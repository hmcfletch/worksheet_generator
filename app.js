(function () {
  'use strict';

  var DEFAULT_NUMBERS = '1-9';
  var DEFAULT_FOCUS = '';
  var DEFAULT_OPS = ['+', '-', '*', '/'];
  var DEFAULT_NEG = false;
  var DEFAULT_DEC = false;
  var DEFAULT_FONT_SIZE = 'medium';
  var OP_SYMBOLS = { '+': '+', '-': '−', '*': '×', '/': '÷' };

  /**
   * Number of equations that fill one page for each font size (2 columns).
   */
  var FILL_PAGE_COUNT_BY_SIZE = { small: 50, medium: 38, large: 26 };
  function getFillPageCount(fontSize) {
    return FILL_PAGE_COUNT_BY_SIZE[fontSize] || FILL_PAGE_COUNT_BY_SIZE.medium;
  }

  /**
   * Parse a range string like "1-4,7,8" into a sorted array of integers [1,2,3,4,7,8].
   * Invalid tokens or ranges (min > max) are skipped. Returns [] if nothing valid.
   */
  function parseRangeString(str) {
    if (typeof str !== 'string' || !str.trim()) return [];
    var seen = {};
    var parts = str.split(',').map(function (p) { return p.trim(); });
    for (var i = 0; i < parts.length; i++) {
      var part = parts[i];
      if (part.indexOf('-') !== -1) {
        var rangeParts = part.split('-').map(function (x) { return x.trim(); });
        if (rangeParts.length !== 2) continue;
        var min = parseInt(rangeParts[0], 10);
        var max = parseInt(rangeParts[1], 10);
        if (isNaN(min) || isNaN(max) || min > max) continue;
        for (var n = min; n <= max; n++) seen[n] = true;
      } else {
        var num = parseInt(part, 10);
        if (!isNaN(num)) seen[num] = true;
      }
    }
    return Object.keys(seen).map(Number).sort(function (a, b) { return a - b; });
  }

  /**
   * Simple string hash for seeding (djb2-style).
   */
  function hashString(str) {
    var h = 5381;
    for (var i = 0; i < str.length; i++) {
      h = ((h << 5) + h) + str.charCodeAt(i) | 0;
    }
    return h >>> 0;
  }

  /**
   * Mulberry32 seeded PRNG. Returns a function that returns next uint32.
   */
  function mulberry32(seed) {
    return function () {
      var t = seed += 0x6D2B79F5;
      t = Math.imul(t ^ t >>> 15, t | 1);
      t ^= t + Math.imul(t ^ t >>> 7, t | 61);
      return (t ^ t >>> 14) >>> 0;
    };
  }

  /**
   * Fisher–Yates shuffle using a seeded next() that returns 0..(2^32-1).
   */
  function seededShuffle(arr, next) {
    var a = arr.slice();
    for (var i = a.length - 1; i > 0; i--) {
      var j = (next() % (i + 1)) >>> 0;
      var tmp = a[i];
      a[i] = a[j];
      a[j] = tmp;
    }
    return a;
  }

  /**
   * Build equation key for dedupe/sort: "a op b" with a <= b for + and *.
   */
  function equationKey(eq) {
    var a = eq.a, b = eq.b, op = eq.op;
    if ((op === '+' || op === '*') && a > b) {
      a = eq.b;
      b = eq.a;
    }
    return a + ' ' + op + ' ' + b;
  }

  /**
   * Build list of candidate equations from numbers, operators, and options.
   * Each item: { a, b, op, key }.
   */
  function buildCandidates(numbers, operators, allowNeg, allowDec) {
    var list = [];
    var i, j, a, b, key;

    for (i = 0; i < numbers.length; i++) {
      for (j = 0; j < numbers.length; j++) {
        a = numbers[i];
        b = numbers[j];

        if (operators.indexOf('+') !== -1) {
          key = equationKey({ a: a, b: b, op: '+' });
          list.push({ a: a, b: b, op: '+', key: key });
        }
        if (operators.indexOf('-') !== -1) {
          if (!allowNeg && a < b) continue;
          key = equationKey({ a: a, b: b, op: '-' });
          list.push({ a: a, b: b, op: '-', key: key });
        }
        if (operators.indexOf('*') !== -1) {
          key = equationKey({ a: a, b: b, op: '*' });
          list.push({ a: a, b: b, op: '*', key: key });
        }
        if (operators.indexOf('/') !== -1 && b !== 0) {
          if (!allowDec && a % b !== 0) continue;
          key = equationKey({ a: a, b: b, op: '/' });
          list.push({ a: a, b: b, op: '/', key: key });
        }
      }
    }

    return list;
  }

  /**
   * Dedupe by key, then sort by key for determinism.
   */
  function dedupeAndSort(candidates) {
    var byKey = {};
    for (var i = 0; i < candidates.length; i++) {
      var c = candidates[i];
      if (!byKey[c.key]) byKey[c.key] = c;
    }
    return Object.keys(byKey).sort().map(function (k) { return byKey[k]; });
  }

  /**
   * When focus is specified: keep only equations where one operand is in focusSet
   * and the other is in numbersSet (order either way). So e.g. 10+3 and 4+10 are ok;
   * 10+10 and 3+4 are not.
   * If focusSet is empty, keep all.
   */
  function applyFocus(candidates, focusSet, numbersSet) {
    if (!focusSet || focusSet.length === 0) return candidates;
    return candidates.filter(function (eq) {
      var aInFocus = focusSet.indexOf(eq.a) !== -1;
      var bInFocus = focusSet.indexOf(eq.b) !== -1;
      var aInNumbers = numbersSet.indexOf(eq.a) !== -1;
      var bInNumbers = numbersSet.indexOf(eq.b) !== -1;
      return (aInFocus && bInNumbers) || (aInNumbers && bInFocus);
    });
  }

  /** Minimum number of equations between repeats of the same equation */
  var MIN_GAP_BETWEEN_REPEATS = 10;

  /**
   * Generate final equation list: build → focus → dedupe/sort → fill to N with repeats.
   * When we need more than unique equations, we start over from the pool. Repeated
   * equations are spaced at least MIN_GAP_BETWEEN_REPEATS apart (same equation not
   * within that many positions of itself).
   */
  /**
   * When focus numbers are specified, the pool for building equations is numbers ∪ focus
   * so that focus numbers outside the Numbers range (e.g. Focus: 5, 10 with Numbers: 1-9)
   * still produce equations containing them.
   */
  function effectiveNumberSet(numbers, focus) {
    if (!focus || focus.length === 0) return numbers;
    var seen = {};
    numbers.forEach(function (n) { seen[n] = true; });
    focus.forEach(function (n) { seen[n] = true; });
    return Object.keys(seen).map(Number).sort(function (a, b) { return a - b; });
  }

  function generateEquations(options) {
    var numbers = options.numbers;
    var focus = options.focus || [];
    var operators = options.operators;
    var allowNeg = options.allowNegative;
    var allowDec = options.allowDecimal;
    var count = Math.max(1, options.count | 0);
    var variant = options.variant || '';

    if (!numbers.length || !operators.length) return [];

    var pool = effectiveNumberSet(numbers, focus);
    var candidates = buildCandidates(pool, operators, allowNeg, allowDec);
    candidates = applyFocus(candidates, focus, numbers);
    candidates = dedupeAndSort(candidates);

    if (candidates.length === 0) return [];

    var seed = hashString('v' + variant);
    var next = mulberry32(seed);
    var result = [];
    var recent = []; /* keys of last MIN_GAP_BETWEEN_REPEATS equations */

    for (var i = 0; i < count; i++) {
      var available = candidates.filter(function (eq) {
        return recent.indexOf(eq.key) === -1;
      });
      var pick;
      if (available.length === 0) {
        pick = candidates.filter(function (eq) { return eq.key === recent[0]; })[0];
      } else {
        pick = available[(next() % available.length) >>> 0];
      }
      result.push(pick);
      recent.push(pick.key);
      if (recent.length > MIN_GAP_BETWEEN_REPEATS) recent.shift();
    }
    return result;
  }

  /**
   * Read state from URL. Returns object with numbers, focus, operators, allowNegative, allowDecimal, count, variant.
   */
  function readStateFromUrl() {
    var params = new URLSearchParams(window.location.search);
    var numbers = params.get('numbers');
    var focus = params.get('focus');
    var ops = params.get('ops');
    var neg = params.get('neg');
    var dec = params.get('dec');
    var n = params.get('n');
    var v = params.get('v');
    var size = params.get('size');

    var operators = [];
    if (ops) {
      var map = { '+': '+', '-': '-', '*': '*', '/': '/' };
      ops.split(',').forEach(function (x) {
        x = x.trim();
        if (map[x]) operators.push(map[x]);
      });
    }
    if (operators.length === 0) operators = DEFAULT_OPS.slice();

    var fontSize = size === 'small' || size === 'medium' || size === 'large' ? size : DEFAULT_FONT_SIZE;

    var count = null;
    if (n != null && n !== '') {
      var parsed = parseInt(n, 10);
      if (!isNaN(parsed) && parsed > 0) count = parsed;
    }

    return {
      numbers: numbers != null && numbers !== '' ? numbers : DEFAULT_NUMBERS,
      focus: focus != null ? focus : DEFAULT_FOCUS,
      operators: operators,
      allowNegative: neg === '1',
      allowDecimal: dec === '1',
      count: count,
      variant: v != null && v !== '' ? v : '',
      fontSize: fontSize
    };
  }

  /**
   * Build URL search string from state (only non-defaults if desired; here we include all for reproducibility).
   */
  function buildSearchParams(state) {
    var p = new URLSearchParams();
    if (state.numbers !== DEFAULT_NUMBERS) p.set('numbers', state.numbers);
    if (state.focus !== DEFAULT_FOCUS) p.set('focus', state.focus);
    if (state.operators.length !== DEFAULT_OPS.length || state.operators.join(',') !== DEFAULT_OPS.join(',')) {
      p.set('ops', state.operators.join(','));
    }
    if (state.allowNegative) p.set('neg', '1');
    if (state.allowDecimal) p.set('dec', '1');
    if (state.count != null) p.set('n', String(state.count));
    if (state.fontSize !== DEFAULT_FONT_SIZE) p.set('size', state.fontSize);
    if (state.variant) p.set('v', state.variant);
    return p.toString();
  }

  function pushUrl(state) {
    var q = buildSearchParams(state);
    var url = q ? window.location.pathname + '?' + q : window.location.pathname;
    window.history.replaceState({}, '', url);
  }

  /**
   * Generate a new random variant string.
   */
  function newVariant() {
    var chars = 'abcdefghijklmnopqrstuvwxyz0123456789';
    var s = '';
    for (var i = 0; i < 6; i++) {
      s += chars[Math.floor(Math.random() * chars.length)];
    }
    return s;
  }

  // --- DOM and app state ---
  var form = document.getElementById('worksheetForm');
  var numbersInput = document.getElementById('numbers');
  var focusInput = document.getElementById('focus');
  var allowNegCheck = document.getElementById('allowNeg');
  var allowDecCheck = document.getElementById('allowDec');
  var variantInput = document.getElementById('variant');
  var fontSizeSelect = document.getElementById('fontSize');
  var fillPageCheck = document.getElementById('fillPage');
  var countInput = document.getElementById('count');
  var countGroup = document.querySelector('.count-group');
  var negGroup = document.getElementById('negGroup');
  var decGroup = document.getElementById('decGroup');
  var validationEl = document.getElementById('validationMessage');
  var worksheetPaper = document.getElementById('worksheetPaper');
  var equationsContainer = document.getElementById('equationsContainer');
  var worksheetFooter = document.getElementById('worksheetFooter');
  var newWorksheetBtn = document.getElementById('newWorksheetBtn');
  var printBtn = document.getElementById('printBtn');

  function getOperatorsFromForm() {
    var ops = [];
    form.querySelectorAll('input[name="op"]:checked').forEach(function (el) {
      ops.push(el.value);
    });
    return ops;
  }

  function getStateFromForm() {
    var variantVal = variantInput.value.trim();
    var fillPage = fillPageCheck.checked;
    var count = null;
    if (!fillPage) {
      var countVal = countInput.value.trim();
      if (countVal !== '') {
        var parsed = parseInt(countVal, 10);
        if (!isNaN(parsed) && parsed > 0) count = parsed;
      }
    }
    return {
      numbers: numbersInput.value.trim() || DEFAULT_NUMBERS,
      focus: focusInput.value.trim(),
      operators: getOperatorsFromForm(),
      allowNegative: allowNegCheck.checked,
      allowDecimal: allowDecCheck.checked,
      count: count,
      fillPage: fillPage,
      variant: variantVal,
      fontSize: fontSizeSelect.value
    };
  }

  function setFormFromState(state) {
    numbersInput.value = state.numbers;
    focusInput.value = state.focus;
    form.querySelectorAll('input[name="op"]').forEach(function (el) {
      el.checked = state.operators.indexOf(el.value) !== -1;
    });
    allowNegCheck.checked = state.allowNegative;
    allowDecCheck.checked = state.allowDecimal;
    variantInput.value = state.variant || '';
    fontSizeSelect.value = state.fontSize || DEFAULT_FONT_SIZE;
    fillPageCheck.checked = state.count == null;
    if (fillPageCheck.checked) {
      countInput.value = String(getFillPageCount(state.fontSize));
    } else {
      countInput.value = state.count != null ? String(state.count) : '';
    }
    updateCountGroupDisplay();
  }

  function updateCountGroupDisplay() {
    var fillPage = fillPageCheck.checked;
    var maxPerPage = getFillPageCount(fontSizeSelect.value);
    countGroup.classList.toggle('fill-page-checked', fillPage);
    countInput.setAttribute('max', String(maxPerPage));
    if (fillPage) {
      countInput.value = String(maxPerPage);
    }
  }

  function updateConditionalVisibility() {
    var ops = getOperatorsFromForm();
    negGroup.classList.toggle('visible', ops.indexOf('-') !== -1);
    decGroup.classList.toggle('visible', ops.indexOf('/') !== -1);
  }

  function setValidation(message, isError) {
    validationEl.textContent = message || '';
    validationEl.className = 'validation-message' + (isError ? ' error' : '');
  }

  function formatFooterSummary(state, variantLabel) {
    var numbers = state.numbers;
    var focus = state.focus ? state.focus : 'none';
    var opSym = state.operators.map(function (o) { return OP_SYMBOLS[o]; }).join(' ');
    var parts = [
      'Numbers: ' + numbers,
      'Focus: ' + focus,
      'Operators: ' + opSym,
      state.operators.indexOf('-') !== -1 ? (state.allowNegative ? 'Negatives allowed' : 'No negatives') : null,
      state.operators.indexOf('/') !== -1 ? (state.allowDecimal ? 'Fractions allowed' : 'Whole numbers only') : null
    ].filter(Boolean);
    if (variantLabel) parts.push('Variant: ' + variantLabel);
    return parts.join(' | ');
  }

  /**
   * For commutative ops (+ *), randomly swap operand order so focus numbers
   * appear in either position. Uses variant + index for deterministic result.
   */
  function renderEquation(eq, index, variant) {
    var sym = OP_SYMBOLS[eq.op];
    var left = eq.a;
    var right = eq.b;
    if (eq.op === '+' || eq.op === '*') {
      var swapSeed = hashString((variant || '') + eq.key + String(index));
      if ((swapSeed % 2) === 1) {
        left = eq.b;
        right = eq.a;
      }
    }
    var row = document.createElement('div');
    row.className = 'equation-row';
    row.innerHTML =
      '<span class="num">' + left + '</span>' +
      '<span class="op">' + sym + '</span>' +
      '<span class="num">' + right + '</span>' +
      '<span class="eq">=</span>' +
      '<span class="blank"></span>';
    return row;
  }

  function render() {
    var state = getStateFromForm();
    var numbers = parseRangeString(state.numbers);
    var focus = parseRangeString(state.focus);

    worksheetPaper.className = 'worksheet-paper font-size-' + (state.fontSize || DEFAULT_FONT_SIZE);
    updateConditionalVisibility();
    updateCountGroupDisplay();

    if (numbers.length === 0) {
      setValidation('Please enter a valid numbers range (e.g. 1-9 or 1-4,7,8).', true);
      equationsContainer.innerHTML = '';
      worksheetFooter.textContent = '';
      return;
    }

    if (state.operators.length === 0) {
      setValidation('Select at least one operator.', true);
      equationsContainer.innerHTML = '';
      worksheetFooter.textContent = '';
      return;
    }

    var maxPerPage = getFillPageCount(state.fontSize);
    var effectiveCount = state.count != null ? state.count : maxPerPage;

    if (!state.fillPage && effectiveCount > maxPerPage) {
      setValidation('Cannot use more than ' + maxPerPage + ' equations (one page maximum).', true);
      equationsContainer.innerHTML = '';
      worksheetFooter.textContent = '';
      return;
    }

    var equations = generateEquations({
      numbers: numbers,
      focus: focus,
      operators: state.operators,
      allowNegative: state.allowNegative,
      allowDecimal: state.allowDecimal,
      count: effectiveCount,
      variant: state.variant
    });

    if (equations.length === 0) {
      setValidation('No equations match the focus numbers. Try broader numbers or focus.', true);
      equationsContainer.innerHTML = '';
      worksheetFooter.textContent = '';
      return;
    }

    setValidation('');
    equationsContainer.innerHTML = '';
    equations.forEach(function (eq, index) {
      equationsContainer.appendChild(renderEquation(eq, index, state.variant));
    });

    var variantLabel = state.variant || 'default';
    worksheetFooter.textContent = formatFooterSummary(state, variantLabel);
  }

  function syncUrlAndRender() {
    var state = getStateFromForm();
    pushUrl(state);
    render();
  }

  form.addEventListener('input', function (e) {
    if (e.target === countInput && fillPageCheck.checked) {
      var fillVal = getFillPageCount(fontSizeSelect.value);
      var parsed = parseInt(countInput.value, 10);
      if (!isNaN(parsed) && parsed !== fillVal) {
        fillPageCheck.checked = false;
      }
    }
    syncUrlAndRender();
  });
  form.addEventListener('change', function (e) {
    if (e.target === fillPageCheck && fillPageCheck.checked) {
      countInput.value = String(getFillPageCount(fontSizeSelect.value));
    }
    syncUrlAndRender();
  });

  newWorksheetBtn.addEventListener('click', function () {
    variantInput.value = newVariant();
    syncUrlAndRender();
  });

  printBtn.addEventListener('click', function () {
    window.print();
  });

  // Tooltip: position popup with viewport margins, size to content
  var tooltipPopup = document.getElementById('tooltipPopup');
  var VIEWPORT_MARGIN = 16;
  function showTooltip(icon, text) {
    if (!text) return;
    tooltipPopup.textContent = text;
    tooltipPopup.classList.add('visible');
    tooltipPopup.setAttribute('aria-hidden', 'false');
    tooltipPopup.style.left = '-9999px';
    tooltipPopup.style.top = '0';
    var rect = icon.getBoundingClientRect();
    var tw = tooltipPopup.offsetWidth;
    var th = tooltipPopup.offsetHeight;
    var left = rect.left + rect.width / 2 - tw / 2;
    left = Math.max(VIEWPORT_MARGIN, Math.min(left, window.innerWidth - tw - VIEWPORT_MARGIN));
    var top = rect.top - th - 4;
    tooltipPopup.style.left = left + 'px';
    tooltipPopup.style.top = top + 'px';
  }
  function hideTooltip() {
    tooltipPopup.classList.remove('visible');
    tooltipPopup.setAttribute('aria-hidden', 'true');
  }
  document.querySelectorAll('.info-icon').forEach(function (icon) {
    icon.addEventListener('mouseenter', function () {
      var text = icon.getAttribute('data-tooltip');
      showTooltip(icon, text);
    });
    icon.addEventListener('mouseleave', hideTooltip);
  });

  // Initial load from URL; if no variant in URL, generate one and update URL
  (function init() {
    var state = readStateFromUrl();
    if (!state.variant) {
      state.variant = newVariant();
    }
    setFormFromState(state);
    pushUrl(state);
    render();
  })();
})();
