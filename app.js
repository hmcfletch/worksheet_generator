(function () {
  'use strict';

  var DEFAULT_NUMBERS = '1-9';
  var DEFAULT_FOCUS = '';
  var DEFAULT_OPS = ['+', '-', '*', '/'];
  var DEFAULT_OPERANDS = 2;
  var DEFAULT_NEG = false;
  var DEFAULT_DEC = false;
  var DEFAULT_FONT_SIZE = 'medium';
  var DEFAULT_LAYOUT = 'horizontal';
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
   * Build equation key for dedupe/sort. For + and *, operands are sorted for canonical key.
   * Each equation has { operands: number[], op, key }.
   */
  function equationKey(operands, op) {
    var parts = Array.isArray(operands) ? operands.slice() : [];
    if (op === '+' || op === '*') {
      parts.sort(function (a, b) { return a - b; });
    }
    return parts.join(' ' + op + ' ');
  }

  /**
   * Generate all N-tuples from pool (with replacement).
   */
  function nTuples(pool, n) {
    if (n <= 0) return [[]];
    var rest = nTuples(pool, n - 1);
    var out = [];
    for (var i = 0; i < pool.length; i++) {
      for (var j = 0; j < rest.length; j++) {
        out.push([pool[i]].concat(rest[j]));
      }
    }
    return out;
  }

  /**
   * Left-to-right subtraction result: (a - b) - c - ...
   */
  function subResult(operands) {
    var r = operands[0];
    for (var i = 1; i < operands.length; i++) {
      r = r - operands[i];
    }
    return r;
  }

  /**
   * Left-to-right division: ((a/b)/c)/... Returns null if any divisor is 0 or (when !allowDec) non-integer step.
   */
  function divResult(operands, allowDec) {
    var r = operands[0];
    for (var i = 1; i < operands.length; i++) {
      if (operands[i] === 0) return null;
      r = r / operands[i];
      if (!allowDec && r !== Math.floor(r)) return null;
    }
    return r;
  }

  /**
   * Build list of candidate equations from numbers, operators, operand count, and options.
   * Each item: { operands: number[], op, key }.
   */
  function buildCandidates(numbers, operators, numOperands, allowNeg, allowDec) {
    var list = [];
    var tuples = nTuples(numbers, numOperands);
    var i, t, op, key;

    for (i = 0; i < tuples.length; i++) {
      t = tuples[i];

      if (operators.indexOf('+') !== -1) {
        key = equationKey(t, '+');
        list.push({ operands: t, op: '+', key: key });
      }
      if (operators.indexOf('-') !== -1) {
        if (!allowNeg && subResult(t) < 0) continue;
        key = equationKey(t, '-');
        list.push({ operands: t, op: '-', key: key });
      }
      if (operators.indexOf('*') !== -1) {
        key = equationKey(t, '*');
        list.push({ operands: t, op: '*', key: key });
      }
      if (operators.indexOf('/') !== -1) {
        if (divResult(t, allowDec) === null) continue;
        key = equationKey(t, '/');
        list.push({ operands: t, op: '/', key: key });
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
   * When focus is specified: keep only equations where at least one operand is in focusSet.
   * If focusSet is empty, keep all.
   */
  function applyFocus(candidates, focusSet) {
    if (!focusSet || focusSet.length === 0) return candidates;
    return candidates.filter(function (eq) {
      var ops = eq.operands;
      if (!Array.isArray(ops)) return false;
      return ops.some(function (n) { return focusSet.indexOf(n) !== -1; });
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
    var numOperands = Math.max(2, Math.min(4, (options.numOperands != null && options.numOperands !== '') ? (options.numOperands | 0) : DEFAULT_OPERANDS));
    var allowNeg = options.allowNegative;
    var allowDec = options.allowDecimal;
    var count = Math.max(1, options.count | 0);
    var variant = options.variant || '';

    if (!numbers.length || !operators.length) return [];

    var pool = effectiveNumberSet(numbers, focus);
    var candidates = buildCandidates(pool, operators, numOperands, allowNeg, allowDec);
    candidates = applyFocus(candidates, focus);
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
    var operandsParam = params.get('operands');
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
    var layout = params.get('layout');
    if (layout !== 'horizontal' && layout !== 'vertical') layout = DEFAULT_LAYOUT;

    var operands = DEFAULT_OPERANDS;
    if (operandsParam != null && operandsParam !== '') {
      var opParsed = parseInt(operandsParam, 10);
      if (!isNaN(opParsed) && opParsed >= 2 && opParsed <= 4) operands = opParsed;
    }

    var count = null;
    if (n != null && n !== '') {
      var parsed = parseInt(n, 10);
      if (!isNaN(parsed) && parsed > 0) count = parsed;
    }

    return {
      numbers: numbers != null && numbers !== '' ? numbers : DEFAULT_NUMBERS,
      focus: focus != null ? focus : DEFAULT_FOCUS,
      operators: operators,
      operands: operands,
      allowNegative: neg === '1',
      allowDecimal: dec === '1',
      count: count,
      variant: v != null && v !== '' ? v : '',
      fontSize: fontSize,
      layout: layout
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
    if (state.operands !== DEFAULT_OPERANDS) p.set('operands', String(state.operands));
    if (state.allowNegative) p.set('neg', '1');
    if (state.allowDecimal) p.set('dec', '1');
    if (state.count != null) p.set('n', String(state.count));
    if (state.fontSize !== DEFAULT_FONT_SIZE) p.set('size', state.fontSize);
    if (state.layout !== DEFAULT_LAYOUT) p.set('layout', state.layout);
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
  var operandsInput = document.getElementById('operands');
  var allowNegCheck = document.getElementById('allowNeg');
  var allowDecCheck = document.getElementById('allowDec');
  var variantInput = document.getElementById('variant');
  var fontSizeSelect = document.getElementById('fontSize');
  var fillPageCheck = document.getElementById('fillPage');
  var countInput = document.getElementById('count');
  var countGroup = document.querySelector('.count-group');
  var negGroup = document.getElementById('negGroup');
  var decGroup = document.getElementById('decGroup');
  var operandsGroup = document.getElementById('operandsGroup');
  var operandsNote = document.getElementById('operandsNote');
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

  function getLayoutFromForm() {
    var radio = form.querySelector('input[name="layout"]:checked');
    return (radio && (radio.value === 'horizontal' || radio.value === 'vertical')) ? radio.value : DEFAULT_LAYOUT;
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
    var operators = getOperatorsFromForm();
    var operandsVal = parseInt(operandsInput.value, 10);
    var operands = (!isNaN(operandsVal) && operandsVal >= 2 && operandsVal <= 4) ? operandsVal : DEFAULT_OPERANDS;
    var additionOnly = operators.length === 1 && operators[0] === '+';
    if (!additionOnly) operands = 2;
    return {
      numbers: numbersInput.value.trim() || DEFAULT_NUMBERS,
      focus: focusInput.value.trim(),
      operators: operators,
      operands: operands,
      allowNegative: allowNegCheck.checked,
      allowDecimal: allowDecCheck.checked,
      count: count,
      fillPage: fillPage,
      variant: variantVal,
      fontSize: fontSizeSelect.value,
      layout: getLayoutFromForm()
    };
  }

  function setFormFromState(state) {
    numbersInput.value = state.numbers;
    focusInput.value = state.focus;
    form.querySelectorAll('input[name="op"]').forEach(function (el) {
      el.checked = state.operators.indexOf(el.value) !== -1;
    });
    var additionOnly = state.operators && state.operators.length === 1 && state.operators[0] === '+';
    var operands = (state.operands != null && state.operands >= 2 && state.operands <= 4) ? state.operands : DEFAULT_OPERANDS;
    if (!additionOnly) operands = 2;
    operandsInput.value = String(operands);
    allowNegCheck.checked = state.allowNegative;
    allowDecCheck.checked = state.allowDecimal;
    variantInput.value = state.variant || '';
    fontSizeSelect.value = state.fontSize || DEFAULT_FONT_SIZE;
    var layout = state.layout === 'vertical' ? 'vertical' : 'horizontal';
    form.querySelectorAll('input[name="layout"]').forEach(function (el) {
      el.checked = el.value === layout;
    });
    fillPageCheck.checked = state.count == null;
    if (fillPageCheck.checked) {
      countInput.value = String(getFillPageCount(state.fontSize));
    } else {
      countInput.value = state.count != null ? String(state.count) : '';
    }
    updateCountGroupDisplay();
    updateOperandsVisibility();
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
    updateOperandsVisibility();
  }

  function updateOperandsVisibility() {
    var ops = getOperatorsFromForm();
    var additionOnly = ops.length === 1 && ops[0] === '+';
    operandsGroup.classList.toggle('operands-restricted', !additionOnly);
    operandsInput.disabled = !additionOnly;
    operandsInput.max = additionOnly ? '4' : '2';
    if (!additionOnly) {
      operandsInput.value = '2';
    }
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
      'Operands: ' + (state.operands != null ? state.operands : DEFAULT_OPERANDS),
      'Focus: ' + focus,
      'Operators: ' + opSym,
      state.operators.indexOf('-') !== -1 ? (state.allowNegative ? 'Negatives allowed' : 'No negatives') : null,
      state.operators.indexOf('/') !== -1 ? (state.allowDecimal ? 'Fractions allowed' : 'Whole numbers only') : null
    ].filter(Boolean);
    if (variantLabel) parts.push('Variant: ' + variantLabel);
    return parts.join(' | ');
  }

  /**
   * For commutative ops (+ *), shuffle operand order for display (deterministic from variant + index).
   */
  function renderEquation(eq, index, variant) {
    var sym = OP_SYMBOLS[eq.op];
    var operandsArr = Array.isArray(eq.operands) ? eq.operands : (eq.a != null && eq.b != null ? [eq.a, eq.b] : []);
    var operands = operandsArr.slice();
    if (eq.op === '+' || eq.op === '*') {
      var seed = hashString((variant || '') + eq.key + String(index));
      operands = seededShuffle(operands, mulberry32(seed));
    }
    var row = document.createElement('div');
    row.className = 'equation-row';
    var html = '';
    for (var i = 0; i < operands.length; i++) {
      if (i > 0) html += '<span class="op">' + sym + '</span>';
      html += '<span class="num">' + operands[i] + '</span>';
    }
    html += '<span class="eq">=</span><span class="blank"></span>';
    row.innerHTML = html;
    return row;
  }

  /**
   * Vertical layout: stacked, right-aligned for column alignment (carrying/borrowing).
   * One equation block with operator on the left of subsequent rows, then answer blank.
   */
  function renderEquationVertical(eq, index, variant) {
    var sym = OP_SYMBOLS[eq.op];
    var operandsArr = Array.isArray(eq.operands) ? eq.operands : (eq.a != null && eq.b != null ? [eq.a, eq.b] : []);
    var operands = operandsArr.slice();
    if (eq.op === '+' || eq.op === '*') {
      var seed = hashString((variant || '') + eq.key + String(index));
      operands = seededShuffle(operands, mulberry32(seed));
    }
    var maxLen = 1;
    for (var i = 0; i < operands.length; i++) {
      var len = String(operands[i]).length;
      if (len > maxLen) maxLen = len;
    }
    var block = document.createElement('div');
    block.className = 'equation-block equation-block-vertical';
    block.setAttribute('data-digit-width', String(maxLen));
    var html = '';
    for (var i = 0; i < operands.length; i++) {
      var numStr = String(operands[i]);
      if (i === 0) {
        html += '<div class="equation-line equation-line-num"><span class="num">' + numStr + '</span></div>';
      } else {
        html += '<div class="equation-line equation-line-op"><span class="op-left">' + sym + '</span><span class="num">' + numStr + '</span></div>';
      }
    }
    html += '<div class="equation-line equation-answer"><span class="blank"></span></div>';
    block.innerHTML = html;
    block.style.minWidth = (maxLen + 2) + 'ch';
    return block;
  }

  function render() {
    var state = getStateFromForm();
    var numbers = parseRangeString(state.numbers);
    var focus = parseRangeString(state.focus);

    worksheetPaper.className = 'worksheet-paper font-size-' + (state.fontSize || DEFAULT_FONT_SIZE) +
      (state.layout === 'vertical' ? ' layout-vertical' : '');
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
      numOperands: state.operands,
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
    var isVertical = state.layout === 'vertical';
    equations.forEach(function (eq, index) {
      equationsContainer.appendChild(isVertical
        ? renderEquationVertical(eq, index, state.variant)
        : renderEquation(eq, index, state.variant));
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
