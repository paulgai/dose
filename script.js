"use strict";

const miceGrid = document.getElementById("miceGrid");
const doseSlider = document.getElementById("doseSlider");
const doseValue = document.getElementById("doseValue");
const doseEquivalence = document.getElementById("doseEquivalence");
const doseDownBtn = document.getElementById("doseDownBtn");
const doseUpBtn = document.getElementById("doseUpBtn");
const irradiationButton = document.querySelector(".irradiation-button");
const radiationEffects = document.getElementById("radiationEffects");
const playBtn = document.getElementById("playBtn");
const pauseBtn = document.getElementById("pauseBtn");
const restartBtn = document.getElementById("restartBtn");
const backBtn = document.getElementById("backBtn");
const nextBtn = document.getElementById("nextBtn");
const chartGrid = document.getElementById("chartGrid");
const chartTicks = document.getElementById("chartTicks");
const savedCurves = document.getElementById("savedCurves");
const chartBars = document.getElementById("chartBars");
const impactChart = document.getElementById("impactChart");
const impactArea = document.getElementById("impactArea");
const impactPath = document.getElementById("impactPath");
const impactMarker = document.getElementById("impactMarker");
const savedCurveHoverMarker = document.getElementById("savedCurveHoverMarker");
const timeDisplay = document.getElementById("timeDisplay");
const affectedDisplay = document.getElementById("affectedDisplay");
const doseDisplay = document.getElementById("doseDisplay");
const doseLogBody = document.getElementById("doseLogBody");
const chartTooltip = document.getElementById("chartTooltip");
const saveCurveBtn = document.getElementById("saveCurveBtn");
const clearSavedCurvesBtn = document.getElementById("clearSavedCurvesBtn");

const TOTAL_MICE = 100;
const MAX_MONTHS = 24;
const DAYS_PER_MONTH = 30;
const MAX_DAYS = Math.round(MAX_MONTHS * DAYS_PER_MONTH);
const TIME_STEP_DAYS = 10;
const DOSE_SLIDER_BREAK = 1050;
const DOSE_SLIDER_MAX = 1500;
const PLAYBACK_DAY_STEP = TIME_STEP_DAYS;
const PLAYBACK_INTERVAL_MS = 140;
const HAZARD_PARAMS = {
  a: 0.0016664,
  b: 0.00000287,
  c: 0.003,
  k: 5,
  L: 2,
  A: 0.05,
  m: 8,
  D_th: 5,
  k_d: 12,
  L_d: 0.3,
  immediateKillK: 1.2,
  immediateKillD50: 18,
};
const CHART = {
  left: 88,
  right: 748,
  top: 36,
  bottom: 448,
};

const simulationState = {
  cumulativeDose: 0,
  doseEvents: [],
  currentDay: 0,
  isPlaying: false,
  timerId: null,
  series: [],
  mouseCells: [],
  deadMouseIndices: new Set(),
  mouseMotionTimers: [],
  savedCurvePaths: [],
};

function sliderToDose(rawValue) {
  const position = Number(rawValue);

  if (position <= DOSE_SLIDER_BREAK) {
    return Math.round(((position / DOSE_SLIDER_BREAK) * 10) * 10) / 10;
  }

  return (
    10 +
    Math.round(
      (((position - DOSE_SLIDER_BREAK) / (DOSE_SLIDER_MAX - DOSE_SLIDER_BREAK)) *
        20) *
        10,
    ) /
      10
  );
}

function clampSliderValue(value) {
  if (!doseSlider) {
    return value;
  }

  const min = Number(doseSlider.min);
  const max = Number(doseSlider.max);
  return Math.min(max, Math.max(min, value));
}

function doseToSliderValue(targetDose) {
  const dose = Math.min(30, Math.max(0, targetDose));

  if (dose <= 10) {
    return Math.round((dose / 10) * DOSE_SLIDER_BREAK);
  }

  return Math.round(
    DOSE_SLIDER_BREAK +
      ((dose - 10) / 20) * (DOSE_SLIDER_MAX - DOSE_SLIDER_BREAK),
  );
}

function formatDose(value) {
  return `Δόση: ${value.toFixed(1)} Gy`;
}

function formatChestXRayEquivalence(value) {
  const chestXRayCount = Math.round(value * 10000);
  return `Ισοδυναμεί με περίπου ${chestXRayCount.toLocaleString("en-US")} ακτινογραφίες θώρακος.`;
}

function getDoseIntensity(dose) {
  return Math.min(Math.max(dose / 30, 0), 1);
}

function dayToMonth(day) {
  return day / DAYS_PER_MONTH;
}

function monthToX(month) {
  return CHART.left + (month / MAX_MONTHS) * (CHART.right - CHART.left);
}

function xToMonth(x) {
  const clampedX = Math.min(CHART.right, Math.max(CHART.left, x));
  return ((clampedX - CHART.left) / (CHART.right - CHART.left)) * MAX_MONTHS;
}

function countToY(count) {
  return CHART.bottom - (count / TOTAL_MICE) * (CHART.bottom - CHART.top);
}

function formatDoseLabel(value) {
  return `${value.toFixed(1)} Gy`;
}

function logistic(value) {
  return 1 / (1 + Math.exp(-value));
}

function getDoseStatsUpToMonth(month, doseEvents) {
  let totalDose = 0;
  let lastExposureMonth = null;
  let thresholdCrossMonth = null;

  doseEvents
    .filter((event) => dayToMonth(event.timeDay) <= month)
    .sort((left, right) => left.timeDay - right.timeDay)
    .forEach((event) => {
      const eventMonth = dayToMonth(event.timeDay);
      totalDose += event.dose;
      lastExposureMonth = eventMonth;

      if (thresholdCrossMonth === null && totalDose >= HAZARD_PARAMS.D_th) {
        thresholdCrossMonth = eventMonth;
      }
    });

  return {
    totalDose,
    lastExposureMonth,
    thresholdCrossMonth,
  };
}

function deterministicHazard(month, doseStats) {
  const { A, m, D_th, k_d, L_d } = HAZARD_PARAMS;
  const { totalDose, lastExposureMonth, thresholdCrossMonth } = doseStats;

  if (lastExposureMonth === null) {
    return 0;
  }

  const activationMonth =
    thresholdCrossMonth !== null ? thresholdCrossMonth : lastExposureMonth;
  const doseGate = logistic(m * (totalDose - D_th));
  const timeGate = logistic(k_d * (month - activationMonth - L_d));

  return A * doseGate * timeGate;
}

function immediateKillFraction(dose) {
  const { immediateKillK, immediateKillD50 } = HAZARD_PARAMS;
  return logistic(immediateKillK * (dose - immediateKillD50));
}

function immediateDeathsUpToMonth(month, doseEvents) {
  let survivors = TOTAL_MICE;

  doseEvents
    .filter((event) => dayToMonth(event.timeDay) <= month)
    .sort((left, right) => left.timeDay - right.timeDay)
    .forEach((event) => {
      const deathsNow = survivors * immediateKillFraction(event.dose);
      survivors -= deathsNow;
    });

  return TOTAL_MICE - survivors;
}

function totalHazard(month, doseEvents) {
  const { a, b, c, k, L } = HAZARD_PARAMS;
  const doseStats = getDoseStatsUpToMonth(month, doseEvents);
  const doseContribution = doseEvents.reduce((sum, event) => {
    const eventMonth = dayToMonth(event.timeDay);

    if (eventMonth > month) {
      return sum;
    }

    return (
      sum + (c * event.dose) / (1 + Math.exp(-k * (month - eventMonth - L)))
    );
  }, 0);

  return (
    a + b * month + doseContribution + deterministicHazard(month, doseStats)
  );
}

function integrateHazard(tDay, doseEvents, dtDays = TIME_STEP_DAYS) {
  let integral = 0;

  for (let uDay = 0; uDay < tDay; uDay += dtDays) {
    integral +=
      totalHazard(dayToMonth(uDay), doseEvents) * (dtDays / DAYS_PER_MONTH);
  }

  return integral;
}

function estimatedDeaths(tDay, doseEvents) {
  const tMonth = dayToMonth(tDay);
  const immediateDeaths = immediateDeathsUpToMonth(tMonth, doseEvents);
  const survivorsAfterImmediate = TOTAL_MICE - immediateDeaths;
  const H = integrateHazard(tDay, doseEvents);
  const delayedDeaths = survivorsAfterImmediate * (1 - Math.exp(-H));

  return Math.min(TOTAL_MICE, immediateDeaths + delayedDeaths);
}

function renderDoseLog() {
  if (!doseLogBody) {
    return;
  }

  if (simulationState.doseEvents.length === 0) {
    doseLogBody.innerHTML =
      '<div class="dose-log-empty">Δεν έχει δοθεί ακόμα δόση.</div>';
    return;
  }

  doseLogBody.innerHTML = simulationState.doseEvents
    .map((event) => {
      return `
        <div class="dose-log-row" role="row">
          <span role="cell">${formatDoseLabel(event.dose)}</span>
          <span role="cell">ημέρα ${event.timeDay}</span>
        </div>
      `;
    })
    .join("");
}

function recomputeCumulativeDose() {
  simulationState.cumulativeDose = simulationState.doseEvents.reduce(
    (sum, event) => sum + event.dose,
    0,
  );
}

function buildSeries(doseEvents) {
  const data = [{ day: 0, month: 0, affected: 0 }];

  for (let day = TIME_STEP_DAYS; day <= MAX_DAYS; day += TIME_STEP_DAYS) {
    data.push({
      day,
      month: dayToMonth(day),
      affected: Math.min(TOTAL_MICE, estimatedDeaths(day, doseEvents)),
    });
  }

  return data;
}

function createSvgNode(tagName, attributes) {
  const node = document.createElementNS("http://www.w3.org/2000/svg", tagName);

  Object.entries(attributes).forEach(([key, value]) => {
    node.setAttribute(key, String(value));
  });

  return node;
}

function buildCurvePath(points) {
  if (points.length === 0) {
    return "";
  }

  return `M ${points.join(" L ")}`;
}

function getChartPointerPosition(event) {
  if (!impactChart) {
    return { x: 0, y: 0 };
  }

  const rect = impactChart.getBoundingClientRect();
  const scaleX = rect.width > 0 ? 800 / rect.width : 1;
  const scaleY = rect.height > 0 ? 520 / rect.height : 1;

  return {
    x: (event.clientX - rect.left) * scaleX,
    y: (event.clientY - rect.top) * scaleY,
  };
}

function getNearestSeriesPoint(series, chartX) {
  if (!series || series.length === 0) {
    return null;
  }

  const approximateDay =
    Math.round((xToMonth(chartX) * DAYS_PER_MONTH) / TIME_STEP_DAYS) *
    TIME_STEP_DAYS;
  const clampedDay = Math.min(MAX_DAYS, Math.max(0, approximateDay));

  return (
    series.find((point) => point.day === clampedDay) ??
    series[series.length - 1] ??
    null
  );
}

function formatTooltipHtml(point) {
  return `t = ${point.day} \u03b7\u03bc\u03ad\u03c1\u03b5\u03c2 (${point.month.toFixed(1)} \u03bc\u03ae\u03bd\u03b5\u03c2)<br>\u0398\u03ac\u03bd\u03b1\u03c4\u03bf\u03b9 = ${Math.round(point.affected)}`;
}

function showSavedCurveMarker(point) {
  if (!savedCurveHoverMarker || !point) {
    return;
  }

  savedCurveHoverMarker.setAttribute("cx", monthToX(point.month));
  savedCurveHoverMarker.setAttribute("cy", countToY(point.affected));
  savedCurveHoverMarker.setAttribute("r", point.day === 0 ? "0" : "6");
}

function hideSavedCurveMarker() {
  if (!savedCurveHoverMarker) {
    return;
  }

  savedCurveHoverMarker.setAttribute("r", "0");
}

function renderSavedCurves() {
  if (!savedCurves) {
    return;
  }

  savedCurves.innerHTML = "";
  hideSavedCurveMarker();

  simulationState.savedCurvePaths.forEach((savedCurve) => {
    const path = createSvgNode("path", {
      class: "chart-saved-path",
      d: savedCurve.pathData,
    });
    const hitPath = createSvgNode("path", {
      class: "chart-saved-hit",
      d: savedCurve.pathData,
    });

    hitPath.addEventListener("mouseenter", (event) => {
      const pointer = getChartPointerPosition(event);
      const point = getNearestSeriesPoint(savedCurve.series, pointer.x);

      if (!point) {
        return;
      }

      showSavedCurveMarker(point);
      showChartTooltip(event, point);
    });
    hitPath.addEventListener("mousemove", (event) => {
      const pointer = getChartPointerPosition(event);
      const point = getNearestSeriesPoint(savedCurve.series, pointer.x);

      if (!point) {
        return;
      }

      showSavedCurveMarker(point);
      moveChartTooltip(event, point);
    });
    hitPath.addEventListener("mouseleave", () => {
      hideSavedCurveMarker();
      hideChartTooltip();
    });

    savedCurves.appendChild(path);
    savedCurves.appendChild(hitPath);
  });
}

function randomSample(items, count) {
  const pool = [...items];
  const selected = [];

  for (let i = 0; i < count && pool.length > 0; i += 1) {
    const pickIndex = Math.floor(Math.random() * pool.length);
    selected.push(pool[pickIndex]);
    pool.splice(pickIndex, 1);
  }

  return selected;
}

function setMouseCellState(index, isDead) {
  const cell = simulationState.mouseCells[index];

  if (!cell) {
    return;
  }

  cell.src = isDead ? "images/mouse_dead_64.png" : "images/mouse_64.png";
  cell.dataset.state = isDead ? "dead" : "alive";
  cell.classList.toggle("mouse-dead", isDead);
  cell.classList.toggle("mouse-alive", !isDead);
  cell.classList.remove("is-twitching");
}

function scheduleMouseMotion(index) {
  const cell = simulationState.mouseCells[index];

  if (!cell) {
    return;
  }

  const delay = 700 + Math.random() * 2400;

  simulationState.mouseMotionTimers[index] = window.setTimeout(() => {
    if (!cell || cell.dataset.state !== "alive") {
      scheduleMouseMotion(index);
      return;
    }

    const angle = (Math.random() > 0.5 ? 1 : -1) * (1 + Math.random()) * 2;
    cell.style.setProperty("--mouse-twitch-angle", `${angle.toFixed(2)}deg`);
    cell.classList.remove("is-twitching");
    void cell.offsetWidth;
    cell.classList.add("is-twitching");

    window.setTimeout(() => {
      cell.classList.remove("is-twitching");
    }, 240);

    scheduleMouseMotion(index);
  }, delay);
}

function syncMouseDeaths(targetDeaths) {
  const desiredDeaths = Math.max(0, Math.min(TOTAL_MICE, targetDeaths));
  const currentDeaths = simulationState.deadMouseIndices.size;

  if (
    desiredDeaths === currentDeaths ||
    simulationState.mouseCells.length === 0
  ) {
    return;
  }

  if (desiredDeaths > currentDeaths) {
    const aliveIndices = simulationState.mouseCells
      .map((_, index) => index)
      .filter((index) => !simulationState.deadMouseIndices.has(index));
    const toKill = randomSample(aliveIndices, desiredDeaths - currentDeaths);

    toKill.forEach((index) => {
      simulationState.deadMouseIndices.add(index);
      setMouseCellState(index, true);
    });

    return;
  }

  const deadIndices = [...simulationState.deadMouseIndices];
  const toRevive = randomSample(deadIndices, currentDeaths - desiredDeaths);

  toRevive.forEach((index) => {
    simulationState.deadMouseIndices.delete(index);
    setMouseCellState(index, false);
  });
}

function showChartTooltip(event, point) {
  if (!chartTooltip) {
    return;
  }

  const pointer = getChartPointerPosition(event);

  chartTooltip.hidden = false;
  chartTooltip.innerHTML = `t = ${point.day} ημέρες (${point.month.toFixed(1)} μήνες)<br>Θάνατοι = ${Math.round(point.affected)}`;
  chartTooltip.innerHTML = `t = ${point.day} ημέρες (${point.month.toFixed(1)} μήνες)<br>Θάνατοι = ${Math.round(point.affected)}`;
  chartTooltip.innerHTML = formatTooltipHtml(point);
  chartTooltip.dataset.side = point.month > 18 ? "left" : "right";
  chartTooltip.style.left =
    point.month > 18 ? `${pointer.x - 170}px` : `${pointer.x + 14}px`;
  chartTooltip.style.top = `${pointer.y - 14}px`;
}

function moveChartTooltip(event, point) {
  if (!chartTooltip || chartTooltip.hidden) {
    return;
  }

  const pointer = getChartPointerPosition(event);
  chartTooltip.innerHTML = `t = ${point.day} ημέρες (${point.month.toFixed(1)} μήνες)<br>Θάνατοι = ${Math.round(point.affected)}`;
  chartTooltip.innerHTML = `t = ${point.day} ημέρες (${point.month.toFixed(1)} μήνες)<br>Θάνατοι = ${Math.round(point.affected)}`;
  chartTooltip.innerHTML = formatTooltipHtml(point);
  const showLeft = point.month > 18;
  chartTooltip.dataset.side = showLeft ? "left" : "right";
  chartTooltip.style.left = showLeft
    ? `${pointer.x - 170}px`
    : `${pointer.x + 14}px`;
  chartTooltip.style.top = `${pointer.y - 14}px`;
}

function hideChartTooltip() {
  if (!chartTooltip) {
    return;
  }

  chartTooltip.hidden = true;
}

function renderChartFrame(dayValue) {
  if (
    !impactArea ||
    !impactPath ||
    !impactMarker ||
    !chartBars ||
    !timeDisplay ||
    !affectedDisplay ||
    !doseDisplay
  ) {
    return;
  }

  const visibleData = simulationState.series.filter(
    (point) => point.day <= dayValue,
  );
  const points = visibleData.map(
    (point) => `${monthToX(point.month)},${countToY(point.affected)}`,
  );
  const linePath = buildCurvePath(points);
  const areaPath =
    points.length > 0
      ? `${linePath} L ${monthToX(visibleData[visibleData.length - 1].month)},${CHART.bottom} L ${monthToX(visibleData[0].month)},${CHART.bottom} Z`
      : "";
  const currentPoint = visibleData[visibleData.length - 1] ?? {
    day: 0,
    month: 0,
    affected: 0,
  };

  impactPath.setAttribute("d", linePath);
  impactArea.setAttribute("d", areaPath);
  impactMarker.setAttribute("cx", monthToX(currentPoint.month));
  impactMarker.setAttribute("cy", countToY(currentPoint.affected));
  impactMarker.setAttribute("r", currentPoint.month === 0 ? "0" : "7");
  hideSavedCurveMarker();

  chartBars.innerHTML = "";

  visibleData
    .filter((point) => point.day > 0 && point.day % TIME_STEP_DAYS === 0)
    .forEach((point) => {
      const x = monthToX(point.month) - 5;
      const y = countToY(point.affected);
      const height = CHART.bottom - y;
      const bar = createSvgNode("rect", {
        class: "chart-bar",
        x,
        y,
        width: 10,
        height: Math.max(height, 0),
        rx: 2,
      });

      bar.addEventListener("mouseenter", (event) => {
        showChartTooltip(event, point);
      });
      bar.addEventListener("mousemove", (event) => {
        moveChartTooltip(event, point);
      });
      bar.addEventListener("mouseleave", () => {
        hideChartTooltip();
      });

      chartBars.appendChild(bar);
    });

  timeDisplay.textContent = `t = ${currentPoint.day} ημέρες (${currentPoint.month.toFixed(1)} μήνες)`;
  affectedDisplay.textContent = `Θάνατοι = ${Math.round(currentPoint.affected)}`;
  doseDisplay.textContent = `D = ${simulationState.cumulativeDose.toFixed(1)} Gy`;
  syncMouseDeaths(Math.round(currentPoint.affected));
  renderSavedCurves();
}

function initializeChartSkeleton() {
  if (!chartGrid || !chartTicks) {
    return;
  }

  chartGrid.innerHTML = "";
  chartTicks.innerHTML = "";

  [0, 25, 50, 75, 100].forEach((count) => {
    const y = countToY(count);
    const gridLine = createSvgNode("line", {
      class: "chart-grid-line",
      x1: CHART.left,
      y1: y,
      x2: CHART.right,
      y2: y,
    });
    const tickLine = createSvgNode("line", {
      class: "chart-tick-line",
      x1: CHART.left - 8,
      y1: y,
      x2: CHART.left,
      y2: y,
    });
    const tickText = createSvgNode("text", {
      class: "chart-tick-text",
      x: CHART.left - 18,
      y: y + 5,
      "text-anchor": "end",
    });

    tickText.textContent = String(count);
    chartGrid.appendChild(gridLine);
    chartTicks.appendChild(tickLine);
    chartTicks.appendChild(tickText);
  });

  [0, 6, 12, 18, 24].forEach((month) => {
    const x = monthToX(month);
    const tickLine = createSvgNode("line", {
      class: "chart-tick-line",
      x1: x,
      y1: CHART.bottom,
      x2: x,
      y2: CHART.bottom + 8,
    });
    const tickText = createSvgNode("text", {
      class: "chart-tick-text",
      x,
      y: CHART.bottom + 28,
      "text-anchor": "middle",
    });

    tickText.textContent = String(month);
    chartTicks.appendChild(tickLine);
    chartTicks.appendChild(tickText);
  });
}

function rebuildSimulation() {
  recomputeCumulativeDose();
  simulationState.series = buildSeries(simulationState.doseEvents);
  renderDoseLog();
  renderChartFrame(simulationState.currentDay);
}

function stepTimeline(direction) {
  stopPlayback();
  simulationState.currentDay = Math.min(
    MAX_DAYS,
    Math.max(0, simulationState.currentDay + direction * TIME_STEP_DAYS),
  );
  renderChartFrame(simulationState.currentDay);
}

function stopPlayback() {
  simulationState.isPlaying = false;

  if (simulationState.timerId !== null) {
    window.clearInterval(simulationState.timerId);
    simulationState.timerId = null;
  }
}

function startPlayback() {
  if (simulationState.isPlaying) {
    return;
  }

  if (simulationState.currentDay >= MAX_DAYS) {
    simulationState.currentDay = 0;
    renderChartFrame(simulationState.currentDay);
  }

  simulationState.isPlaying = true;
  simulationState.timerId = window.setInterval(() => {
    if (simulationState.currentDay >= MAX_DAYS) {
      stopPlayback();
      return;
    }

    simulationState.currentDay += PLAYBACK_DAY_STEP;
    renderChartFrame(simulationState.currentDay);
  }, PLAYBACK_INTERVAL_MS);
}

function buildRadiationEffect(dose) {
  if (!radiationEffects || !miceGrid) {
    return;
  }

  const intensity = getDoseIntensity(dose);
  const rayCount = 8 + Math.round(intensity * 18);
  const waveCount = 2 + Math.round(intensity * 3);

  radiationEffects.innerHTML = "";
  radiationEffects.style.setProperty("--dose-intensity", intensity.toFixed(3));
  miceGrid.style.setProperty("--dose-intensity", intensity.toFixed(3));

  for (let i = 0; i < rayCount; i += 1) {
    const ray = document.createElement("span");
    const spread = -34 + (68 / Math.max(rayCount - 1, 1)) * i;
    const jitter = (Math.random() - 0.5) * 7;
    const width = 8 + intensity * 18 + Math.random() * 12;
    const delay = i * (18 - intensity * 8);

    ray.className = "radiation-ray";
    ray.style.setProperty("--ray-angle", `${spread + jitter}deg`);
    ray.style.setProperty("--ray-width", `${width}px`);
    ray.style.setProperty("--ray-delay", `${Math.max(delay, 0)}ms`);
    radiationEffects.appendChild(ray);
  }

  for (let i = 0; i < waveCount; i += 1) {
    const wave = document.createElement("span");
    wave.className = "radiation-wave";
    wave.style.setProperty("--wave-size", `${80 + i * 20 + intensity * 20}px`);
    wave.style.setProperty("--wave-delay", `${i * 130}ms`);
    radiationEffects.appendChild(wave);
  }

  radiationEffects.classList.remove("is-active");
  miceGrid.classList.remove("is-hit");

  void radiationEffects.offsetWidth;

  radiationEffects.classList.add("is-active");
  miceGrid.classList.add("is-hit");

  window.setTimeout(() => {
    radiationEffects.classList.remove("is-active");
    miceGrid.classList.remove("is-hit");
    radiationEffects.innerHTML = "";
  }, 1600);
}

if (doseSlider && doseValue) {
  const updateDoseValue = () => {
    const dose = sliderToDose(doseSlider.value);
    doseValue.textContent = formatDose(dose);

    if (doseEquivalence) {
      doseEquivalence.textContent = formatChestXRayEquivalence(dose);
    }
  };

  updateDoseValue();
  doseSlider.addEventListener("input", updateDoseValue);
}

if (doseSlider && doseDownBtn && doseUpBtn) {
  const stepDose = (direction) => {
    const currentDose = sliderToDose(doseSlider.value);
    const nextDose = Math.round((currentDose + direction * 0.1) * 10) / 10;
    doseSlider.value = String(clampSliderValue(doseToSliderValue(nextDose)));
    doseValue.textContent = formatDose(sliderToDose(doseSlider.value));

    if (doseEquivalence) {
      doseEquivalence.textContent = formatChestXRayEquivalence(
        sliderToDose(doseSlider.value),
      );
    }
  };

  doseDownBtn.addEventListener("click", () => {
    stepDose(-1);
  });

  doseUpBtn.addEventListener("click", () => {
    stepDose(1);
  });
}

if (irradiationButton && doseSlider) {
  irradiationButton.addEventListener("click", () => {
    const dose = sliderToDose(doseSlider.value);
    simulationState.doseEvents = simulationState.doseEvents.filter(
      (event) => event.timeDay <= simulationState.currentDay,
    );
    const existingEvent = simulationState.doseEvents.find(
      (event) => event.timeDay === simulationState.currentDay,
    );

    if (existingEvent) {
      existingEvent.dose += dose;
    } else {
      simulationState.doseEvents.push({
        dose,
        timeDay: simulationState.currentDay,
      });
    }
    irradiationButton.classList.add("is-firing");
    buildRadiationEffect(dose);
    rebuildSimulation();

    window.setTimeout(() => {
      irradiationButton.classList.remove("is-firing");
    }, 900);
  });
}

if (playBtn) {
  playBtn.addEventListener("click", () => {
    startPlayback();
  });
}

if (pauseBtn) {
  pauseBtn.addEventListener("click", () => {
    stopPlayback();
  });
}

if (backBtn) {
  backBtn.addEventListener("click", () => {
    stepTimeline(-1);
  });
}

if (nextBtn) {
  nextBtn.addEventListener("click", () => {
    stepTimeline(1);
  });
}

if (restartBtn) {
  restartBtn.addEventListener("click", () => {
    saveCurrentCurve();
    resetCurrentSimulation();
  });
}

function resetCurrentSimulation() {
  stopPlayback();
  simulationState.doseEvents = [];
  simulationState.cumulativeDose = 0;
  simulationState.currentDay = 0;
  rebuildSimulation();

  if (doseSlider && doseValue) {
    const dose = sliderToDose(doseSlider.value);
    doseValue.textContent = formatDose(dose);

    if (doseEquivalence) {
      doseEquivalence.textContent = formatChestXRayEquivalence(dose);
    }
  }
}

function saveCurrentCurve() {
  const visibleData = simulationState.series.filter(
    (point) => point.day <= simulationState.currentDay,
  );
  const points = visibleData.map(
    (point) => `${monthToX(point.month)},${countToY(point.affected)}`,
  );
  const pathData = buildCurvePath(points);

  if (!pathData) {
    return false;
  }

  simulationState.savedCurvePaths.push({
    pathData,
    series: visibleData.map((point) => ({ ...point })),
  });
  renderSavedCurves();
  return true;
}

if (saveCurveBtn) {
  saveCurveBtn.remove();
}

if (clearSavedCurvesBtn) {
  clearSavedCurvesBtn.addEventListener("click", () => {
    simulationState.savedCurvePaths = [];
    hideChartTooltip();
    hideSavedCurveMarker();
    renderSavedCurves();
  });
}

if (miceGrid) {
  const fragment = document.createDocumentFragment();

  for (let i = 0; i < 100; i += 1) {
    const cell = document.createElement("div");
    cell.className = "mice-cell";

    const img = document.createElement("img");
    img.src = "images/mouse_64.png";
    img.alt = "";
    img.loading = "lazy";
    img.decoding = "async";
    img.dataset.state = "alive";
    img.classList.add("mouse-alive");

    cell.appendChild(img);
    fragment.appendChild(cell);
    simulationState.mouseCells.push(img);
    simulationState.mouseMotionTimers.push(null);
  }

  miceGrid.appendChild(fragment);

  simulationState.mouseCells.forEach((_, index) => {
    scheduleMouseMotion(index);
  });
}

initializeChartSkeleton();
rebuildSimulation();
