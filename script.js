// =============================================================================
// --- DOM Elements ---
// =============================================================================
const eastingInput = document.getElementById('easting');
const northingInput = document.getElementById('northing');
const convertBtn = document.getElementById('convert-btn');
const latResult = document.getElementById('latitude-result');
const lonResult = document.getElementById('longitude-result');
const latResultBox = document.getElementById('lat-result-box');
const lonResultBox = document.getElementById('lon-result-box');
const errorMessage = document.getElementById('error-message');
const manualActionsContainer = document.getElementById('manual-actions-container');
const csvUploadInput = document.getElementById('csv-upload');
const processCsvBtn = document.getElementById('process-csv-btn');
const csvResultsSection = document.getElementById('csv-results-section');
const csvResultsBody = document.getElementById('csv-results-body');
const csvErrorMessage = document.getElementById('csv-error-message');
const csvColumnSelection = document.getElementById('csv-column-selection');
const pointNameColumnSelect = document.getElementById('point-name-column');
const eastingColumnSelect = document.getElementById('easting-column');
const northingColumnSelect = document.getElementById('northing-column');
const myPointsSection = document.getElementById('my-points-section');
const myPointsContainer = document.getElementById('my-points-container');
const myPointsBtn = document.getElementById('my-points-btn');
const savePointBtn = document.getElementById('save-point-btn');
const myLatSpan = document.getElementById('my-lat');
const myLonSpan = document.getElementById('my-lon');
const addPointBtn = document.getElementById('add-point-btn');
const manualInputInterface = document.getElementById('manual-input-interface');
const csvUploadInterface = document.getElementById('csv-upload-interface');
const pahitHeightInput = document.getElementById('pahit-height');
const antHeight1Input = document.getElementById('ant-height-1');
const antHeight2Input = document.getElementById('ant-height-2');
const calcHeightBtn = document.getElementById('calc-height-btn');
const heightError = document.getElementById('height-error');
const heightResults = document.getElementById('height-results');
const resVA = document.getElementById('res-va');
const resVP = document.getElementById('res-vp');
const resDiff = document.getElementById('res-diff');
const resAvg = document.getElementById('res-avg');
const diffBox = document.getElementById('diff-box');

// =============================================================================
// --- Global State ---
// =============================================================================
let currentMode = 'manual';
let userLocation = null;
let savedPoints = [];
let csvData = [];
let csvHeaders = [];
let deviceHeading = 0;
let arrowElements = [];
let lastConversion = null;
let modeToggleButton;
let modeDropdown;

// =============================================================================
// --- Geodetic Math ---
// =============================================================================

/**
 * Converts ITM coordinates (Easting, Northing) to WGS84 (Latitude, Longitude).
 * Implements a full 7-parameter Helmert datum shift from GRS80 to WGS84.
 */
function convertItmToWgs84(easting, northing) {
    // --- GRS80 Ellipsoid Parameters ---
    const a = 6378137;              // Semi-major axis (meters)
    const f = 1 / 298.257222101;    // Inverse flattening
    const e_sq = 2 * f - f ** 2;    // First eccentricity squared
    const e_prime_sq = e_sq / (1 - e_sq);

    // --- ITM Projection Parameters ---
    const lat0_rad = 31.7343936111111 * Math.PI / 180;
    const lon0_rad = 35.2045169444444 * Math.PI / 180;
    const k0 = 1.0000067;
    const false_easting = 219529.584;
    const false_northing = 626907.39;

    // Meridian arc coefficients
    const M0_coeff0 = 1 - e_sq / 4 - 3 * e_sq ** 2 / 64 - 5 * e_sq ** 3 / 256;
    const M0_coeff2 = 3 * e_sq / 8 + 3 * e_sq ** 2 / 32 + 45 * e_sq ** 3 / 1024;
    const M0_coeff4 = 15 * e_sq ** 2 / 256 + 45 * e_sq ** 3 / 1024;
    const M0_coeff6 = 35 * e_sq ** 3 / 3072;

    const M0 = a * (M0_coeff0 * lat0_rad - M0_coeff2 * Math.sin(2 * lat0_rad) + M0_coeff4 * Math.sin(4 * lat0_rad) - M0_coeff6 * Math.sin(6 * lat0_rad));

    // --- Inverse Transverse Mercator projection (grid -> geodetic on GRS80) ---
    const M = M0 + (northing - false_northing) / k0;
    const mu = M / (a * M0_coeff0);
    const e1 = (1 - Math.sqrt(1 - e_sq)) / (1 + Math.sqrt(1 - e_sq));

    const phi1_coeff2 = 3 * e1 / 2 - 27 * e1 ** 3 / 32;
    const phi1_coeff4 = 21 * e1 ** 2 / 16 - 55 * e1 ** 4 / 32;
    const phi1_coeff6 = 151 * e1 ** 3 / 96;
    const phi1_coeff8 = 1097 * e1 ** 4 / 512;

    // Footprint latitude (phi1)
    const phi1 = mu + phi1_coeff2 * Math.sin(2 * mu) + phi1_coeff4 * Math.sin(4 * mu) + phi1_coeff6 * Math.sin(6 * mu) + phi1_coeff8 * Math.sin(8 * mu);

    const C1 = e_prime_sq * Math.cos(phi1) ** 2;
    const T1 = Math.tan(phi1) ** 2;
    const N1 = a / Math.sqrt(1 - e_sq * Math.sin(phi1) ** 2);
    const R1 = a * (1 - e_sq) / Math.pow(1 - e_sq * Math.sin(phi1) ** 2, 1.5);
    const D = (easting - false_easting) / (N1 * k0);

    const lat_rad_grs80 = phi1 - (N1 * Math.tan(phi1) / R1) * (D ** 2 / 2 - (5 + 3 * T1 + 10 * C1 - 4 * C1 ** 2 - 9 * e_prime_sq) * D ** 4 / 24 + (61 + 90 * T1 + 298 * C1 + 45 * T1 ** 2 - 252 * e_prime_sq - 3 * C1 ** 2) * D ** 6 / 720);
    const lon_rad_grs80 = lon0_rad + (D - (1 + 2 * T1 + C1) * D ** 3 / 6 + (5 - 2 * C1 + 28 * T1 - 3 * C1 ** 2 + 8 * e_prime_sq + 24 * T1 ** 2) * D ** 5 / 120) / Math.cos(phi1);

    // --- Convert GRS80 geodetic -> Cartesian (X, Y, Z) ---
    const h_grs80 = 0;
    const sinLat_grs80 = Math.sin(lat_rad_grs80);
    const cosLat_grs80 = Math.cos(lat_rad_grs80);
    const sinLon_grs80 = Math.sin(lon_rad_grs80);
    const cosLon_grs80 = Math.cos(lon_rad_grs80);
    const N_grs80 = a / Math.sqrt(1 - e_sq * sinLat_grs80 ** 2);
    const X_grs80 = (N_grs80 + h_grs80) * cosLat_grs80 * cosLon_grs80;
    const Y_grs80 = (N_grs80 + h_grs80) * cosLat_grs80 * sinLon_grs80;
    const Z_grs80 = (N_grs80 * (1 - e_sq) + h_grs80) * sinLat_grs80;

    // --- 7-parameter Helmert datum shift: GRS80 -> WGS84 ---
    const dX = -24.0024, dY = -17.1032, dZ = -17.8444;         // Translations (meters)
    const rX_arcsec = -0.33077, rY_arcsec = -1.85269, rZ_arcsec = 1.66969; // Rotations (arcseconds)
    const s_ppm = 5.4262;                                        // Scale factor (ppm)

    const toRadians = Math.PI / (180 * 3600);
    const rX = rX_arcsec * toRadians;
    const rY = rY_arcsec * toRadians;
    const rZ = rZ_arcsec * toRadians;
    const s_factor = s_ppm * 1e-6;

    const X_wgs84 = dX + (1 + s_factor) * X_grs80 - rZ * Y_grs80 + rY * Z_grs80;
    const Y_wgs84 = dY + rZ * X_grs80 + (1 + s_factor) * Y_grs80 - rX * Z_grs80;
    const Z_wgs84 = dZ - rY * X_grs80 + rX * Y_grs80 + (1 + s_factor) * Z_grs80;

    // --- Convert WGS84 Cartesian -> geodetic (iterative Bowring method) ---
    const a_wgs84 = 6378137, f_wgs84 = 1 / 298.257223563;
    const e_sq_wgs84 = 2 * f_wgs84 - f_wgs84 ** 2;
    const p = Math.sqrt(X_wgs84 ** 2 + Y_wgs84 ** 2);
    let lon_rad_wgs84 = Math.atan2(Y_wgs84, X_wgs84);
    let lat_rad_wgs84 = Math.atan2(Z_wgs84, p * (1 - e_sq_wgs84));

    // Iterate until the latitude converges (typically 3-4 iterations are enough)
    for (let i = 0; i < 10; i++) {
        const lat_prev = lat_rad_wgs84;
        const N_wgs84 = a_wgs84 / Math.sqrt(1 - e_sq_wgs84 * Math.sin(lat_prev) ** 2);
        lat_rad_wgs84 = Math.atan2(Z_wgs84 + e_sq_wgs84 * N_wgs84 * Math.sin(lat_prev), p);
        if (Math.abs(lat_rad_wgs84 - lat_prev) < 1e-12) break;
    }

    return {
        latitude: lat_rad_wgs84 * 180 / Math.PI,
        longitude: lon_rad_wgs84 * 180 / Math.PI,
    };
}

/**
 * Returns approximate magnetic declination for Israel (2026).
 * Base value ~5.45° for central Israel, with a small latitude correction.
 * The declination is slightly higher in the north than in the south (~0.3-0.4° difference).
 */
function calculateMagneticDeclination(lat, lon) {
    const baseDeclination = 5.45;
    const latDiff = lat - 32.0; // Offset from Tel Aviv latitude
    const latCorrection = latDiff * 0.1;
    return baseDeclination + latCorrection;
}

/**
 * Calculates the great-circle distance between two lat/lon points using the Haversine formula.
 * Returns distance in kilometers.
 */
function calculateDistance(lat1, lon1, lat2, lon2) {
    const R = 6371; // Earth's radius in km
    const dLat = (lat2 - lat1) * Math.PI / 180;
    const dLon = (lon2 - lon1) * Math.PI / 180;
    const a =
        Math.sin(dLat / 2) * Math.sin(dLat / 2) +
        Math.cos(lat1 * Math.PI / 180) * Math.cos(lat2 * Math.PI / 180) *
        Math.sin(dLon / 2) * Math.sin(dLon / 2);
    const c = 2 * Math.atan2(Math.sqrt(a), Math.sqrt(1 - a));
    return R * c;
}

/**
 * Formats a distance in meters to a human-readable string.
 * - >= 1000 m  → "30.0 km"
 * - >= 10 m    → "932 m"
 * - < 10 m     → "9.04 m"
 */
function formatDistance(meters) {
    if (meters >= 1000) {
        return (meters / 1000).toFixed(1) + ' km';
    } else if (meters >= 10) {
        return Math.round(meters) + ' m';
    } else {
        return meters.toFixed(2) + ' m';
    }
}

/**
 * Calculates the initial bearing (forward azimuth) from point 1 to point 2.
 * Returns a value in degrees [0, 360).
 */
function calculateBearing(lat1, lon1, lat2, lon2) {
    const φ1 = lat1 * Math.PI / 180;
    const φ2 = lat2 * Math.PI / 180;
    const Δλ = (lon2 - lon1) * Math.PI / 180;

    const y = Math.sin(Δλ) * Math.cos(φ2);
    const x =
        Math.cos(φ1) * Math.sin(φ2) -
        Math.sin(φ1) * Math.cos(φ2) * Math.cos(Δλ);

    const θ = Math.atan2(y, x);
    return (θ * 180 / Math.PI + 360) % 360;
}

// =============================================================================
// --- Excel Export ---
// =============================================================================

/**
 * Exports a single vertical measurement record to an .xlsx file.
 * Kept at module scope so it isn't re-created on every save button click.
 */
function saveVerticalMeasurementExcel(data) {
    const worksheet = XLSX.utils.aoa_to_sheet([
        ["Field", "Value"],
        ["Surveyor", data.surveyor],
        ["Device Type", data.deviceType],
        ["Antenna Number", data.antennaNum],
        ["Receiver Number", data.receiverNum],
        ["Point Name", data.pointName],
        ["Point Name in Receiver", data.receiverPoint],
        ["Measurement Number", data.measurementNum],
        ["Date", data.date],
        ["Start Time", data.startTime],
        ["Antenna Measure 1 (m)", data.h1],
        ["Antenna Measure 2 (m)", data.h2],
        ["Pahit Height (m)", data.pahit],
        ["Antenna Vertical Height (VA)", data.VA],
        ["Pahit Vertical Height (VP)", data.VP],
        ["Height Difference", data.diff],
        ["Average Height", data.average],
    ]);

    worksheet['!cols'] = [{ wch: 30 }, { wch: 25 }];

    const workbook = XLSX.utils.book_new();
    XLSX.utils.book_append_sheet(workbook, worksheet, "Vertical Survey");
    XLSX.writeFile(workbook, `${data.pointName}_${data.date}_${data.startTime}.xlsx`);
}

// =============================================================================
// --- Compass ---
// =============================================================================

/**
 * Rotates all direction arrows in the saved-points list based on the current
 * device heading and magnetic declination. Uses transform to avoid conflicts
 * with other CSS properties.
 */
function updateArrowsRotation() {
    const declination = userLocation
        ? calculateMagneticDeclination(userLocation.latitude, userLocation.longitude)
        : 5.3; // Fallback declination when location is unavailable

    arrowElements.forEach(arrow => {
        const bearing = parseFloat(arrow.dataset.bearing);
        if (isNaN(bearing)) return;
        const finalRotation = (bearing - (deviceHeading + declination) + 720) % 360;
        arrow.style.transform = `rotate(${finalRotation}deg)`;
    });
}

/**
 * Handles the raw DeviceOrientation event.
 * Uses webkitCompassHeading on iOS (true heading); falls back to alpha on Android.
 * Android's alpha increases counter-clockwise, so it must be inverted.
 */
function handleOrientation(event) {
    let heading = event.webkitCompassHeading || event.alpha;

    if (typeof heading !== 'undefined') {
        if (!event.webkitCompassHeading) {
            heading = 360 - heading; // Invert Android's counter-clockwise alpha
        }
        deviceHeading = heading;
        updateArrowsRotation();
    }
}

/**
 * Requests permission to use device orientation sensors (required on iOS 13+)
 * and registers the appropriate event listener for iOS or Android.
 */
async function requestCompassPermission() {
    const statusText = document.getElementById('compass-status');
    const btn = document.getElementById('activate-compass-btn');

    try {
        // iOS / Safari requires an explicit permission request
        if (typeof DeviceOrientationEvent !== 'undefined' && typeof DeviceOrientationEvent.requestPermission === 'function') {
            const permission = await DeviceOrientationEvent.requestPermission();

            if (permission === 'granted') {
                window.addEventListener('deviceorientation', handleOrientation);
                finalizeCompassActivation(btn, statusText);
            } else {
                statusText.textContent = 'Access denied ❌';
                statusText.classList.add('text-red-500');
            }
        } else {
            // Android and other browsers — permission is usually granted automatically
            window.addEventListener('deviceorientationabsolute', handleOrientation, true);
            finalizeCompassActivation(btn, statusText);
        }
    } catch (error) {
        console.error(error);
        statusText.textContent = 'Error enabling compass ⚠️';
    }
}

/** Updates the UI after the compass is successfully activated. */
function finalizeCompassActivation(btn, status) {
    status.textContent = 'Compass active ✅';
    status.classList.replace('text-gray-500', 'text-green-500');
    btn.style.display = 'none'; // Hide the activation button once done
}

document.getElementById('activate-compass-btn').addEventListener('click', requestCompassPermission);

// =============================================================================
// --- Rendering ---
// =============================================================================

/**
 * Renders the result of a manual ITM→WGS84 conversion into the UI.
 * BUG FIX: Guards against a null result so the function doesn't crash on
 * invalid input.
 */
function renderManualResults(result) {
    if (!result) return; // Guard: do nothing if conversion produced no result

    const lat = result.latitude.toFixed(6);
    const lon = result.longitude.toFixed(6);

    latResult.textContent = lat;
    lonResult.textContent = lon;

    latResultBox?.classList.add('success');
    lonResultBox?.classList.add('success');

    const googleMapsUrl = `https://www.google.com/maps?q=${lat},${lon}`;
    const wazeUrl = `https://www.waze.com/ul?ll=${lat},${lon}&navigate=yes`;

    manualActionsContainer.innerHTML = `
        <a href="${googleMapsUrl}" target="_blank" class="map-button">Google Maps</a>
        <a href="${wazeUrl}" target="_blank" class="map-button">Waze</a>
    `;
    manualActionsContainer.style.display = 'flex';
    addPointBtn.style.display = 'inline-block';
}

/**
 * Re-renders the full saved-points list from the global savedPoints array.
 * Clears arrowElements and repopulates it so compass rotation stays in sync.
 */
function renderSavedPoints() {
    myPointsContainer.innerHTML = '';
    arrowElements = []; // Reset the arrow reference list on each full re-render

    const template = document.getElementById('point-card-template');

    if (savedPoints.length === 0) {
        myPointsContainer.innerHTML = '<p class="text-gray-500 text-center">No points saved yet.</p>';
        return;
    }

    savedPoints.forEach((point, index) => {
        const clone = template.content.cloneNode(true);

        // Populate text fields
        clone.querySelector('.point-name').textContent = point.name || `Point ${index + 1}`;
        clone.querySelector('.point-date').textContent = `Saved: ${point.timestamp}`;
        clone.querySelector('.point-lat').textContent = Number(point.latitude).toFixed(6);
        clone.querySelector('.point-lon').textContent = Number(point.longitude).toFixed(6);

        // Navigation links
        clone.querySelector('.waze-link').href = `https://www.waze.com/ul?ll=${point.latitude},${point.longitude}&navigate=yes`;
        clone.querySelector('.maps-link').href = `https://www.google.com/maps?q=${point.latitude},${point.longitude}`;

        // Delete button
        const deleteBtn = clone.querySelector('.delete-point-btn');
        deleteBtn.onclick = () => {
            savedPoints.splice(index, 1);
            saveToLocalStorage();
            renderSavedPoints();
        };

        // --- Distance and direction arrow ---
        const arrow = clone.querySelector('.direction-arrow');

        if (userLocation) {
            const distKm = calculateDistance(
                userLocation.latitude, userLocation.longitude,
                point.latitude, point.longitude
            );
            const distMeters = distKm * 1000;
            clone.querySelector('.point-distance').textContent = formatDistance(distMeters);

            const bearing = calculateBearing(
                userLocation.latitude, userLocation.longitude,
                point.latitude, point.longitude
            );

            arrow.dataset.bearing = bearing; // Store bearing for the rotation function
            arrowElements.push(arrow);       // Register arrow so compass updates can reach it
        }

        myPointsContainer.appendChild(clone);
    });
}

// =============================================================================
// --- UI / Mode Management ---
// =============================================================================

/** Switches the visible interface panel and resets shared error/result state. */
function showInterface(mode) {
    currentMode = mode;
    document.querySelectorAll('.interface-section').forEach(container => {
        container.classList.add('hidden');
    });

    // Reset error messages when switching modes
    errorMessage.classList.add('hidden');
    csvErrorMessage.classList.add('hidden');

    // Reset height calculator results
    heightResults.classList.add('hidden');
    diffBox.classList.remove('bg-red-100');
    heightError.textContent = '';

    let title = '';

    switch (mode) {
        case 'manual':
            document.getElementById('manual-input-interface').classList.remove('hidden');
            title = 'Manual Input';
            break;
        case 'csv':
            document.getElementById('csv-upload-interface').classList.remove('hidden');
            title = 'CSV Upload';
            break;
        case 'static':
            document.getElementById('static-data-interface').classList.remove('hidden');
            title = 'Vertical Distance Calculator';
            break;
        case 'controlpoint':
            document.getElementById('control-point-interface').classList.remove('hidden');
            title = 'Control Point Form';
            break;
    }

    // Update the dropdown button label while preserving the SVG chevron icon
    const modeBtn = document.getElementById('options-menu');
    if (modeBtn) {
        const icon = modeBtn.querySelector('svg');
        modeBtn.childNodes[0].textContent = title + ' ';
        if (icon) modeBtn.appendChild(icon);
    }
    document.getElementById('mode-dropdown')?.classList.add('hidden');
}

// =============================================================================
// --- CSV Handling ---
// =============================================================================

/** Extracts and returns header names from the first line of a CSV string. */
function getCsvHeaders(csvText) {
    if (!csvText) return null;
    const firstLine = csvText.split('\n')[0].trim();
    return firstLine.replace(/^\uFEFF/, '').split(',').map(header => header.trim()); // Strip BOM if present
}

/** Populates all three column-selector dropdowns with the parsed CSV headers. */
function populateColumnSelectors(headers) {
    pointNameColumnSelect.innerHTML = '';
    eastingColumnSelect.innerHTML = '';
    northingColumnSelect.innerHTML = '';

    const defaultOption = document.createElement('option');
    defaultOption.value = '';
    defaultOption.textContent = 'Choose a column...';
    defaultOption.disabled = true;
    defaultOption.selected = true;

    pointNameColumnSelect.appendChild(defaultOption.cloneNode(true));
    eastingColumnSelect.appendChild(defaultOption.cloneNode(true));
    northingColumnSelect.appendChild(defaultOption.cloneNode(true));

    headers.forEach(header => {
        const option = document.createElement('option');
        option.value = header;
        option.textContent = header;
        pointNameColumnSelect.appendChild(option.cloneNode(true));
        eastingColumnSelect.appendChild(option.cloneNode(true));
        northingColumnSelect.appendChild(option);
    });
}

/**
 * Tries to auto-select column dropdowns based on common header name patterns.
 * Users can always override the selection manually.
 */
function autoSelectCsvColumns() {
    const headerMap = {
        'easting':   ['Easting', 'E', 'ITM_X', 'X'],
        'northing':  ['Northing', 'N', 'ITM_Y', 'Y'],
        'pointName': ['Name', 'PointName', 'ID', 'PointID']
    };

    const findMatch = (target) => {
        const matches = headerMap[target];
        for (let header of csvHeaders) {
            if (matches.includes(header.trim())) return header;
        }
        return '';
    };

    eastingColumnSelect.value  = findMatch('easting');
    northingColumnSelect.value = findMatch('northing');
    pointNameColumnSelect.value = findMatch('pointName');
}

/** Parses an uploaded CSV file using PapaParse and populates the column selectors. */
function parseCsvFile(file) {
    csvErrorMessage.classList.add('hidden');
    csvColumnSelection.classList.add('hidden');
    csvData = [];
    csvHeaders = [];

    Papa.parse(file, {
        header: true,
        dynamicTyping: true,
        skipEmptyLines: true,
        complete: function (results) {
            if (results.data.length === 0) {
                csvErrorMessage.textContent = 'CSV file is empty or headers are missing.';
                csvErrorMessage.classList.remove('hidden');
                processCsvBtn.disabled = true;
                return;
            }

            csvData = results.data;
            csvHeaders = results.meta.fields || Object.keys(csvData[0]);

            [pointNameColumnSelect, eastingColumnSelect, northingColumnSelect].forEach(select => {
                select.innerHTML = '';
                if (select.id === 'point-name-column') {
                    const defaultOption = document.createElement('option');
                    defaultOption.value = '';
                    defaultOption.textContent = '-- No Name Column --';
                    select.appendChild(defaultOption);
                }

                csvHeaders.forEach(header => {
                    const option = document.createElement('option');
                    option.value = header;
                    option.textContent = header;
                    select.appendChild(option);
                });
            });

            autoSelectCsvColumns();
            csvColumnSelection.classList.remove('hidden');
            processCsvBtn.disabled = false;
        },
        error: function (error) {
            csvErrorMessage.textContent = `Error parsing CSV: ${error.message}`;
            csvErrorMessage.classList.remove('hidden');
            processCsvBtn.disabled = true;
        }
    });
}

/**
 * Converts all rows in the parsed CSV, adds successful results to savedPoints,
 * persists to localStorage, and renders the results table and points list.
 *
 * BUG FIX: actionsHtml was previously an implicit global and was built but never
 * inserted into the table row. The row is now populated correctly.
 * BUG FIX: saveToLocalStorage() is now called after the CSV batch is processed.
 */
function processConvertedCsv() {
    // Guard: abort if required DOM elements are missing
    if (!csvErrorMessage || !csvResultsBody || !csvResultsSection) {
        console.error("Missing CSV HTML elements");
        return;
    }

    csvErrorMessage.classList.add('hidden');
    csvResultsBody.innerHTML = '';
    csvResultsSection.classList.add('hidden');

    const eastingCol = eastingColumnSelect.value;
    const northingCol = northingColumnSelect.value;
    const nameCol = pointNameColumnSelect.value;

    if (!eastingCol || !northingCol) {
        csvErrorMessage.textContent = 'Please select both Easting and Northing columns.';
        csvErrorMessage.classList.remove('hidden');
        return;
    }

    const convertedPoints = csvData.map((row, index) => {
        const easting = parseFloat(row[eastingCol]);
        const northing = parseFloat(row[northingCol]);
        const pointName = nameCol ? row[nameCol] : `Row ${index + 1}`;

        let wgs84 = null;
        let status = 'Success';

        if (isNaN(easting) || isNaN(northing) || easting <= 0 || northing <= 0) {
            status = 'Error: Invalid ITM values';
        } else {
            wgs84 = convertItmToWgs84(easting, northing);
            if (wgs84) {
                savedPoints.push({
                    name: pointName,
                    easting,
                    northing,
                    latitude: wgs84.latitude,
                    longitude: wgs84.longitude
                });
            } else {
                status = 'Error: Conversion failed';
            }
        }

        return { name: pointName, easting, northing, wgs84, status };
    });

    // Persist all newly added points and re-render the list once after the full batch
    saveToLocalStorage();
    renderSavedPoints();

    // Populate the results table
    convertedPoints.forEach(point => {
        const row = csvResultsBody.insertRow();
        const statusClass = point.status === 'Success' ? 'text-green-600' : 'text-red-500';

        const wgs84Text = point.status === 'Success'
            ? `${point.wgs84.latitude.toFixed(6)}, ${point.wgs84.longitude.toFixed(6)}`
            : `<span class="${statusClass}">${point.status}</span>`;

        // BUG FIX: build the row cells and actually insert them into the DOM
        let actionsHtml = '<td></td>'; // Default empty cell for failed rows
        if (point.status === 'Success') {
            const lat = point.wgs84.latitude.toFixed(6);
            const lon = point.wgs84.longitude.toFixed(6);
            const googleMapsUrl = `https://www.google.com/maps?q=${lat},${lon}`;
            const wazeUrl = `https://www.waze.com/ul?ll=${lat},${lon}&navigate=yes`;
            actionsHtml = `
                <td>
                    <a href="${googleMapsUrl}" target="_blank" class="map-button-csv google">Maps</a>
                    <a href="${wazeUrl}" target="_blank" class="map-button-csv waze">Waze</a>
                </td>
            `;
        }

        row.innerHTML = `
            <td class="px-3 py-2">${point.name}</td>
            <td class="px-3 py-2">${wgs84Text}</td>
            ${actionsHtml}
        `;
    });

    csvResultsSection.classList.remove('hidden');
    myPointsSection.classList.remove('hidden');
}

// =============================================================================
// --- Event Handlers ---
// =============================================================================

/** Handles the Convert button click in manual input mode. */
function handleManualConvert() {
    errorMessage.classList.add('hidden');

    const easting = parseFloat(eastingInput.value);
    const northing = parseFloat(northingInput.value);

    if (isNaN(easting) || isNaN(northing) || easting <= 0 || northing <= 0) {
        errorMessage.textContent = 'Please enter valid, positive ITM Easting and Northing values.';
        errorMessage.classList.remove('hidden');
        return; // BUG FIX: early return prevents calling renderManualResults(null)
    }

    const wgs84 = convertItmToWgs84(easting, northing);
    renderManualResults(wgs84);

    // Store the result so the "Add Point" button can retrieve it later
    lastConversion = { easting, northing, latitude: wgs84.latitude, longitude: wgs84.longitude };
    addPointBtn.style.display = 'inline-block';
}

/**
 * Handles the "Add Point to List" button click.
 * Reads from lastConversion (set after a successful manual convert) so it always
 * has reliable data, unlike the old handleAddPoint which re-parsed DOM text.
 *
 * BUG FIX: The duplicate handleAddPoint function (which read coordinates back
 * from DOM text and was registered via DOMContentLoaded) has been removed.
 * This single listener using lastConversion is the canonical implementation.
 */
addPointBtn.addEventListener('click', () => {
    if (!lastConversion) {
        console.warn('No conversion data available. Run a conversion before adding a point.');
        return;
    }

    const pointName = prompt("Please enter a name for this point:", "Manual Point");
    if (!pointName) return; // User cancelled or entered empty string

    const { easting, northing, latitude, longitude } = lastConversion;

    savedPoints.push({ name: pointName, easting, northing, latitude, longitude });
    saveToLocalStorage();
    renderSavedPoints();

    // Reset the manual input UI
    eastingInput.value = '';
    northingInput.value = '';
    latResult.textContent = '-';
    lonResult.textContent = '-';
    latResultBox?.classList.remove('success');
    lonResultBox?.classList.remove('success');
    manualActionsContainer.style.display = 'none';
    manualActionsContainer.innerHTML = '';
    addPointBtn.style.display = 'none';
    lastConversion = null;

    myPointsSection.classList.remove('hidden');
});

// Height calculator
if (calcHeightBtn) {
    calcHeightBtn.addEventListener('click', () => {
        const selectedDevice = document.querySelector('input[name="device"]:checked').value;

        const h1 = parseFloat(antHeight1Input.value);
        const h2 = parseFloat(antHeight2Input.value);
        const pHeight = parseFloat(pahitHeightInput.value);

        heightError.textContent = '';
        heightResults.classList.add('hidden');
        diffBox.classList.remove('bg-red-100');

        if (isNaN(h1) || isNaN(h2) || isNaN(pHeight)) {
            heightError.textContent = 'Please enter all three height measurements.';
            heightResults.classList.remove('hidden');
            return;
        }

        // Device-specific antenna constants
        let R_ant, O_ant;
        if (selectedDevice === 'trimble') {
            R_ant = 0.16981; // 169.81 mm radius
            O_ant = 0.04434; // 44.34 mm offset
        } else if (selectedDevice === 'topcon') {
            R_ant = 0.149;   // 149 mm radius
            O_ant = 0.03;    // 30 mm offset
        } else {
            R_ant = 0.16981; // Default fallback (Trimble values)
            O_ant = 0.04434;
        }

        // Pahit rod constants (shared across device types)
        const R_pahit = 0.15;
        const O_pahit = 0.0015;

        // Calculate V1 — first vertical antenna height
        let v1 = 0;
        if (h1 > R_ant) {
            v1 = Math.sqrt(Math.pow(h1, 2) - Math.pow(R_ant, 2)) - O_ant;
        } else {
            heightError.textContent = 'Antenna Measure 1 is too small.';
            return;
        }

        // Calculate V2 — second vertical antenna height
        let v2 = 0;
        if (h2 > R_ant) {
            v2 = Math.sqrt(Math.pow(h2, 2) - Math.pow(R_ant, 2)) - O_ant;
        } else {
            heightError.textContent = 'Antenna Measure 2 is too small.';
            return;
        }

        // VA — average of the two vertical antenna measurements
        const VA = (v1 + v2) / 2;

        // VP — vertical pahit rod height
        let VP = 0;
        if (pHeight > R_pahit) {
            VP = Math.sqrt(Math.pow(pHeight, 2) - Math.pow(R_pahit, 2)) - O_pahit;
        } else {
            heightError.textContent = 'Pahit Height is too small (must be > 0.15m).';
            return;
        }

        const diff = Math.abs(VA - VP);
        const average = (VA + VP) / 2;

        // Highlight the difference box in red if the discrepancy exceeds 4 mm
        if (diff >= 0.004) {
            diffBox.classList.add('bg-red-100');
        }

        resVA.textContent = VA.toFixed(4) + ' m';
        resVP.textContent = VP.toFixed(4) + ' m';
        resDiff.textContent = diff.toFixed(4) + ' m';
        resAvg.textContent = average.toFixed(4) + ' m';

        heightResults.classList.remove('hidden');
    });
}

// =============================================================================
// --- Initialization (DOMContentLoaded) ---
// =============================================================================

document.addEventListener('DOMContentLoaded', () => {
    if (convertBtn) convertBtn.addEventListener('click', handleManualConvert);

    if (myPointsBtn) {
        myPointsBtn.addEventListener('click', () => {
            const aboutSection = document.getElementById('about-section');
            myPointsSection.classList.toggle('hidden');
            aboutSection.classList.toggle('hidden');

            if (!myPointsSection.classList.contains('hidden')) {
                renderSavedPoints();
                myPointsBtn.textContent = 'Hide Saved Points';
            } else {
                myPointsBtn.textContent = 'View Saved Points';
            }
        });
    }

    if (csvUploadInput) {
        csvUploadInput.addEventListener('change', (e) => {
            const file = e.target.files[0];
            if (file) parseCsvFile(file);
        });
    }

    if (processCsvBtn) processCsvBtn.addEventListener('click', processConvertedCsv);

    // --- Save height measurement to Excel ---
    const saveBtn = document.getElementById('save-height-btn');
    const saveError = document.getElementById('save-error');

    if (saveBtn) {
        saveBtn.addEventListener('click', () => {
            const surveyor       = document.getElementById('surveyor-name')?.value.trim();
            const deviceType     = document.querySelector('input[name="device"]:checked')?.value || '';
            const antennaNum     = document.getElementById('antenna-num')?.value.trim();
            const receiverNum    = document.getElementById('receiver-num')?.value.trim();
            const pointName      = document.getElementById('point-name')?.value.trim();
            const receiverPoint  = document.getElementById('receiver-point')?.value.trim();
            const measurementNum = document.getElementById('measurement-num')?.value.trim();
            const date           = document.getElementById('measurement-date')?.value.trim();
            const startTime      = document.getElementById('start-time')?.value.trim();
            const h1             = antHeight1Input?.value.trim();
            const h2             = antHeight2Input?.value.trim();
            const pahit          = pahitHeightInput?.value.trim();

            // Read calculated results (strip the ' m' unit suffix)
            const VA      = resVA?.textContent.trim().replace(' m', '');
            const VP      = resVP?.textContent.trim().replace(' m', '');
            const diff    = resDiff?.textContent.trim().replace(' m', '');
            const average = resAvg?.textContent.trim().replace(' m', '');

            if (!surveyor || !pointName || !date || !startTime) {
                if (saveError) saveError.textContent = '⚠ Please fill in all metadata fields (Surveyor, Point Name, Date, Time).';
                return;
            }

            if (!VA || !average || VA === '' || average === '') {
                if (saveError) saveError.textContent = '⚠ Please calculate the height first.';
                return;
            }

            if (saveError) saveError.textContent = '';

            saveVerticalMeasurementExcel({
                surveyor, deviceType, antennaNum, receiverNum,
                pointName, receiverPoint, measurementNum,
                date, startTime, h1, h2, pahit,
                VA, VP, diff, average
            });

            // Keep persistent fields: Surveyor, Device toggle, Antenna Number
            // Clear everything else
            document.getElementById('receiver-num').value    = '';
            document.getElementById('point-name').value      = '';
            document.getElementById('receiver-point').value  = '';
            document.getElementById('measurement-num').value = '';
            document.getElementById('measurement-date').value = '';
            document.getElementById('start-time').value      = '';
            antHeight1Input.value  = '';
            antHeight2Input.value  = '';
            pahitHeightInput.value = '';

            // Clear results display
            resVA.textContent   = '';
            resVP.textContent   = '';
            resDiff.textContent = '';
            resAvg.textContent  = '';
            heightResults.classList.add('hidden');
            diffBox.classList.remove('bg-red-100');
        });
    }

    // --- Device toggle visual highlight ---
    // Tailwind's CDN overrides the CSS :checked+div selector, so we drive
    // the active state with JS instead.
    const deviceLabels = document.querySelectorAll('.device-toggle');
    function updateDeviceToggle() {
        deviceLabels.forEach(label => {
            const input = label.querySelector('input[type="radio"]');
            const div   = label.querySelector('div');
            if (!input || !div) return;
            if (input.checked) {
                div.classList.add('bg-indigo-600', 'text-white', 'shadow');
                div.classList.remove('text-gray-700');
            } else {
                div.classList.remove('bg-indigo-600', 'text-white', 'shadow');
                div.classList.add('text-gray-700');
            }
        });
    }
    deviceLabels.forEach(label => {
        label.querySelector('input[type="radio"]')?.addEventListener('change', updateDeviceToggle);
    });
    updateDeviceToggle(); // Apply on load (Topcon is checked by default)

    // --- Mode switching ---
    modeToggleButton = document.getElementById('options-menu');
    modeDropdown = document.getElementById('mode-dropdown');
    const menuManualInput = document.getElementById('menu-manual-input');
    const menuCsvUpload = document.getElementById('menu-csv-upload');
    const menuStaticData = document.getElementById('menu-static-data');

    if (modeToggleButton && modeDropdown) {
        modeToggleButton.addEventListener('click', () => {
            modeDropdown.classList.toggle('hidden');
        });
    }

    if (menuManualInput) {
        menuManualInput.addEventListener('click', (event) => {
            event.preventDefault();
            showInterface('manual');
        });
    }

    if (menuCsvUpload) {
        menuCsvUpload.addEventListener('click', (event) => {
            event.preventDefault();
            showInterface('csv');
        });
    }

    if (menuStaticData) {
        menuStaticData.addEventListener('click', (event) => {
            event.preventDefault();
            showInterface('static');
        });
    }

    const menuControlPoint = document.getElementById('menu-control-point');
    if (menuControlPoint) {
        menuControlPoint.addEventListener('click', (event) => {
            event.preventDefault();
            showInterface('controlpoint');
        });
    }

    // Close the dropdown when clicking anywhere outside it
    window.addEventListener('click', function (e) {
        if (modeDropdown && !modeToggleButton.contains(e.target) && !modeDropdown.contains(e.target)) {
            modeDropdown.classList.add('hidden');
        }
    });

    showInterface('manual');
});

// =============================================================================
// --- Geolocation ---
// =============================================================================

// Watch the device's GPS position continuously.
// On each update: refresh the My Points list so distances and arrows are current.
navigator.geolocation?.watchPosition(
    position => {
        userLocation = {
            latitude: position.coords.latitude,
            longitude: position.coords.longitude
        };

        if (myLatSpan) myLatSpan.textContent = userLocation.latitude.toFixed(6);
        if (myLonSpan) myLonSpan.textContent = userLocation.longitude.toFixed(6);

        if (savedPoints.length > 0) {
            renderSavedPoints();
        }
    },
    error => {
        if (myLatSpan) myLatSpan.textContent = 'Unavailable';
        if (myLonSpan) myLonSpan.textContent = 'Unavailable';
        console.warn('Geolocation error:', error.message);
    },
    {
        enableHighAccuracy: true, // Needed for accurate distance tracking
        timeout: 5000,
        maximumAge: 0
    }
);

// =============================================================================
// --- Local Storage ---
// =============================================================================

/** Serialises the savedPoints array and writes it to localStorage. */
function saveToLocalStorage() {
    localStorage.setItem('itm_converter_points', JSON.stringify(savedPoints));
}

/** Reads saved points from localStorage and triggers an initial render. */
function loadFromLocalStorage() {
    const stored = localStorage.getItem('itm_converter_points');
    if (stored) {
        savedPoints = JSON.parse(stored);
        renderSavedPoints();
    }
}

// Load persisted points immediately on script execution
loadFromLocalStorage();

// =============================================================================
// --- Control Point Form (דף תיאור נקודת בקרה) ---
// =============================================================================

let cpCurrentStep = 1;
const CP_TOTAL_STEPS = 6;
const cpPhotos = { main: null, env1: null, env2: null, env3: null, env4: null };

// Attach photo listeners once the DOM is ready
document.addEventListener('DOMContentLoaded', () => {
    ['main', 'env1', 'env2', 'env3', 'env4'].forEach(key => {
        const input = document.getElementById('cp-photo-' + key);
        if (input) input.addEventListener('change', () => cpHandlePhoto(key, input));
    });

    // Allow clicking completed step tabs to go back
    const tabContainer = document.getElementById('cp-step-tabs');
    if (tabContainer) {
        tabContainer.addEventListener('click', e => {
            const tab = e.target.closest('.cp-step-tab');
            if (!tab) return;
            const target = parseInt(tab.dataset.step);
            if (target >= cpCurrentStep) return; // only navigate back via tabs
            cpJumpTo(target);
        });
    }
});

/** Reads an uploaded image file into base64 and shows a thumbnail. */
function cpHandlePhoto(key, input) {
    const file = input.files[0];
    if (!file) return;
    const thumbEl = document.getElementById('cp-thumb-' + key);
    const reader = new FileReader();
    reader.onload = e => {
        cpPhotos[key] = e.target.result;
        if (thumbEl) {
            thumbEl.innerHTML = '';
            const img = document.createElement('img');
            img.src = e.target.result;
            img.style.cssText = 'width:56px;height:56px;object-fit:cover;border-radius:6px;border:1px solid #ddd';
            thumbEl.appendChild(img);
        }
    };
    reader.readAsDataURL(file);
}

/** Validate required fields for the given step. Returns true if valid. */
function cpValidateStep(step) {
    const rules = {
        1: [['cp-name', 'cp-err-name'], ['cp-date', 'cp-err-date']],
        2: [['cp-y', 'cp-err-y'], ['cp-x', 'cp-err-x']],
        3: [['cp-sign-type', 'cp-err-sign-type']],
    };
    if (!rules[step]) return true;
    let ok = true;
    rules[step].forEach(([fieldId, errId]) => {
        const el = document.getElementById(fieldId);
        const err = document.getElementById(errId);
        const empty = !el.value.trim();
        el.classList.toggle('border-red-500', empty);
        if (err) err.classList.toggle('hidden', !empty);
        if (empty) ok = false;
    });
    return ok;
}

/** Move forward or backward through the steps. */
function cpNavigate(dir) {
    if (dir === 1 && !cpValidateStep(cpCurrentStep)) return;

    // Mark current tab as done when advancing
    if (dir === 1) {
        const doneTab = document.querySelector(`#cp-step-tabs .cp-step-tab[data-step="${cpCurrentStep}"]`);
        if (doneTab) {
            doneTab.classList.remove('bg-indigo-600', 'text-white');
            doneTab.classList.add('bg-green-100', 'text-green-700');
            doneTab.textContent = doneTab.textContent.trim() + ' ✓';
        }
    }

    document.getElementById('cp-step-' + cpCurrentStep).classList.add('hidden');
    cpCurrentStep = Math.min(Math.max(cpCurrentStep + dir, 1), CP_TOTAL_STEPS);
    document.getElementById('cp-step-' + cpCurrentStep).classList.remove('hidden');

    // Update active tab highlight
    document.querySelectorAll('#cp-step-tabs .cp-step-tab').forEach(t => {
        if (parseInt(t.dataset.step) === cpCurrentStep) {
            t.classList.remove('text-gray-400', 'bg-white', 'bg-green-100', 'text-green-700');
            t.classList.add('bg-indigo-600', 'text-white');
        }
    });

    const isLast = cpCurrentStep === CP_TOTAL_STEPS;
    document.getElementById('cp-btn-back').disabled = cpCurrentStep === 1;
    document.getElementById('cp-btn-next').classList.toggle('hidden', isLast);
    document.getElementById('cp-btn-export').classList.toggle('hidden', !isLast);

    if (isLast) cpBuildSummary();
}

/** Jump directly to a previous step (used by tab clicks). */
function cpJumpTo(target) {
    document.getElementById('cp-step-' + cpCurrentStep).classList.add('hidden');
    cpCurrentStep = target;
    document.getElementById('cp-step-' + cpCurrentStep).classList.remove('hidden');

    document.querySelectorAll('#cp-step-tabs .cp-step-tab').forEach(t => {
        if (parseInt(t.dataset.step) === cpCurrentStep) {
            t.classList.remove('text-gray-400', 'bg-white', 'bg-green-100', 'text-green-700');
            t.classList.add('bg-indigo-600', 'text-white');
        }
    });

    document.getElementById('cp-btn-back').disabled = cpCurrentStep === 1;
    document.getElementById('cp-btn-next').classList.remove('hidden');
    document.getElementById('cp-btn-export').classList.add('hidden');
}

/** Populate the review grid on the summary step. */
function cpBuildSummary() {
    const fields = [
        ['cp-name',        'שם נקודה'],
        ['cp-date',        'תאריך'],
        ['cp-address',     'כתובת'],
        ['cp-surveyor',    'שם המודד'],
        ['cp-y',           'קואורד׳ Y'],
        ['cp-x',           'קואורד׳ X'],
        ['cp-sign-type',   'סוג סימן'],
        ['cp-sign-center', 'הדגשת מרכז'],
        ['cp-sign-height', 'גובה סימן (מ׳)'],
        ['cp-site',        'מקום בניית הנקודה'],
        ['cp-surface',     'תשתית'],
        ['cp-details',     'פרטים נוספים'],
    ];
    const grid = document.getElementById('cp-summary-grid');
    if (!grid) return;
    grid.innerHTML = '';
    fields.forEach(([id, label]) => {
        const el = document.getElementById(id);
        if (!el) return;
        const val = el.options
            ? (el.options[el.selectedIndex]?.text || '')
            : el.value.trim();
        const div = document.createElement('div');
        div.className = 'bg-gray-50 border border-gray-200 rounded-lg p-2';
        div.innerHTML = `<div class="text-xs text-gray-500 font-semibold mb-1">${label}</div>
                         <div class="text-sm ${val ? 'text-gray-800 font-medium' : 'text-gray-400 italic'}">${val || 'לא הוזן'}</div>`;
        grid.appendChild(div);
    });
}

// =============================================================================
// --- Control Point DOCX Export (fills the official template exactly) ---
// =============================================================================

// Template embedded as base64 — this IS the original DG_DG-DirectiveChapterB-B03_Template.docx
const CP_TEMPLATE_B64 = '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cmRmLXN5bnRheC1ucyMiPiA8cmRmOkRlc2NyaXB0aW9uIHJkZjphYm91dD0iIiB4bWxuczp4bXA9Imh0dHA6Ly9ucy5hZG9iZS5jb20veGFwLzEuMC8iIHhtbG5zOmRjPSJodHRwOi8vcHVybC5vcmcvZGMvZWxlbWVudHMvMS4xLyIgeG1sbnM6cGhvdG9zaG9wPSJodHRwOi8vbnMuYWRvYmUuY29tL3Bob3Rvc2hvcC8xLjAvIiB4bWxuczp4bXBNTT0iaHR0cDovL25zLmFkb2JlLmNvbS94YXAvMS4wL21tLyIgeG1sbnM6c3RFdnQ9Imh0dHA6Ly9ucy5hZG9iZS5jb20veGFwLzEuMC9zVHlwZS9SZXNvdXJjZUV2ZW50IyIgeG1wOkNyZWF0b3JUb29sPSJBZG9iZSBQaG90b3Nob3AgQ0MgKFdpbmRvd3MpIiB4bXA6Q3JlYXRlRGF0ZT0iMjAxOC0wOC0yMlQwOToxNzozMSswMzowMCIgeG1wOk1vZGlmeURhdGU9IjIwMTktMDctMjNUMTA6MDA6NDQrMDM6MDAiIHhtcDpNZXRhZGF0YURhdGU9IjIwMTktMDctMjNUMTA6MDA6NDQrMDM6MDAiIGRjOmZvcm1hdD0iaW1hZ2UvcG5nIiBwaG90b3Nob3A6Q29sb3JNb2RlPSIzIiBwaG90b3Nob3A6SUNDUHJvZmlsZT0iQWRvYmUgUkdCICgxOTk4KSIgeG1wTU06SW5zdGFuY2VJRD0ieG1wLmlpZDo4ODRjMWVhMC1jZTE1LTg4NGQtODRjNy0yNTdkNjE0OWI0YmYiIHhtcE1NOkRvY3VtZW50SUQ9ImFkb2JlOmRvY2lkOnBob3Rvc2hvcDo2OGM5Mzg2Yy1iODRiLTc0NDYtYWRiNC1lNGI0YTU3MjcwMzYiIHhtcE1NOk9yaWdpbmFsRG9jdW1lbnRJRD0ieG1wLmRpZDpjZjVmN2ZlNi0zOTMxLTA1NGUtYjBlMS0wYjg1YWU1NGM1ZWQiPiA8eG1wTU06SGlzdG9yeT4gPHJkZjpTZXE+IDxyZGY6bGkgc3RFdnQ6YWN0aW9uPSJjcmVhdGVkIiBzdEV2dDppbnN0YW5jZUlEPSJ4bXAuaWlkOmNmNWY3ZmU2LTM5MzEtMDU0ZS1iMGUxLTBiODVhZTU0YzVlZCIgc3RFdnQ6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';

/** Converts a base64 string to Uint8Array. */
function b64ToUint8(b64) {
    const bin = atob(b64);
    const arr = new Uint8Array(bin.length);
    for (let i = 0; i < bin.length; i++) arr[i] = bin.charCodeAt(i);
    return arr;
}

/** Escapes a plain string for safe embedding inside XML text. */
function xmlEsc(s) {
    return (s || '').replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');
}

/**
 * Core replacement: finds the Nth occurrence (0-indexed) of an SDT field by alias,
 * then replaces its sdtContent with the given XML string.
 * Works by walking the string directly — no regex, no greedy spanning issues.
 */
function replaceSdtContent(xml, fieldAlias, newContent, n = 0) {
    const aliasStr = `<w:alias w:val="${fieldAlias}"`;
    let searchFrom = 0;
    let occurrence = 0;

    while (true) {
        const aliasIdx = xml.indexOf(aliasStr, searchFrom);
        if (aliasIdx === -1) break; // field not found

        if (occurrence === n) {
            const SC_OPEN  = '<w:sdtContent>';
            const SC_CLOSE = '</w:sdtContent>';
            const scStart = xml.indexOf(SC_OPEN, aliasIdx);
            if (scStart === -1) break;
            const contentStart = scStart + SC_OPEN.length;
            const scEnd = xml.indexOf(SC_CLOSE, contentStart);
            if (scEnd === -1) break;

            return xml.slice(0, contentStart) + newContent + xml.slice(scEnd);
        }

        occurrence++;
        searchFrom = aliasIdx + aliasStr.length;
    }
    return xml; // no change if field not found
}

/** Builds a standard RTL run XML element with the given text value. */
function rtlRun(value) {
    const esc = xmlEsc(value);
    return `<w:r><w:rPr><w:rFonts w:asciiTheme="minorBidi" w:hAnsiTheme="minorBidi"/><w:rtl/></w:rPr>` +
           `<w:t xml:space="preserve">${esc}</w:t></w:r>`;
}

/**
 * Replaces a run-level SDT field (content is directly a <w:r>).
 * Most fields in this template are run-level.
 */
function fillRunField(xml, alias, value, n = 0) {
    return replaceSdtContent(xml, alias, rtlRun(value), n);
}

/**
 * Replaces a TC-level SDT field (content is a <w:tc><w:p>…</w:p></w:tc>).
 * Used for the Y and X coordinate fields which live inside a table cell SDT.
 * Preserves the <w:tc> and its <w:tcPr>, replaces only the paragraph content.
 */
function fillTcField(xml, alias, value) {
    const aliasStr = `<w:alias w:val="${alias}"`;
    const aliasIdx = xml.indexOf(aliasStr);
    if (aliasIdx === -1) return xml;

    const SC_OPEN  = '<w:sdtContent>';
    const SC_CLOSE = '</w:sdtContent>';
    const scStart     = xml.indexOf(SC_OPEN, aliasIdx);
    const contentStart = scStart + SC_OPEN.length;
    const scEnd       = xml.indexOf(SC_CLOSE, contentStart);
    const oldContent  = xml.slice(contentStart, scEnd);

    // Find the <w:tcPr>…</w:tcPr> block inside the existing content and keep it
    const tcPrStart = oldContent.indexOf('<w:tcPr>');
    const tcPrEnd   = oldContent.indexOf('</w:tcPr>') + '</w:tcPr>'.length;
    const tcPr      = tcPrStart !== -1 ? oldContent.slice(tcPrStart, tcPrEnd) : '';

    const newPara =
        `<w:p><w:pPr><w:rPr>` +
        `<w:rFonts w:asciiTheme="minorBidi" w:hAnsiTheme="minorBidi"/><w:rtl/>` +
        `</w:rPr></w:pPr>${rtlRun(value)}</w:p>`;

    const newContent = `<w:tc><w:tcPr>${tcPr}</w:tcPr>${newPara}</w:tc>`;

    // Reconstruct tcPr properly: preserve original tcPr from oldContent
    const origTcOpen  = oldContent.indexOf('<w:tc>');
    const origTcPrEnd = oldContent.indexOf('</w:tcPr>') + '</w:tcPr>'.length;
    const origTcPr    = origTcOpen !== -1 ? oldContent.slice(origTcOpen + '<w:tc>'.length, origTcPrEnd) : '';

    const fixedContent = `<w:tc>${origTcPr}${newPara}</w:tc>`;

    return xml.slice(0, contentStart) + fixedContent + xml.slice(scEnd);
}

/**
 * Replaces a picture SDT with an inline drawing referencing the given relationship ID.
 * Only replaces the FIRST matching SDT with this alias — call multiple times for
 * subsequent photo slots.
 */
function fillPictureField(xml, alias, rid, widthEmu, heightEmu, imgId, imgName, n = 0) {
    const drawing =
        `<w:p><w:pPr><w:jc w:val="center"/></w:pPr>` +
        `<w:r><w:rPr><w:noProof/></w:rPr><w:drawing>` +
        `<wp:inline xmlns:wp="http://schemas.openxmlformats.org/drawingml/2006/wordprocessingDrawing" distT="0" distB="0" distL="0" distR="0">` +
        `<wp:extent cx="${widthEmu}" cy="${heightEmu}"/>` +
        `<wp:effectExtent l="0" t="0" r="0" b="0"/>` +
        `<wp:docPr id="${imgId}" name="${imgName}"/>` +
        `<wp:cNvGraphicFramePr><a:graphicFrameLocks xmlns:a="http://schemas.openxmlformats.org/drawingml/2006/main" noChangeAspect="1"/></wp:cNvGraphicFramePr>` +
        `<a:graphic xmlns:a="http://schemas.openxmlformats.org/drawingml/2006/main">` +
        `<a:graphicData uri="http://schemas.openxmlformats.org/drawingml/2006/picture">` +
        `<pic:pic xmlns:pic="http://schemas.openxmlformats.org/drawingml/2006/picture">` +
        `<pic:nvPicPr><pic:cNvPr id="0" name="${imgName}"/><pic:cNvPicPr><a:picLocks noChangeAspect="1"/></pic:cNvPicPr></pic:nvPicPr>` +
        `<pic:blipFill><a:blip r:embed="${rid}"/><a:stretch><a:fillRect/></a:stretch></pic:blipFill>` +
        `<pic:spPr><a:xfrm><a:off x="0" y="0"/><a:ext cx="${widthEmu}" cy="${heightEmu}"/></a:xfrm>` +
        `<a:prstGeom prst="rect"><a:avLst/></a:prstGeom></pic:spPr>` +
        `</pic:pic></a:graphicData></a:graphic></wp:inline></w:drawing></w:r></w:p>`;

    return replaceSdtContent(xml, alias, drawing, n);
}

/**
 * Main export: loads the embedded template, fills all fields, injects photos,
 * and triggers a .docx download.
 */
async function cpExportDocx() {
    const btn = document.getElementById('cp-btn-export');
    btn.disabled = true;
    btn.textContent = '⏳ מייצא...';

    try {
        if (typeof JSZip === 'undefined') throw new Error('JSZip לא נטענה — רענן את הדף');

        // 1. Load template
        const zip = await JSZip.loadAsync(b64ToUint8(CP_TEMPLATE_B64));

        // 2. Read XML files
        let docXml  = await zip.file('word/document.xml').async('string');
        let relsXml = await zip.file('word/_rels/document.xml.rels').async('string');

        // 3. Collect form values
        const getVal   = id => document.getElementById(id)?.value.trim() || '';
        const getLabel = id => {
            const el = document.getElementById(id);
            return el?.options ? (el.options[el.selectedIndex]?.text || '') : (el?.value.trim() || '');
        };

        // 4. Fill all text fields
        docXml = fillRunField(docXml, 'שם נקודה',             getVal('cp-name'));
        docXml = fillRunField(docXml, 'כתובת',                getVal('cp-address'));
        docXml = fillRunField(docXml, 'גובה הסימן מעל הקרקע', getVal('cp-sign-height'));
        docXml = fillRunField(docXml, 'אתר',                  getLabel('cp-site'));
        docXml = fillRunField(docXml, 'מקום הסימן',           getLabel('cp-surface'));
        docXml = fillRunField(docXml, 'שם המודד',             getVal('cp-surveyor'));
        docXml = fillRunField(docXml, 'סוג סימן_תיאור מילולי', getLabel('cp-sign-type'));
        docXml = fillRunField(docXml, 'סימון_תיאור מילולי',   getLabel('cp-sign-center'));

        // "פרטים נוספים" appears twice in the template:
        //   occurrence 0 = "תיאור מילולי לאופן בניית הנקודה" row
        //   occurrence 1 = "פרטים נוספים" row at the bottom
        docXml = fillRunField(docXml, 'פרטים נוספים', getVal('cp-sign-desc'), 0);
        docXml = fillRunField(docXml, 'פרטים נוספים', getVal('cp-details'),   1);

        // Date: convert yyyy-mm-dd → dd/mm/yyyy
        const rawDate = getVal('cp-date');
        const fmtDate = rawDate ? rawDate.split('-').reverse().join('/') : '';
        docXml = fillRunField(docXml, 'תאריך', fmtDate);

        // TC-level fields (coordinate SDTs wrap a full <w:tc>)
        docXml = fillTcField(docXml, 'קואורדינטות מקורבות_Y', getVal('cp-y'));
        docXml = fillTcField(docXml, 'קואורדינטות מקורבות_X', getVal('cp-x'));

        // 5. Inject photos
        let nextRid   = 20;
        let nextImgId = 50;

        // Photo slots: main sign photo + 4 environment photos
        // Occurrence index tracks which 'צילום סביבת הנקודה' SDT to fill next
        const photoSlots = [
            { key: 'main', alias: 'סוג סימן_תמונה',     occurrence: 0, w: 1447138, h: 1447138 },
            { key: 'env1', alias: 'צילום סביבת הנקודה', occurrence: 0, w: 2146852, h: 2146852 },
            { key: 'env2', alias: 'צילום סביבת הנקודה', occurrence: 1, w: 2106930, h: 2106930 },
            { key: 'env3', alias: 'צילום סביבת הנקודה', occurrence: 2, w: 2146852, h: 2146852 },
            { key: 'env4', alias: 'צילום סביבת הנקודה', occurrence: 3, w: 2130811, h: 2130811 },
        ];

        for (const slot of photoSlots) {
            const dataUrl = cpPhotos[slot.key];
            if (!dataUrl) continue;

            const rid     = `rId${nextRid++}`;
            const imgId   = nextImgId++;
            const ext     = (dataUrl.startsWith('data:image/jpeg') || dataUrl.startsWith('data:image/jpg')) ? 'jpg' : 'png';
            const mime    = ext === 'jpg' ? 'image/jpeg' : 'image/png';
            const fname   = `photo_${slot.key}.${ext}`;
            const imgName = `photo_${slot.key}`;

            zip.file(`word/media/${fname}`, b64ToUint8(dataUrl.split(',')[1]));

            relsXml = relsXml.replace(
                '</Relationships>',
                `  <Relationship Id="${rid}" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/image" Target="media/${fname}"/>\n</Relationships>`
            );

            let ctXml = await zip.file('[Content_Types].xml').async('string');
            if (!ctXml.includes(`Extension="${ext}"`)) {
                ctXml = ctXml.replace('</Types>', `  <Default Extension="${ext}" ContentType="${mime}"/>\n</Types>`);
                zip.file('[Content_Types].xml', ctXml);
            }

            docXml = fillPictureField(docXml, slot.alias, rid, slot.w, slot.h, imgId, imgName, slot.occurrence);
        }

        // 6. Write back
        zip.file('word/document.xml', docXml);
        zip.file('word/_rels/document.xml.rels', relsXml);

        // 7. Download
        const name = getVal('cp-name') || 'ללא-שם';
        const date = getVal('cp-date') || 'ללא-תאריך';
        const blob = await zip.generateAsync({
            type: 'blob',
            mimeType: 'application/vnd.openxmlformats-officedocument.wordprocessingml.document',
            compression: 'DEFLATE',
            compressionOptions: { level: 6 }
        });

        const url = URL.createObjectURL(blob);
        const a   = document.createElement('a');
        a.href     = url;
        a.download = `נקודת-בקרה_${name}_${date}.docx`;
        a.click();
        URL.revokeObjectURL(url);

    } catch (err) {
        console.error('CP export error:', err);
        alert('שגיאה בייצוא: ' + err.message);
    }

    btn.disabled = false;
    btn.textContent = '⬇ ייצא Word';
}
