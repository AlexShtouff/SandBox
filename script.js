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
        ["Key", "Value"],
        ["Surveyor", data.surveyor],
        ["Point Name", data.pointName],
        ["Date", data.date],
        ["Start Time", data.startTime],
        ["Antenna Vertical Height", data.VA],
        ["Pahit Vertical Height", data.VP],
        ["Average Height", data.average],
        ["Height Difference", data.diff],
    ]);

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
            const surveyor  = document.getElementById('surveyor-name')?.value.trim();
            const pointName = document.getElementById('point-name')?.value.trim();
            const date      = document.getElementById('survey-date')?.value.trim();
            const startTime = document.getElementById('start-time')?.value.trim();

            // Read results from the display boxes (strip the ' m' unit suffix)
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

            saveVerticalMeasurementExcel({ surveyor, pointName, date, startTime, VA, VP, average, diff });

            // Clear all input fields after a successful save
            document.getElementById('surveyor-name').value = '';
            document.getElementById('point-name').value = '';
            document.getElementById('receiver-point').value = '';
            document.getElementById('survey-date').value = '';
            document.getElementById('start-time').value = '';
            document.getElementById('end-time').value = '';
            antHeight1Input.value = '';
            antHeight2Input.value = '';
            pahitHeightInput.value = '';

            // Clear results display
            resVA.textContent = '';
            resVP.textContent = '';
            resDiff.textContent = '';
            resAvg.textContent = '';
            heightResults.classList.add('hidden');
            diffBox.classList.remove('bg-red-100');
        });
    }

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

/** Export the filled form to a .docx file using the docx.js library. */
async function cpExportDocx() {
    const btn = document.getElementById('cp-btn-export');
    btn.disabled = true;
    btn.textContent = '⏳ מייצא...';

    try {
        const { Document, Packer, Paragraph, TextRun, Table, TableRow, TableCell,
                ImageRun, AlignmentType, WidthType, BorderStyle, ShadingType } = docx;

        // Collect field values
        const getVal   = id => document.getElementById(id)?.value.trim() || '';
        const getLabel = id => {
            const el = document.getElementById(id);
            return el?.options ? (el.options[el.selectedIndex]?.text || '') : (el?.value.trim() || '');
        };

        const name        = getVal('cp-name');
        const date        = getVal('cp-date');
        const address     = getVal('cp-address');
        const surveyor    = getVal('cp-surveyor');
        const yCoord      = getVal('cp-y');
        const xCoord      = getVal('cp-x');
        const signType    = getLabel('cp-sign-type');
        const signCenter  = getLabel('cp-sign-center');
        const signHeight  = getVal('cp-sign-height');
        const signDesc    = getVal('cp-sign-desc');
        const site        = getLabel('cp-site');
        const surface     = getLabel('cp-surface');
        const details     = getVal('cp-details');

        // Table styling helpers
        const border = { style: BorderStyle.SINGLE, size: 4, color: 'C5D3E8' };
        const borders = { top: border, bottom: border, left: border, right: border };
        const W = 9360; // page content width in DXA (A4 with 0.5" margins)
        const COL = W / 4;

        const labelCell = (text, span = 1) => new TableCell({
            columnSpan: span,
            width: { size: COL * span, type: WidthType.DXA },
            borders,
            shading: { fill: 'EBF0F7', type: ShadingType.CLEAR },
            margins: { top: 80, bottom: 80, left: 120, right: 120 },
            children: [new Paragraph({
                bidirectional: true,
                children: [new TextRun({ text, bold: true, size: 20, font: 'Arial', rightToLeft: true })]
            })]
        });

        const valueCell = (text, span = 1) => new TableCell({
            columnSpan: span,
            width: { size: COL * span, type: WidthType.DXA },
            borders,
            margins: { top: 80, bottom: 80, left: 120, right: 120 },
            children: [new Paragraph({
                bidirectional: true,
                children: [new TextRun({ text: text || '—', size: 20, font: 'Arial', rightToLeft: true })]
            })]
        });

        // Build image run from base64 data URL, or return a placeholder paragraph
        const makeImgPara = async (dataUrl) => {
            if (!dataUrl) return new Paragraph({ children: [new TextRun({ text: 'לא הועלתה תמונה', size: 18, font: 'Arial', color: '888888', rightToLeft: true })] });
            const base64 = dataUrl.split(',')[1];
            const isJpeg = dataUrl.includes('image/jpeg') || dataUrl.includes('image/jpg');
            const buf = Uint8Array.from(atob(base64), c => c.charCodeAt(0));
            return new Paragraph({
                bidirectional: true,
                children: [new ImageRun({
                    data: buf,
                    transformation: { width: 200, height: 150 },
                    type: isJpeg ? 'jpg' : 'png',
                })]
            });
        };

        const mainPara = await makeImgPara(cpPhotos.main);
        const envParas = await Promise.all(
            ['env1', 'env2', 'env3', 'env4']
                .filter(k => cpPhotos[k])
                .map(k => makeImgPara(cpPhotos[k]))
        );
        const envCell = new TableCell({
            columnSpan: 3, width: { size: COL * 3, type: WidthType.DXA }, borders,
            margins: { top: 80, bottom: 80, left: 120, right: 120 },
            children: envParas.length ? envParas : [new Paragraph({ children: [new TextRun({ text: 'לא הועלו תמונות', size: 18, font: 'Arial', color: '888888', rightToLeft: true })] })]
        });

        const doc = new Document({
            sections: [{
                properties: {
                    page: {
                        size: { width: 11906, height: 16838 }, // A4
                        margin: { top: 720, right: 720, bottom: 720, left: 720 },
                    }
                },
                children: [
                    new Paragraph({
                        alignment: AlignmentType.CENTER,
                        bidirectional: true,
                        spacing: { before: 0, after: 240 },
                        children: [new TextRun({ text: 'דף תיאור נקודת בקרה', bold: true, size: 36, font: 'Arial', rightToLeft: true })]
                    }),
                    new Table({
                        width: { size: W, type: WidthType.DXA },
                        columnWidths: [COL, COL, COL, COL],
                        rows: [
                            new TableRow({ children: [labelCell('שם נקודה'), valueCell(name), labelCell('תאריך'), valueCell(date)] }),
                            new TableRow({ children: [labelCell('כתובת'), valueCell(address, 3)] }),
                            new TableRow({ children: [labelCell('קואורד׳ Y'), valueCell(yCoord), labelCell('קואורד׳ X'), valueCell(xCoord)] }),
                            new TableRow({ children: [labelCell('סוג סימן'), valueCell(signType), labelCell('הדגשת מרכז'), valueCell(signCenter)] }),
                            new TableRow({ children: [labelCell('גובה סימן (מ׳)'), valueCell(signHeight), labelCell('שם המודד'), valueCell(surveyor)] }),
                            new TableRow({ children: [labelCell('מקום בניית הנקודה'), valueCell(site), labelCell('תשתית'), valueCell(surface)] }),
                            new TableRow({ children: [labelCell('תיאור מילולי'), valueCell(signDesc, 3)] }),
                            new TableRow({ children: [labelCell('פרטים נוספים'), valueCell(details, 3)] }),
                            new TableRow({ children: [
                                labelCell('תצלום סימן הנקודה'),
                                new TableCell({ columnSpan: 3, width: { size: COL * 3, type: WidthType.DXA }, borders, margins: { top: 80, bottom: 80, left: 120, right: 120 }, children: [mainPara] })
                            ]}),
                            new TableRow({ children: [labelCell('צילומי סביבה'), envCell] }),
                        ]
                    })
                ]
            }]
        });

        const buffer = await Packer.toBuffer(doc);
        const blob = new Blob([buffer], { type: 'application/vnd.openxmlformats-officedocument.wordprocessingml.document' });
        const url = URL.createObjectURL(blob);
        const a = document.createElement('a');
        a.href = url;
        a.download = `נקודת-בקרה_${name || 'ללא-שם'}_${date || 'ללא-תאריך'}.docx`;
        a.click();
        URL.revokeObjectURL(url);

    } catch (err) {
        console.error('Control Point export error:', err);
        alert('שגיאה בייצוא: ' + err.message);
    }

    btn.disabled = false;
    btn.textContent = '⬇ ייצא Word';
}
