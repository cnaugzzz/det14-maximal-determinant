"""Check the 2023 and 2026 order-14 witnesses, using only the standard library.

The first matrix on printed page B-6 (PDF page 242) of Guillermo Núñez
Ponasso's WPI dissertation, Appendix B.3, gives THESIS_ROWS in exponent
notation, left to right and top to bottom:
https://digital.wpi.edu/downloads/jm214s708#page=242

The 2026 target is M14 in section 4 of https://arxiv.org/abs/2611.27591.
Its archived exponent array is shipped in ancillary.zip. We also compare
that array directly to e14, the definition underlying the Lean witness.
"""

import re
from pathlib import Path
from zipfile import ZipFile


THESIS_ROWS = (
    "02100112202200", "12000211012102", "21001202212201", "11010012211000",
    "21000210102010", "22020222200002", "01221212020120", "00121211121001",
    "20112212001121", "00022112110111", "02210202121111", "11120001000211",
    "11111100100102", "01011121001212",
)

# Zero-based maps from thesis indices to the corresponding 2026 indices.
ROW_MAP = (1, 0, 2, 4, 3, 5, 7, 8, 6, 10, 9, 12, 13, 11)
COLUMN_MAP = (9, 6, 2, 4, 1, 12, 11, 13, 3, 7, 5, 8, 0, 10)
COLUMN_PHASE = (0, 0, 0, 0, 0, 2, 0, 2, 1, 1, 1, 2, 0, 2)

ROOT = Path(__file__).resolve().parents[1]
PAPER_TEXT = "ancillary/bundle/aip/raw/2026-11/20261127-arxiv.org-2611-2.27591.txt"
LEAN_SOURCE = ROOT / "lean/ResearchMath/Problems/Det14/Witness.lean"


def main():
    with ZipFile(ROOT / "ancillary.zip") as archive:
        paper = archive.read(PAPER_TEXT).decode("utf-8")
    printed = paper.split(r"M_{14}=M_{14}^{\intercal}=", 1)[1].split(r"\end{array}", 1)[0]
    published_rows = re.findall(r"(?<![012&])([012](?:&[012]){13})(?![012&])", printed)
    published = [row.replace("&", "") for row in published_rows]

    witness = LEAN_SOURCE.read_text(encoding="utf-8")
    definition = witness.split("def e14 :", 1)[1].split("noncomputable def M14", 1)[0]
    lean_rows = re.findall(r"!\[([012](?:,[012]){13})\]", definition)
    formal = [row.replace(",", "") for row in lean_rows]
    if len(published) != 14 or formal != published:
        raise ValueError("The 2026 exponent array and the Lean witness do not match.")

    indices = list(range(14))
    if sorted(ROW_MAP) != indices or sorted(COLUMN_MAP) != indices:
        raise ValueError("Invalid index permutation.")
    if len(THESIS_ROWS) != 14 or any(len(row) != 14 for row in THESIS_ROWS):
        raise ValueError("Invalid dimensions of the thesis matrix.")
    for i, row in enumerate(THESIS_ROWS):
        for j, exponent in enumerate(row):
            actual = (int(exponent) + COLUMN_PHASE[j]) % 3
            expected = int(published[ROW_MAP[i]][COLUMN_MAP[j]])
            if actual != expected:
                raise ValueError(f"Witness discrepancy at thesis row {i}, column {j}.")
    print("All 196 exponent identities hold. The transformed thesis matrix equals the 2026 and Lean witnesses.")


if __name__ == "__main__":
    main()
