#!/usr/bin/env python3
"""Generate Solution.lean from Challenge.lean: the compared statement, character for character, with
`sorry` replaced by one `exact` of the library theorem. The definition block is NOT repeated: the Solution
imports it from CoincidenceCount/Defs.lean, whose block must equal the Challenge's (checked here).

Usage (from the repository root):  python3 scripts/make_solution.py > Solution.lean
"""
import sys

BEGIN, END = "-- BEGIN DEFINITION\n", "-- END DEFINITION\n"


def block(text):
    return text[text.index(BEGIN):text.index(END) + len(END)]


def main():
    ch = open("Challenge.lean", encoding="utf-8").read()
    defs = open("CoincidenceCount/Defs.lean", encoding="utf-8").read()
    if block(ch) != block(defs):
        sys.stderr.write("DEFINITION BLOCK DIFFERS between Challenge.lean and CoincidenceCount/Defs.lean\n")
        sys.exit(1)
    start = ch.index("namespace CoincidenceTable\n")
    stmt = ch[start:]
    if stmt.count("  sorry\n") != 1:
        sys.stderr.write("expected exactly one `sorry` in the compared statement\n")
        sys.exit(1)
    stmt = stmt.replace("  sorry\n", "  exact CoincidenceCount.eleven_rows\n")
    head = '''module
public import Mathlib
public import CoincidenceCount.Rows.Eleven

@[expose] public section
/-!
# Solution

The statement of `Challenge.lean`, stated identically, proved by one `exact` of the library theorem
`CoincidenceCount.eleven_rows` (CoincidenceCount/Rows/Eleven.lean). The definition `CoincidenceCount.ZnOf`
is that of the imported module `CoincidenceCount.Defs`, whose text `Challenge.lean` carries.
This file is generated from `Challenge.lean` by `scripts/make_solution.py`.
-/

set_option autoImplicit false

open Polynomial

'''
    sys.stdout.write(head + stmt)


if __name__ == "__main__":
    main()
