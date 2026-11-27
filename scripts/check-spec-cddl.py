#!/usr/bin/env python3
"""Checks that every CDDL rule quoted in spec/core.md matches its definition in spec/core.cddl.

Rules are compared after removing comments, whitespace, and trailing commas before a closing
bracket, so that a rule may be quoted on one line or several. Exits nonzero on any difference,
or if a quoted rule is not defined in core.cddl.
"""

import pathlib
import re
import sys

RULE = re.compile(r"^([A-Za-z][A-Za-z0-9-]*)\s*=", re.MULTILINE)


def rules(text):
    """The rules in CDDL source, by name, each normalized."""
    text = re.sub(r";[^\n]*", "", text)
    starts = list(RULE.finditer(text))
    found = {}
    for match, following in zip(starts, starts[1:] + [None]):
        body = text[match.start() : following.start() if following else len(text)]
        body = re.sub(r"\s+", "", body)
        found[match.group(1)] = re.sub(r",([}\]])", r"\1", body)
    return found


def main():
    spec_dir = pathlib.Path(__file__).resolve().parent.parent / "spec"
    defined = rules((spec_dir / "core.cddl").read_text())
    prose = (spec_dir / "core.md").read_text()
    blocks = re.findall(r"^```cddl\n(.*?)^```", prose, re.MULTILINE | re.DOTALL)
    problems, quoted = [], 0
    for block in blocks:
        for name, body in rules(block).items():
            quoted += 1
            if name not in defined:
                problems.append(f"core.md quotes `{name}`, which core.cddl does not define")
            elif defined[name] != body:
                problems.append(f"core.md quotes `{name}` differently from core.cddl")
    for problem in problems:
        print(f"FAIL {problem}")
    print(f"{quoted - len(problems)} of {quoted} quoted rules match core.cddl")
    sys.exit(1 if problems or not quoted else 0)


if __name__ == "__main__":
    main()
