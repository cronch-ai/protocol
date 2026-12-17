#!/usr/bin/env python3
"""Checks that every CDDL rule quoted in spec/<name>.md matches its definition in spec/<name>.cddl,
for spec/core.md, and for each extension's and each transport's specification that has a CDDL
file.

Rules are compared after removing comments, whitespace, and trailing commas before a closing
bracket, so that a rule may be quoted on one line or several. Exits nonzero on any difference,
or if a quoted rule is not defined in the specification's CDDL file.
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


# Rules a document quotes from another document's CDDL: core.md quotes the combinators' forms.
ALSO = {"core": ["languages/combinators"]}


def check(spec_dir, name):
    """The problems with, and the number of, the rules that spec/<name>.md quotes."""
    defined = rules((spec_dir / f"{name}.cddl").read_text())
    for other in ALSO.get(name, []):
        defined.update(rules((spec_dir / f"{other}.cddl").read_text()))
    prose = (spec_dir / f"{name}.md").read_text()
    blocks = re.findall(r"^```cddl\n(.*?)^```", prose, re.MULTILINE | re.DOTALL)
    problems, quoted = [], 0
    for block in blocks:
        for rule, body in rules(block).items():
            quoted += 1
            if rule not in defined:
                problems.append(f"{name}.md quotes `{rule}`, which {name}.cddl does not define")
            elif defined[rule] != body:
                problems.append(f"{name}.md quotes `{rule}` differently from {name}.cddl")
    return problems, quoted


def main():
    spec_dir = pathlib.Path(__file__).resolve().parent.parent / "spec"
    names = sorted(
        str(p.relative_to(spec_dir).with_suffix(""))
        for pattern in ("*.cddl", "transports/*.cddl", "languages/*.cddl")
        for p in spec_dir.glob(pattern)
        if p.with_suffix(".md").exists()
    )
    failed = "core" not in names
    for name in names:
        problems, quoted = check(spec_dir, name)
        for problem in problems:
            print(f"FAIL {problem}")
        print(f"{quoted - len(problems)} of {quoted} rules quoted in {name}.md match {name}.cddl")
        failed = failed or bool(problems) or not quoted
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
