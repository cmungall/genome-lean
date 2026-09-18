#!/usr/bin/env python3
"""Check proof policy in Lean code, excluding comments, strings, and Verso prose.

This is a source policy check, not a replacement for Lean elaboration or the
transitive environment audit. Verso checked blocks must retain named proofs.
"""

from dataclasses import dataclass
from pathlib import Path
import re
import sys


@dataclass(frozen=True)
class Token:
    value: str
    offset: int


def lean_tokens(text: str, offset: int = 0):
    """Lex identifiers/punctuation while skipping nested comments and literals."""
    i = 0
    while i < len(text):
        if text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        elif text.startswith("/-", i):
            depth = 1
            i += 2
            while i < len(text) and depth:
                if text.startswith("/-", i):
                    depth += 1
                    i += 2
                elif text.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
        elif match := re.match(r'r(#+)"', text[i:]):
            end = text.find('"' + match[1], i + len(match[0]))
            i = len(text) if end < 0 else end + 1 + len(match[1])
        elif text[i] == '"':
            i += 1
            while i < len(text):
                if text[i] == "\\":
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
        elif match := re.match(r"'(?:\\.|[^'\\])'", text[i:]):
            i += len(match[0])
        elif text[i] == "«":
            end = text.find("»", i + 1)
            if end < 0:
                return
            yield Token(text[i + 1:end], offset + i)
            i = end + 1
        elif text[i].isalpha() or text[i] == "_":
            start = i
            i += 1
            while i < len(text) and (text[i].isalnum() or text[i] in "_'⁻⁺"):
                i += 1
            yield Token(text[start:i], offset + start)
        elif text.startswith("=>", i):
            yield Token("=>", offset + i)
            i += 2
        elif text[i].isspace():
            i += 1
        else:
            yield Token(text[i], offset + i)
            i += 1


def code_tokens(text: str):
    """Scan ordinary Lean followed, if present, by a Verso #doc document."""
    previous = ""
    document = False
    for token in lean_tokens(text):
        yield token
        if previous == "#" and token.value == "doc":
            document = True
        if document and token.value == "=>":
            yield from document_tokens(text, token.offset + 2)
            return
        previous = token.value


def document_tokens(text: str, offset: int):
    body = text[offset:]
    lines = body.splitlines(keepends=True)
    position = offset
    fence = None
    code_start = None
    code = []
    metadata = False
    for line in lines:
        stripped = line.strip()
        match = re.match(r"(`{3,})(.*)$", stripped)
        if match and fence is None:
            fence = len(match[1])
            info = match[2].strip()
            code_start = position + len(line) if re.match(r"lean(?:\s|$)", info) else None
            code = []
            if code_start is not None:
                # These flags discard declarations or accept failed elaboration.
                for flag in re.finditer(r"-\s*keep\b|\+\s*error\b", info):
                    yield Token("discarded_verso_proof", position + line.index(match[2]) + flag.start())
        elif match and fence is not None and len(match[1]) >= fence and not match[2].strip():
            if code_start is not None:
                yield from lean_tokens("".join(code), code_start)
            fence = None
            code_start = None
        elif fence is not None:
            if code_start is not None:
                code.append(line)
        elif stripped == "%%%":
            metadata = not metadata
        elif metadata:
            yield from lean_tokens(line, position)
        else:
            # Inline Lean terms are checked too; ordinary backtick prose is not.
            for inline in re.finditer(r"\{lean(?:\s[^}]*)?\}`([^`]*)`", line):
                yield from lean_tokens(inline[1], position + inline.start(1))
        position += len(line)


FORBIDDEN = {
    "sorry": "unfinished proof",
    "admit": "unfinished proof",
    "axiom": "additional logical assumption",
    "example": "anonymous proof; use a named theorem so the audit retains it",
    "native_decide": "compiler-dependent decision procedure",
    "ofReduceBool": "direct compiler-trust reference",
    "trustCompiler": "direct compiler-trust reference",
    "implemented_by": "executable implementation override",
    "extern": "external executable implementation",
    "discarded_verso_proof": "Verso proofs must be retained and successfully checked",
}


def violations(text: str):
    previous = ""
    for token in code_tokens(text):
        reason = FORBIDDEN.get(token.value)
        if token.value == "native" and previous == "+":
            reason = "compiler-dependent +native decision procedure"
        if reason:
            line = text.count("\n", 0, token.offset) + 1
            yield line, token.value, reason
        previous = token.value


def main(paths: list[str]) -> int:
    failed = False
    for name in paths:
        for line, token, reason in violations(Path(name).read_text()):
            print(f"{name}:{line}: forbidden {token!r}: {reason}", file=sys.stderr)
            failed = True
    return int(failed)


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
