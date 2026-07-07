#!/usr/bin/env python3
"""Generate Canary_ files to verify WIP proofs match target axiom signatures.

For each (Target.lean, WIP_Target.lean) pair where Target has axioms,
generates Canary_Target.lean that imports the WIP version and, for each axiom,
creates a theorem with the same signature proved by calling the WIP theorem.

This catches:
  - Type signature mismatches between axiom and WIP theorem
  - Theorems proved with sorry (canary will show sorry warnings)
  - Missing theorems in the WIP file

Usage: python3 scripts/generate_canaries.py
"""

import os
import re
import sys
from pathlib import Path

BASE_DIR = "QuantitativePR"


def find_pairs(base_dir):
    """Find (target_path, wip_path) pairs where target has axioms."""
    pairs = []
    for root, _, files in os.walk(base_dir):
        for f in sorted(files):
            if (f.endswith('.lean') and
                not f.startswith('WIP_') and
                not f.startswith('Canary_')):
                wip = os.path.join(root, 'WIP_' + f)
                if os.path.exists(wip):
                    target = os.path.join(root, f)
                    with open(target) as fh:
                        if re.search(r'^axiom ', fh.read(), re.MULTILINE):
                            pairs.append((target, wip))
    return pairs


def find_top_level_colon(text):
    """Find the first ':' not nested inside brackets."""
    depth = 0
    for i, c in enumerate(text):
        if c in '({[':
            depth += 1
        elif c in ')}]':
            depth -= 1
        elif c == ':' and depth == 0:
            return i
    return -1


def extract_explicit_params(param_text):
    """Extract explicit parameter names from a Lean parameter list.

    Handles nested brackets correctly:
      {n : ℕ} (A : ℝ) (hA : 0 < A) (a b : Fin n → ℝ)
    returns ['A', 'hA', 'a', 'b']
    """
    names = []
    i = 0
    while i < len(param_text):
        if param_text[i] == '(':
            # Explicit parameter group — find the matching ')'
            depth = 1
            j = i + 1
            while j < len(param_text) and depth > 0:
                if param_text[j] == '(':
                    depth += 1
                elif param_text[j] == ')':
                    depth -= 1
                j += 1
            group = param_text[i+1:j-1]
            colon = find_top_level_colon(group)
            if colon >= 0:
                name_part = group[:colon].strip()
                for n in name_part.split():
                    if n and n.isidentifier():
                        names.append(n)
            i = j
        elif param_text[i] in '{[':
            # Implicit or instance — skip
            close = '}' if param_text[i] == '{' else ']'
            depth = 1
            j = i + 1
            while j < len(param_text) and depth > 0:
                if param_text[j] == param_text[i]:
                    depth += 1
                elif param_text[j] == close:
                    depth -= 1
                j += 1
            i = j
        else:
            i += 1
    return names


def find_last_top_level_colon(text):
    """Find the last ':' at bracket depth 0 (the return type separator)."""
    depth = 0
    last = -1
    for i, c in enumerate(text):
        if c in '({[':
            depth += 1
        elif c in ')}]':
            depth -= 1
        elif c == ':' and depth == 0:
            last = i
    return last


def parse_axioms(content):
    """Parse axiom declarations from file content.

    Returns list of (name, full_text, explicit_param_names).
    """
    axioms = []
    lines = content.split('\n')
    i = 0
    # Keywords that start a new top-level declaration
    decl_starts = (
        'axiom ', 'theorem ', 'lemma ', 'def ', 'noncomputable def ',
        'private ', 'protected ', 'instance ', 'class ', 'structure ',
        'end ', 'namespace ', 'section', '/-!', '#', 'attribute ',
        'variable ', 'open ', 'set_option ',
    )

    while i < len(lines):
        stripped = lines[i].strip()
        if stripped.startswith('axiom '):
            decl_lines = [lines[i]]
            j = i + 1
            while j < len(lines):
                s = lines[j].strip()
                if s == '' or any(s.startswith(k) for k in decl_starts):
                    break
                decl_lines.append(lines[j])
                j += 1

            full_text = '\n'.join(decl_lines)

            # Extract axiom name
            match = re.match(r'\s*axiom\s+(\S+)', full_text)
            if match:
                name = match.group(1)

                # Everything after the name, up to end of declaration
                after_name = full_text[full_text.index(name) + len(name):]

                # The last top-level ':' separates params from return type
                last_colon = find_last_top_level_colon(after_name)
                if last_colon >= 0:
                    param_text = after_name[:last_colon]
                    explicit_params = extract_explicit_params(param_text)
                else:
                    explicit_params = []

                axioms.append((name, full_text, explicit_params))
            i = j
        else:
            i += 1
    return axioms


def file_to_module(filepath):
    """Convert file path like 'QuantitativePR/Core/WIP_Foo.lean' to 'QuantitativePR.Core.WIP_Foo'."""
    return filepath.replace('.lean', '').replace('/', '.')


def extract_preamble(content):
    """Extract the preamble (imports, opens, namespace, section) from a Lean file.

    Returns the non-import preamble lines (open, namespace, section, noncomputable).
    """
    preamble = []
    for line in content.split('\n'):
        stripped = line.strip()
        if (stripped.startswith('noncomputable ') or
            stripped.startswith('open ') or
            stripped.startswith('namespace ')):
            preamble.append(line)
        elif stripped.startswith('import ') or stripped == '':
            continue
        else:
            # Stop at first declaration
            if (stripped.startswith('axiom ') or stripped.startswith('def ') or
                stripped.startswith('lemma ') or stripped.startswith('theorem ') or
                stripped.startswith('/-') or stripped.startswith('#') or
                stripped.startswith('structure ') or stripped.startswith('class ') or
                stripped.startswith('instance ') or stripped.startswith('variable ') or
                stripped.startswith('private ') or stripped.startswith('protected ')):
                break
            # Other preamble lines (like blank lines between opens)
            preamble.append(line)
    return preamble


def extract_postamble(content):
    """Extract closing lines (end namespace, end section)."""
    lines = content.rstrip().split('\n')
    postamble = []
    for line in reversed(lines):
        stripped = line.strip()
        if stripped.startswith('end ') or stripped == '':
            postamble.insert(0, line)
        else:
            break
    return postamble


def find_private_decls(wip_path):
    """Find names of private declarations in the WIP file."""
    privates = set()
    with open(wip_path) as f:
        for line in f:
            m = re.match(r'\s*private\s+(?:theorem|lemma|def)\s+(\S+)', line)
            if m:
                privates.add(m.group(1))
    return privates


def generate_canary(target_path, wip_path):
    """Generate canary file content for a target/WIP pair."""
    with open(target_path) as f:
        content = f.read()

    axioms = parse_axioms(content)
    if not axioms:
        return None

    # Filter out axioms whose WIP counterparts are private
    privates = find_private_decls(wip_path)
    axioms = [(n, t, p) for n, t, p in axioms if n not in privates]
    if not axioms:
        return None

    wip_module = file_to_module(wip_path)
    preamble = extract_preamble(content)
    postamble = extract_postamble(content)

    out = []
    out.append(f'import {wip_module}')
    out.append(f'/-!')
    out.append(f'  Canary file — auto-generated by scripts/generate_canaries.py')
    out.append(f'  Verifies that WIP proofs match the axiom signatures in {target_path}')
    out.append(f'-/')
    out.append('')
    for line in preamble:
        out.append(line)
    out.append('')

    for name, full_text, explicit_params in axioms:
        # Replace 'axiom name' with 'theorem canary_name'
        canary_text = full_text.replace(f'axiom {name}', f'theorem canary_{name}', 1)
        # Build the proof term: name arg1 arg2 ...
        args = ' '.join(explicit_params)
        proof = f'{name} {args}'.strip()
        out.append(f'{canary_text} :=')
        out.append(f'  {proof}')
        out.append('')

    # Remove trailing blank lines before postamble
    while out and out[-1].strip() == '':
        out.pop()
    out.append('')
    for line in postamble:
        if line.strip():  # skip blank lines in postamble
            out.append(line)
    out.append('')  # final newline

    return '\n'.join(out)


def main():
    pairs = find_pairs(BASE_DIR)
    print(f"Found {len(pairs)} target files with axioms")

    generated = 0
    for target, wip in pairs:
        canary_content = generate_canary(target, wip)
        if canary_content is None:
            continue

        # Canary path: same dir, Canary_ prefix
        dirname = os.path.dirname(target)
        basename = os.path.basename(target)
        canary_path = os.path.join(dirname, f'Canary_{basename}')

        with open(canary_path, 'w') as f:
            f.write(canary_content)

        with open(canary_path) as fh:
            axiom_count = fh.read().count('theorem canary_')
        print(f"  {canary_path} ({axiom_count} canary theorems)")
        generated += 1

    print(f"\nGenerated {generated} canary files")


if __name__ == '__main__':
    main()
