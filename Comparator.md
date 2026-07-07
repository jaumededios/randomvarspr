# Comparator Setup

This repository has one comparator target:

- `QuantitativePR/Comparator/config.json`

The challenge module imports only Mathlib and restates the public theorem type
from `Showcase`. The solution module is only a wrapper around the
public showcase file.

Run the check with:

```bash
./scripts/run_local_comparator.sh
```

If the comparator tools are not installed, run:

```bash
./scripts/setup_local_comparator_linux.sh
```

The setup script installs local copies under `.proof-audit-tools/`.
