# Files from a public library

12 files in `RadiativeBounds/Support/TauCeti/` come from [Tau Ceti](https://github.com/TauCetiProject/TauCeti) at commit `8da081f38942`, the version that [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) uses at commit `da9b15ab8c97`. Tau Ceti is licensed under the Apache License 2.0 (`LICENSE` in the top folder). Every file keeps its copyright notice and its authors, and names the module that it was taken from.

## What they provide

They prove existence, uniqueness and smooth dependence on the initial point for ordinary differential equations, and the inverse function theorem that this needs. `RadiativeBounds/Support/FlowIntegral.lean` uses them for the flow of a vector field, and the library uses this for the null geodesics in curved shells. No definition of Tau Ceti stands in a compared statement.

## What was changed

1. Declarations that are not needed here are left out.
2. The module names begin with `RadiativeBounds.Support.TauCeti`, and the imports are changed accordingly.
3. In some files an `open` command names `_root_.MeasureTheory` in place of `MeasureTheory`.

The declarations that are kept are unchanged. The descriptions at the head of the files are those of the original library, so they also name declarations that are left out here.

[Mathlib](https://github.com/leanprover-community/mathlib4) v4.37.1 is a dependency. None of its files is copied here.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE` in the top folder.
