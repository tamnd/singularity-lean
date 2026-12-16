/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.Bridge.Separation
import Singularity.Frames.Bridge.VertexDimension
import Singularity.Frames.Bridge.VertexDimensionQuotient
import Singularity.Frames.Bridge.VertexDimensionTrdeg

/-!
# The bridge to the localized frame

This folder holds the bridge for Statement P (issue #1432): the lemmas that connect the frames of the main line to the
localized frame of a link frame.

* `Singularity/Frames/Bridge/Separation.lean`: separating polynomials at a local ring, the clause `sep` of item B1.
* `Singularity/Frames/Bridge/VertexDimension*.lean`: the dimension fields of a log chart built from log coordinates,
  step ii of the bridge item B6b of item A1.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/
