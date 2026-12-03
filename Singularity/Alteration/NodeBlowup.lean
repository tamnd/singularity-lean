/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Alteration.NodeBlowup.Regular
import Singularity.Alteration.NodeBlowup.QuotientChartOne
import Singularity.Alteration.NodeBlowup.QuotientChartTwo
import Singularity.Alteration.NodeBlowup.FirstCharts
import Singularity.Alteration.NodeBlowup.OtherCharts
import Singularity.Alteration.NodeBlowup.Cover
import Singularity.Alteration.NodeBlowup.Scheme
import Singularity.Alteration.NodeBlowup.Family

/-!
# The node and the blowup of a node

This module collects the files on the node of Volume 8, Chapter 2 of the handbook. The node is the ring `A[[u, v]] / (uv - h)` over a local ring `A`. Its blowup is used in the proof of the theorem of de Jong.

## Files

* `Singularity.Alteration.NodeBlowup.Regular`: Volume 8, Section 2.1, Lemma 2.1.3 and Corollary 2.1.4. The node is regular if and only if `h ∉ 𝔪_A²`.
* `Singularity.Alteration.NodeBlowup.QuotientChartOne` and `Singularity.Alteration.NodeBlowup.QuotientChartTwo`: Volume 8, Section 2.1, Proposition 2.1.5, the two charts as quotient rings.
* `Singularity.Alteration.NodeBlowup.FirstCharts` and `Singularity.Alteration.NodeBlowup.OtherCharts`: Volume 8, Section 2.4, Proposition 2.4.3, the charts `u`, `t₁`, `v` and `t₂` of the blowup of `(u, v, t₁, t₂)`.
* `Singularity.Alteration.NodeBlowup.Cover`: Volume 8, Section 2.4, Proposition 2.4.3, the four charts cover the blowup, in an algebraic form. The file also proves part 1 of Volume 4, Lemma 1.1.3, in an algebraic form.
* `Singularity.Alteration.NodeBlowup.Scheme`: Volume 8, Section 2.4, Proposition 2.4.3, the blowup of the node as the scheme `Proj S`. The four charts `D₊(x t)` are `Spec` of the ring charts, and they cover the blowup.
* `Singularity.Alteration.NodeBlowup.Family`: Volume 8, Section 2.4, Proposition 2.4.3, the blowup of the node over the base. The node `B[x, y] / (x y - h)` of a family is free over `B`. The charts `u` and `v` are smooth over `Spec R`, the charts `t₁` and `t₂` are the node of a family over a new base, the blowup is flat over `Spec R`, and in each chart the exceptional locus is cut out by one equation.

The blowup of the node is not a family of curves over the old base, so the file `Family` proves the local form of de Jong instead (step B2.2 of the milestone issue tamnd/singularity#9). A semistable family of curves over a base scheme is not defined in Mathlib, and it is not in this module.
-/
