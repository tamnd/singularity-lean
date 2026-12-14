/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Abhyankar.ConstantField
import Singularity.Monomialization.Abhyankar.CorankZeroHensel
import Singularity.Monomialization.Abhyankar.DefectInduction
import Singularity.Monomialization.Abhyankar.Defectless
import Singularity.Monomialization.Abhyankar.DefectlessIn
import Singularity.Monomialization.Abhyankar.Gauss
import Singularity.Monomialization.Abhyankar.Henselization
import Singularity.Monomialization.Abhyankar.Inequality
import Singularity.Monomialization.Abhyankar.LocalUniformization
import Singularity.Monomialization.Abhyankar.Main
import Singularity.Monomialization.Abhyankar.NormalForm
import Singularity.Monomialization.Abhyankar.PerfectUniformization
import Singularity.Monomialization.Abhyankar.RankOne
import Singularity.Monomialization.Abhyankar.RankReduction
import Singularity.Monomialization.Abhyankar.RankOneUniformization
import Singularity.Monomialization.Abhyankar.ResidueField
import Singularity.Monomialization.Abhyankar.Separable
import Singularity.Monomialization.Abhyankar.SeparableDefect
import Singularity.Monomialization.Abhyankar.Stability
import Singularity.Monomialization.Abhyankar.Tower
import Singularity.Monomialization.Abhyankar.ValueGroup

/-!
# Abhyankar valuations

Sections 13.4 and 13.5 of Volume 10 of the handbook: the Gauss formulas for elements of `Ω` with independent values and independent residues, Steps 2 and 4 of the proof of Proposition 13.4.2 (`Abhyankar/Gauss.lean`), Abhyankar's inequality in `Ω` with Definition 13.4.1, Abhyankar subfields (`Abhyankar/Inequality.lean`), the tower of Gauss extensions of Step 2 of the proof of Theorem 13.4.5 (`Abhyankar/Tower.lean`), the value group part of Proposition 13.4.2(a) (`Abhyankar/ValueGroup.lean`), the residue field of a field of corank `0` (`Abhyankar/ResidueField.lean`), and Proposition 13.4.2(b), the trivially valued subfield `κ₀` of `K^h` with the residue field of `K`, with the normal form of Proposition 13.4.2 (`Abhyankar/NormalForm.lean`), Theorem 13.4.3, Kuhlmann's generalized stability theorem, stated as `GeneralizedStability` with Definition 4.4.2 and the special case for the normal form that the book derives from it (`Abhyankar/Stability.lean`), the adjunction of trivially valued constants (`Abhyankar/ConstantField.lean`), the case of Theorem 13.4.3 that Corollary 13.4.4 uses, proved directly: the henselization of `κ₀(x₁, …, x_r)` has no proper finite immediate extension in `Ω` (`Abhyankar/Defectless.lean`), Proposition 13.4.2(d) and Corollary 13.4.4, the normal form has the henselization of `K` (`Abhyankar/Henselization.lean`), the henselization of a function field of corank `0` has no proper finite immediate extension and its finite extensions are again such henselizations (`Abhyankar/CorankZeroHensel.lean`), Theorem 13.4.5, Abhyankar valuations have LM (`Abhyankar/Main.lean`), a function field of corank `0` whose residue field is separably generated over `k` is separably generated over `k` (`Abhyankar/Separable.lean`), Proposition 13.5.1, the rank one valuation `O_w = (O_v)_𝔮` below a valuation of a function field (`Abhyankar/RankOne.lean`), Theorem 13.5.2(a), the reduction to rank one for local uniformization over a fixed field (`Abhyankar/RankReduction.lean`), Remark 13.4.6, the rank one case of the theorem of Knaf and Kuhlmann over a perfect field of characteristic `p`, Abhyankar valuations of rank one have local uniformization with monomial data (`Abhyankar/RankOneUniformization.lean`), Theorem 4.3.3 over a field of characteristic `p` in every rank, for a residue field separably generated over `k`, by a reduction to rank one that stays inside Abhyankar valuations (`Abhyankar/PerfectUniformization.lean`), and Theorem 13.5.2(b), the reduction to rank one with monomial data as the cited named input `ReductionToRankOne`, with Corollary 13.5.3, local uniformization in every rank from LM (`Abhyankar/LocalUniformization.lean`).
-/
