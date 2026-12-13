/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Frame.Flag
import Singularity.Flows.Proof.Frame.LeadingTerm
import Singularity.Flows.Proof.Frame.RelationDegree

/-!
# Orthonormal flag frames from the residue input of a flag

This file is part of item F28-2 of the plan for the proof of Statement F (issue #1434). Let `T` be
a tangent setting (`Singularity.Hull.TangentSetting`) of an embedding `η : K → P`, with base field
`K'`, and let `h_0 = 1, h_1, ..., h_r` generate `K` over `k`. The Gram-Schmidt process
(`Singularity.Hull.TangentSetting.exists_flag`) gives a flag `x_a = ∑_l A_{al} η(h'_l)` over `K'`
that is orthonormal and spans every `η(h_l)`. Such a flag is the frame part of an orthonormal flag
frame (`Singularity.Hull.OrthonormalFlagFrame`) as soon as it has the residue input
`Singularity.Hull.TangentSetting.FlagFrameInput`, an open hard problem: residue generation,
exact relations and strict series.

* The field `exists_mul_mem` of the frame comes from the span of the flag
  (`Singularity.Hull.TangentSetting.exists_mul_mem_of_span`).
* The exact relations of the input need no degree bound: one bound for all of them comes from the
  Hilbert basis theorem (`Singularity.Hull.exists_relations_totalDegree_le`).
* The field `exists_series` of the frame is the third part of the input.

## Main results

* `Singularity.Hull.TangentSetting.FlagFrameInput`: the residue input of the flags of `h`.
* `Singularity.Hull.TangentSetting.nonempty_orthonormalFlagFrame`: an orthonormal flag frame from
  the residue input.
-/

open NNReal MvPowerSeries

universe u

noncomputable section

namespace Singularity

namespace Hull

open Polydisc

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n n' j : ℕ}

namespace TangentSetting

variable (T : TangentSetting p w η n n' j)

/-- Open hard problem (F28-2 hR): the residue input of the flags of `h_0, ..., h_r`. For every
subfamily `h'` of the `h_l` and every lower triangular matrix `A` over `K'` with nonzero diagonal
entries in `P₀` whose vectors `x_a = ∑_l A_{al} η(h'_l)` are orthonormal over `K'` and span every
`η(h_l)` over `K'`, as for the Gram-Schmidt flags of `Singularity.Hull.TangentSetting.exists_flag`,
the following three statements hold. A polynomial over `P` is integral when its coefficients lie in
`K'` and have absolute value at most `1`.

* (i) Residue generation: every element `y` of absolute value at most `1` of the closure of
  `K'[η(K)]` has an integral polynomial `G` with `|y - G(x)| < 1`.
* (ii) Exact relations, with no degree bound: every integral polynomial `G` with `|G(x)| < 1` is
  congruent, coefficientwise modulo the maximal ideal, to a combination `∑_s H_s R_s` of integral
  polynomials `H_s` and integral relations `R_s` of `x` (`R_s(x) = 0`).
* (iii) Strict series: every element `y` of the closure of `K'[η(K)]` is the value at `x` of a
  restricted power series with coefficients in `K'` of absolute value at most `|y|`.

The open content is residue generation, defectlessness (stability) and strictness. The Abhyankar
equality itself holds at every level. Given (i), the parts (ii) and (iii) rest on the generalized
stability theorem of valuation theory (the frame field is defectless over its Gauss subfield), a
standard published theorem that is not yet formalized here. So (ii) and (iii) are not open
mathematics; residue generation (i) is the real open content. -/
def FlagFrameInput {r : ℕ} (h : Fin (r + 1) → K) : Prop :=
  ∀ (M : ℕ) (h' : Fin M → K) (A : Matrix (Fin M) (Fin M) P), (∀ a, ∃ l, h' a = h l) →
    (∀ a l, A a l ∈ T.K') → (∀ a, A a a ∈ T.P₀) → (∀ a, A a a ≠ 0) →
    (∀ a l, a < l → A a l = 0) →
    (∀ c : Fin M → P, (∀ a, c a ∈ T.K') → ∀ a, w (c a) ≤ w (∑ b, c b * flagVec A η h' b)) →
    (∀ l, ∃ c : Fin M → P, (∀ a, c a ∈ T.K') ∧ η (h l) = ∑ a, c a * flagVec A η h' a) →
      (∀ y ∈ T.adjoinClosure, w y ≤ 1 → ∃ G : MvPolynomial (Fin M) P,
          (∀ u, G.coeff u ∈ T.K' ∧ w (G.coeff u) ≤ 1) ∧
            w (y - MvPolynomial.eval (flagVec A η h') G) < 1) ∧
      (∀ G : MvPolynomial (Fin M) P, (∀ u, G.coeff u ∈ T.K' ∧ w (G.coeff u) ≤ 1) →
        w (MvPolynomial.eval (flagVec A η h') G) < 1 →
          ∃ (s : ℕ) (R H : Fin s → MvPolynomial (Fin M) P),
            (∀ i u, (R i).coeff u ∈ T.K' ∧ w ((R i).coeff u) ≤ 1 ∧
              (H i).coeff u ∈ T.K' ∧ w ((H i).coeff u) ≤ 1) ∧
            (∀ i, MvPolynomial.eval (flagVec A η h') (R i) = 0) ∧
              ∀ u, w ((G - ∑ i, H i * R i).coeff u) < 1) ∧
      ∀ y ∈ T.adjoinClosure, ∃ c : MvPowerSeries (Fin M) P, IsUnitRestricted w c ∧
        (∀ u, coeff u c ∈ T.K' ∧ w (coeff u c) ≤ w y) ∧ HasValueAt w (flagVec A η h') c y

/-- **An orthonormal flag frame from the residue input.** If `h_0 = 1, h_1, ..., h_r` generate
`K` over `k` and their flags have the residue input `Singularity.Hull.TangentSetting.FlagFrameInput`,
then `T` has an orthonormal flag frame: the Gram-Schmidt flag of the `h_l`, with the multipliers
of its span and one degree bound for its relations. -/
theorem nonempty_orthonormalFlagFrame {r : ℕ} (h : Fin (r + 1) → K) (h0 : h 0 = 1)
    (hgen : IntermediateField.adjoin k (Set.range h) = ⊤) (hR : T.FlagFrameInput h) :
    Nonempty (OrthonormalFlagFrame T) := by
  obtain ⟨M, h', A, hsub, hone, hA, hdiag, hne, hlow, hval, horth, hspan⟩ := T.exists_flag h h0
  obtain ⟨-, hrel, hser⟩ := hR M h' A hsub hA hdiag hne hlow horth hspan
  obtain ⟨N, hN⟩ := exists_relations_totalDegree_le w T.K' (flagVec A η h') hrel
  exact ⟨{
    M := M
    h := h'
    A := A
    A_mem := hA
    diag_mem := hdiag
    diag_ne_zero := hne
    lower := hlow
    exists_eq_one := hone
    valuation_le_one := fun a => (hval a).le
    orthonormal := horth
    exists_series := hser
    exists_mul_mem := T.exists_mul_mem_of_span hgen hA hspan
    N := N
    exists_relations := hN }⟩

end TangentSetting

end Hull

end Singularity
