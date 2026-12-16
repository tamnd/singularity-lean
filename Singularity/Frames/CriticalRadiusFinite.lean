/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CriticalRadiusSpan
import Singularity.Frames.CubeLink

/-!
# The critical radius from finitely many coefficients

Definition 11.4.3 of Volume 10 of the handbook. Under condition (C2) for `(θ, Λ)`, the critical radius of a stable ideal `J` at a point `z` of the link is read from finitely many Taylor coefficients of finitely many generators, and the number of coefficients can be taken the same at every point of the link, for radii `ρ ≤ ρ₁ < Λ`. This is the finiteness behind the piecewise linearity of `log ρ_J` in item PC.9a of Statement P.

## The proof

Under (C2), `|θ_m(g)|_z ≤ Λ^(-m)`, and `Λ^(-m) ≤ |J|_z ρ^(-m)` once `(ρ / Λ)^m ≤ |J|_z`. Since `ρ / Λ ≤ 1`, this holds for every `m ≥ M` once `(ρ / Λ)^M ≤ |J|_z` (`LinkFrame.flowBounded_iff_of_span_of_pow_le`).

The support of a stable ideal `J` lies in the support of `π`, so `π` lies in the radical of `J`. The variety `X` is quasi-compact and locally Noetherian, so on each of finitely many affine opens that cover `X` a power of the finitely generated ideal of `π` lies in `J`, and `π^N ≤ J` for one `N` (`LinkFrame.exists_pow_boundary_le`). Then `|J|_z ≥ |π|_z^N = e^(-N)` on the whole link (`LinkFrame.exists_exp_neg_le_idealNorm`). Taking `M` with `(ρ₁ / Λ)^M ≤ e^(-N)` gives one `M` for every point and every `ρ ≤ ρ₁` (`LinkFrame.exists_le_criticalRadius_iff`).

## Main results

* `LinkFrame.flowBounded_iff_of_span_of_pow_le`: only the degrees `1 ≤ m < M` matter once `(ρ / Λ)^M ≤ |J|_z`.
* `LinkFrame.exists_pow_boundary_le`, `LinkFrame.exists_exp_neg_le_idealNorm`: a stable ideal contains a power `π^N` of the boundary, so its norm is at least `e^(-N)` on the whole link.
* `LinkFrame.exists_le_criticalRadius_iff`: one degree bound `M` for the whole link.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry PowerSeries

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}
  {θ : A.X.functionField →+* PowerSeries A.X.functionField}

/-- Definition 11.4.3 with finitely many degrees: under (C2) for `(θ, Λ)` at `z` and `0 < ρ ≤ Λ`, if `(ρ / Λ)^M ≤ |J|_z`, then `N_{J,z}(ρ) = |J|_z` holds once `|θ_m(g)|_z ρ^m ≤ |J|_z` for the generators `g` in `s` and the degrees `1 ≤ m < M`. The degrees `m ≥ M` follow from (C2), since `Λ^(-m) ≤ |J|_z ρ^(-m)`. -/
theorem flowBounded_iff_of_span_of_pow_le (hθ : ∀ g, constantCoeff (θ g) = g) {Λ ρ : ℝ}
    (hρ : 0 < ρ) (hρΛ : ρ ≤ Λ) {J : A.X.IdealSheafData} {z : A.Link}
    {s : Set (A.X.presheaf.stalk z.centre)} (hs : stalkIdeal J z.centre = Ideal.span s)
    (hC2 : ∀ (g : A.X.presheaf.stalk z.centre) (m : ℕ),
      z.NormLE (coeff m (θ (algebraMap _ _ g))) (1 / Λ ^ m))
    {M : ℕ} (hM : (ρ / Λ) ^ M ≤ z.idealNorm J) :
    FlowBounded θ ρ J z ↔ ∀ g ∈ s, ∀ m : ℕ, 0 < m → m < M →
      z.NormLE (coeff m (θ (algebraMap _ _ g))) (z.idealNorm J / ρ ^ m) := by
  rw [flowBounded_iff_of_span hθ hρ hρΛ hs hC2]
  refine ⟨fun h g hg m hm _ => h g hg m hm, fun h g hg m hm => ?_⟩
  rcases lt_or_ge m M with hmM | hmM
  · exact h g hg m hm hmM
  have hΛ : 0 < Λ := hρ.trans_le hρΛ
  have hq0 : 0 ≤ ρ / Λ := div_nonneg hρ.le hΛ.le
  have hq1 : ρ / Λ ≤ 1 := (div_le_one hΛ).2 hρΛ
  have hpow : (ρ / Λ) ^ m ≤ z.idealNorm J := (pow_le_pow_of_le_one hq0 hq1 hmM).trans hM
  refine (hC2 g m).mono ?_
  rw [div_pow, div_le_iff₀ (pow_pos hΛ m)] at hpow
  rw [div_le_div_iff₀ (pow_pos hΛ m) (pow_pos hρ m), one_mul]
  exact hpow

/-- A stable ideal contains a power of the boundary: its support lies in the support of `π`, so `π` lies in its radical, and on each of finitely many affine opens that cover the quasi-compact, locally Noetherian variety `X` a power of the finitely generated ideal of `π` lies in it. -/
theorem exists_pow_boundary_le {J : A.X.IdealSheafData} (hJ : A.IsStable J) :
    ∃ N : ℕ, A.boundary ^ N ≤ J := by
  have hrad : A.boundary ≤ J.radical := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support]
    exact (Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp le_rfl).trans
      (Scheme.IdealSheafData.vanishingIdeal_antimono hJ.2.1)
  have hN : ∀ U : A.X.affineOpens, ∃ N : ℕ, A.boundary.ideal U ^ N ≤ J.ideal U := fun U => by
    have := IsLocallyNoetherian.component_noetherian U
    exact Ideal.exists_pow_le_of_le_radical_of_fg (hrad U) (IsNoetherian.noetherian _)
  choose N hN using hN
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun U : A.X.affineOpens => (U.1 : Set A.X))
    (fun U => U.1.isOpen) fun x _ => by
      obtain ⟨U, hU⟩ := exists_affineOpens_mem x
      exact Set.mem_iUnion.2 ⟨U, hU⟩
  refine ⟨t.sup N, Scheme.IdealSheafData.le_of_iSup_eq_top (fun U : t => U.1) ?_ fun U => ?_⟩
  · refine top_le_iff.mp fun x _ => ?_
    obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨U, hU⟩, hxU⟩
  · rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply]
    exact (Ideal.pow_le_pow_right (Finset.le_sup U.2)).trans (hN U.1)

/-- A stable ideal has norm at least `e^(-N)` on the whole link, for one `N`: it contains `π^N`, and `|π|_z = e^(-1)`. -/
theorem exists_exp_neg_le_idealNorm {J : A.X.IdealSheafData} (hJ : A.IsStable J) :
    ∃ N : ℕ, ∀ z : A.Link, Real.exp (-(N : ℝ)) ≤ z.idealNorm J := by
  obtain ⟨N, hN⟩ := exists_pow_boundary_le hJ
  refine ⟨N, fun z => ?_⟩
  calc Real.exp (-(N : ℝ)) = z.idealNorm A.boundary ^ N := by
        rw [z.idealNorm_boundary, ← Real.exp_nat_mul, mul_neg_one]
    _ = z.idealNorm (A.boundary ^ N) := (z.idealNorm_pow _ N).symm
    _ ≤ z.idealNorm J := z.idealNorm_mono hN

/-- Definition 11.4.3 with finitely many conditions, the same at every point of the link: if `(θ, Λ)` satisfies (C2) on the link and `ρ₁ < Λ`, there is one `M` such that for every point `z`, every set `s` of generators of the stalk of the stable ideal `J` at the centre of `z` and every `0 < ρ ≤ ρ₁`, `ρ ≤ ρ_J(z)` if and only if `|θ_m(g)|_z ρ^m ≤ |J|_z` for `g ∈ s` and `1 ≤ m < M`. -/
theorem exists_le_criticalRadius_iff (hθ : ∀ g, constantCoeff (θ g) = g) {Λ ρ₁ : ℝ}
    (hΛ : 0 < Λ) (hρ₁Λ : ρ₁ < Λ) {J : A.X.IdealSheafData} (hJ : A.IsStable J)
    (hC2 : ∀ (z : A.Link) (g : A.X.presheaf.stalk z.centre) (m : ℕ),
      z.NormLE (coeff m (θ (algebraMap _ _ g))) (1 / Λ ^ m)) :
    ∃ M : ℕ, ∀ (z : A.Link) (s : Set (A.X.presheaf.stalk z.centre)),
      stalkIdeal J z.centre = Ideal.span s → ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₁ →
        (ρ ≤ criticalRadius θ Λ J z ↔ ∀ g ∈ s, ∀ m : ℕ, 0 < m → m < M →
          z.NormLE (coeff m (θ (algebraMap _ _ g))) (z.idealNorm J / ρ ^ m)) := by
  obtain ⟨N, hN⟩ := exists_exp_neg_le_idealNorm hJ
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (Real.exp_pos (-(N : ℝ)))
    ((div_lt_one hΛ).2 hρ₁Λ)
  refine ⟨M, fun z s hs ρ hρ hρρ₁ => ?_⟩
  have hρΛ : ρ ≤ Λ := hρρ₁.trans hρ₁Λ.le
  have hpow : (ρ / Λ) ^ M ≤ z.idealNorm J :=
    ((pow_le_pow_left₀ (div_nonneg hρ.le hΛ.le) (div_le_div_of_nonneg_right hρρ₁ hΛ.le) M).trans
      hM.le).trans (hN z)
  rw [← flowBounded_iff_of_span_of_pow_le hθ hρ hρΛ hs (hC2 z) hpow]
  exact (flowBounded_iff_le_criticalRadius (mul_pos hΛ (idealNorm_pos hJ z))
    (mul_le_of_le_one_right hΛ.le (z.idealNorm_le_one J))
    (flowBounded_mul_idealNorm hΛ hJ (hC2 z)) hρ hρΛ).symm

end LinkFrame

end Singularity
