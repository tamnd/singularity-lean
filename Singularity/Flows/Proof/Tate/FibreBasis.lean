/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Tate.DistinguishedDivision

/-!
# The quotient of the Tate algebra by a distinguished series

For the leaf route of Statement F (issue #1434, item R-W), let `E` be a complete ultrametric normed
field and `h` an element of the Tate algebra `E⟨X⟩` in one variable that is distinguished of degree
`D` with tail bound `θ < 1` (`Singularity.Tate.IsDistinguished`). The classes of
`1, X, ..., X^(D-1)` then form a basis of `E⟨X⟩ / (h)` over `E`. Applied to `h = H - y` with
`‖y‖ < 1`, this is the basis of the fibre algebra of `H` over `y`.

## Main definitions

* `Singularity.Tate.tateX`: the variable as an element of the Tate algebra.
* `Singularity.Tate.IsDistinguished.quotientBasis`: the basis of `E⟨X⟩ / (h)`.

## Main results

* `Singularity.Tate.IsDistinguished.sub_C`: `H - y` is distinguished when `H` is and `‖y‖ < 1`.
* `Singularity.Tate.exists_eq_C_add_X_mul`: a restricted series is its constant term plus `X`
  times a restricted series.
* `Singularity.Tate.IsDistinguished.exists_coeff_mul_ne_zero`: `H g` has a nonzero coefficient of
  index at least `D` for every nonzero restricted `g`.
* `Singularity.Tate.IsDistinguished.quotientBasis_apply`: the basis vectors are the classes of
  `X^i`.

## Proof

The classes of `X^i` span: by `Singularity.Tate.IsDistinguished.exists_eq_sum_comp`, every `f` is
`∑_{i < D} c_i(h) X^i`, and writing `c_i = c_i(0) + X d_i` gives `c_i(h) = c_i(0) + h d_i(h)`, which
is `c_i(0)` modulo `h`. They are independent: if `∑ a_i X^i = h g` with `g ≠ 0`, take the largest
index `m` at which `|g_m|` is the sup norm of `g`. In the coefficient of `X^(D + m)` in `h g` the
term `h_D g_m` has norm `|g|`, and every other term `h_a g_b` is smaller: for `a > D` because
`|h_a| ≤ θ < 1`, and for `a < D` because then `b > m`. So that coefficient is nonzero, while the
coefficients of `∑ a_i X^i` vanish from `X^D` on.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open MvPowerSeries
open scoped Polynomial

namespace Singularity.Tate

open Polydisc

variable {E : Type*} [NormedField E] [IsUltrametricDist E]

/-- The variable `X 0` as an element of the Tate algebra in one variable. -/
noncomputable def tateX : tateAlgebra E (Fin 1) :=
  ⟨X 0, by rw [← MvPolynomial.coe_X]; exact isGaussRestricted_coe _⟩

theorem coe_tateX : ((tateX : tateAlgebra E (Fin 1)) : MvPowerSeries (Fin 1) E) = X 0 :=
  rfl

/-- A restricted series in one variable is its constant term plus `X` times a restricted series. -/
theorem exists_eq_C_add_X_mul {c : MvPowerSeries (Fin 1) E} (hc : IsRestrictedSeries c) :
    ∃ d : MvPowerSeries (Fin 1) E, IsRestrictedSeries d ∧ c = C (constantCoeff c) + X 0 * d := by
  have hdvd : (X 0 : MvPowerSeries (Fin 1) E) ∣ c - C (constantCoeff c) := by
    refine X_dvd_iff.2 fun m hm => ?_
    have hm0 : m = 0 := by rw [← single_zero_apply m, hm, Finsupp.single_zero]
    rw [hm0, map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_C, sub_self]
  obtain ⟨d, hd⟩ := hdvd
  have hcd : ∀ u, coeff u d = coeff (Finsupp.single 0 1 + u) (c - C (constantCoeff c)) :=
    fun u => by rw [hd, X_def, coeff_add_monomial_mul, one_mul]
  have hC : IsRestrictedSeries (C (constantCoeff c) : MvPowerSeries (Fin 1) E) := by
    rw [← MvPolynomial.coe_C]; exact isGaussRestricted_coe _
  refine ⟨d, isRestrictedSeries_iff.2 fun ε hε => ?_, eq_add_of_sub_eq' hd⟩
  refine ((isRestrictedSeries_iff.1 ((tateAlgebra E _).sub_mem hc hC) ε hε).preimage
    (add_right_injective (Finsupp.single 0 1)).injOn).subset fun u hu => ?_
  show ε ≤ ‖coeff (Finsupp.single 0 1 + u) (c - C (constantCoeff c))‖
  rw [← hcd]
  exact hu

namespace IsDistinguished

variable {H : MvPowerSeries (Fin 1) E} {D : ℕ} {θ : ℝ}

/-- Moving the constant term of a distinguished series by `y` with `‖y‖ < 1` keeps it
distinguished. -/
theorem sub_C (hH : IsDistinguished H D θ) {y : E} (hy : ‖y‖ < 1) :
    IsDistinguished (H - C y) D θ := by
  classical
  have hC : IsRestrictedSeries (C y : MvPowerSeries (Fin 1) E) := by
    rw [← MvPolynomial.coe_C]; exact isGaussRestricted_coe _
  refine ⟨(tateAlgebra E _).sub_mem hH.restricted hC, fun u => ?_, ?_, ?_, fun u hu => ?_⟩
  · rw [map_sub, coeff_C]
    split_ifs
    · rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hH.norm_coeff_le_one u) ?_)
      rw [norm_neg]; exact hy.le
    · rw [sub_zero]; exact hH.norm_coeff_le_one u
  · rw [map_sub, constantCoeff_C, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hH.norm_constantCoeff_lt ?_)
    rwa [norm_neg]
  · rw [map_sub, coeff_C, ite_eq_right (Finsupp.single_ne_zero.2 hH.pos_degree.ne'),
      hH.coeff_single_eq_one, sub_zero]
  · have hu0 : u ≠ 0 := fun h => by simp [h] at hu
    rw [map_sub, coeff_C, ite_eq_right hu0, sub_zero]
    exact hH.norm_coeff_le u hu

/-- If `H` is distinguished with tail bound `θ < 1` and `g` is a nonzero restricted series, then
`H g` has a nonzero coefficient of index at least `D`. -/
theorem exists_coeff_mul_ne_zero (hH : IsDistinguished H D θ) (hθ1 : θ < 1)
    {g : MvPowerSeries (Fin 1) E} (hg : IsRestrictedSeries g) (hg0 : g ≠ 0) :
    ∃ u : Fin 1 →₀ ℕ, D ≤ u 0 ∧ coeff u (H * g) ≠ 0 := by
  classical
  obtain ⟨v, hv⟩ : ∃ v, coeff v g ≠ 0 := by
    by_contra h
    push Not at h
    exact hg0 (ext fun v => by simpa using h v)
  -- a coefficient of maximal norm
  have hS := isRestrictedSeries_iff.1 hg _ (norm_pos_iff.2 hv)
  obtain ⟨t, -, htmax⟩ :=
    hS.toFinset.exists_max_image (fun t => ‖coeff t g‖)
      ⟨v, hS.mem_toFinset.2 (show ‖coeff v g‖ ≤ ‖coeff v g‖ from le_rfl)⟩
  set B := ‖coeff t g‖ with hB
  have hBle : ∀ s, ‖coeff s g‖ ≤ B := fun s => by
    by_cases hs : ‖coeff v g‖ ≤ ‖coeff s g‖
    · exact htmax s (hS.mem_toFinset.2 hs)
    · exact (not_le.1 hs).le.trans (htmax v (hS.mem_toFinset.2
        (show ‖coeff v g‖ ≤ ‖coeff v g‖ from le_rfl)))
  have hBpos : 0 < B := (norm_pos_iff.2 hv).trans_le (hBle v)
  -- the largest index where the maximum is attained
  have hT := isRestrictedSeries_iff.1 hg B hBpos
  obtain ⟨w, hw, hwmax⟩ :=
    hT.toFinset.exists_max_image (fun s => s 0) ⟨t, hT.mem_toFinset.2 hB.le⟩
  have hwB : ‖coeff w g‖ = B := le_antisymm (hBle w) (hT.mem_toFinset.1 hw)
  have hlt : ∀ s : Fin 1 →₀ ℕ, w 0 < s 0 → ‖coeff s g‖ < B := fun s hs => by
    by_contra h
    exact absurd (hwmax s (hT.mem_toFinset.2 (not_lt.1 h))) (not_le.2 hs)
  refine ⟨Finsupp.single 0 D + w, by simp, fun h0 => ?_⟩
  have hmem : (Finsupp.single (0 : Fin 1) D, w) ∈
      Finset.HasAntidiagonal.antidiagonal (Finsupp.single (0 : Fin 1) D + w) :=
    Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
  rw [coeff_mul, ← Finset.add_sum_erase _ _ hmem, hH.coeff_single_eq_one, one_mul] at h0
  -- every other term of the coefficient has norm less than `B`
  have hrest : ‖∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (Finsupp.single (0 : Fin 1) D + w)).erase
      (Finsupp.single 0 D, w), coeff p.1 H * coeff p.2 g‖ < B := by
    rcases ((Finset.HasAntidiagonal.antidiagonal (Finsupp.single (0 : Fin 1) D + w)).erase
      (Finsupp.single 0 D, w)).eq_empty_or_nonempty with he | hne
    · rw [he, Finset.sum_empty, norm_zero]; exact hBpos
    obtain ⟨p, hp, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
      fun p => coeff p.1 H * coeff p.2 g
    refine hle.trans_lt ?_
    obtain ⟨hpne, hpmem⟩ := Finset.mem_erase.1 hp
    have hsum : p.1 0 + p.2 0 = D + w 0 := by
      simpa using congrArg (fun s : Fin 1 →₀ ℕ => s 0)
        (Finset.HasAntidiagonal.mem_antidiagonal.1 hpmem)
    rw [norm_mul]
    rcases lt_trichotomy (p.1 0) D with h1 | h1 | h1
    · calc ‖coeff p.1 H‖ * ‖coeff p.2 g‖ ≤ 1 * ‖coeff p.2 g‖ :=
            mul_le_mul_of_nonneg_right (hH.norm_coeff_le_one _) (norm_nonneg _)
        _ < B := by rw [one_mul]; exact hlt _ (by omega)
    · exfalso
      have e1 : p.1 = Finsupp.single 0 D := by rw [← single_zero_apply p.1, h1]
      have e2 : p.2 = w := by
        have h2 := Finset.HasAntidiagonal.mem_antidiagonal.1 hpmem
        rw [e1] at h2
        exact add_left_cancel h2
      exact hpne (Prod.ext e1 e2)
    · calc ‖coeff p.1 H‖ * ‖coeff p.2 g‖ ≤ θ * B :=
            mul_le_mul (hH.norm_coeff_le _ h1) (hBle _) (norm_nonneg _) hH.nonneg
        _ < B := mul_lt_of_lt_one_left hBpos hθ1
  have h2 := congrArg norm (eq_neg_of_add_eq_zero_left h0)
  rw [norm_neg, hwB] at h2
  linarith

/-- If `∑_{i < D} a_i X^i = H g` with `g` restricted and `θ < 1`, then every `a_i` is `0`. -/
theorem eq_zero_of_sum_eq_mul (hH : IsDistinguished H D θ) (hθ1 : θ < 1) {a : Fin D → E}
    {g : MvPowerSeries (Fin 1) E} (hg : IsRestrictedSeries g)
    (h : ∑ i : Fin D, a i • (X 0 : MvPowerSeries (Fin 1) E) ^ (i : ℕ) = H * g) : ∀ i, a i = 0 := by
  classical
  have hcoeff : ∀ u : Fin 1 →₀ ℕ, coeff u (∑ i : Fin D, a i • (X 0 : MvPowerSeries (Fin 1) E) ^
      (i : ℕ)) = ∑ i : Fin D, if u 0 = i then a i else 0 := fun u => by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_smul, coeff_X_pow]
    have hu : u = Finsupp.single 0 (i : ℕ) ↔ u 0 = i :=
      ⟨fun h => by rw [h, Finsupp.single_eq_same], fun h => by rw [← h, single_zero_apply]⟩
    simp only [hu, mul_ite, mul_one, mul_zero]
  have hg0 : g = 0 := by
    by_contra hne
    obtain ⟨u, hu, hne'⟩ := hH.exists_coeff_mul_ne_zero hθ1 hg hne
    refine hne' ?_
    rw [← h, hcoeff]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right (by have := i.isLt; omega)
  intro i
  have hi := hcoeff (Finsupp.single 0 i)
  rw [h, hg0, mul_zero, map_zero, Finsupp.single_eq_same] at hi
  simp only [Fin.val_inj, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hi
  exact hi.symm

variable [CompleteSpace E] {h : tateAlgebra E (Fin 1)}

omit [CompleteSpace E] in
/-- The classes of `1, X, ..., X^(D-1)` modulo a distinguished `h` are linearly independent. -/
theorem linearIndependent_mk_X_pow (hh : IsDistinguished (h : MvPowerSeries (Fin 1) E) D θ)
    (hθ1 : θ < 1) :
    LinearIndependent E fun i : Fin D =>
      Ideal.Quotient.mkₐ E (Ideal.span {h}) (tateX ^ (i : ℕ)) := by
  refine Fintype.linearIndependent_iff.2 fun a ha => ?_
  have h0 : Ideal.Quotient.mkₐ E (Ideal.span {h}) (∑ i : Fin D, a i • tateX ^ (i : ℕ)) = 0 := by
    rw [map_sum]
    simpa only [map_smul] using ha
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at h0
  obtain ⟨g, hg⟩ := h0
  refine hh.eq_zero_of_sum_eq_mul hθ1 g.2 ?_
  have hg' := congrArg Subtype.val hg
  push_cast [coe_tateX] at hg'
  rw [← hg', mul_comm]

/-- The classes of `1, X, ..., X^(D-1)` modulo a distinguished `h` span `E⟨X⟩ / (h)`. -/
theorem span_mk_X_pow_eq_top (hh : IsDistinguished (h : MvPowerSeries (Fin 1) E) D θ)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ⊤ ≤ Submodule.span E (Set.range fun i : Fin D =>
      Ideal.Quotient.mkₐ E (Ideal.span {h}) (tateX ^ (i : ℕ))) := by
  rintro x -
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective E (Ideal.span {h}) x
  have hτ : IsAdmissibleSubst 1 (fun _ : Fin 1 => (h : MvPowerSeries (Fin 1) E)) :=
    fun _ => ⟨hh.norm_coeff_le_one, hh.norm_constantCoeff_lt.le⟩
  have hτR : ∀ m : Fin 1, IsRestrictedSeries ((fun _ => (h : MvPowerSeries (Fin 1) E)) m) :=
    fun _ => h.2
  obtain ⟨c, hcR, -, hc⟩ := hh.exists_eq_sum_comp hθ0 hθ1 f.2
    (norm_coeff_le_supNorm (IsRestrictedSeries.isBoundedSeries f.2))
  set φ := compAlgHom hτ hτR with hφ
  have hφX : φ tateX = h := Subtype.ext (by
    show comp NormedField.valuation _ (X 0) = _
    rw [← MvPolynomial.coe_X, comp_coe_valuation, MvPolynomial.aeval_X])
  -- each `c_i(h)` is its constant term modulo `h`
  have hmod : ∀ i, Ideal.Quotient.mkₐ E (Ideal.span {h}) (φ ⟨c i, hcR i⟩) =
      algebraMap E _ (constantCoeff (c i)) := fun i => by
    obtain ⟨d, hdR, hd⟩ := exists_eq_C_add_X_mul (hcR i)
    have h1 : (⟨c i, hcR i⟩ : tateAlgebra E (Fin 1)) =
        algebraMap E _ (constantCoeff (c i)) + tateX * ⟨d, hdR⟩ :=
      Subtype.ext (hd.trans (by simp [MvPowerSeries.algebraMap_apply, coe_tateX]))
    rw [h1, map_add, map_mul, AlgHom.commutes, hφX, map_add, map_mul, AlgHom.commutes,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self h),
      zero_mul, add_zero]
  have hf : f = ∑ i ∈ Finset.range D, φ ⟨c i, hcR i⟩ * tateX ^ i :=
    Subtype.ext (hc.trans (by push_cast; rfl))
  rw [hf, map_sum, Finset.sum_range]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_mul, hmod, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **The basis of `E⟨X⟩ / (h)`** for `h` distinguished of degree `D` with tail bound
`0 < θ < 1`: the classes of `1, X, ..., X^(D-1)`. -/
noncomputable def quotientBasis (hh : IsDistinguished (h : MvPowerSeries (Fin 1) E) D θ)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    Module.Basis (Fin D) E (tateAlgebra E (Fin 1) ⧸ Ideal.span {h}) :=
  Module.Basis.mk (linearIndependent_mk_X_pow hh hθ1) (span_mk_X_pow_eq_top hh hθ0 hθ1)

theorem quotientBasis_apply (hh : IsDistinguished (h : MvPowerSeries (Fin 1) E) D θ)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (i : Fin D) :
    hh.quotientBasis hθ0 hθ1 i = Ideal.Quotient.mk _ (tateX ^ (i : ℕ)) := by
  rw [quotientBasis, Module.Basis.mk_apply, Ideal.Quotient.mkₐ_eq_mk]

end IsDistinguished

end Singularity.Tate
