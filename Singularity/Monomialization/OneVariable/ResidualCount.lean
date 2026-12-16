/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.HahnModel
import Singularity.Monomialization.Induction.NewtonPolygon
import Singularity.Monomialization.OneVariable.Measure
import Singularity.Monomialization.OneVariable.Outside

/-!
# The residual count

The residual count after Definition 16.5.3 of Volume 10 of the handbook. Let `F`, `U`, `c_0` and the monomial chart `S` of `F` be as in Definition 16.5.3: `|u| = |U - c_0|` is not in `|F^×|`, `|u^n x^α| = 1` exactly for the multiples of `(e, -g)` with `e = p^i`, and the coefficients of `φ(Y) = ψ(Y + c_0)` are monomials of `S`. Let `ζ = u^e / x^g` be the unit monomial and `ψ̄'` the residual polynomial. If `Ω` is algebraically closed, the number of zeros of `ψ` in `D^-(U, δ)`, counted with multiplicity, is `e mult_ζ̄(ψ̄')`, and this is the potential `pot(F, U, ψ)`.

The proof is the book's. Choose `y_0 ∈ Ω` with `y_0^e = x^g`, so `|y_0| = |u|`, and put `f(T) = φ(y_0 T) / (φ_{n_0} y_0^{n_0})`. Its coefficients have absolute value at most `1`, and its reduction is `T^{n_0} ψ̄'(T^e)`. The zeros of `f` near `t_0' = u / y_0` are counted by the multiplicity of `t̄_0` as a root of the reduction (`card_roots_filter_absVal_sub_lt_one`), and `t̄_0^e = ζ̄`. Since `e` is a power of `p`, the multiplicity of `t̄_0` as a root of `ψ̄'(T^e)` is `e` times the multiplicity of `ζ̄` as a root of `ψ̄'` (Mathlib's `Polynomial.rootMultiplicity_expand_pow`).

## Main results

* `card_roots_filter_absVal_sub_lt_one`: for a polynomial `f` over the valuation ring of `Ω` and `t` in it, the zeros `τ` of `f` with `|τ - t| < 1` number the multiplicity of `t̄` as a root of the reduction `f̄`, when `f̄ ≠ 0`.
* `coeff_residualPoly`: the coefficients of `ψ̄'` are the `c̄_m` for every `m`.
* `card_roots_filter_absVal_sub_lt`: the residual count for `φ`, the zeros `τ` of `φ` with `|u - τ| < |u|` number `e mult_ζ̄(ψ̄')`.
* `pot_eq_mul_rootMultiplicity`: the residual count for `ψ`, `pot(F, U, ψ) = e mult_ζ̄(ψ̄')`.

## Choices

The book reduces `f` coefficientwise. Here `f` is written over the valuation ring `{|f| ≤ 1}` of `Ω` and reduced by the residue map `residueRingHom` of `Charts/HahnModel.lean`, so that the reduction commutes with the shift `T ↦ T + t`. The count by reduction is then the Newton polygon count of Theorem 5.3.3(b), `card_roots_filter_lt`, at radius `1`, applied to `f(T + t)`. The potential is defined for every pair `(F, U)`, so `pot_eq_mul_rootMultiplicity` does not ask that `(F, U)` be a state; its disc is `D^-(U, δ)` by Lemma 15.1.3(d) since `δ` is attained at `c_0` (Lemma 16.5.1).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Monomialization

open Charts

section Reduction

variable {κ : Type u} [Field κ]

/-- The count of zeros by reduction, in the proof of the residual count: let `Ω` be algebraically closed, `f` a polynomial over the valuation ring of `Ω` and `t` in the valuation ring. If the reduction `f̄` is non-zero, the zeros `τ` of `f` with `|τ - t| < 1`, counted with multiplicity, number the multiplicity of `t̄` as a root of `f̄`. -/
theorem card_roots_filter_absVal_sub_lt_one [IsAlgClosed (HahnSeries ℝ κ)]
    (f : Polynomial (absVal (κ := κ)).integer) (t : (absVal (κ := κ)).integer)
    (hf : f.map residueRingHom ≠ 0) :
    Multiset.card ((f.map (absVal (κ := κ)).integer.subtype).roots.filter
      fun τ => absVal (τ - (t : HahnSeries ℝ κ)) < 1) =
      (f.map residueRingHom).rootMultiplicity (residueRingHom t) := by
  classical
  set G := f.comp (X + C t)
  have hGr : G.map residueRingHom = (f.map residueRingHom).comp (X + C (residueRingHom t)) := by
    simp [G, Polynomial.map_comp]
  have hGr0 : G.map residueRingHom ≠ 0 := by
    rw [hGr]
    exact fun h => hf (comp_X_add_C_eq_zero_iff.1 h)
  have hGi : G.map (Subring.subtype _) =
      (f.map (Subring.subtype _)).comp (C 1 * X + C (t : HahnSeries ℝ κ)) := by
    simp [G, Polynomial.map_comp]
  have hG0 : G.map (Subring.subtype _) ≠ 0 := fun h => hGr0 (by
    rw [(Polynomial.map_eq_zero_iff fun a b h => Subtype.ext h).1 h, Polynomial.map_zero])
  have hroots : (G.map (Subring.subtype _)).roots =
      (f.map (Subring.subtype _)).roots.map fun τ => τ - (t : HahnSeries ℝ κ) := by
    rw [hGi, roots_comp_C_mul_X_add_C _ _ _ isUnit_one]
    simp [Ring.inverse_one]
  have hcard : Multiset.card ((f.map (Subring.subtype _)).roots.filter
      fun τ => absVal (τ - (t : HahnSeries ℝ κ)) < 1) =
      Multiset.card ((G.map (Subring.subtype _)).roots.filter fun τ => absVal τ < 1) := by
    rw [hroots, Multiset.filter_map, Multiset.card_map]
    rfl
  rw [hcard, card_roots_filter_lt (v := absVal) hG0 (IsAlgClosed.splits _) one_pos,
    rootMultiplicity_eq_natTrailingDegree, ← hGr]
  have hcoeff : ∀ n, absVal ((G.map (Subring.subtype _)).coeff n) ≤ 1 := fun n => by
    rw [coeff_map]
    exact (G.coeff n).2
  have hres : ∀ n, (G.map residueRingHom).coeff n =
      residue ((G.map (Subring.subtype _)).coeff n) :=
    fun n => by rw [coeff_map, coeff_map]; rfl
  have ha1 :
      absVal ((G.map (Subring.subtype _)).coeff (G.map residueRingHom).natTrailingDegree) = 1 := by
    refine le_antisymm (hcoeff _) (not_lt.1 fun h => hGr0 (trailingCoeff_eq_zero.1 ?_))
    rw [trailingCoeff, hres]
    exact residue_eq_zero_of_absVal_lt_one h
  have hnorm : gaussNorm absVal 1 (G.map (Subring.subtype _)) = 1 :=
    gaussNorm_eq_of (fun j => by rw [one_pow, mul_one]; exact hcoeff j)
      (by rw [one_pow, mul_one, ha1])
  refine gaussIndexMin_eq_of (by rw [one_pow, mul_one, ha1, hnorm]) fun j hj => ?_
  rw [one_pow, mul_one, hnorm]
  refine lt_of_le_of_ne (hcoeff j) fun h => ?_
  have h0 := coeff_eq_zero_of_lt_natTrailingDegree hj
  rw [hres] at h0
  exact residue_ne_zero_of_absVal_eq_one h h0

end Reduction

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {F : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ} {φ : Polynomial F}
  {u : HahnSeries ℝ κ} {g : Fin C.r → ℤ} {p i : ℕ}

/-- The least dominant index is at most every dominant index. -/
theorem leastDominant_le {n : ℕ} (hn : n ∈ dominantIndices φ u) : leastDominant φ u ≤ n := by
  rw [leastDominant, dite_eq_left ⟨n, hn⟩]
  exact Finset.min'_le _ _ hn

/-- The coefficient of `Z^m` in the residual polynomial `ψ̄'` is `c̄_m` for every `m`, when `e ≥ 1`. -/
theorem coeff_residualPoly {e : ℕ} (he : 0 < e) (m : ℕ) :
    (residualPoly C φ u g e).coeff m = residue (residualCoeff C φ u g e m) := by
  rw [residualPoly, finsetSum_coeff]
  by_cases hm : m < φ.natDegree + 1
  · rw [Finset.sum_eq_single m (fun b _ hb => by simp [Ne.symm hb])
      (fun h => absurd (Finset.mem_range.2 hm) h), coeff_C_mul_X_pow, ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun b hb => by
      rw [coeff_C_mul_X_pow, ite_eq_right]
      exact fun h => hm (h ▸ Finset.mem_range.1 hb)]
    have hnot : leastDominant φ u + e * m ∉ dominantIndices φ u := fun h => by
      have h1 := le_natDegree_of_mem_supp _ (Finset.mem_filter.1 h).1
      have h2 := Nat.le_mul_of_pos_left m he
      omega
    rw [residualCoeff, ite_eq_right hnot]
    simp [residue]

/-- **The residual count** after Definition 16.5.3 of Volume 10, for `φ`: let `Ω` be algebraically closed and `k` of characteristic `p`, `S` a monomial chart of `F`, `u ≠ 0` with `|u^n x^α| = 1` exactly for the multiples of `(e, -g)`, `e = p^i`, and `φ ≠ 0` with monomial coefficients. Then the zeros `τ` of `φ` with `|u - τ| < |u|`, counted with multiplicity, number `e mult_ζ̄(ψ̄')`, where `ζ = u^e x^{-g}` and `ψ̄'` is the residual polynomial. -/
theorem card_roots_filter_absVal_sub_lt [IsAlgClosed (HahnSeries ℝ κ)] [hp : Fact p.Prime]
    [CharP k p] (hC : IsMonomialChart F C) (hu : u ≠ 0)
    (hker : ∀ b, absVal (adjMonomial C u b) = 1 ↔ ∃ t : ℤ, b = t • (((p ^ i : ℕ) : ℤ), -g))
    (hφ : ∀ n ∈ φ.support, IsMonomial C (φ.coeff n : HahnSeries ℝ κ)) (hφ0 : φ ≠ 0) :
    Multiset.card ((φ.map (algebraMap F (HahnSeries ℝ κ))).roots.filter
      fun τ => absVal (u - τ) < absVal u) =
      p ^ i * (residualPoly C φ u g (p ^ i)).rootMultiplicity
        (residue (adjMonomial C u (((p ^ i : ℕ) : ℤ), -g))) := by
  classical
  have he : 0 < p ^ i := pow_pos hp.out.pos i
  have hz := hC.z_ne_zero
  have hζ : absVal (adjMonomial C u (((p ^ i : ℕ) : ℤ), -g)) = 1 :=
    (hker _).2 ⟨1, (one_smul _ _).symm⟩
  have hg : absVal (zMonomial C g) = absVal u ^ p ^ i := by
    have h := hζ
    rw [absVal_adjMonomial_eq_one_iff hu hz, ← absVal_zpow_eq_iff hu hz, zpow_natCast,
      map_pow] at h
    exact h.symm
  obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_pow_nat_eq (zMonomial C g) he
  have hu' : absVal u ≠ 0 := (Valuation.ne_zero_iff _).2 hu
  have hy : absVal y₀ = absVal u :=
    (pow_left_inj₀ zero_le zero_le he.ne').1 (by rw [← map_pow, hy₀, hg])
  have hy0 : y₀ ≠ 0 := fun h => hu' (by rw [← hy, h, map_zero])
  have h0 := leastDominant_mem (u := u) hφ0
  have hc0 := coeff_ne_zero_of_mem_dominantIndices h0
  have hyn := pow_ne_zero (leastDominant φ u) hy0
  obtain ⟨N, hN⟩ : ∃ N : HahnSeries ℝ κ,
      N = (φ.coeff (leastDominant φ u) : HahnSeries ℝ κ) * y₀ ^ leastDominant φ u := ⟨_, rfl⟩
  have hN0 : N ≠ 0 := hN ▸ mul_ne_zero hc0 hyn
  -- `f(T) = φ(y_0 T) / (φ_{n_0} y_0^{n_0})`
  obtain ⟨f, hf⟩ : ∃ f : Polynomial (HahnSeries ℝ κ),
      f = Polynomial.C N⁻¹ *
        (φ.map (algebraMap F (HahnSeries ℝ κ))).comp (Polynomial.C y₀ * X) := ⟨_, rfl⟩
  have hfc : ∀ n, f.coeff n = (φ.coeff n : HahnSeries ℝ κ) * y₀ ^ n / N := fun n => by
    rw [hf, coeff_C_mul, comp_C_mul_X_coeff, coeff_map, div_eq_inv_mul]
    rfl
  have hM : ∀ n, absVal (φ.coeff n : HahnSeries ℝ κ) * absVal u ^ n ≤ absVal N := fun n => by
    rw [hN, map_mul, map_pow, hy]
    by_cases hn : n ∈ φ.support
    · exact (Finset.mem_filter.1 h0).2 n hn
    · rw [notMem_support_iff.1 hn]
      simp
  have hfabs : ∀ n, absVal (f.coeff n) =
      absVal (φ.coeff n : HahnSeries ℝ κ) * absVal u ^ n / absVal N := fun n => by
    rw [hfc, map_div₀, map_mul, map_pow, hy]
  have hf1 : ∀ n, absVal (f.coeff n) ≤ 1 := fun n => by
    rw [hfabs]
    exact div_le_one_of_le₀ (hM n) zero_le
  obtain ⟨fO, hfO⟩ : ∃ fO : Polynomial (absVal (κ := κ)).integer,
      fO.map (absVal (κ := κ)).integer.subtype = f :=
    ⟨f.toSubring _ fun c hc => by
      obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 (Finset.mem_coe.1 hc)
      exact (Valuation.mem_integer_iff _ _).2 (hf1 n), map_toSubring _ _ _⟩
  have hfOc : ∀ n, ((fO.coeff n : (absVal (κ := κ)).integer) : HahnSeries ℝ κ) = f.coeff n :=
    fun n => by rw [← hfO, coeff_map]; rfl
  obtain ⟨t, ht⟩ : ∃ t : (absVal (κ := κ)).integer, (t : HahnSeries ℝ κ) = u / y₀ :=
    ⟨⟨u / y₀, (Valuation.mem_integer_iff _ _).2 (by rw [map_div₀, hy, div_self hu'])⟩, rfl⟩
  -- the reduction of `f` is `T^{n_0} ψ̄'(T^e)`
  have hred : fO.map residueRingHom =
      X ^ leastDominant φ u * expand κ (p ^ i) (residualPoly C φ u g (p ^ i)) := by
    ext n
    rw [coeff_map, residueRingHom_apply, hfOc, coeff_X_pow_mul', coeff_expand he]
    by_cases hn : n ∈ dominantIndices φ u
    · have hle := leastDominant_le hn
      have hdvd : p ^ i ∣ n - leastDominant φ u := by
        have h := dvd_sub_of_mem_dominantIndices hC hu hker hφ hn h0
        rw [← Nat.cast_sub hle] at h
        exact Int.natCast_dvd_natCast.1 h
      obtain ⟨m, hm⟩ := hdvd
      have hn' : n = leastDominant φ u + p ^ i * m := by omega
      rw [ite_eq_left hle, ite_eq_left ⟨m, hm⟩, hm, Nat.mul_div_cancel_left m he, coeff_residualPoly he,
        residualCoeff, ite_eq_left (hn' ▸ hn), ← hn', hfc, hN]
      congr 1
      rw [hn', pow_add, pow_mul, hy₀]
      field_simp
    · have hlt : absVal (f.coeff n) < 1 := by
        rw [hfabs]
        refine (div_lt_one ((Valuation.pos_iff _).2 hN0)).2 ?_
        by_cases hs : n ∈ φ.support
        · obtain ⟨n', hn', hlt⟩ : ∃ n' ∈ φ.support,
              absVal (φ.coeff n : HahnSeries ℝ κ) * absVal u ^ n <
                absVal (φ.coeff n' : HahnSeries ℝ κ) * absVal u ^ n' := by
            by_contra h
            push Not at h
            exact hn (Finset.mem_filter.2 ⟨hs, h⟩)
          exact hlt.trans_le (hM n')
        · rw [notMem_support_iff.1 hs]
          simpa using (Valuation.pos_iff _).2 hN0
      rw [residue_eq_zero_of_absVal_lt_one hlt]
      split_ifs with h1 h2
      · rw [coeff_residualPoly he, residualCoeff, ite_eq_right]
        · simp [residue]
        · rwa [Nat.mul_div_cancel' h2, Nat.add_sub_cancel' h1]
      · rfl
      · rfl
  have hprod : X ^ leastDominant φ u * expand κ (p ^ i) (residualPoly C φ u g (p ^ i)) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ X_ne_zero) ((expand_ne_zero he).2 fun h => ?_)
    have h1 := residualPoly_coeff_zero (C := C) (u := u) (g := g) (e := p ^ i) hφ0
    rw [h, coeff_zero] at h1
    exact zero_ne_one h1
  have key := card_roots_filter_absVal_sub_lt_one fO t (hred ▸ hprod)
  -- the multiplicity of `t̄_0` in `T^{n_0} ψ̄'(T^e)` is `e mult_ζ̄(ψ̄')`
  have ht0 : residueRingHom t ≠ 0 := by
    rw [residueRingHom_apply]
    exact residue_ne_zero_of_absVal_eq_one (by rw [ht, map_div₀, hy, div_self hu'])
  have hX : (X ^ leastDominant φ u : Polynomial κ).rootMultiplicity (residueRingHom t) = 0 :=
    rootMultiplicity_eq_zero (by simp [ht0])
  have : CharP κ p := charP_of_injective_algebraMap (algebraMap k κ).injective p
  have : ExpChar κ p := ExpChar.prime hp.out
  rw [hred, rootMultiplicity_mul hprod, hX, zero_add, rootMultiplicity_expand_pow, ← map_pow,
    residueRingHom_apply] at key
  have hζt : ((t ^ p ^ i : (absVal (κ := κ)).integer) : HahnSeries ℝ κ) =
      adjMonomial C u (((p ^ i : ℕ) : ℤ), -g) := by
    rw [SubmonoidClass.coe_pow, ht, adjMonomial, zMonomial_neg, zpow_natCast, div_pow, hy₀,
      div_eq_mul_inv]
  rw [← hζt, ← key, hfO]
  -- the zeros of `f` near `t_0` are the `τ / y_0` for the zeros `τ` of `φ` near `u`
  have hroots : f.roots =
      (φ.map (algebraMap F (HahnSeries ℝ κ))).roots.map fun τ => y₀⁻¹ * τ := by
    have h := roots_comp_C_mul_X_add_C (φ.map (algebraMap F (HahnSeries ℝ κ))) y₀ 0
      (IsUnit.mk0 _ hy0)
    simp only [C_0, add_zero, Ring.inverse_eq_inv, sub_zero] at h
    rw [hf, roots_C_mul _ (inv_ne_zero hN0), h]
  rw [hroots, Multiset.filter_map, Multiset.card_map]
  refine congrArg Multiset.card (Multiset.filter_congr fun τ _ => ?_)
  show absVal (u - τ) < absVal u ↔ absVal (y₀⁻¹ * τ - (t : HahnSeries ℝ κ)) < 1
  rw [ht, show y₀⁻¹ * τ - u / y₀ = (τ - u) / y₀ by field_simp, map_div₀, hy,
    div_lt_one ((Valuation.pos_iff _).2 hu), Valuation.map_sub_swap]

/-- **The residual count** after Definition 16.5.3 of Volume 10: let `Ω` be algebraically closed and `k` of characteristic `p`, `S` a monomial chart of `F`, `c_0 ∈ F` with `|U - c_0| ∉ |F^×|`, `u = U - c_0`, `|u^n x^α| = 1` exactly for the multiples of `(e, -g)`, `e = p^i`, and `ψ ≠ 0` such that `φ(Y) = ψ(Y + c_0)` has monomial coefficients. Then `ψ` has `e mult_ζ̄(ψ̄')` zeros in `D^-(U, δ)`, counted with multiplicity, and this is `pot(F, U, ψ)`. -/
theorem pot_eq_mul_rootMultiplicity [IsAlgClosed (HahnSeries ℝ κ)] [Fact p.Prime] [CharP k p]
    (hC : IsMonomialChart F C) {U : HahnSeries ℝ κ} (hU : U ∉ F) {c₀ : F}
    (hv : absVal (U - (c₀ : HahnSeries ℝ κ)) ∉ valueSet F)
    (hker : ∀ b, absVal (adjMonomial C (U - (c₀ : HahnSeries ℝ κ)) b) = 1 ↔
      ∃ t : ℤ, b = t • (((p ^ i : ℕ) : ℤ), -g))
    {ψ : Polynomial F} (hψ : ψ ≠ 0)
    (hφ : ∀ n ∈ (ψ.comp (X + Polynomial.C c₀)).support,
      IsMonomial C ((ψ.comp (X + Polynomial.C c₀)).coeff n : HahnSeries ℝ κ)) :
    pot F U ψ = p ^ i *
      (residualPoly C (ψ.comp (X + Polynomial.C c₀)) (U - (c₀ : HahnSeries ℝ κ)) g
        (p ^ i)).rootMultiplicity (residue (adjMonomial C (U - (c₀ : HahnSeries ℝ κ)) (((p ^ i : ℕ) : ℤ), -g))) := by
  classical
  have hδ := absVal_sub_eq_distance_of_not_mem_valueSet c₀.2 hv
  have hu : U - (c₀ : HahnSeries ℝ κ) ≠ 0 := fun h => hU (by
    rw [sub_eq_zero.1 h]
    exact c₀.2)
  have hmap : (ψ.comp (X + Polynomial.C c₀)).map (algebraMap F (HahnSeries ℝ κ)) =
      (ψ.map (algebraMap F (HahnSeries ℝ κ))).comp
        (Polynomial.C 1 * X + Polynomial.C (c₀ : HahnSeries ℝ κ)) := by
    rw [Polynomial.map_comp]
    congr 1
    simp
  rw [pot, disc_eq_of_attained ⟨_, c₀.2, hδ⟩,
    ← card_roots_filter_absVal_sub_lt hC hu hker hφ fun h => hψ (comp_X_add_C_eq_zero_iff.1 h),
    hmap, roots_comp_C_mul_X_add_C _ _ _ isUnit_one, Multiset.filter_map, Multiset.card_map]
  refine congrArg Multiset.card (Multiset.filter_congr fun z _ => ?_)
  simp only [Function.comp_apply, Ring.inverse_one, one_mul, Set.mem_ofPred_eq,
    sub_sub_sub_cancel_right, hδ]

end Singularity.Monomialization
