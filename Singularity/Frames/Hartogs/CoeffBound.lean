/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.Hartogs.Defs
import Singularity.Frames.Hartogs.Substitution

/-!
# The commutation substitution is the identity modulo the maximal ideal

This file proves step (G19d) of item PC.7f of the plan for Statement P (issue #1432). Let `z` be a local subring of a field `K` and `Rs ⊆ z` a subring. Let `q : K → K[[X]]` and `α₀ : K → K[[Y]]` be flows with `q(x_i) = x_i + X_i` (additive `i`) or `q(x_i) = x_i (1 + X_i)` (multiplicative `i`), and rescale them to `φ = q(u X)` and `α = α₀(u′ Y)`. Then `φ(x_i) = x_i + w_i X_i` with `w_i = u` or `w_i = u x_i`, so the series `g_i` of step (G19c) is defined. If `h ∈ Rs`, the flows `q(h X)` and `α₀` preserve `Rs`, `x_i ∈ Rs`, `h / x_i ∈ Rs` for multiplicative `i`, `α₀` fixes `u`, `q` fixes `u′`, and `u / h` and `u′ / h³` lie in the maximal ideal `m_z`, then every coefficient of `g_i - X_i` lies in `m_z` (`Singularity.Hartogs.coeff_commuteSubst_sub_X_mem`).

Write `w_i = u y_i` with `y_i = 1` or `y_i = x_i`. Then `g_i - X_i = N T⁻¹ / w_i`, where `N = A₁(x_i) - α(x_i) - X_i α(w_i)` and `T = α(y_i) / y_i` is a series over `z` with constant term `1`. The coefficient of `Y^a X^e` in `N / w_i` vanishes when `a = 0` or `e = 0`, and otherwise it is `u^{|e|-1} u′^{|a|} c / y_i - [e = e_i] u′^{|a|} c′ / y_i` with `h^{|e|} c` and `c′` in `Rs`, which lies in `u′ / h³ · z ⊆ m_z`.

When the two double expansions agree up to the swap of the two blocks of variables, `g_i = X_i` (`Singularity.Hartogs.commuteSubst_eq_X_of_commute`).

The helper `Singularity.Hartogs.sumFlatten_map_C_eq_rename` reads a series in `Y` with constant coefficients in `K[[X]]` as the same series in `K[[Y, X]]`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries

noncomputable section

namespace Singularity.Hartogs

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {σX σY : Type*}

/-- A series in `Y` read in `K[[Y, X]]` through its coefficients in `K[[X]]` is the same series renamed. -/
theorem sumFlatten_map_C_eq_rename (F : MvPowerSeries σY K) :
    sumFlatten (map (C : K →+* MvPowerSeries σX K) F) =
      rename (Function.Embedding.inl : σY ↪ σY ⊕ σX) F := by
  classical
  ext n
  obtain ⟨⟨a, b⟩, rfl⟩ := (sumSplit σY σX).symm.surjective n
  rw [coeff_sumFlatten, AddEquiv.apply_symm_apply, coeff_rename_inl, coeff_map, coeff_C]

/-- **Step (G19d).** For the rescaled flows `φ = q(u X)` and `α = α₀(u′ Y)`, every coefficient of `g_i - X_i` lies in the maximal ideal of `z`. This is STRONGER than the paper's bound: it assumes `u′ / h³ ∈ m_z` in place of `u′ / h⁴ ∈ m_z`. -/
theorem coeff_commuteSubst_sub_X_mem (z : LocalSubring K) {Rs : Subring K}
    (hRs : Rs ≤ z.toSubring) (q : K →ₐ[k] MvPowerSeries σX K) (α₀ : K →ₐ[k] MvPowerSeries σY K)
    (hq0 : ∀ f, constantCoeff (q f) = f) (hα₀0 : ∀ f, constantCoeff (α₀ f) = f)
    (x : σX → K) (mult : σX → Prop) [DecidablePred mult] (hx0 : ∀ i, x i ≠ 0)
    (hqx : ∀ i, q (x i) = if mult i then C (x i) * (1 + X i) else C (x i) + X i)
    {h u u' : K} (hh : h ∈ Rs) (hh0 : h ≠ 0) (hu0 : u ≠ 0)
    (hxR : ∀ i, x i ∈ Rs) (hxh : ∀ i, mult i → h / x i ∈ Rs)
    (hqR : PreservesSubring (rescaleFlow h q) Rs) (hαR : PreservesSubring α₀ Rs)
    (hαu : α₀ u = C u) (hqu' : q u' = C u')
    (huh : u / h ∈ maxSet z) (hu'h : u' / h ^ 3 ∈ maxSet z) (i : σX) (d : σY ⊕ σX →₀ ℕ) :
    coeff d (commuteSubst (rescaleFlow u q) (rescaleFlow u' α₀) x
      (fun i => if mult i then u * x i else u) i - X (Sum.inr i)) ∈ maxSet z := by
  classical
  set w : σX → K := fun i => if mult i then u * x i else u with hw_def
  set y : K := if mult i then x i else 1 with hy_def
  have hy0 : y ≠ 0 := by rw [hy_def]; split_ifs; exacts [hx0 i, one_ne_zero]
  have hyR : y ∈ Rs := by rw [hy_def]; split_ifs; exacts [hxR i, Rs.one_mem]
  have hhy : h / y ∈ Rs := by rw [hy_def]; split_ifs with hm; exacts [hxh i hm, by rwa [div_one]]
  have hwy : w i = u * y := by simp only [hw_def, hy_def]; split_ifs <;> simp
  have hw0 : w i ≠ 0 := by rw [hwy]; exact mul_ne_zero hu0 hy0
  have hz : ∀ {a : K}, a ∈ Rs → a ∈ z.toSubring := fun ha => hRs ha
  have hhz := hz hh
  have huz : u / h ∈ z.toSubring := mem_of_mem_maxSet huh
  have hu'z : u' ∈ z.toSubring := by
    have e : h ^ 3 * (u' / h ^ 3) = u' := by field_simp
    rw [← e]
    exact z.toSubring.mul_mem (z.toSubring.pow_mem hhz 3) (mem_of_mem_maxSet hu'h)
  have hT2 : ∀ a : σY →₀ ℕ, a ≠ 0 → u' ^ a.degree * coeff a (α₀ y) / y ∈ maxSet z := by
    intro a ha
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero (mt (Finsupp.degree_eq_zero_iff a).mp ha)
    have e : u' ^ a.degree * coeff a (α₀ y) / y =
        (u' ^ n * h ^ 2 * (h / y) * coeff a (α₀ y)) * (u' / h ^ 3) := by
      rw [hn]; field_simp; ring
    rw [e]
    exact mul_mem_maxSet (z.toSubring.mul_mem (z.toSubring.mul_mem (z.toSubring.mul_mem
      (z.toSubring.pow_mem hu'z n) (z.toSubring.pow_mem hhz 2)) (hz hhy)) (hz (hαR y hyR a))) hu'h
  have hT1 : ∀ a : σY →₀ ℕ, a ≠ 0 → ∀ e : σX →₀ ℕ, e ≠ 0 →
      u ^ e.degree * (u' ^ a.degree * coeff e (q (coeff a (α₀ (x i))))) / (u * y) ∈ maxSet z := by
    intro a ha e he
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero (mt (Finsupp.degree_eq_zero_iff a).mp ha)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (mt (Finsupp.degree_eq_zero_iff e).mp he)
    have hc := hqR _ (hαR _ (hxR i) a) e
    rw [coeff_rescaleFlow, hm] at hc
    have e' : u ^ e.degree * (u' ^ a.degree * coeff e (q (coeff a (α₀ (x i))))) / (u * y) =
        ((u / h) ^ m * (h ^ (m + 1) * coeff e (q (coeff a (α₀ (x i))))) * u' ^ n * h * (h / y)) *
          (u' / h ^ 3) := by
      rw [hn, hm, div_pow]; field_simp; ring
    rw [e']
    exact mul_mem_maxSet (z.toSubring.mul_mem (z.toSubring.mul_mem (z.toSubring.mul_mem
      (z.toSubring.mul_mem (z.toSubring.pow_mem huz m) (hz hc)) (z.toSubring.pow_mem hu'z n)) hhz)
      (hz hhy)) hu'h
  -- the series `T = α(y) / y`, a unit over `z`
  set T : MvPowerSeries σY K := rescaleFlow u' α₀ y * C y⁻¹ with hT
  have hT0 : constantCoeff T = 1 := by
    rw [hT, map_mul, constantCoeff_rescaleFlow u' hα₀0, constantCoeff_C, mul_inv_cancel₀ hy0]
  have hTz : ∀ a, coeff a T ∈ z.toSubring := by
    intro a
    rw [hT, mul_comm, coeff_C_mul, coeff_rescaleFlow]
    by_cases ha : a = 0
    · rw [ha, map_zero, pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply, hα₀0,
        inv_mul_cancel₀ hy0]
      exact z.toSubring.one_mem
    · have := mem_of_mem_maxSet (hT2 a ha)
      rwa [div_eq_inv_mul] at this
  obtain ⟨S, hSz, hTS⟩ := exists_mul_eq_one_of_mem_range ((mem_range_map_subtype_iff _ T).2 hTz)
    (by rw [hT0]; exact one_ne_zero) (by rw [hT0, inv_one]; exact z.toSubring.one_mem)
  have hSz' := (mem_range_map_subtype_iff _ S).1 hSz
  have hαw : rescaleFlow u' α₀ (w i) = C (w i) * T := by
    have hyy : (C y : MvPowerSeries σY K) * C y⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hy0, map_one]
    rw [hwy, map_mul, rescaleFlow_eq_C u' hαu, hT, map_mul C]
    linear_combination (-(C u * rescaleFlow u' α₀ y)) * hyy
  have hW : C (w i)⁻¹ * rescaleFlow u' α₀ (w i) * S = 1 := by
    have hww : (C (w i)⁻¹ : MvPowerSeries σY K) * C (w i) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hw0, map_one]
    rw [hαw]
    linear_combination (T * S) * hww + hTS
  have hinv : (rescaleFlow u' α₀ (w i))⁻¹ = C (w i)⁻¹ * S :=
    (MvPowerSeries.inv_eq_iff_mul_eq_one (by rw [constantCoeff_rescaleFlow u' hα₀0]; exact hw0)).2
      (by linear_combination hW)
  -- the numerator `N`, read with coefficients in `K[[X]]`
  set N₀ : MvPowerSeries σY (MvPowerSeries σX K) :=
    map (rescaleFlow u q : K →+* MvPowerSeries σX K) (rescaleFlow u' α₀ (x i)) -
      map (C : K →+* MvPowerSeries σX K) (rescaleFlow u' α₀ (x i)) -
        C (X i) * map (C : K →+* MvPowerSeries σX K) (rescaleFlow u' α₀ (w i)) with hN₀
  have E1 : sumFlatten (C (C (w i)⁻¹) * N₀) = C (w i)⁻¹ *
      (doubleExpand (rescaleFlow u' α₀) (rescaleFlow u q) (x i) -
        rename (Function.Embedding.inl : σY ↪ σY ⊕ σX) (rescaleFlow u' α₀ (x i)) -
          X (Sum.inr i) * rename (Function.Embedding.inl : σY ↪ σY ⊕ σX) (rescaleFlow u' α₀ (w i))) := by
    rw [hN₀, map_mul, map_sub, map_sub, map_mul, sumFlatten_C_C, sumFlatten_map_C_eq_rename,
      sumFlatten_map_C_eq_rename, sumFlatten_C_eq_rename, rename_X]
    rfl
  have E2 : C (w i)⁻¹ * rename (Function.Embedding.inl : σY ↪ σY ⊕ σX) (rescaleFlow u' α₀ (w i)) *
      rename (Function.Embedding.inl : σY ↪ σY ⊕ σX) S = 1 := by
    have := congrArg (rename (Function.Embedding.inl : σY ↪ σY ⊕ σX)) hW
    rwa [map_mul, map_mul, rename_C, map_one] at this
  have key : commuteSubst (rescaleFlow u q) (rescaleFlow u' α₀) x w i - X (Sum.inr i) =
      sumFlatten (C (C (w i)⁻¹) * N₀) * rename (Function.Embedding.inl : σY ↪ σY ⊕ σX) S := by
    rw [E1, commuteSubst, hinv, map_mul, rename_C]
    linear_combination X (Sum.inr i) * E2
  rw [key, mul_comm]
  refine coeff_mul_mem_maxSet (fun d => ?_) (fun d => ?_) d
  · obtain ⟨⟨a, e⟩, rfl⟩ := (sumSplit σY σX).symm.surjective d
    rw [coeff_rename_inl]
    split_ifs
    exacts [hSz' a, z.toSubring.zero_mem]
  obtain ⟨⟨a, e⟩, rfl⟩ := (sumSplit σY σX).symm.surjective d
  have hN : coeff e (coeff a N₀) = coeff e (rescaleFlow u q (coeff a (rescaleFlow u' α₀ (x i)))) -
      (if e = 0 then coeff a (rescaleFlow u' α₀ (x i)) else 0) -
        (if e = Finsupp.single i 1 then coeff a (rescaleFlow u' α₀ (w i)) else 0) := by
    simp only [hN₀, map_sub, coeff_map, coeff_C_mul, coeff_C, RingHom.coe_coe]
    rw [mul_comm, coeff_C_mul, coeff_X]
    split_ifs <;> simp
  rw [coeff_sumFlatten, AddEquiv.apply_symm_apply, coeff_C_mul, coeff_C_mul, hN]
  by_cases he : e = 0
  · rw [he, ite_eq_left rfl, ite_eq_right (Finsupp.single_ne_zero.2 one_ne_zero).symm,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_rescaleFlow u hq0, sub_self, sub_zero,
      mul_zero]
    exact zero_mem_maxSet z
  rw [ite_eq_right he, sub_zero, coeff_rescaleFlow, coeff_rescaleFlow u' α₀ (w i), coeff_rescaleFlow]
  by_cases ha : a = 0
  · have hqe : coeff e (q (x i)) = if e = Finsupp.single i 1 then y else 0 := by
      rw [hqx, hy_def]
      split_ifs <;> simp_all [mul_add, coeff_C_mul, coeff_C, coeff_X]
    rw [ha, map_zero, pow_zero, one_mul, one_mul, coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply, hα₀0, hα₀0, hqe]
    split_ifs with hei
    · rw [hei, Finsupp.degree_single, pow_one, hwy, sub_self, mul_zero]
      exact zero_mem_maxSet z
    · rw [mul_zero, sub_zero, mul_zero]
      exact zero_mem_maxSet z
  have hq : coeff e (q (u' ^ a.degree * coeff a (α₀ (x i)))) =
      u' ^ a.degree * coeff e (q (coeff a (α₀ (x i)))) := by
    rw [map_mul, map_pow, hqu', ← map_pow, coeff_C_mul]
  have hαw₀ : coeff a (α₀ (w i)) = u * coeff a (α₀ y) := by
    rw [hwy, map_mul, hαu, coeff_C_mul]
  rw [hq, hαw₀, mul_sub]
  refine sub_mem_maxSet ?_ ?_
  · rw [hwy, mul_comm, ← div_eq_mul_inv]
    exact hT1 a ha e he
  · split_ifs
    · have e' : (w i)⁻¹ * (u' ^ a.degree * (u * coeff a (α₀ y))) =
          u' ^ a.degree * coeff a (α₀ y) / y := by
        rw [hwy]; field_simp
      rw [e']
      exact hT2 a ha
    · rw [mul_zero]
      exact zero_mem_maxSet z

variable {φ : K →ₐ[k] MvPowerSeries σX K} {α : K →ₐ[k] MvPowerSeries σY K}

/-- If the double expansion of `α` then `φ` is that of `φ` then `α` with the two blocks of variables swapped, then `g_i = X_i`. -/
theorem commuteSubst_eq_X_of_commute (hα0 : ∀ f, constantCoeff (α f) = f) (x w : σX → K)
    (hw : ∀ i, w i ≠ 0) (hφx : ∀ i, φ (x i) = C (x i) + C (w i) * X i)
    (hcomm : ∀ f, doubleExpand α φ f =
      rename (Equiv.sumComm σX σY).toEmbedding (doubleExpand φ α f)) (i : σX) :
    commuteSubst φ α x w i = X (Sum.inr i) := by
  have hr : ∀ F : MvPowerSeries σY K, rename (Equiv.sumComm σX σY).toEmbedding
      (rename (Function.Embedding.inr : σY ↪ σX ⊕ σY) F) =
        rename (Function.Embedding.inl : σY ↪ σY ⊕ σX) F := fun F => by
    rw [rename_rename]
    rfl
  have hV : rename (Function.Embedding.inl : σY ↪ σY ⊕ σX) (α (w i)) *
      rename (Function.Embedding.inl : σY ↪ σY ⊕ σX) (α (w i))⁻¹ = 1 := by
    rw [← map_mul, MvPowerSeries.mul_inv_cancel _ (by rw [hα0]; exact hw i), map_one]
  rw [commuteSubst, hcomm, doubleExpand_apply, hφx, map_add, map_mul, extendCoeffwise_C_eq_rename,
    extendCoeffwise_C_eq_rename, extendCoeffwise_X, map_add, map_mul, RingHom.coe_coe, hr, hr,
    rename_X]
  change (_ + _ * X (Sum.inr i) - _) * _ = _
  linear_combination X (Sum.inr i) * hV

end Hartogs

end Singularity
