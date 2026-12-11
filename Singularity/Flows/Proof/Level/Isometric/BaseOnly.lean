/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.SupField

/-!
# Substitutions that involve only the base variables

This file is a lemma for part (c) of step F26-8 of item F26 of the plan for Statement F (issue #1434), the step `Singularity.Model.TaylorDataAutomorphismLift` (paragraph *The inputs at one level.* of the subsection "The descent on levels" of Section 19.3). Let `f` be a family of `j` series in the `j` base variables whose linear part is an invertible matrix, and let `ρ` be a family of `j` series in all `n` variables without constant terms. If every `f_b ∘ ρ` involves only the base variables, then so does every `ρ_m`.

## Main results

* `Singularity.Model.exists_eq_single_of_degree_eq_one`: an exponent of degree `1` is a single variable.
* `Singularity.Model.eq_of_subst_eq_of_isUnit`: substitution into a family with invertible linear part is injective on families without constant terms.
* `Singularity.Model.extendVars_frameCoeff_of_subst`: if `f ∘ ρ` involves only the base variables, then each `ρ_m` is its part `frameCoeff hj (ρ m) 0` in the base variables.

## Proof

Injectivity. Let `ρ` and `ρ'` have no constant terms and `f ∘ ρ = f ∘ ρ'`. By induction on `N` every difference `ρ_m - ρ'_m` has order at least `N`. Suppose this holds for `N`. For an exponent `d` of degree at least `2`, writing `ρ^d - ρ'^d` as a telescoping sum shows that it has order at least `N + 1`. So at an exponent `e` of degree `N` the coefficient of `f_b ∘ ρ - f_b ∘ ρ'` is `∑_m L_bm (ρ_m - ρ'_m)_e`, where `L` is the linear part of `f`. It vanishes, and `L` is invertible, so every `(ρ_m - ρ'_m)_e` vanishes.

Base variables. Let `κ` set the fibre variables to `0`. It is a substitution, so it commutes with substitution into `f`, and it is a left inverse of `extendVars hj`. Hence `ρ' = extendVars hj (κ ∘ ρ)` has `f ∘ ρ' = extendVars hj (κ (f ∘ ρ)) = f ∘ ρ`, and injectivity gives `ρ = ρ'`. Taking the part in the base variables, `κ (ρ m) = frameCoeff hj (ρ m) 0`.
-/

open MvPowerSeries

open scoped Matrix

noncomputable section

namespace Singularity

namespace Model

section Inverse

variable {τ R : Type*} [CommRing R]

/-- An exponent of degree `1` is a single variable. -/
theorem exists_eq_single_of_degree_eq_one {σ : Type*} {d : σ →₀ ℕ} (hd : d.degree = 1) :
    ∃ m, d = Finsupp.single m 1 := by
  classical
  have h0 : d ≠ 0 := by
    rintro rfl
    simp at hd
  obtain ⟨m, hm⟩ := Finsupp.ne_iff.1 h0
  have hle : d m ≤ 1 := hd ▸ Finsupp.le_degree m d
  have h1 : d m = 1 := by
    rw [Finsupp.coe_zero, Pi.zero_apply] at hm
    omega
  refine ⟨m, ?_⟩
  have hs : Finsupp.single m 1 ≤ d := by
    intro i
    rw [Finsupp.single_apply]
    split_ifs with h
    · subst h
      omega
    · exact Nat.zero_le _
  have hdeg : (d - Finsupp.single m 1).degree = 0 := by
    have := map_add Finsupp.degree (d - Finsupp.single m 1) (Finsupp.single m 1)
    rw [tsub_add_cancel_of_le hs, hd, Finsupp.degree_single] at this
    omega
  rw [Finsupp.degree_eq_zero_iff, tsub_eq_zero_iff_le] at hdeg
  exact le_antisymm hdeg hs

/-- The order of `a b - a' b'` from the orders of `a - a'` and `b - b'`. -/
private theorem le_order_mul_sub_add_one {a a' b b' : MvPowerSeries τ R} {N p q : ℕ∞}
    (ha : N + p ≤ (a - a').order + 1) (ha' : p ≤ a'.order) (hb : N + q ≤ (b - b').order + 1)
    (hb' : q ≤ b.order) : N + (p + q) ≤ (a * b - a' * b').order + 1 := by
  have e : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
  have h1 : N + (p + q) ≤ (a - a').order + b.order + 1 :=
    calc N + (p + q) = (N + p) + q := (add_assoc _ _ _).symm
      _ ≤ ((a - a').order + 1) + b.order := add_le_add ha hb'
      _ = (a - a').order + b.order + 1 := add_right_comm _ _ _
  have h2 : N + (p + q) ≤ a'.order + (b - b').order + 1 :=
    calc N + (p + q) = p + (N + q) := add_left_comm _ _ _
      _ ≤ a'.order + ((b - b').order + 1) := add_le_add ha' hb
      _ = a'.order + (b - b').order + 1 := (add_assoc _ _ _).symm
  rw [e]
  calc N + (p + q) ≤ min ((a - a').order + b.order) (a'.order + (b - b').order) + 1 := by
        rw [← min_add_add_right]
        exact le_min h1 h2
    _ ≤ ((a - a') * b + a' * (b - b')).order + 1 := by
        gcongr
        exact (min_le_min le_order_mul le_order_mul).trans min_order_le_add

/-- The order of `x^k - y^k` for series without constant terms. -/
private theorem le_order_pow_sub_add_one {x y : MvPowerSeries τ R} {N : ℕ∞}
    (hx : constantCoeff x = 0) (hy : constantCoeff y = 0) (hxy : N ≤ (x - y).order) (k : ℕ) :
    N + k ≤ (x ^ k - y ^ k).order + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ]
    exact le_order_mul_sub_add_one ih (le_order_pow_of_constantCoeff_eq_zero k hy)
      (by gcongr) (one_le_order_iff_constCoeff_eq_zero.2 hx)

/-- The order of `∏ x_i^(k_i) - ∏ y_i^(k_i)` for series without constant terms. -/
private theorem le_order_prod_sub_add_one {ι : Type*} {x y : ι → MvPowerSeries τ R} {N : ℕ∞}
    (hx : ∀ i, constantCoeff (x i) = 0) (hy : ∀ i, constantCoeff (y i) = 0)
    (hxy : ∀ i, N ≤ (x i - y i).order) (k : ι → ℕ) (s : Finset ι) :
    N + ((∑ i ∈ s, k i : ℕ) : ℕ∞) ≤ (∏ i ∈ s, x i ^ k i - ∏ i ∈ s, y i ^ k i).order + 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi, Nat.cast_add,
      mul_comm (x i ^ k i), mul_comm (y i ^ k i), add_comm (k i : ℕ∞)]
    refine le_order_mul_sub_add_one ih ?_ (le_order_pow_sub_add_one (hx i) (hy i) (hxy i) _)
      (le_order_pow_of_constantCoeff_eq_zero _ (hx i))
    calc ((∑ i ∈ s, k i : ℕ) : ℕ∞) = ∑ i ∈ s, (k i : ℕ∞) := Nat.cast_sum _ _
      _ ≤ ∑ i ∈ s, (y i ^ k i).order :=
          Finset.sum_le_sum fun i _ => le_order_pow_of_constantCoeff_eq_zero _ (hy i)
      _ ≤ _ := le_order_prod _ _

/-- **Substitution into a family with invertible linear part is injective** on families without
constant terms: if `f_b ∘ ρ = f_b ∘ ρ'` for every `b`, then `ρ = ρ'`. -/
theorem eq_of_subst_eq_of_isUnit {σ : Type*} [Fintype σ] [DecidableEq σ]
    (f : σ → MvPowerSeries σ R)
    (hL : IsUnit (Matrix.of fun b m : σ => coeff (Finsupp.single m 1) (f b)))
    {ρ ρ' : σ → MvPowerSeries τ R} (hρ0 : ∀ m, constantCoeff (ρ m) = 0)
    (hρ'0 : ∀ m, constantCoeff (ρ' m) = 0) (h : ∀ b, subst ρ (f b) = subst ρ' (f b)) :
    ρ = ρ' := by
  classical
  have hs : HasSubst ρ := hasSubst_of_constantCoeff_zero hρ0
  have hs' : HasSubst ρ' := hasSubst_of_constantCoeff_zero hρ'0
  have key : ∀ N : ℕ, ∀ m, (N : ℕ∞) ≤ (ρ m - ρ' m).order := by
    intro N
    induction N with
    | zero => intro m; simp
    | succ N ih =>
      have hv : ∀ e : τ →₀ ℕ, e.degree ≤ N → ∀ m, coeff e (ρ m - ρ' m) = 0 := by
        intro e he
        have hvec : (Matrix.of fun b m : σ => coeff (Finsupp.single m 1) (f b)) *ᵥ
            (fun m => coeff e (ρ m - ρ' m)) = 0 := by
          funext b
          have hab : coeff e (subst ρ (f b)) - coeff e (subst ρ' (f b)) = 0 := by
            rw [h b, sub_self]
          rw [coeff_subst hs, coeff_subst hs', ← finsum_sub_distrib (coeff_subst_finite hs _ _)
            (coeff_subst_finite hs' _ _), finsum_eq_sum_of_support_subset (s := Finset.univ.image
              (fun m => Finsupp.single m 1)), Finset.sum_image] at hab
          · simpa [Matrix.mulVec, dotProduct, Finsupp.prod_single_index, mul_sub] using hab
          · intro m _ m' _ hmm
            exact Finsupp.single_left_injective one_ne_zero hmm
          · intro d hd
            rw [Function.mem_support] at hd
            rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
            by_contra hd1
            refine hd ?_
            rcases Nat.lt_or_ge d.degree 2 with hd2 | hd2
            · rcases Nat.lt_or_ge d.degree 1 with hd0 | hd0
              · rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hd0
                subst hd0
                simp
              · obtain ⟨m, rfl⟩ := exists_eq_single_of_degree_eq_one (d := d) (by omega)
                exact absurd ⟨m, rfl⟩ hd1
            · have ho : (N : ℕ∞) + (d.degree : ℕ) ≤
                  ((d.prod fun s e => ρ s ^ e) - d.prod fun s e => ρ' s ^ e).order + 1 :=
                le_order_prod_sub_add_one hρ0 hρ'0 ih d d.support
              have hlt : (e.degree : ℕ∞) <
                  ((d.prod fun s e => ρ s ^ e) - d.prod fun s e => ρ' s ^ e).order := by
                revert ho
                generalize ((d.prod fun s e => ρ s ^ e) - d.prod fun s e => ρ' s ^ e).order = o
                induction o using ENat.recTopCoe with
                | top => intro _; exact ENat.natCast_lt_top _
                | coe o =>
                  intro ho
                  norm_cast at ho ⊢
                  omega
              have hc := coeff_of_lt_order hlt
              rw [map_sub, sub_eq_zero] at hc
              rw [hc, sub_self]
        obtain ⟨u, hu⟩ := hL
        have hw := congrArg (fun v => (↑u⁻¹ : Matrix σ σ R) *ᵥ v) hvec
        simp only [Matrix.mulVec_mulVec, ← hu, Units.inv_mul, Matrix.one_mulVec,
          Matrix.mulVec_zero] at hw
        exact fun m => congrFun hw m
      intro m
      refine nat_le_order fun e he => hv e ?_ m
      exact_mod_cast Nat.lt_succ_iff.1 he
  funext m
  have ht : (ρ m - ρ' m).order = ⊤ :=
    top_le_iff.1 (ENat.forall_natCast_le_iff_le.1 fun a _ => key a m)
  exact sub_eq_zero.1 (order_eq_top_iff.1 ht)

end Inverse

/-- **Substitutions that involve only the base variables.** Let `f` be a family of `j` series in
the `j` base variables with invertible linear part, and let `ρ` be a family of `j` series in all
`n` variables without constant terms. If every `f_b ∘ ρ` involves only the base variables, then
so does every `ρ_m`: it is its part `frameCoeff hj (ρ m) 0` in the base variables. -/
theorem extendVars_frameCoeff_of_subst {P : Type*} [Field P] {n j : ℕ} (hj : j ≤ n)
    (f : Fin j → MvPowerSeries (Fin j) P)
    (hL : IsUnit (Matrix.of fun b m : Fin j => coeff (Finsupp.single m 1) (f b)))
    (ρ : Fin j → MvPowerSeries (Fin n) P) (hρ0 : ∀ m, constantCoeff (ρ m) = 0)
    (hρ : ∀ b, ∃ g : MvPowerSeries (Fin j) P, subst ρ (f b) = extendVars hj g) :
    ∀ m, ρ m = extendVars hj (frameCoeff hj (ρ m) 0) := by
  classical
  set a : Fin n → MvPowerSeries (Fin j) P :=
    fun i => if h : (i : ℕ) < j then X ⟨i, h⟩ else 0 with ha_def
  have ha0 : ∀ i, constantCoeff (a i) = 0 := by
    intro i
    simp only [ha_def]
    split_ifs <;> simp
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  have hX : HasSubst fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) P) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have hκ : ∀ g : MvPowerSeries (Fin j) P, subst a (extendVars hj g) = g := by
    intro g
    rw [extendVars, subst_comp_subst_apply hX ha]
    have e : (fun m : Fin j => subst a (X (Fin.castLE hj m) : MvPowerSeries (Fin n) P)) = X := by
      funext m
      rw [subst_X ha, ha_def]
      simp [m.2]
    rw [e, subst_self]
    rfl
  have hκ0 : ∀ m, constantCoeff (subst a (ρ m)) = 0 :=
    fun m => constantCoeff_subst_eq_zero ha ha0 (hρ0 m)
  have hρ'0 : ∀ m, constantCoeff (extendVars hj (subst a (ρ m))) = 0 :=
    fun m => constantCoeff_subst_eq_zero hX (fun _ => constantCoeff_X _) (hκ0 m)
  have hsub : ∀ b, subst ρ (f b) = subst (fun m => extendVars hj (subst a (ρ m))) (f b) := by
    intro b
    obtain ⟨g, hg⟩ := hρ b
    have h1 : subst (fun m => subst a (ρ m)) (f b) = g := by
      rw [← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hρ0) ha, hg, hκ]
    rw [hg, ← h1, extendVars]
    exact subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hκ0) hX _
  have heq := eq_of_subst_eq_of_isUnit f hL hρ0 hρ'0 hsub
  intro m
  have hm : ρ m = extendVars hj (subst a (ρ m)) := congrFun heq m
  have hfr : frameCoeff hj (ρ m) 0 = subst a (ρ m) := by
    ext J
    conv_lhs => rw [hm]
    rw [coeff_frameCoeff, Finsupp.mapDomain_zero, add_zero, coeff_extendVars]
  rw [hfr]
  exact hm

end Model

end Singularity
