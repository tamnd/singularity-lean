/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5ValueAscent
import Singularity.Valuation.T5Perturb

/-!
# M goes up along a value-transcendental family, for Target T5

This file is a step to Target T5 of the milestone S13 (issue #678). It proves Theorem 9.84.1, part 2, of the handbook (Volume 9) for a family `y = (y_1, ..., y_r)` of value-transcendental elements, by induction on `r` from the case of one element (`Singularity.T5ValueAscent.hasPropertyM_of_isValueTranscendental`). It also proves the part of Theorem 9.84.1, part 1, on the value group: each value of `K(y)^×` is `v(a) ∏ v(y_j)^{n_j}` with `a ∈ K^×` and `n ∈ ℤ^r`, and `n` is unique.

The values are in multiplicative notation: a larger additive value is a smaller multiplicative value.

## Main definitions

* `IsValueTranscendentalFamily`: the family `y` is value-transcendental over `K`. Each `y_j` is not zero, and if `∏ v(y_j)^{c_j}` is the value of a nonzero element of `K` for `c ∈ ℤ^r`, then `c = 0`.

## Main results

* `isValueTranscendentalFamily_iff`: the definition is the condition of the handbook. The values `w_j = ν(y_j)` are linearly independent over `ℚ` modulo `ℚΓ_K`: if a positive power of `∏ v(y_j)^{c_j}` is the value of a nonzero element of `K`, then `c = 0`.
* `IsValueTranscendentalFamily.isValueTranscendental_zero` and `IsValueTranscendentalFamily.tail`: the hypotheses pass to the steps of the induction. The element `y_0` is value-transcendental over `K`, and the family `(y_1, ..., y_r)` is value-transcendental over `K(y_0)`.
* `exists_valuation_eq_prod` and `eq_of_valuation_mul_prod_eq`: Theorem 9.84.1, part 1, on the value group. Each value of `K(y)^×` is `v(a) ∏ v(y_j)^{n_j}`, and `n` is unique.
* `hasPropertyM_comap_adjoin_simple`: the step of the induction. Let `K` be an intermediate field of `F/k`, and let `y` be value-transcendental over `K`. If M(`K`) holds, then M(`K(y)`) holds. The fields have the restrictions of `V`.
* `hasPropertyM_comap_adjoin_family`: M(`K`) gives M(`K(y)`) for a value-transcendental family `y`.
* `hasPropertyM_of_isValueTranscendentalFamily`: Theorem 9.84.1, part 2. Let the residue field of `V` be `k`, and let `F = K(y_1, ..., y_r)` with `y` value-transcendental over `K`. If M(`K`) holds, then M(`F`) holds.

## The proof

The induction takes `K_0 = K` and `K_{j+1} = K_j(y_j)`. The step from `K_j` to `K_{j+1}` is the case of one element, applied to the field `K_{j+1}` with the restriction of `V`. The hypotheses pass to this field.

* The residue field of the restriction of `V` to an intermediate field is `k`: if `v(z) ≤ 1`, then `v(z - c) < 1` for some `c ∈ k`, and `z - c` lies in the intermediate field.
* The value of an element of `K_{j+1}` is its value in `F`. So `y_j` is value-transcendental over `K_j` inside `K_{j+1}`.
* The element `y_0` is value-transcendental over `K`: take `c = (n, 0, ..., 0)`. The family `(y_1, ..., y_r)` is value-transcendental over `K(y_0)`: each value of `K(y_0)^×` is `v(a) v(y_0)^n` with `a ∈ K^×` (Theorem 9.84.1, part 1, for one element, `Singularity.T5MAscent.exists_valuation_eq_of_mem_adjoin`), so a relation `v(b) = ∏_{j ≥ 1} v(y_j)^{c_j}` with `b ∈ K(y_0)^×` gives the relation `v(a) = v(y_0)^{-n} ∏_{j ≥ 1} v(y_j)^{c_j}` over `K`.
* M is invariant under a valued `k`-isomorphism (`Singularity.T5Perturb.hasPropertyM_of_algEquiv`). This moves M between the field `K_j` inside `F` and the same field inside `K_{j+1}`, and between `F` and the intermediate field `⊤`.

The proof needs none of the hypotheses of the handbook on `k`, on the rank of `V` or on the finite generation of `F`. It needs only that the residue field of `V` is `k`.

## What is not proved

* Theorem 9.84.1, part 1: the algebraic independence of `y` over `K` is not stated for the family. Each `y_j` is transcendental over `K(y_0, ..., y_{j-1})` (`Singularity.T5MAscent.transcendental` with `IsValueTranscendentalFamily.tail`). The statements on the transcendence degree and the class `𝒞(n + r, k)` are not in Lean.
* Theorem 9.84.1, part 3 (MG with full good rings). The property MG of Definition 11.31.1 and Lemma 11.31.3 are not in Lean for a general corank. Lemma 11.31.3 is in Lean only for corank 2 and `A = k`: it is the named statement `Singularity.T5KindOne.FullGoodRingOfPropertyM`, and it is proved (`Singularity.T5FullGoodRing.fullGoodRingOfPropertyM`).

## References

* The handbook, Volume 9, Section 9.84 (Theorem 9.84.1) and Lemma 6.16.1.
-/

open Polynomial IntermediateField

namespace Singularity

namespace T5ValueAscentFamily

open T5MAscent T5ValueAscent

universe u

/-! ### Value-transcendental families -/

section Family

variable {K L Γ₀ : Type*} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation L Γ₀)

variable (K) in
/-- **A value-transcendental family** (Volume 9, Section 9.84 of the handbook, the hypothesis of Theorem 9.84.1). Each `y_j` is not zero, and if `∏ v(y_j)^{c_j}` is the value of a nonzero element of `K` for some `c ∈ ℤ^r`, then `c = 0`. In additive notation, `c · w ∈ Γ_K` gives `c = 0`, with `w_j = ν(y_j)`. By `isValueTranscendentalFamily_iff`, this is the condition `c · w ∈ ℚΓ_K ⇒ c = 0` of the handbook. -/
def IsValueTranscendentalFamily {r : ℕ} (y : Fin r → L) : Prop :=
  (∀ j, y j ≠ 0) ∧ ∀ c : Fin r → ℤ, ∀ a : K, a ≠ 0 →
    v (algebraMap K L a) = ∏ j, v (y j) ^ c j → c = 0

variable {v}

/-- **The rational form of the definition** (Volume 9, Section 9.84 of the handbook). The family `y` is value-transcendental over `K` if and only if each `y_j` is not zero and the values `w_j = ν(y_j)` are linearly independent over `ℚ` modulo `ℚΓ_K`: if a positive power of `∏ v(y_j)^{c_j}` is the value of a nonzero element of `K`, then `c = 0`. -/
theorem isValueTranscendentalFamily_iff {r : ℕ} {y : Fin r → L} :
    IsValueTranscendentalFamily K v y ↔ (∀ j, y j ≠ 0) ∧ ∀ c : Fin r → ℤ, ∀ N : ℕ, 0 < N →
      ∀ a : K, a ≠ 0 → v (algebraMap K L a) = (∏ j, v (y j) ^ c j) ^ N → c = 0 := by
  refine ⟨fun ⟨h0, h⟩ => ⟨h0, fun c N hN a ha hva => ?_⟩, fun ⟨h0, h⟩ =>
    ⟨h0, fun c a ha hva => h c 1 one_pos a ha (by rw [pow_one]; exact hva)⟩⟩
  have hNc : (N : ℤ) • c = 0 := by
    refine h _ a ha ?_
    rw [hva, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul, zpow_natCast]
  funext j
  have := congrFun hNc j
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at this
  rcases this with h1 | h1
  · omega
  · exact h1

/-- **The first element of the family** is value-transcendental over `K`. -/
theorem IsValueTranscendentalFamily.isValueTranscendental_zero {r : ℕ} {y : Fin (r + 1) → L}
    (hy : IsValueTranscendentalFamily K v y) : IsValueTranscendental K v (y 0) := by
  classical
  refine ⟨hy.1 0, fun n hn a ha h => ?_⟩
  have hc := hy.2 (Pi.single 0 (n : ℤ)) a ha (by
    rw [h, Fintype.prod_eq_single 0 fun j hj => by rw [Pi.single_eq_of_ne hj, zpow_zero]]
    rw [Pi.single_eq_same, zpow_natCast])
  have := congrFun hc 0
  rw [Pi.single_eq_same, Pi.zero_apply] at this
  omega

end Family

/-! ### The value group of `K(y)` -/

section ValueGroup

variable {k F Γ₀ : Type*} [Field k] [Field F] [Algebra k F] [LinearOrderedCommGroupWithZero Γ₀]
  {v : Valuation F Γ₀}

/-- **The tail of the family** is value-transcendental over `K(y_0)` (the step of the induction in Theorem 9.84.1). Each value of `K(y_0)^×` is `v(a) v(y_0)^n` with `a ∈ K^×`, so a relation over `K(y_0)` gives a relation over `K`. -/
theorem IsValueTranscendentalFamily.tail {K : IntermediateField k F} {r : ℕ}
    {y : Fin (r + 1) → F} (hy : IsValueTranscendentalFamily K v y) :
    IsValueTranscendentalFamily (adjoin k ((K : Set F) ∪ {y 0})) v (fun j => y j.succ) := by
  refine ⟨fun j => hy.1 j.succ, fun c b hb hvb => ?_⟩
  have hbmem : ((b : F)) ∈ adjoin K {y 0} := by
    rw [← IntermediateField.mem_restrictScalars k, restrictScalars_adjoin]
    exact b.2
  obtain ⟨a, ha, n, hva⟩ := exists_valuation_eq_of_mem_adjoin hy.isValueTranscendental_zero hbmem
    (by exact_mod_cast hb)
  have hy0 : v (y 0) ≠ 0 := (Valuation.ne_zero_iff v).2 (hy.1 0)
  have hc := hy.2 (Fin.cons (-n) c) a ha (by
    rw [Fin.prod_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    have hb' : v (algebraMap (adjoin k ((K : Set F) ∪ {y 0})) F b) = v (b : F) := rfl
    rw [← hvb, hb', hva, zpow_neg, mul_comm (v (algebraMap K F a)), ← mul_assoc,
      inv_mul_cancel₀ (zpow_ne_zero n hy0), one_mul])
  funext j
  have := congrFun hc j.succ
  rwa [Fin.cons_succ] at this

/-- **The value group of `K(y)`** (Volume 9, Theorem 9.84.1, part 1, of the handbook). Let `y` be value-transcendental over `K`. Each nonzero `z ∈ K(y)` has the value `v(a) ∏ v(y_j)^{n_j}` with `a ∈ K^×` and `n ∈ ℤ^r`. -/
theorem exists_valuation_eq_prod : ∀ {r : ℕ} {K : IntermediateField k F} {y : Fin r → F},
    IsValueTranscendentalFamily K v y → ∀ {z : F}, z ∈ adjoin k ((K : Set F) ∪ Set.range y) →
      z ≠ 0 → ∃ a : K, a ≠ 0 ∧ ∃ n : Fin r → ℤ, v z = v (algebraMap K F a) * ∏ j, v (y j) ^ n j
  | 0, K, y, _, z, hz, hz0 => by
    rw [Set.range_eq_empty, Set.union_empty, adjoin_self] at hz
    exact ⟨⟨z, hz⟩, fun h => hz0 (congrArg Subtype.val h), 0, by
      rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]; rfl⟩
  | r + 1, K, y, hy, z, hz, hz0 => by
    have hz' : z ∈ adjoin k ((adjoin k ((K : Set F) ∪ {y 0}) : Set F) ∪
        Set.range fun j : Fin r => y j.succ) := by
      refine adjoin_le_iff.2 ?_ hz
      rintro w (hw | ⟨i, rfl⟩)
      · exact subset_adjoin _ _ (Or.inl (subset_adjoin _ _ (Or.inl hw)))
      · refine Fin.cases ?_ (fun j => ?_) i
        · exact subset_adjoin _ _ (Or.inl (subset_adjoin _ _ (Or.inr rfl)))
        · exact subset_adjoin _ _ (Or.inr ⟨j, rfl⟩)
    obtain ⟨b, hb, n, hvz⟩ := exists_valuation_eq_prod hy.tail hz' hz0
    have hbmem : ((b : F)) ∈ adjoin K {y 0} := by
      rw [← IntermediateField.mem_restrictScalars k, restrictScalars_adjoin]
      exact b.2
    obtain ⟨a, ha, m, hva⟩ := exists_valuation_eq_of_mem_adjoin hy.isValueTranscendental_zero
      hbmem (by exact_mod_cast hb)
    refine ⟨a, ha, Fin.cons m n, ?_⟩
    rw [hvz, Fin.prod_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    have hb' : v (algebraMap (adjoin k ((K : Set F) ∪ {y 0})) F b) = v (b : F) := rfl
    rw [hb', hva, mul_assoc]

/-- **The sum `Γ_K ⊕ ⊕_j ℤ w_j` is direct** (Volume 9, Theorem 9.84.1, part 1, of the handbook). If `a, b ∈ K^×` and `v(a) ∏ v(y_j)^{n_j} = v(b) ∏ v(y_j)^{n'_j}`, then `n = n'`. -/
theorem eq_of_valuation_mul_prod_eq {K : IntermediateField k F} {r : ℕ} {y : Fin r → F}
    (hy : IsValueTranscendentalFamily K v y) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    {n n' : Fin r → ℤ}
    (h : v (algebraMap K F a) * ∏ j, v (y j) ^ n j = v (algebraMap K F b) * ∏ j, v (y j) ^ n' j) :
    n = n' := by
  have hy0 : ∀ j, v (y j) ≠ 0 := fun j => (Valuation.ne_zero_iff v).2 (hy.1 j)
  have hb' : v (algebraMap K F b) ≠ 0 := valuation_algebraMap_ne_zero hb
  have hP : ∏ j, v (y j) ^ n j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hy0 j)
  have hc := hy.2 (n' - n) (a / b) (div_ne_zero ha hb) (by
    rw [map_div₀, map_div₀]
    rw [div_eq_iff hb']
    have : ∏ j, v (y j) ^ (n' - n) j = (∏ j, v (y j) ^ n' j) / ∏ j, v (y j) ^ n j := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Pi.sub_apply, zpow_sub₀ (hy0 j)]
    rw [this, div_mul_eq_mul_div, eq_div_iff hP, mul_comm _ (v (algebraMap K F b)), h])
  rw [sub_eq_zero] at hc
  exact hc.symm

end ValueGroup

/-! ### Values in an intermediate field -/

section Comap

variable {F : Type*} [Field F] {V : ValuationSubring F} {K : Type*} [Field K]

/-- **Equal values in a subfield.** For a field map `f : K → F`, two elements of `K` have the same value for the restriction of `V` if and only if their images have the same value. -/
theorem valuation_comap_eq_iff (f : K →+* F) (a b : K) :
    (V.comap f).valuation a = (V.comap f).valuation b ↔ V.valuation (f a) = V.valuation (f b) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp only [map_zero, Valuation.zero_iff, _root_.map_eq_zero_iff f f.injective]
  have hfb : f b ≠ 0 := (_root_.map_ne_zero f).mpr hb
  rw [← div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 hb), ← map_div₀,
    valuation_comap_eq_one_iff, map_div₀ f, map_div₀,
    div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 hfb)]

end Comap

/-! ### Theorem 9.84.1, part 2 -/

section Ascent

variable {k F : Type u} [Field k] [Field F] [Algebra k F] {V : ValuationSubring F}

/-- The field `K` inside the intermediate field `L ⊇ K`, as a field isomorphic to `K`. -/
def comapEquiv {K L : IntermediateField k F} (hKL : K ≤ L) : K ≃ₐ[k] K.comap L.val where
  toFun x := ⟨⟨x, hKL x.2⟩, x.2⟩
  invFun x := ⟨(x : L), x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- **The value of a polynomial in the subfield.** Let `K ≤ L` and `y ∈ L`. The value in `F` of `P(y)`, computed in `L` with the coefficients moved to `K` inside `L`, is `P(y)`. -/
theorem coe_aeval_map_comapEquiv {K L : IntermediateField k F} (hKL : K ≤ L) {y : F} (hyL : y ∈ L)
    (P : K[X]) :
    ((aeval (⟨y, hyL⟩ : L) (P.map ((comapEquiv hKL : K ≃ₐ[k] K.comap L.val) : K →+* K.comap L.val)) :
      L) : F) = aeval y P := by
  rw [aeval_def, aeval_def]
  change L.val.toRingHom _ = _
  rw [Polynomial.hom_eval₂, Polynomial.eval₂_map]
  rfl

/-- **The step of the induction** (Volume 9, Theorem 9.84.1, part 2, of the handbook, for one element, inside `F`). Let the residue field of `V` be `k`, let `K` be an intermediate field of `F/k`, and let `y` be value-transcendental over `K`. If M(`K`) holds, then M(`K(y)`) holds. The fields have the restrictions of `V`. -/
theorem hasPropertyM_comap_adjoin_simple (hk : ∀ c : k, algebraMap k F c ∈ V)
    (hres : ∀ y ∈ V, ∃ c : k, V.valuation (y - algebraMap k F c) < 1)
    {K : IntermediateField k F} {y : F} (hy : IsValueTranscendental K V.valuation y)
    (hM : HasPropertyM k (V.comap (algebraMap K F))) :
    HasPropertyM k (V.comap (algebraMap (adjoin k ((K : Set F) ∪ {y})) F)) := by
  set L := adjoin k ((K : Set F) ∪ {y}) with hL
  have hKL : K ≤ L := fun x hx => subset_adjoin _ _ (Or.inl hx)
  have hyL : y ∈ L := subset_adjoin _ _ (Or.inr rfl)
  set e := comapEquiv hKL with he
  set V' := V.comap (algebraMap L F) with hV'
  set y' : L := ⟨y, hyL⟩ with hy'
  refine hasPropertyM_of_isValueTranscendental (K := K.comap L.val) (y := y') ?_ ?_ ?_ ?_ ?_
  · intro c
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hk c
  · intro z hz
    obtain ⟨c, hc⟩ := hres (z : F) hz
    refine ⟨c, ?_⟩
    rw [valuation_comap_lt_one_iff, map_sub, ← IsScalarTower.algebraMap_apply]
    exact hc
  · refine ⟨fun h => hy.1 (congrArg Subtype.val h), fun n hn a ha h => ?_⟩
    rw [← map_pow, valuation_comap_eq_iff, map_pow, map_pow] at h
    refine hy.2 n hn (e.symm a) (fun h0 => ha ?_) h
    rw [← e.apply_symm_apply a, h0, map_zero]
  · rw [eq_top_iff]
    intro z _
    have hz : (z : F) ∈ adjoin K {y} := by
      rw [← IntermediateField.mem_restrictScalars k, restrictScalars_adjoin]
      exact z.2
    obtain ⟨P, Q, hPQ⟩ := (mem_adjoin_simple_iff K _).1 hz
    refine (mem_adjoin_simple_iff _ _).2 ⟨P.map (e : K →+* K.comap L.val),
      Q.map (e : K →+* K.comap L.val), Subtype.ext ?_⟩
    rw [hPQ, IntermediateField.coe_div, coe_aeval_map_comapEquiv, coe_aeval_map_comapEquiv]
  · exact T5Perturb.hasPropertyM_of_algEquiv e (fun _ => Iff.rfl) hM

/-- The field `K(y_0)(y_1, ..., y_r)` is `K(y_0, ..., y_r)`. -/
theorem adjoin_tail_eq {K : IntermediateField k F} {r : ℕ} (y : Fin (r + 1) → F) :
    adjoin k ((adjoin k ((K : Set F) ∪ {y 0}) : Set F) ∪ Set.range fun j : Fin r => y j.succ) =
      adjoin k ((K : Set F) ∪ Set.range y) := by
  refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin_le_iff.2 ?_)
  · rintro w (hw | ⟨j, rfl⟩)
    · refine adjoin_le_iff.2 ?_ hw
      rintro u (hu | rfl)
      · exact subset_adjoin _ _ (Or.inl hu)
      · exact subset_adjoin _ _ (Or.inr ⟨0, rfl⟩)
    · exact subset_adjoin _ _ (Or.inr ⟨j.succ, rfl⟩)
  · rintro w (hw | ⟨i, rfl⟩)
    · exact subset_adjoin _ _ (Or.inl (subset_adjoin _ _ (Or.inl hw)))
    · refine Fin.cases ?_ (fun j => ?_) i
      · exact subset_adjoin _ _ (Or.inl (subset_adjoin _ _ (Or.inr rfl)))
      · exact subset_adjoin _ _ (Or.inr ⟨j, rfl⟩)

/-- **M goes up along a value-transcendental family, inside `F`** (Volume 9, Theorem 9.84.1, part 2, of the handbook). Let the residue field of `V` be `k`, let `K` be an intermediate field of `F/k`, and let `y = (y_0, ..., y_{r-1})` be value-transcendental over `K`. If M(`K`) holds, then M(`K(y)`) holds. The proof is an induction on `r`. -/
theorem hasPropertyM_comap_adjoin_family (hk : ∀ c : k, algebraMap k F c ∈ V)
    (hres : ∀ y ∈ V, ∃ c : k, V.valuation (y - algebraMap k F c) < 1) :
    ∀ {r : ℕ} {K : IntermediateField k F} {y : Fin r → F},
      IsValueTranscendentalFamily K V.valuation y → HasPropertyM k (V.comap (algebraMap K F)) →
      HasPropertyM k (V.comap (algebraMap (adjoin k ((K : Set F) ∪ Set.range y)) F))
  | 0, K, y, _, hM => by
    have h : adjoin k ((K : Set F) ∪ Set.range y) = K := by
      rw [Set.range_eq_empty, Set.union_empty, adjoin_self]
    rw [h]
    exact hM
  | r + 1, K, y, hy, hM => by
    have hM1 := hasPropertyM_comap_adjoin_simple hk hres hy.isValueTranscendental_zero hM
    have := hasPropertyM_comap_adjoin_family hk hres hy.tail hM1
    rwa [adjoin_tail_eq] at this

/-- **M goes up along a value-transcendental family** (Volume 9, Theorem 9.84.1, part 2, of the handbook). Let the residue field of `V` be `k`, and let `F = K(y_0, ..., y_{r-1})` with `y` value-transcendental over `K`. If M(`K`) holds, then M(`F`) holds. This form does not need the hypotheses of the handbook on `k`, on the rank of `V`, on the finite generation of `F` or on the valuation of `K`. -/
theorem hasPropertyM_of_isValueTranscendentalFamily (hk : ∀ c : k, algebraMap k F c ∈ V)
    (hres : ∀ y ∈ V, ∃ c : k, V.valuation (y - algebraMap k F c) < 1)
    {K : IntermediateField k F} {r : ℕ} {y : Fin r → F}
    (hy : IsValueTranscendentalFamily K V.valuation y) (htop : adjoin K (Set.range y) = ⊤)
    (hM : HasPropertyM k (V.comap (algebraMap K F))) : HasPropertyM k V := by
  have h := hasPropertyM_comap_adjoin_family hk hres hy hM
  have htop' : adjoin k ((K : Set F) ∪ Set.range y) = ⊤ := by
    rw [← restrictScalars_adjoin, htop, restrictScalars_top]
  rw [htop'] at h
  exact T5Perturb.hasPropertyM_of_algEquiv IntermediateField.topEquiv (fun _ => Iff.rfl) h

end Ascent

end T5ValueAscentFamily

end Singularity
