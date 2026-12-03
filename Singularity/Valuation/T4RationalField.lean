/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T4Assembly
import Singularity.Valuation.T1DominanceInputs
import Singularity.Valuation.GroundFieldTrdeg

/-!
# The rational field `k(x, z)` is in the setting of Target T1

This file is a step to Target T4 of the milestone S12 (issue #676), the complete case over the first level (Volume 9, Theorem 3.57.5 and Corollary 3.57.6 of the handbook). It is the box F1 of issue #676, and the bridge for the box F2. It proves that the field `E' = k(x, z)` of the named statement `Singularity.T4Assembly.RationalFieldM` (Volume 9, Theorem 3.47.2 of the handbook) has all the hypotheses of Target T1 with `r = m`. So the statement of Target T1 for the property M gives `RationalFieldM`.

Let `k` be an algebraically closed field, let `V` be a valuation ring of rank one of a field `F` with `k ⊆ V`, let `x ∈ F ^ m` have values that are linearly independent, let `K₀ = k(x)`, let `z ∈ F` be transcendental over `K₀`, and let `E' = k(x, z)` be immediate over `K₀`. Let `V' = V ∩ E'`.

## The proof

1. **The field.** The field `E'` is generated over `k` by the `m + 1` elements `x_1, ..., x_m, z`. So it is a function field over `k`.
2. **The transcendence degree.** The values of `x` are linearly independent, so `x` is algebraically independent over `k` (`Singularity.T1DominanceInputs.algebraicIndependent_of_hasFreeValues`). The element `z` is transcendental over `K₀`. So `(x, z)` is a transcendence basis of `E'` over `k`, and `trdeg_k E' = m + 1`.
3. **The value group** (Volume 9, Lemma 3.55.2 of the handbook). The map `a ↦ v(x ^ a)` from `ℤ ^ m` to the value group of `V'` is injective, because the values of `x` are linearly independent. Each nonzero element of `E'` has the value of an element of `K₀`, because `E'` is immediate over `K₀`, and each nonzero element of `K₀` has the value of a Laurent monomial `x ^ a` (`Singularity.T4PBasis.exists_value_eq_of_mem_adjoin`). So the map is an isomorphism. The value group of `V'` is finitely generated, and its rational rank is `m`.
4. **The rank.** The values of `V'` are values of `V`, and `V` has rank one. So the value group of `V'` is archimedean, and it is not trivial because `m ≥ 1`. Its only convex subgroups are `1` and the group (`Singularity.rankOne_iff_mulArchimedean`). So `dim V' = 1` (`Singularity.ringKrullDim_eq_natCard_convexSubgroup_sub_one`).
5. **The residue field.** Let `y ∈ E'` have `v y = 1`. Then `E'` is immediate over `K₀`, so there is `c ∈ K₀` with `v(y - c) < 1`, and the residue of `c` is in `k` (`Singularity.T4PBasis.exists_sub_algebraMap_lt_one_of_mem_adjoin`). So the residue field of `V'` is `k` (`Singularity.T4PBasis.algebraMap_residueField_surjective_of_forall`).

## Main results

* `Singularity.T4RationalField.isFunctionField`: `k(x, z)` is a function field over `k`.
* `Singularity.T4RationalField.trdeg_eq`: `trdeg_k k(x, z) = m + 1`.
* `Singularity.T4RationalField.valueEquiv`: the value group of `V'` is isomorphic to `ℤ ^ m`.
* `Singularity.T4RationalField.ringKrullDim_comap_eq_one`: `dim V' = 1`.
* `Singularity.T4RationalField.algebraMap_residueField_surjective`: the residue field of `V'` is `k`.
* `Singularity.T4RationalField.hypotheses_of_rationalField`: all the hypotheses of Target T1 hold for `V'` with `r = m`.
* `Singularity.T4RationalField.rationalFieldM_of_propertyM`: the statement of Target T1 for the property M gives `Singularity.T4Assembly.RationalFieldM p`.

## What is not proved

* The file does not prove the property M of Target T1. The theorem `rationalFieldM_of_propertyM` takes it as a hypothesis, written out in the form of `Singularity.PropertyMDefectOneFinitelyGenerated p r` for each `r`, under the hypothesis that `p` is prime. So `RationalFieldM` is not proved here. `Singularity.T1PropertyM.propertyMDefectOneFinitelyGenerated_holds` proves the property M of Target T1, and `Singularity.T4Final.rationalFieldM_holds` uses it to prove `RationalFieldM`.
* The handbook proves Theorem 3.47.2 for each field of Setting RF (Definition 3.46.1), also when the value group of `E'` is not finitely generated. The named statement `RationalFieldM` takes `E'` immediate over `K₀`. Then the value group is `ℤ ^ m`, and Target T1 applies. The file does not treat the other cases of Setting RF.

## References

* Volume 9, Sections 3.46 and 3.47 of the handbook (Definition 3.46.1, Definition 3.47.1 and Theorem 3.47.2).
* Volume 9, Section 3.55 of the handbook (Lemma 3.55.2).
* Volume 9, Section 3.57 of the handbook (Theorem 3.57.5).
* Volume 3, Section 1.2 of the handbook (Corollary 1.2.4 and Lemma 1.2.6).
-/

open IsLocalRing

namespace Singularity

namespace T4RationalField

open T1DescentAssembly

universe u

/-! ### The field `k(x, z)` -/

section Field

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {m : ℕ}

/-- The field `k(x, z)` is the field that the family `(z, x)`, indexed by `Option (Fin m)`, generates over `k`. -/
theorem adjoin_insert_eq_adjoin_range (z : F) (x : Fin m → F) :
    IntermediateField.adjoin k (insert z (Set.range x)) =
      IntermediateField.adjoin k (Set.range fun o : Option (Fin m) => o.elim z x) := by
  rw [Option.range_elim]

/-- **The field `k(x, z)` is a function field.** It is generated over `k` by the `m + 1` elements `x_1, ..., x_m, z`. -/
theorem isFunctionField (z : F) (x : Fin m → F) :
    IsFunctionField k (IntermediateField.adjoin k (insert z (Set.range x))) := by
  rw [adjoin_insert_eq_adjoin_range]
  exact IntermediateField.fg_def.2 ⟨_, Set.finite_range _, adjoin_range_adjoinRangeElem _⟩

variable {V : ValuationSubring F} [Algebra k V] [IsScalarTower k V F] {x : Fin m → F} {z : F}

/-- **The family `(x, z)` is algebraically independent over `k`.** The values of `x` are linearly independent, so `x` is algebraically independent over `k` (`Singularity.T1DominanceInputs.algebraicIndependent_of_hasFreeValues`). The element `z` is transcendental over `k(x)`. -/
theorem algebraicIndependent_option (hx : IsValueIndependent V x)
    (hz : Transcendental (IntermediateField.adjoin k (Set.range x)) z) :
    AlgebraicIndependent k fun o : Option (Fin m) => o.elim z x :=
  AlgebraicIndependent.option_iff.2
    ⟨T1DominanceInputs.algebraicIndependent_of_hasFreeValues
      (fun _ hc => MonomialValuation.valuation_algebraMap_eq_one hc) hx.1 hx.2,
      IntermediateField.transcendental_adjoin_iff.1 hz⟩

/-- **The transcendence degree of `k(x, z)` is `m + 1`.** The family `(x, z)` is algebraically independent over `k` and generates `k(x, z)`, so it is a transcendence basis. -/
theorem trdeg_eq (hx : IsValueIndependent V x)
    (hz : Transcendental (IntermediateField.adjoin k (Set.range x)) z) :
    Algebra.trdeg k (IntermediateField.adjoin k (insert z (Set.range x))) = (m + 1 : ℕ) := by
  rw [adjoin_insert_eq_adjoin_range]
  have h := (isTranscendenceBasis_adjoinRangeElem
    (algebraicIndependent_option hx hz)).lift_cardinalMk_eq_trdeg
  rw [Cardinal.mk_option, Cardinal.mk_fin] at h
  refine Cardinal.lift_injective.{0} ?_
  rw [← h]
  simp

end Field

/-! ### Rank one -/

section RankOne

/-- **A valuation ring with an archimedean value group has dimension one**, if the value group is not trivial. The only convex subgroups are `1` and the group (Volume 3, Lemma 1.2.6 of the handbook), and the dimension is `2 - 1 = 1` (Volume 3, Corollary 1.2.4). -/
theorem ringKrullDim_eq_one_of_mulArchimedean {L : Type*} [Field L] (B : ValuationSubring L)
    [MulArchimedean B.ValueGroupˣ] [Nontrivial B.ValueGroupˣ] : ringKrullDim B = 1 := by
  obtain ⟨hbt, hH⟩ := (rankOne_iff_mulArchimedean (G := B.ValueGroupˣ)).2 inferInstance
  classical
  let e : {H : Subgroup B.ValueGroupˣ // IsConvexSubgroup H} ≃ Bool :=
    { toFun := fun H => decide (H.1 = ⊤)
      invFun := fun b => if b then ⟨⊤, isConvexSubgroup_top⟩ else ⟨⊥, isConvexSubgroup_bot⟩
      left_inv := fun H => by
        rcases hH H.1 H.2 with h | h
        · obtain ⟨H, hc⟩ := H
          subst h
          simp [hbt]
        · obtain ⟨H, hc⟩ := H
          subst h
          simp
      right_inv := fun b => by cases b <;> simp [hbt] }
  have : Finite {H : Subgroup B.ValueGroupˣ // IsConvexSubgroup H} := Finite.of_equiv _ e.symm
  rw [ringKrullDim_eq_natCard_convexSubgroup_sub_one, Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_bool]
  rfl

end RankOne

/-! ### The restriction of `V` to a field over `k(x)` -/

section Restriction

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {V : ValuationSubring F}
  [Algebra k V] [IsScalarTower k V F] {m : ℕ} {x : Fin m → F} {E : IntermediateField k F}

/-- The element `x_i` of `F` as an element of a field `E` that contains `k(x)`. -/
def elem (h₀ : IntermediateField.adjoin k (Set.range x) ≤ E) (i : Fin m) : E :=
  ⟨x i, h₀ (IntermediateField.subset_adjoin k _ (Set.mem_range_self i))⟩

omit [Algebra k V] [IsScalarTower k V F] in
/-- The elements `x_i` of `E` are not zero. -/
theorem elem_ne_zero (hx : IsValueIndependent V x)
    (h₀ : IntermediateField.adjoin k (Set.range x) ≤ E) (i : Fin m) : elem h₀ i ≠ 0 := fun h =>
  hx.1 i (congrArg ((↑) : E → F) h)

/-- The Laurent monomial `x ^ a` of `E` is the Laurent monomial `x ^ a` of `F`. -/
theorem coe_laurentMonomial_elem (h₀ : IntermediateField.adjoin k (Set.range x) ≤ E)
    (a : Fin m → ℤ) : ((laurentMonomial (elem h₀) a : E) : F) = laurentMonomial x a := by
  change algebraMap E F (∏ i, elem h₀ i ^ a i) = ∏ i, x i ^ a i
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => map_zpow₀ (algebraMap E F) _ _

omit [Algebra k V] [IsScalarTower k V F] in
/-- The values of `V ∩ E` on `E` compare as the values of `V`. -/
theorem valuation_comap_eq_iff (a b : E) :
    (V.comap (algebraMap E F)).valuation a = (V.comap (algebraMap E F)).valuation b ↔
      V.valuation (a : F) = V.valuation (b : F) :=
  valuation_eq_iff_of_comap_eq rfl a b

omit [Algebra k V] [IsScalarTower k V F] in
/-- The strict order of the values of `V ∩ E` on `E` is the order of the values of `V`. -/
theorem valuation_comap_lt_iff (a b : E) :
    (V.comap (algebraMap E F)).valuation a < (V.comap (algebraMap E F)).valuation b ↔
      V.valuation (a : F) < V.valuation (b : F) :=
  valuation_lt_iff_of_comap_eq rfl a b

/-- The map `a ↦ v(x ^ a)` from `ℤ ^ m` to the value group of `V ∩ E`, written additively. -/
noncomputable def valueHom (hx : IsValueIndependent V x)
    (h₀ : IntermediateField.adjoin k (Set.range x) ≤ E) :
    (Fin m → ℤ) →+ Additive (V.comap (algebraMap E F)).ValueGroupˣ :=
  AddMonoidHom.mk' (fun a => Additive.ofMul (monomialValue _ (elem_ne_zero hx h₀) a))
    fun a b => by
      change Additive.ofMul _ = Additive.ofMul (_ * _)
      congr 1
      ext
      rw [Units.val_mul, toMul_ofMul, toMul_ofMul, coe_monomialValue, coe_monomialValue, coe_monomialValue,
        laurentMonomial_add (elem_ne_zero hx h₀), map_mul]

omit [Algebra k V] [IsScalarTower k V F] in
/-- The map `a ↦ v(x ^ a)` is injective, because the values of `x` are linearly independent. -/
theorem valueHom_injective (hx : IsValueIndependent V x)
    (h₀ : IntermediateField.adjoin k (Set.range x) ≤ E) :
    Function.Injective (valueHom hx h₀) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => hx.2 a ?_
  have h1 := congrArg Units.val (ofMul_eq_zero.1 ha)
  rw [coe_monomialValue, Units.val_one, ← map_one (V.comap (algebraMap E F)).valuation,
    valuation_comap_eq_iff, coe_laurentMonomial_elem, OneMemClass.coe_one, map_one] at h1
  exact h1

/-- The map `a ↦ v(x ^ a)` is surjective. Each nonzero element of `E` has the value of an element of `k(x)`, because `E` is immediate over `k(x)`. Each nonzero element of `k(x)` has the value of a Laurent monomial (`Singularity.T4PBasis.exists_value_eq_of_mem_adjoin`). -/
theorem valueHom_surjective (hx : IsValueIndependent V x)
    (h₀ : IntermediateField.adjoin k (Set.range x) ≤ E)
    (himm : IsImmediateOver V (IntermediateField.adjoin k (Set.range x)) E) :
    Function.Surjective (valueHom hx h₀) := by
  intro g
  obtain ⟨e, he⟩ := (V.comap (algebraMap E F)).valuation_surjective
    ((Additive.toMul g : (V.comap (algebraMap E F)).ValueGroupˣ) :
      (V.comap (algebraMap E F)).ValueGroup)
  have he0 : (e : F) ≠ 0 := fun h0 => by
    have : e = 0 := Subtype.ext h0
    rw [this, map_zero] at he
    exact Units.ne_zero _ he.symm
  obtain ⟨c, hc, hec⟩ := himm.1 e e.2
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, Valuation.zero_iff] at hec
    exact he0 hec
  obtain ⟨a, ha⟩ := T4PBasis.exists_value_eq_of_mem_adjoin hx hc hc0
  refine ⟨a, ?_⟩
  change Additive.ofMul _ = g
  rw [← ofMul_toMul g]
  congr 1
  ext
  rw [coe_monomialValue, ← he, valuation_comap_eq_iff, coe_laurentMonomial_elem]
  exact (hec.trans ha).symm

/-- **The value group of `V ∩ E` is `ℤ ^ m`** (Volume 9, Lemma 3.55.2 of the handbook). Let `E` contain `k(x)` and be immediate over `k(x)`. Then `a ↦ v(x ^ a)` is an isomorphism of `ℤ ^ m` onto the value group of `V ∩ E`, written additively. -/
noncomputable def valueEquiv (hx : IsValueIndependent V x)
    (h₀ : IntermediateField.adjoin k (Set.range x) ≤ E)
    (himm : IsImmediateOver V (IntermediateField.adjoin k (Set.range x)) E) :
    (Fin m → ℤ) ≃+ Additive (V.comap (algebraMap E F)).ValueGroupˣ :=
  AddEquiv.ofBijective (valueHom hx h₀) ⟨valueHom_injective hx h₀, valueHom_surjective hx h₀ himm⟩

/-- **The value group of `V ∩ E` is finitely generated.** It is isomorphic to `ℤ ^ m` (`valueEquiv`). -/
theorem module_finite (hx : IsValueIndependent V x)
    (h₀ : IntermediateField.adjoin k (Set.range x) ≤ E)
    (himm : IsImmediateOver V (IntermediateField.adjoin k (Set.range x)) E) :
    Module.Finite ℤ (Additive (V.comap (algebraMap E F)).ValueGroupˣ) :=
  Module.Finite.equiv (valueEquiv hx h₀ himm).toIntLinearEquiv

/-- **The rational rank of `V ∩ E` is `m`.** The value group is isomorphic to `ℤ ^ m` (`valueEquiv`). -/
theorem rationalRank_comap_eq (hx : IsValueIndependent V x)
    (h₀ : IntermediateField.adjoin k (Set.range x) ≤ E)
    (himm : IsImmediateOver V (IntermediateField.adjoin k (Set.range x)) E) :
    rationalRank (V.comap (algebraMap E F)) = m := by
  rw [rationalRank_eq_rank_int]
  have h := (valueEquiv hx h₀ himm).toIntLinearEquiv.lift_rank_eq
  rw [rank_fin_fun] at h
  simpa using h.symm

omit [Algebra k V] [IsScalarTower k V F] in
/-- **The value group of `V ∩ E` is archimedean.** The values of `V ∩ E` are values of `V`, and `V` has rank one (`Singularity.exists_valuation_pow_lt_of_ringKrullDim_eq_one`). -/
theorem mulArchimedean_comap (hV : ringKrullDim V = 1) :
    MulArchimedean (V.comap (algebraMap E F)).ValueGroupˣ := by
  refine ⟨fun g h hh => ?_⟩
  obtain ⟨a, ha⟩ := (V.comap (algebraMap E F)).valuation_surjective (g : _)
  obtain ⟨b, hb⟩ := (V.comap (algebraMap E F)).valuation_surjective (h : _)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    exact Units.ne_zero _ ha.symm
  have hb1 : (V.comap (algebraMap E F)).valuation b⁻¹ < 1 := by
    rw [map_inv₀, hb, ← Units.val_inv_eq_inv_val, ← Units.val_one, Units.val_lt_val]
    exact inv_lt_one'.2 hh
  rw [← map_one (V.comap (algebraMap E F)).valuation, valuation_comap_lt_iff,
    OneMemClass.coe_one, map_one] at hb1
  obtain ⟨n, hn⟩ := exists_valuation_pow_lt_of_ringKrullDim_eq_one V hV hb1
    (b := ((a⁻¹ : E) : F)) (by simpa using ha0)
  rw [← map_pow, ← IntermediateField.coe_pow, ← valuation_comap_lt_iff, map_pow, map_inv₀,
    map_inv₀, ha, hb, ← Units.val_inv_eq_inv_val, ← Units.val_inv_eq_inv_val,
    ← Units.val_pow_eq_pow_val, Units.val_lt_val, inv_pow, inv_lt_inv_iff] at hn
  exact ⟨n, hn.le⟩

omit [Algebra k V] [IsScalarTower k V F] in
/-- **The value group of `V ∩ E` is not trivial**, for `m ≥ 1`. The value of `x_1` is not `1`. -/
theorem nontrivial_comap (hx : IsValueIndependent V x)
    (h₀ : IntermediateField.adjoin k (Set.range x) ≤ E) (hm : 0 < m) :
    Nontrivial (V.comap (algebraMap E F)).ValueGroupˣ := by
  refine nontrivial_of_ne (monomialValue _ (elem_ne_zero hx h₀) (Pi.single ⟨0, hm⟩ 1)) 1
    fun h => ?_
  have h0 : valueHom hx h₀ (Pi.single ⟨0, hm⟩ 1) = valueHom hx h₀ 0 := by
    rw [map_zero]
    exact ofMul_eq_zero.2 h
  have := congrFun (valueHom_injective hx h₀ h0) ⟨0, hm⟩
  simp at this

omit [Algebra k V] [IsScalarTower k V F] in
/-- **The valuation ring `V ∩ E` has dimension one.** Its value group is archimedean and not trivial. So its only convex subgroups are `1` and the group (Volume 3, Lemma 1.2.6 of the handbook), and its dimension is `2 - 1 = 1` (Volume 3, Corollary 1.2.4). -/
theorem ringKrullDim_comap_eq_one (hV : ringKrullDim V = 1) (hx : IsValueIndependent V x)
    (h₀ : IntermediateField.adjoin k (Set.range x) ≤ E) (hm : 0 < m) :
    ringKrullDim (V.comap (algebraMap E F)) = 1 := by
  have := nontrivial_comap hx h₀ hm
  have := mulArchimedean_comap (E := E) hV
  exact ringKrullDim_eq_one_of_mulArchimedean _

/-- **The residue field of `V ∩ E` is `k`.** Let `y ∈ E` have `v y = 1`. Then `E` is immediate over `k(x)`, so there is `c ∈ k(x)` with `v(y - c) < 1`, and the residue of `c` is in `k` (`Singularity.T4PBasis.exists_sub_algebraMap_lt_one_of_mem_adjoin`). -/
theorem algebraMap_residueField_surjective [Algebra k (V.comap (algebraMap E F))]
    [IsScalarTower k (V.comap (algebraMap E F)) E] (hx : IsValueIndependent V x)
    (himm : IsImmediateOver V (IntermediateField.adjoin k (Set.range x)) E) :
    Function.Surjective (algebraMap k (ResidueField (V.comap (algebraMap E F)))) := by
  refine T4PBasis.algebraMap_residueField_surjective_of_forall fun y hy => ?_
  have hy' : V.valuation (y : F) = 1 := (valuation_eq_one_iff_of_comap_eq rfl y).1 hy
  obtain ⟨c, hc, hyc⟩ := himm.2 y y.2 hy'
  have hc1 : V.valuation c = 1 :=
    (Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap, hy']; exact hyc)).trans hy'
  obtain ⟨d, hd⟩ := T4PBasis.exists_sub_algebraMap_lt_one_of_mem_adjoin hx hc hc1
  refine ⟨d, ?_⟩
  rw [← map_one (V.comap (algebraMap E F)).valuation, valuation_comap_lt_iff,
    OneMemClass.coe_one, map_one]
  have h : ((y - algebraMap k E d : E) : F) = ((y : F) - c) + (c - algebraMap k F d) := by
    rw [AddSubgroupClass.coe_sub, IntermediateField.coe_algebraMap_apply]
    ring
  rw [h]
  exact Valuation.map_add_lt _ hyc hd

end Restriction

/-! ### The hypotheses of Target T1 -/

section Hypotheses

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {V : ValuationSubring F}
  {m : ℕ} {x : Fin m → F} {z : F}

/-- **The field `k(x, z)` is in the setting of Target T1** (box F1 of issue #676). In the setting of `Singularity.T4Assembly.RationalFieldM`, let `E' = k(x, z)` and `V' = V ∩ E'`, with any structure of a `k`-algebra on `V'` that is compatible with `E'`. Then `E'` is a function field over `k` with `trdeg_k E' = m + 1`, `V'` has rank one and residue field `k`, and the value group of `V'` is finitely generated of rational rank `m`. These are the hypotheses of `Singularity.PropertyMDefectOneFinitelyGenerated p m`. -/
theorem hypotheses_of_rationalField (hkV : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hm : 0 < m) (hx : IsValueIndependent V x)
    (hz : Transcendental (IntermediateField.adjoin k (Set.range x)) z)
    (himm : IsImmediateOver V (IntermediateField.adjoin k (Set.range x))
      (IntermediateField.adjoin k (insert z (Set.range x))))
    [Algebra k (V.comap (algebraMap (IntermediateField.adjoin k (insert z (Set.range x))) F))]
    [IsScalarTower k
      (V.comap (algebraMap (IntermediateField.adjoin k (insert z (Set.range x))) F))
      (IntermediateField.adjoin k (insert z (Set.range x)))] :
    IsFunctionField k (IntermediateField.adjoin k (insert z (Set.range x))) ∧
      Algebra.trdeg k (IntermediateField.adjoin k (insert z (Set.range x))) = (m + 1 : ℕ) ∧
      ringKrullDim
        (V.comap (algebraMap (IntermediateField.adjoin k (insert z (Set.range x))) F)) = 1 ∧
      Function.Surjective (algebraMap k (ResidueField
        (V.comap (algebraMap (IntermediateField.adjoin k (insert z (Set.range x))) F)))) ∧
      Module.Finite ℤ (Additive
        (V.comap (algebraMap (IntermediateField.adjoin k (insert z (Set.range x))) F)).ValueGroupˣ) ∧
      rationalRank
        (V.comap (algebraMap (IntermediateField.adjoin k (insert z (Set.range x))) F)) = m := by
  let _ : Algebra k V := ((algebraMap k F).codRestrict V.toSubring hkV).toAlgebra
  have _ : IsScalarTower k V F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h₀ : IntermediateField.adjoin k (Set.range x) ≤
      IntermediateField.adjoin k (insert z (Set.range x)) :=
    IntermediateField.adjoin.mono k _ _ (Set.subset_insert z _)
  exact ⟨isFunctionField z x, trdeg_eq hx hz, ringKrullDim_comap_eq_one hV hx h₀ hm,
    algebraMap_residueField_surjective hx himm, module_finite hx h₀ himm,
    rationalRank_comap_eq hx h₀ himm⟩

end Hypotheses

/-! ### The named statement `RationalFieldM` -/

/-- **The statement of Target T1 for the property M gives `RationalFieldM`** (box F2 of issue #676, Volume 9, Theorem 3.47.2 of the handbook in the immediate case). The hypothesis `h` is the statement `Singularity.PropertyMDefectOneFinitelyGenerated p r` for each `r`, written out, under the hypothesis that `p` is prime. The field `E' = k(x, z)` with `V' = V ∩ E'` has all the hypotheses of this statement with `r = m` (`hypotheses_of_rationalField`). The structure of a `k`-algebra on `V'` comes from `k ⊆ V`. -/
theorem rationalFieldM_of_propertyM {p : ℕ}
    (h : p.Prime → ∀ r : ℕ,
      ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
        IsFunctionField k K → Algebra.trdeg k K = (r + 1 : ℕ) →
          ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
            ringKrullDim V = 1 → Function.Surjective (algebraMap k (ResidueField V)) →
              Module.Finite ℤ (Additive V.ValueGroupˣ) → rationalRank V = r →
                HasPropertyM k V) :
    T4Assembly.RationalFieldM.{u} p := by
  intro hp k F _ _ _ _ _ V hkV hV m x z hm hx hz himm
  let _ : Algebra k
      (V.comap (algebraMap (IntermediateField.adjoin k (insert z (Set.range x))) F)) :=
    ((algebraMap k (IntermediateField.adjoin k (insert z (Set.range x)))).codRestrict
      (V.comap (algebraMap (IntermediateField.adjoin k (insert z (Set.range x))) F)).toSubring
      fun a => hkV a).toAlgebra
  have _ : IsScalarTower k
      (V.comap (algebraMap (IntermediateField.adjoin k (insert z (Set.range x))) F))
      (IntermediateField.adjoin k (insert z (Set.range x))) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hypotheses_of_rationalField hkV hV hm hx hz himm
  exact h hp m k _ h₁ h₂ _ h₃ h₄ h₅ h₆

end T4RationalField

end Singularity
