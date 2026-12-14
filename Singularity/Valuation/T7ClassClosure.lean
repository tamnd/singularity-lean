/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Threefold.InseparableStep.PurelyInseparableStepStatement
import Singularity.Valuation.OpenCaseRankOne
import Singularity.Valuation.T1Proof

/-!
# The class of Target T7 is closed under a purely inseparable step

This file is part of the Lean work on Target T7 (milestone S14, issue #685). Target T7 is one purely inseparable step `z ^ p = a` along a valuation of rank 1 with residue field `k`. The Lean statement is `Singularity.LocalUniformizationPthRootStep p n` in `Singularity/Threefold/InseparableStep/PurelyInseparableStepStatement.lean`.

The file proves the part B1 of the milestone for the extensions that Target T7 needs (Volume 9, Lemma 2.8.2 and Proposition 2.8.4 of the handbook). Let `k` be an algebraically closed field of characteristic `p`, let `K` be a function field over `k`, and let `V` be a valuation subring of `K` of rank 1 with residue field `k`. Let `L/K` be a finite extension such that `y ^ (p ^ e) ∈ K` for each `y ∈ L`, and let `W` be a valuation subring of `L` over `V`. Then `L` is a function field over `k` with the same transcendence degree, and `W` has rank 1, residue field `k` and the rational rank of `V`. If the value group of `V` is finitely generated, then the value group of `W` is finitely generated. The extension `L = K(z)` with `z ^ p = a` satisfies the condition for `e = 1`.

With Target T1 (`Singularity.T1Proof.localUniformizationDefectOneFinitelyGenerated_holds`), this gives Target T7 in cell 3 of the milestone: the transcendence degree is `r + 1`, the value group is finitely generated, and its rational rank is `r`.

## Main definitions

* `Singularity.T7ClassClosure.descent`: the map `L → K` with `y ↦ y ^ (p ^ e)`, when `L ^ (p ^ e) ⊆ K`.
* `Singularity.LocalUniformizationPthRootStepFinitelyGenerated`: the statement of Target T7 in cell 3, with a finitely generated value group of rational rank `r` and transcendence degree `r + 1`.

## Main results

* `Singularity.T7ClassClosure.exists_injective_valueGroup_comap`: the value group of a restriction `W ∩ E` is a subgroup of the value group of `W`.
* `Singularity.T7ClassClosure.isFunctionField_of_finiteDimensional`: a finite extension of a function field is a function field (B1.1). It has the same transcendence degree by `Singularity.trdeg_eq_of_finiteDimensional`.
* `Singularity.T7ClassClosure.ringKrullDim_eq_of_pow_mem`: `W` has the rank of `V` (B1.1).
* `Singularity.T7ClassClosure.surjective_algebraMap_residueField_of_pow_mem`: `W` has the residue field `k` (B1.1).
* `Singularity.T7ClassClosure.rationalRank_eq_of_pow_mem`: `W` has the rational rank of `V` (B1.2).
* `Singularity.T7ClassClosure.module_finite_valueGroup_of_pow_mem`: if the value group of `V` is finitely generated, then the value group of `W` is finitely generated (B1.2).
* `Singularity.T7ClassClosure.pow_mem_fieldRange_of_adjoin_eq_top`: the step `L = K(z)` with `z ^ p = a` has `L ^ p ⊆ K`.
* `Singularity.T7ClassClosure.localUniformizationPthRootStep_finitelyGeneratedCorankOne`: for a prime `p`, the statement `LocalUniformizationPthRootStepFinitelyGenerated p r` holds. This is A1 of the milestone.

## The proof

The key is the map `φ : L → K` with `φ(y) = y ^ q` for `q = p ^ e`. It is a map of rings, because the characteristic is `p`. An element `y ∈ L` is in `W` if and only if `y ^ q ∈ W`, so `W` is the inverse image of `V` under `φ`. Thus the value group of `W` is a subgroup of the value group of `V` (`exists_injective_valueGroup_comap` for `φ`), and the value group of `V` is a subgroup of the value group of `W`. A subgroup of a finitely generated abelian group is finitely generated, and the two rational ranks are equal.

The extension `L/K` is purely inseparable, so `W` is integral over `V` and has the same Krull dimension (`Singularity.ringKrullDim_comap_eq_of_isPurelyInseparable`). For the residue field, let `y ∈ W`. The residue of `y ^ q` is the residue of an element of `V`, so it is the image of some `c ∈ k`. The field `k` is algebraically closed, so `c = d ^ q` for some `d ∈ k`. The map `x ↦ x ^ q` is injective on the residue field of `W`, so the residue of `y` is the image of `d`.

For Target T7 in cell 3, the field `L = K(z)` is finite over `K`, and `L ^ p ⊆ K` because `z ^ p ∈ K`. So `W` is a valuation of a function field of transcendence degree `r + 1`, of rank 1, with residue field `k` and a finitely generated value group of rational rank `r`. Target T1 gives local uniformization of `W`. The hypothesis that `V` has local uniformization is not used.

## What is not proved

* The file treats only the extensions with `L ^ (p ^ e) ⊆ K`. This includes each step of the tower of Volume 9, Theorem 2.8.3 of the handbook. A general finite extension, a subfield of finite index, and the index bound `(Γ_L : Γ_K) ≤ [L : K]` are not proved here.
* B1.3 (a local domain dominated by the valuation has residue field `k` and dimension `n`) and B1.4 (the Frobenius map `L → L ^ q` keeps the class) are not in this file.
* Target T7 outside cell 3 is not proved. In particular, Target T7 in dimension 4 for a value group that is not finitely generated, or for a transcendence defect of 2 or more, stays open.

## References

* The handbook, Volume 9, Section 2.8 (Lemma 2.8.2 and Proposition 2.8.4).
* The handbook, Volume 9, Part 4 (Target T1).
-/

open IsLocalRing

universe u

namespace Singularity

namespace T7ClassClosure

section ValueGroup

/-- **The value group of a restriction is a subgroup.** Let `f : E → E'` be a map of fields and let `W` be a valuation subring of `E'`. There is an injective map of groups from the value group of `W ∩ E` to the value group of `W`. It sends the value of `x` to the value of `f(x)`. Its kernel is trivial, because `x` is a unit of `W ∩ E` if and only if `f(x)` is a unit of `W`. -/
theorem exists_injective_valueGroup_comap {E E' : Type*} [Field E] [Field E'] (f : E →+* E')
    (W : ValuationSubring E') :
    ∃ ψ : (W.comap f).ValueGroupˣ →* W.ValueGroupˣ, Function.Injective ψ := by
  set W' := W.comap f
  let a : Eˣ →* W'.ValueGroupˣ := Units.map W'.valuation.toMonoidWithZeroHom.toMonoidHom
  let b : Eˣ →* W.ValueGroupˣ :=
    Units.map (W.valuation.toMonoidWithZeroHom.toMonoidHom.comp f.toMonoidHom)
  have ha : Function.Surjective a := by
    intro γ
    obtain ⟨x, hx⟩ := W'.valuation_surjective γ
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact γ.ne_zero (by rw [← hx, map_zero])
    exact ⟨Units.mk0 x hx0, Units.ext hx⟩
  have hker : a.ker = b.ker := by
    ext x
    have e1 : a x = 1 ↔ W'.valuation (x : E) = 1 := Units.ext_iff
    have e2 : b x = 1 ↔ W.valuation (f x) = 1 := Units.ext_iff
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, e1, e2]
    exact valuation_comap_eq_one_iff W f x
  exact ⟨(QuotientGroup.kerLift b).comp ((QuotientGroup.quotientMulEquivOfEq hker).toMonoidHom.comp
      (QuotientGroup.quotientKerEquivOfSurjective a ha).symm.toMonoidHom),
    (QuotientGroup.kerLift_injective b).comp ((QuotientGroup.quotientMulEquivOfEq hker).injective.comp
      (QuotientGroup.quotientKerEquivOfSurjective a ha).symm.injective)⟩

/-- **A restriction keeps a finitely generated value group.** Let `f : E → E'` be a map of fields and let `W` be a valuation subring of `E'`. If the value group of `W` is finitely generated, then the value group of `W ∩ E` is finitely generated. It is a subgroup of a finitely generated abelian group (`exists_injective_valueGroup_comap`). -/
theorem module_finite_valueGroup_comap {E E' : Type*} [Field E] [Field E'] (f : E →+* E')
    (W : ValuationSubring E') (h : Module.Finite ℤ (Additive W.ValueGroupˣ)) :
    Module.Finite ℤ (Additive (W.comap f).ValueGroupˣ) := by
  obtain ⟨ψ, hψ⟩ := exists_injective_valueGroup_comap f W
  exact Module.Finite.of_injective (MonoidHom.toAdditive ψ).toIntLinearMap hψ

end ValueGroup

section FunctionField

/-- **A finite extension of a function field is a function field.** Let `K` be a function field over `k`, and let `L/K` be a finite extension. Then `L` is finitely generated over `k` as a field. -/
theorem isFunctionField_of_finiteDimensional {k K L : Type*} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L] [FiniteDimensional K L]
    (hK : IsFunctionField k K) : IsFunctionField k L := by
  rw [IsFunctionField, IntermediateField.fg_top_iff] at hK ⊢
  exact Algebra.EssFiniteType.comp k K L

end FunctionField

section Descent

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {p e : ℕ} [ExpChar L p]

/-- **The descent map `L → K`.** Let `L/K` be an extension with `y ^ (p ^ e) ∈ K` for each `y ∈ L`, where `p` is the exponential characteristic of `L`. Then `y ↦ y ^ (p ^ e)` is a map of rings `L → K`. -/
noncomputable def descent (hq : ∀ y : L, y ^ p ^ e ∈ (algebraMap K L).fieldRange) : L →+* K :=
  ((algebraMap K L).rangeRestrictFieldEquiv.symm : (algebraMap K L).fieldRange →+* K).comp
    ((iterateFrobenius L p e).codRestrict _ fun y => by rw [iterateFrobenius_def]; exact hq y)

/-- The descent map sends `y` to `y ^ (p ^ e)`, seen in `K`. -/
theorem algebraMap_descent (hq : ∀ y : L, y ^ p ^ e ∈ (algebraMap K L).fieldRange) (y : L) :
    algebraMap K L (descent hq y) = y ^ p ^ e := by
  rw [descent, RingHom.comp_apply, RingEquiv.coe_toRingHom,
    RingHom.rangeRestrictFieldEquiv_apply_symm_apply, RingHom.codRestrict_apply,
    iterateFrobenius_def]

/-- **The valuation subring over `V` is the inverse image of `V` under the descent map.** Let `W` be a valuation subring of `L` with `W ∩ K = V`. Then `y ∈ W` if and only if `y ^ (p ^ e) ∈ V`. -/
theorem eq_comap_descent (hq : ∀ y : L, y ^ p ^ e ∈ (algebraMap K L).fieldRange)
    {V : ValuationSubring K} {W : ValuationSubring L} (hW : W.comap (algebraMap K L) = V) :
    W = V.comap (descent hq) := by
  have hpe : p ^ e ≠ 0 := pow_ne_zero _ (expChar_pos L p).ne'
  ext y
  rw [ValuationSubring.mem_comap, ← hW, ValuationSubring.mem_comap, algebraMap_descent,
    ← W.valuation_le_one_iff, ← W.valuation_le_one_iff, map_pow, pow_le_one_iff hpe]

omit [ExpChar L p] in
/-- **The extension is purely inseparable.** If `y ^ (p ^ e) ∈ K` for each `y ∈ L`, then `L/K` is purely inseparable. -/
theorem isPurelyInseparable_of_pow_mem [ExpChar K p]
    (hq : ∀ y : L, y ^ p ^ e ∈ (algebraMap K L).fieldRange) : IsPurelyInseparable K L := by
  rw [isPurelyInseparable_iff_pow_mem K p]
  intro y
  obtain ⟨c, hc⟩ := RingHom.mem_fieldRange.1 (hq y)
  exact ⟨e, RingHom.mem_range.2 ⟨c, hc⟩⟩

end Descent

section Class

variable {K L : Type u} [Field K] [Field L] [Algebra K L] {p e : ℕ} [ExpChar K p] [ExpChar L p]
  (hq : ∀ y : L, y ^ p ^ e ∈ (algebraMap K L).fieldRange)
  {V : ValuationSubring K} {W : ValuationSubring L} (hW : W.comap (algebraMap K L) = V)

include hq hW

omit [ExpChar L p] in
/-- **The rank 1 passes to the extension (B1.1).** If `y ^ (p ^ e) ∈ K` for each `y ∈ L`, and `W ∩ K = V`, then `W` and `V` have the same Krull dimension. So `W` has rank 1 when `V` has rank 1. The ring `W` is integral over `V` (`Singularity.ringKrullDim_comap_eq_of_isPurelyInseparable`). -/
theorem ringKrullDim_eq_of_pow_mem : ringKrullDim W = ringKrullDim V := by
  have := isPurelyInseparable_of_pow_mem hq
  rw [← hW, ringKrullDim_comap_eq_of_isPurelyInseparable W]

omit [ExpChar K p] in
/-- **The rational rank passes to the extension (B1.2).** If `y ^ (p ^ e) ∈ K` for each `y ∈ L`, and `W ∩ K = V`, then `W` and `V` have the same rational rank. Each value group is a subgroup of the other one: `V` is the restriction of `W` to `K`, and `W` is the inverse image of `V` under the descent map. -/
theorem rationalRank_eq_of_pow_mem : rationalRank W = rationalRank V := by
  refine le_antisymm ?_ ?_
  · rw [eq_comap_descent hq hW]
    exact rationalRank_comap_le _ V
  · rw [← hW]
    exact rationalRank_comap_le _ W

omit [ExpChar K p] in
/-- **A finitely generated value group passes to the extension (B1.2).** If `y ^ (p ^ e) ∈ K` for each `y ∈ L`, `W ∩ K = V`, and the value group of `V` is finitely generated, then the value group of `W` is finitely generated. It is a subgroup of the value group of `V` through the descent map. -/
theorem module_finite_valueGroup_of_pow_mem (h : Module.Finite ℤ (Additive V.ValueGroupˣ)) :
    Module.Finite ℤ (Additive W.ValueGroupˣ) := by
  rw [eq_comap_descent hq hW]
  exact module_finite_valueGroup_comap _ V h

omit [ExpChar K p] in
/-- **The residue field `k` passes to the extension (B1.1).** Let `k` be an algebraically closed field of exponential characteristic `p`. If `y ^ (p ^ e) ∈ K` for each `y ∈ L`, `W ∩ K = V`, and the residue field of `V` is `k`, then the residue field of `W` is `k`. The residue of `y ^ (p ^ e)` is the image of some `c = d ^ (p ^ e)` in `k`, and then the residue of `y` is the image of `d`. -/
theorem surjective_algebraMap_residueField_of_pow_mem {k : Type*} [Field k] [IsAlgClosed k]
    [ExpChar k p] [Algebra k K] [Algebra k L] [IsScalarTower k K L] [Algebra k V]
    [IsScalarTower k V K] [Algebra k W] [IsScalarTower k W L]
    (hres : Function.Surjective (algebraMap k (ResidueField V))) :
    Function.Surjective (algebraMap k (ResidueField W)) := by
  have hVW : ∀ x : V, algebraMap K L x ∈ W := fun x => by
    rw [← ValuationSubring.mem_comap, hW]
    exact x.2
  let ι : V →+* W := ((algebraMap K L).comp V.subtype).codRestrict W hVW
  have : IsLocalHom ι := by
    refine ⟨fun x hx => ?_⟩
    rw [ValuationSubring.valuation_eq_one_iff] at hx ⊢
    have h := (valuation_comap_eq_one_iff W (algebraMap K L) x).2 hx
    rwa [hW] at h
  have hι : ∀ c : k, ι (algebraMap k V c) = algebraMap k W c := by
    intro c
    apply Subtype.ext
    change algebraMap K L (algebraMap V K (algebraMap k V c)) = algebraMap W L (algebraMap k W c)
    rw [← IsScalarTower.algebraMap_apply k V K, ← IsScalarTower.algebraMap_apply k K L,
      ← IsScalarTower.algebraMap_apply k W L]
  have hmap : ∀ c : k,
      ResidueField.map ι (algebraMap k (ResidueField V) c) = algebraMap k (ResidueField W) c := by
    intro c
    rw [IsScalarTower.algebraMap_apply k V (ResidueField V), ResidueField.algebraMap_eq,
      ResidueField.map_residue, hι, IsScalarTower.algebraMap_apply k W (ResidueField W),
      ResidueField.algebraMap_eq]
  have : ExpChar (ResidueField W) p :=
    expChar_of_injective_algebraMap (algebraMap k (ResidueField W)).injective p
  have hpe : 0 < p ^ e := pow_pos (expChar_pos L p) e
  intro t
  obtain ⟨y, rfl⟩ := residue_surjective t
  have hyV : descent hq (y : L) ∈ V := by
    rw [← hW, ValuationSubring.mem_comap, algebraMap_descent]
    exact pow_mem y.2 _
  obtain ⟨c, hc⟩ := hres (residue V ⟨_, hyV⟩)
  obtain ⟨d, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hpe
  refine ⟨d, iterateFrobenius_inj (ResidueField W) p e ?_⟩
  have hy : ι ⟨_, hyV⟩ = y ^ p ^ e := Subtype.ext (algebraMap_descent hq (y : L))
  rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow, ← hmap, hc,
    ResidueField.map_residue, hy, map_pow]

end Class

section Step

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {p : ℕ}

/-- **The step `z ^ p = a` has `L ^ p ⊆ K`.** Let `L = K[z]` with `z ^ p = a ∈ K`, where `p` is the exponential characteristic of `L`. Then `y ^ p ∈ K` for each `y ∈ L`. The elements `y` with `y ^ p ∈ K` form a subalgebra of `L` over `K`, because `(x + y) ^ p = x ^ p + y ^ p`, and this subalgebra contains `z`. -/
theorem pow_mem_fieldRange_of_adjoin_eq_top [ExpChar L p] {a : K} {z : L}
    (hz : z ^ p = algebraMap K L a) (hL : Algebra.adjoin K {z} = ⊤) (y : L) :
    y ^ p ^ 1 ∈ (algebraMap K L).fieldRange := by
  rw [pow_one]
  let S : Subalgebra K L :=
    { carrier := {y | y ^ p ∈ (algebraMap K L).fieldRange}
      mul_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq, mul_pow] at hx hy ⊢
        exact mul_mem hx hy
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq, add_pow_expChar] at hx hy ⊢
        exact add_mem hx hy
      algebraMap_mem' := fun c => RingHom.mem_fieldRange.2 ⟨c ^ p, map_pow _ _ _⟩ }
  have hzS : z ∈ S := RingHom.mem_fieldRange.2 ⟨a, hz.symm⟩
  have hle : Algebra.adjoin K {z} ≤ S := Algebra.adjoin_le (Set.singleton_subset_iff.2 hzS)
  rw [hL] at hle
  exact hle (Algebra.mem_top (x := y))

/-- **The step `z ^ p = a` is finite.** Let `L = K[z]` with `z ^ p = a ∈ K` and `p ≠ 0`. Then `L/K` is finite. -/
theorem finiteDimensional_of_adjoin_eq_top (hp : p ≠ 0) {a : K} {z : L}
    (hz : z ^ p = algebraMap K L a) (hL : Algebra.adjoin K {z} = ⊤) : FiniteDimensional K L := by
  have hi : IsIntegral K z :=
    ⟨Polynomial.X ^ p - Polynomial.C a, Polynomial.monic_X_pow_sub_C a hp, by simp [hz]⟩
  have h := Algebra.finite_adjoin_simple_of_isIntegral hi
  rw [hL] at h
  exact Module.Finite.equiv Subalgebra.topEquiv.toLinearEquiv

end Step

end T7ClassClosure

section Statement

/-- **The statement of Target T7 in cell 3**: the statement `Singularity.LocalUniformizationPthRootStep p (r + 1)` for the valuations `V` whose value group is finitely generated of rational rank `r`. These are the hypotheses of Target T1 (`Singularity.LocalUniformizationDefectOneFinitelyGenerated p r`). This is a definition of a proposition, not an axiom. It is proved for a prime `p` (`Singularity.T7ClassClosure.localUniformizationPthRootStep_finitelyGeneratedCorankOne`). -/
def LocalUniformizationPthRootStepFinitelyGenerated (p r : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = (r + 1 : ℕ) →
      ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
        ringKrullDim V = 1 → Function.Surjective (algebraMap k (ResidueField V)) →
          Module.Finite ℤ (Additive V.ValueGroupˣ) → rationalRank V = r →
          HasLocalUniformization k V → ∀ a : K, (∀ b : K, b ^ p ≠ a) →
            ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (z : L),
              z ^ p = algebraMap K L a → Algebra.adjoin K {z} = ⊤ →
                ∀ W : ValuationSubring L, W.comap (algebraMap K L) = V →
                  HasLocalUniformization k W

end Statement

namespace T7ClassClosure

/-- **Target T7 in cell 3 (A1 of the milestone).** For a prime `p` and each `r`, the statement `Singularity.LocalUniformizationPthRootStepFinitelyGenerated p r` holds. Let `L = K(z)` with `z ^ p = a`, and let `W` be the valuation subring of `L` over `V`. Then `L` is a function field of transcendence degree `r + 1`, and `W` has rank 1, residue field `k` and a finitely generated value group of rational rank `r`. So Target T1 (`Singularity.T1Proof.localUniformizationDefectOneFinitelyGenerated_holds`) gives local uniformization of `W`. -/
theorem localUniformizationPthRootStep_finitelyGeneratedCorankOne (p r : ℕ) [hp : Fact p.Prime] :
    LocalUniformizationPthRootStepFinitelyGenerated.{u} p r := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hfg hr _ a _ L _ _ _ _ z hz hL W hW
  have : ExpChar k p := ExpChar.prime hp.out
  have : ExpChar K p := expChar_of_injective_algebraMap (algebraMap k K).injective p
  have : ExpChar L p := expChar_of_injective_algebraMap (algebraMap k L).injective p
  have : FiniteDimensional K L := finiteDimensional_of_adjoin_eq_top hp.out.ne_zero hz hL
  have hq := pow_mem_fieldRange_of_adjoin_eq_top hz hL
  have hkW : ∀ c : k, algebraMap k L c ∈ W := by
    intro c
    rw [IsScalarTower.algebraMap_apply k K L, ← ValuationSubring.mem_comap, hW,
      IsScalarTower.algebraMap_apply k V K]
    exact (algebraMap k V c).2
  let : Algebra k W := ((algebraMap k L).codRestrict W hkW).toAlgebra
  have : IsScalarTower k W L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact T1Proof.localUniformizationDefectOneFinitelyGenerated_holds p r k L
    (isFunctionField_of_finiteDimensional hK) ((trdeg_eq_of_finiteDimensional (K := K)).trans htr) W
    ((ringKrullDim_eq_of_pow_mem hq hW).trans hV)
    (surjective_algebraMap_residueField_of_pow_mem hq hW hres)
    (module_finite_valueGroup_of_pow_mem hq hW hfg) ((rationalRank_eq_of_pow_mem hq hW).trans hr)

/-- **The statement of Target T7 in cell 3 holds.** For a prime `p` and each `r`, the statement `Singularity.LocalUniformizationPthRootStepFinitelyGenerated p r` holds. This is the name of the form `_holds` used for the other targets. The proof is `localUniformizationPthRootStep_finitelyGeneratedCorankOne`. -/
theorem localUniformizationPthRootStepFinitelyGenerated_holds (p r : ℕ) [Fact p.Prime] :
    LocalUniformizationPthRootStepFinitelyGenerated.{u} p r :=
  localUniformizationPthRootStep_finitelyGeneratedCorankOne p r

end T7ClassClosure

end Singularity
