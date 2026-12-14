/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.PBasisExistence
import Singularity.Algebra.PBasisSeparable
import Singularity.Valuation.T3PBasisBridge
import Singularity.Valuation.T3RationalDense
import Singularity.Valuation.T3RationalMProof
import Singularity.Valuation.T3RationalSetting
import Singularity.Valuation.T3RFChartStep
import Singularity.Valuation.T3StepFieldOver

/-!
# The chart step for a rational coordinate system

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box D12 of the plan for (UP_m) when the value group is not finitely generated. Let `G` be a rational complete field of rational rank `m` with a rational coordinate system `ζ_0, ..., ζ_m`, and let the value group of `G` be not finitely generated. Let `K_0 = k(ζ)`, with a valuation subring `V` equivalent to the restriction of `v`. Link L1 of the note A11 gives a `p`-basis `w_0, ..., w_m` of `G` and an index `j` with `w_i ∈ k[ζ]` for `i ≠ j`. This file proves that the step field `E_0 = k K_0^p(w_i : i ≠ j)` of `K_0` has the property HR of Theorem 6.7.4. It gives each input of `Singularity.T3RFChartStep.hasRationalHenselianSubfield_of_settingRF` from these data.

## Main definitions

* `coord k ζ i`: the element `ζ_i` as an element of `K_0 = k(ζ)`.
* `stepCoord hwζ`: the elements `w_i` with `i ≠ j`, as a family of `K_0` indexed by `Fin m`.

## Main results

* `adjoin_range_coord`: the elements `ζ_i` generate `K_0` over `k`.
* `isPBasis_coord`: the elements `ζ_i` are a `p`-basis of `K_0` over `k`.
* `injective_of_linearIndependent_pmon`: the entries of a `p`-independent family are distinct.
* `valueGroup_rfValuation_eq_top`: if `K = k(x, w)`, then the value group of `ν = rfValuation k V x w` is the full group of units of the value group of `V`.
* `fg_valueGroup_of_fg_units`: if a dense subfield of `G` has a valuation ring with a finitely generated value group, then the value group of `G` is finitely generated.
* `hasRationalHenselianSubfield_stepFieldOver`: the step field `E_0` of `K_0` has the property HR.

## The proof

Let `x_i = ζ_i` for `i = 1, ..., m` and `w = ζ_0`. Then `K_0 = k(x, w)` is in Setting RF (Lemma 7.4.10, part 1, `Singularity.T3RationalSetting.isT2Data_adjoin_range`). The values of `x_1, ..., x_m` are free, since `ζ` is a rational coordinate system. The elements `w, x_1, ..., x_m` are algebraically independent, so `w` is transcendental over `k(x)`. Each value of `K_0` is a value of `ν`, so the value group of `ν` is the value group of `V`. The field `K_0` is dense in `G`, so `V` and `G` have isomorphic value groups (`Valuation.IsEquiv.orderMonoidIso` and `Singularity.DenseSubfield.image_eq_range`). Thus the value group of `ν` is not finitely generated.

The field `K_0 = k(ζ)` is purely transcendental over `k`, so `ζ` is a `p`-basis of `K_0` (`Singularity.Algebra.isPBasis_of_algebraicIndependent`). The family `w` is a `p`-basis of `G`, so the subfamily `c = (w_i : i ≠ j)` is `p`-independent in `G` and thus in `K_0` (`Singularity.T3RationalDense.linearIndependent_pmon_of_map`). The derivations `∂/∂ζ_l` of `K_0` and `c` give the minor derivation `D'` (`Singularity.T3MinorDerivation.minorDerivation`). It maps `k[ζ]` into itself, it is not zero, and it kills `E_0`. The field `E_0` over `k` has `K_0^p ⊆ E_0` and `[K_0 : E_0] = p` (`Singularity.T3StepFieldOver.isPStep_stepFieldOver`).

## The scope

* The one named hypothesis is `Singularity.T3RationalMProof.LimitStepFactsRF m`, the input of Lemma 7.5.21 in Setting RF (a form of `Singularity.T3CaseAInfinite.LimitStepFacts`). `Singularity.T3RankOneDefectless.limitStepFactsRF_holds` proves it (#1013). `#print axioms` of the main results shows only `propext`, `Classical.choice` and `Quot.sound`.

## References

* The handbook, Volume 9, Lemma 7.4.10, Theorem 7.4.9 and Section 6.7 (Theorem 6.7.4).
* The research notes on Target T3: A11 (links L1 to L9) and D12-assembly-plan.md.
-/

open scoped NNReal

open IntermediateField Module

universe u

namespace Singularity

namespace T3CoordinateStep

open Finset Singularity.Algebra T3RationalComplete T3PBasisBridge T3MinorDerivation T3StepFieldOver
  T3RFChartStep T3RationalMProof T3RationalSetting T3Assembly

/-! ### The coordinates as elements of `k(ζ)` -/

section Coord

variable (k : Type*) {G : Type*} [Field k] [Field G] [Algebra k G] {n : ℕ} {ζ : Fin n → G}

/-- **The coordinate `ζ_i` of `K_0 = k(ζ)`.** -/
def coord (ζ : Fin n → G) (i : Fin n) : adjoin k (Set.range ζ) :=
  ⟨ζ i, subset_adjoin k _ (Set.mem_range_self i)⟩

@[simp]
theorem coe_coord (i : Fin n) : (coord k ζ i : G) = ζ i :=
  rfl

@[simp]
theorem algebraMap_coord (i : Fin n) : algebraMap (adjoin k (Set.range ζ)) G (coord k ζ i) = ζ i :=
  rfl

variable {k}

/-- The coordinates of `K_0` are algebraically independent over `k`. -/
theorem algebraicIndependent_coord (hζ : AlgebraicIndependent k ζ) :
    AlgebraicIndependent k (coord k ζ) :=
  AlgebraicIndependent.of_comp (adjoin k (Set.range ζ)).val hζ

/-- **The coordinates generate `K_0`.** -/
theorem adjoin_range_coord : adjoin k (Set.range (coord k ζ)) = ⊤ := by
  refine eq_top_iff.mpr fun y _ => ?_
  have hy : (y : G) ∈ (adjoin k (Set.range (coord k ζ))).map (adjoin k (Set.range ζ)).val := by
    rw [adjoin_map, ← Set.range_comp]
    exact y.2
  obtain ⟨z, hz, hzy⟩ := (IntermediateField.mem_map _).mp hy
  rwa [show z = y from Subtype.ext hzy] at hz

/-- An element of `k[ζ]` in `G` is an element of `k[ζ]` in `K_0`. -/
theorem mem_algebraAdjoin_coord {y : adjoin k (Set.range ζ)}
    (hy : (y : G) ∈ Algebra.adjoin k (Set.range ζ)) :
    y ∈ Algebra.adjoin k (Set.range (coord k ζ)) := by
  have h : (y : G) ∈ (Algebra.adjoin k (Set.range (coord k ζ))).map (adjoin k (Set.range ζ)).val := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]
    exact hy
  obtain ⟨z, hz, hzy⟩ := Subalgebra.mem_map.mp h
  rwa [show z = y from Subtype.ext hzy] at hz

/-- **The coordinates are a `p`-basis of `K_0`.** The field `K_0 = k(ζ)` is purely transcendental over `k`. -/
theorem isPBasis_coord {p : ℕ} [Fact p.Prime] [CharP (adjoin k (Set.range ζ)) p]
    [DecidableEq (adjoin k (Set.range ζ))] (hζ : AlgebraicIndependent k ζ) :
    IsPBasis k p (univ.image (coord k ζ)) := by
  have : Algebra.IsSeparable (adjoin k (Set.range (coord k ζ))) (adjoin k (Set.range ζ)) :=
    ⟨fun y => by
      have hy : y ∈ adjoin k (Set.range (coord k ζ)) := by
        rw [adjoin_range_coord]
        exact mem_top
      exact isSeparable_algebraMap (⟨y, hy⟩ : adjoin k (Set.range (coord k ζ)))⟩
  exact isPBasis_of_algebraicIndependent (algebraicIndependent_coord hζ)

end Coord

/-! ### Distinct entries -/

section Distinct

variable {K : Type*} [Field K] {p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The entries of a `p`-independent family are distinct.** For `p > 1` the entry `ζ_a` is the `p`-monomial with the exponent `1` at `a` and `0` elsewhere. -/
theorem injective_of_linearIndependent_pmon (hp : 1 < p) {ζ : ι → K}
    (h : LinearIndependent (pthPowers K p) (pmon p ζ)) : Function.Injective ζ := by
  let β : ι → ι → Fin p := fun a i => if i = a then ⟨1, hp⟩ else ⟨0, by omega⟩
  have key : ∀ a, pmon p ζ (β a) = ζ a := fun a => by
    rw [pmon, mon, prod_eq_single a]
    · simp [β, pexp]
    · intro b _ hb
      simp [β, pexp, hb]
    · simp
  intro a b hab
  have hβ := h.injective (show pmon p ζ (β a) = pmon p ζ (β b) by rw [key a, key b, hab])
  by_contra hne
  have h2 := congrFun hβ a
  simp [β, hne] at h2

end Distinct

/-! ### The value group -/

section ValueGroup

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {V : ValuationSubring K} {r : ℕ}
  {x : Fin r → K} {w : K}

/-- **The value group of `ν` is full.** If `K = k(x, w)`, then each value of `K` is a value of `ν = rfValuation k V x w`. -/
theorem valueGroup_rfValuation_eq_top (hK : adjoin k (insert w (Set.range x)) = ⊤) :
    T3AdmissibleSequence.valueGroup (T3RFKeyChain.rfValuation k V x w) = ⊤ := by
  refine eq_top_iff.mpr fun u _ => ?_
  obtain ⟨c, hc⟩ := V.valuation_surjective u.1
  refine mem_valueGroup_of_mem_adjoin ?_ hc.symm
  rw [hK]
  exact mem_top

end ValueGroup

section Dense

variable {k G : Type*} [Field k] [Field G] [Algebra k G] {v : Valuation G ℝ≥0}

/-- **The value group of a dense subfield.** Let `E` be a dense subfield of `G`, and let `V` be a valuation subring of `E` of a valuation equivalent to the restriction of `v`. If the value group of `V` is finitely generated, then the value group of `v` is finitely generated. -/
theorem fg_valueGroup_of_fg_units {E : IntermediateField k G} (hE : DenseSubfield v E.toSubfield)
    {V : ValuationSubring E} (hV : (v.comap (algebraMap E G)).IsEquiv V.valuation)
    (h : Group.FG V.ValueGroupˣ) : (v : G →*₀ ℝ≥0).valueGroup.FG := by
  set v' := v.comap (algebraMap E G)
  have e1 : MonoidWithZeroHom.valueGroup (v' : E →*₀ ℝ≥0) ≃*
      MonoidWithZeroHom.valueGroup (V.valuation : E →*₀ V.ValueGroup) :=
    WithZero.unitsWithZeroEquiv.symm.trans ((Units.mapEquiv
      (hV.orderMonoidIso).toMulEquiv).trans WithZero.unitsWithZeroEquiv)
  have htop : MonoidWithZeroHom.valueGroup (V.valuation : E →*₀ V.ValueGroup) = ⊤ := by
    rw [eq_top_iff]
    intro b _
    exact MonoidWithZeroHom.mem_valueGroup _ (V.valuation_surjective b.1)
  have e : MonoidWithZeroHom.valueGroup (v' : E →*₀ ℝ≥0) ≃* V.ValueGroupˣ :=
    e1.trans ((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv)
  have h1 : Group.FG (MonoidWithZeroHom.valueGroup (v' : E →*₀ ℝ≥0)) :=
    Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  have hrange : Set.range v' = Set.range v := by
    rw [← DenseSubfield.image_eq_range hE]
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, z.2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  have heq : MonoidWithZeroHom.valueGroup (v' : E →*₀ ℝ≥0) =
      MonoidWithZeroHom.valueGroup (v : G →*₀ ℝ≥0) := by
    unfold MonoidWithZeroHom.valueGroup
    congr 1
    ext b
    change (b : ℝ≥0) ∈ Set.range v' ↔ (b : ℝ≥0) ∈ Set.range v
    rw [hrange]
  rw [← heq]
  exact (Group.fg_iff_subgroup_fg _).mp h1

end Dense

/-! ### The step field of `k(ζ)` -/

section Step

variable {p m : ℕ} {k G Ω : Type u} [Field k] [Field G] [Algebra k G] {v : Valuation G ℝ≥0}
  {ζ : Fin (m + 1) → G} {w : Fin (m + 1) → G} {j : Fin (m + 1)}

/-- **The elements `w_i` with `i ≠ j` in `K_0`.** If `w_i ∈ k[ζ]` for `i ≠ j`, then `c_i = w_{j.succAbove i}` is an element of `K_0 = k(ζ)`. -/
def stepCoord (hwζ : ∀ i ≠ j, w i ∈ Algebra.adjoin k (Set.range ζ)) (i : Fin m) :
    adjoin k (Set.range ζ) :=
  ⟨w (j.succAbove i), algebra_adjoin_le_adjoin k _ (hwζ _ (Fin.succAbove_ne j i))⟩

@[simp]
theorem coe_stepCoord (hwζ : ∀ i ≠ j, w i ∈ Algebra.adjoin k (Set.range ζ)) (i : Fin m) :
    (stepCoord hwζ i : G) = w (j.succAbove i) :=
  rfl

/-- **HR for the step field of `k(ζ)`** (Volume 9, Theorem 6.7.4 in Setting RF, with Lemma 7.4.10, part 1, and links L2 to L8 of the note A11). Let `G` be a rational complete field of rational rank `m` with a rational coordinate system `ζ`, and let the value group of `G` be not finitely generated. Let `V` be a valuation subring of `K_0 = k(ζ)` of a valuation equivalent to the restriction of `v`, and let `W` extend `V` to an algebraically closed field `Ω`. Let `w` be a `p`-basis of `G` with `w_i ∈ k[ζ]` for `i ≠ j`. Then the step field `E_0 = k K_0^p(w_i : i ≠ j)` of `K_0` has the property HR for the restriction of `V`. -/
theorem hasRationalHenselianSubfield_stepFieldOver [hp : Fact p.Prime] [IsAlgClosed k] [CharP k p]
    (hLS : LimitStepFactsRF.{u} m)
    (hG : IsRationalCompleteField k v m) (hζ : IsRationalCoordinateSystem k v ⊤ ζ)
    (hnfg : ¬ (v : G →*₀ ℝ≥0).valueGroup.FG) [CharP G p] (hw : IsPBasisFamily p w)
    (hwζ : ∀ i ≠ j, w i ∈ Algebra.adjoin k (Set.range ζ))
    [DecidableEq (adjoin k (Set.range ζ))] {V : ValuationSubring (adjoin k (Set.range ζ))}
    (hVK : (v.comap (algebraMap (adjoin k (Set.range ζ)) G)).IsEquiv V.valuation) [Field Ω]
    [IsAlgClosed Ω] [Algebra (adjoin k (Set.range ζ)) Ω] [Algebra k Ω]
    [IsScalarTower k (adjoin k (Set.range ζ)) Ω] {W : ValuationSubring Ω}
    (hW : W.comap (algebraMap (adjoin k (Set.range ζ)) Ω) = V) :
    HasRationalHenselianSubfield m k (stepFieldOver k p (stepCoord hwζ))
      (V.comap (algebraMap (stepFieldOver k p (stepCoord hwζ)) (adjoin k (Set.range ζ)))) W := by
  have : CharP (adjoin k (Set.range ζ)) p :=
    charP_of_injective_algebraMap (algebraMap k (adjoin k (Set.range ζ))).injective p
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set ζ' := coord k ζ with hζ'def
  set c := stepCoord hwζ with hcdef
  -- The algebra structure of `V` over `k`.
  have hk : ∀ a : k, algebraMap k (adjoin k (Set.range ζ)) a ∈ V := fun a => by
    rw [← ValuationSubring.valuation_le_one_iff, ← hVK.le_one_iff_le_one, Valuation.comap_apply,
      ← IsScalarTower.algebraMap_apply]
    by_cases ha : a = 0
    · rw [ha, map_zero, map_zero]
      exact zero_le_one
    · exact (hG.1 a ha).le
  let : Algebra k V := ((algebraMap k (adjoin k (Set.range ζ))).codRestrict V hk).toAlgebra
  have : IsScalarTower k V (adjoin k (Set.range ζ)) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hT := isT2Data_adjoin_range hG hζ hVK
  -- The coordinates.
  have hζ'alg : AlgebraicIndependent k ζ' := algebraicIndependent_coord hζ.2.1
  have hζ'inj : Function.Injective ζ' := hζ'alg.injective
  have hP : IsPBasis k p (univ.image ζ') := isPBasis_coord hζ.2.1
  have hrange : insert (ζ' 0) (Set.range fun i : Fin m => ζ' i.succ) = Set.range ζ' := by
    rw [← Fin.range_cons]
    exact congrArg Set.range (Fin.cons_self_tail ζ')
  have hK : adjoin k (insert (ζ' 0) (Set.range fun i : Fin m => ζ' i.succ)) = ⊤ := by
    rw [hrange]
    exact adjoin_range_coord
  -- Setting RF.
  have hx0 : ∀ i : Fin m, ζ' i.succ ≠ 0 := fun i h => hζ.2.2.1 i (by
    have h' := congrArg (fun y : adjoin k (Set.range ζ) => v (y : G)) h
    simpa [hζ'def] using h')
  have hfree : T1DescentAssembly.HasFreeValues V fun i : Fin m => ζ' i.succ := fun a ha => by
    refine hζ.2.2.2.1 a ?_
    have h1 := hVK.eq_one_iff_eq_one.mpr ha
    simpa only [laurentMonomial, Valuation.comap_apply, map_prod, map_zpow₀, hζ'def,
      algebraMap_coord] using h1
  have hind : AlgebraicIndependent k fun o : Option (Fin m) => o.elim (ζ' 0) fun i => ζ' i.succ := by
    have h := hζ'alg.comp _ (finSuccEquiv m).symm.injective
    convert h using 1
    funext o
    cases o <;> simp
  have hres := hT.residue_surjective
  have hVd := hT.ringKrullDim_eq
  -- The family `c`.
  have hcinj : Function.Injective c := fun a b hab =>
    Fin.succAbove_right_injective (injective_of_linearIndependent_pmon hp.out.one_lt hw.1
      (congrArg Subtype.val hab))
  have hcind : IsPIndependent k p (univ.image c) := by
    refine (T3PBasisBridge.isPIndependent_image_iff hcinj).2
      (T3RationalDense.linearIndependent_pmon_of_map (algebraMap (adjoin k (Set.range ζ)) G) c ?_)
    exact linearIndependent_pmon_comp hw.1 Fin.succAbove_right_injective
  have hcadj : ∀ i, c i ∈ Algebra.adjoin k (Set.range ζ') := fun i =>
    mem_algebraAdjoin_coord (hwζ _ (Fin.succAbove_ne j i))
  -- The minor derivation.
  let d : Fin (m + 1) → Derivation k (adjoin k (Set.range ζ)) (adjoin k (Set.range ζ)) :=
    fun l => pBasisDerivation hP fun b => if (b : adjoin k (Set.range ζ)) = ζ' l then 1 else 0
  have hd : ∀ l l', d l (ζ' l') = if l' = l then 1 else 0 := fun l l' => by
    rw [show d l (ζ' l') = _ from pBasisDerivation_apply hP _
      ⟨ζ' l', mem_image_of_mem _ (mem_univ l')⟩]
    by_cases hl : l' = l
    · subst hl
      simp
    · simp [hl, hζ'inj.ne hl]
  obtain ⟨b, -, hB⟩ := exists_insert_isPBasis c hP hζ'inj hcind hcinj
  refine hasRationalHenselianSubfield_of_settingRF hp.out hres hVd hW ⟨hx0, hfree⟩
    (T3RFKeyChain.transcendental_of_algebraicIndependent hind) hK ?_
    (hLS k _ V hVd hres _ _ hx0 hfree hind) ?_ (isPStep_stepFieldOver c hP hζ'inj hcind hcinj)
    (minorDerivation d c) (minorDerivation_ne_zero c hd hB)
    (minorDerivation_apply_eq_zero_of_mem d c) ?_ hP ?_
  · rw [hT.trdeg, Nat.cast_add, Nat.cast_one]
  · intro hfg
    rw [valueGroup_rfValuation_eq_top hK] at hfg
    exact hnfg (fg_valueGroup_of_fg_units
      (T3RationalDense.denseSubfield_comap_top_iff.mp hζ.2.2.2.2) hVK (Group.fg_def.mpr hfg))
  · rw [hrange]
    rintro _ ⟨l, rfl⟩
    exact minorDerivation_apply_mem_adjoin c hd hcadj l
  · intro e he
    obtain ⟨l, -, rfl⟩ := mem_image.mp he
    refine Fin.cases (Or.inl rfl) (fun i => Or.inr ⟨i, rfl⟩) l

end Step

end T3CoordinateStep

end Singularity
