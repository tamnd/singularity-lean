/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Singularity.Valuation.Extension.Defect
import Singularity.Valuation.Extension.HenselizationImmediate
import Singularity.Valuation.T1MonomialAlgMax
import Singularity.Valuation.T3QuotedInputs

/-!
# The theorem of Knaf and Kuhlmann from the stability theorem (box L3)

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box L3. It proves the quoted input `Singularity.T3QuotedInputs.KnafKuhlmannTrivialBase` (Volume 9, Theorem 7.4.14 of the handbook, [KK05, Theorem 3.4]) from the named hypothesis `Singularity.T3QuotedInputs.AbhyankarDefectless`. The hypothesis says that the henselization of `k(z)` is defectless when the values of `z` are free (Volume 9, Corollary 5.12.4, part 1, of the handbook, and [Kuh10, Theorem 1.1] in the Abhyankar case). So the quoted input [KK05] goes away, and only the stability theorem stays as a quoted input.

## Main results

* `exists_basis_of_nsmul_mem_span`: let `G` be a subgroup of a torsion free abelian group, with `ρ` elements `g_i ∈ G` that are linearly independent over `ℤ`, and let `n • G` be in the subgroup that the `g_i` generate, for some `n ≠ 0`. Then `G` is free of rank `ρ`: there are `b_1, ..., b_ρ ∈ G`, linearly independent over `ℤ`, that generate `G`.
* `hasFreeValues_iff`: the values of `z` are free (`HasFreeValues`) if and only if the values `v(z_i)`, written additively, are linearly independent over `ℤ`.
* `mem_span_of_mem_valueGroup_adjoin`: when the values of `z` are free, the value group of `k(z)` is the subgroup that the values `v(z_i)` generate (one inclusion, which is the one that the proof uses).
* `isIntegral_of_trdeg`: if `F` has the transcendence degree `ρ` over `k` and `x_1, ..., x_ρ ∈ F` are algebraically independent, then each element of `F` is algebraic over `k(x)`.
* `exists_valueBasis`: Theorem 7.4.14 without the henselization. If `F` is finitely generated of transcendence degree `ρ` over `k` and has `ρ` elements with free values, then it has `y_1, ..., y_ρ` with free values that generate the value group of `F`.
* `le_henselization_of_isDefectlessIn`: if `K ⊆ F`, `F` is algebraic over `K`, the value group of `F` is the value group of `K`, and the henselization of `K` is defectless, then `F` is in the henselization of `K`.
* `exists_free_basis_of_isDefectlessIn`: the conclusion of Theorem 7.4.14 for one valuation ring `W`, when the henselization of `k(z)` is defectless for each `z` with free values.
* `knafKuhlmannTrivialBase_of_abhyankarDefectless`: `AbhyankarDefectless → KnafKuhlmannTrivialBase`.
* `knafKuhlmannTrivialBaseRankOne_of_abhyankarDefectlessRankOne`: the same for a valuation with an archimedean value group, `AbhyankarDefectlessRankOne → KnafKuhlmannTrivialBaseRankOne`.

## The proof

Let `F = k(T)` with `T` finite, of transcendence degree `ρ` over `k`, and let `z_1, ..., z_ρ ∈ F` have free values. Distinct Laurent monomials in `z` have distinct values, so `z` is algebraically independent over `k`, and `F` is finite over `K_0 = k(z)`. By the dominant monomial (Volume 9, Section 3.53 of the handbook), the value group `Γ_{K_0}` is the group `⊕ ℤ v(z_i)`. By the fundamental inequality (Volume 3, Corollary 2.1.3 of the handbook) the index `n = (Γ_{K_0(T)} : Γ_{K_0})` is finite, so `n Γ_F ⊆ ⊕ ℤ v(z_i)`. The value group is torsion free, so `Γ_F` is free of rank `ρ`. Choose `y_i ∈ F` with values that are a basis of `Γ_F`. Then `y` has free values, so it is algebraically independent, and `Γ_{k(y)} = Γ_F`.

Let `H = h_Ω(k(y))` and `M = H(T)`. Then `F ⊆ M`, and `M` is finite over `H`. The field `M` is in the henselization `h_Ω(F)`, which is an immediate extension of `F` (Volume 3, Theorem 3.4.11 of the handbook). So `Γ_M = Γ_F = Γ_{k(y)} ⊆ Γ_H`, and `e = 1`. The residue field of `W` is `k`, so `f = 1`. The hypothesis `AbhyankarDefectless` says that `H` is defectless, so `[M : H] = e f = 1`, and `F ⊆ M = H`. This is Theorem J13.2 of the research notes of the project, which a referee checked.

## The scope of the result

* The named hypothesis `AbhyankarDefectless` is the generalized stability theorem of Kuhlmann [Kuh10, Theorem 1.1] in the Abhyankar case. It is not proved here. Box L1 of issue #673 uses the same hypothesis.
* The final assembly of Target T3 still uses `KnafKuhlmannTrivialBase` as a field of `Singularity.T3QuotedInputs.T3SplitDiscHypotheses`. The change of the assembly to `AbhyankarDefectless` is box A4.
* `#print axioms knafKuhlmannTrivialBase_of_abhyankarDefectless` shows only `propext`, `Classical.choice` and `Quot.sound`.

## References

* The handbook, Volume 9, Theorem 7.4.14 (Theorem 6.9.4 and Theorem 2.6.5), Section 3.53, Corollary 5.12.4, Theorem 5.11.8 and Theorem 5.12.3, and Volume 3, Corollary 2.1.3 and Theorem 3.4.11.
* [KK05] H. Knaf and F.-V. Kuhlmann, Abhyankar places admit local uniformization in any characteristic, Ann. Sci. École Norm. Sup. 38 (2005), Theorem 3.4.
* [Kuh10] F.-V. Kuhlmann, Elimination of ramification I: the generalized stability theorem, Trans. Amer. Math. Soc. 362 (2010), Theorem 1.1.
-/

open IntermediateField Module

namespace Singularity

namespace T3KnafKuhlmannFromStability

open T1DescentAssembly T3QuotedInputs

universe u

/-! ### Free abelian groups of finite rank -/

section Lattice

variable {A : Type*} [AddCommGroup A] [Module.IsTorsionFree ℤ A]

/-- **A group between a lattice and its `1/n` multiple is free** (the step `Γ_F ≅ ℤ^ρ` of the proof of Theorem 7.4.14). Let `A` be a torsion free abelian group, let `g_1, ..., g_ρ ∈ G` be linearly independent over `ℤ`, and let `n • a` be in the span of the `g_i` for each `a ∈ G`, with `n ≠ 0`. Then `G` has a basis `b_1, ..., b_ρ` over `ℤ`. The map `a ↦ n • a` embeds `G` in a free group of rank `ρ`, so `G` is finitely generated, torsion free and of rank `ρ`. -/
theorem exists_basis_of_nsmul_mem_span {ρ n : ℕ} {g : Fin ρ → A} (hg : LinearIndependent ℤ g)
    {G : Submodule ℤ A} (hgG : ∀ i, g i ∈ G) (hn : n ≠ 0)
    (hG : ∀ a ∈ G, n • a ∈ Submodule.span ℤ (Set.range g)) :
    ∃ b : Fin ρ → A, (∀ i, b i ∈ G) ∧ LinearIndependent ℤ b ∧
      ∀ a ∈ G, a ∈ Submodule.span ℤ (Set.range b) := by
  let φ : G →ₗ[ℤ] Submodule.span ℤ (Set.range g) :=
    LinearMap.codRestrict _ ((DistribSMul.toLinearMap ℤ A n).comp G.subtype) fun a => hG a a.2
  have hφ : Function.Injective φ := by
    intro a b hab
    exact Subtype.ext (AddSubgroup.distribSMulToLinearMap_injective_of_isTorsionFree hn
      (congrArg Subtype.val hab))
  have : Module.Finite ℤ (Submodule.span ℤ (Set.range g)) :=
    Module.Finite.span_of_finite ℤ (Set.finite_range g)
  have : Module.Finite ℤ G := Module.Finite.of_injective φ hφ
  have hrank : finrank ℤ G = ρ := by
    refine le_antisymm ?_ ?_
    · calc finrank ℤ G ≤ finrank ℤ (Submodule.span ℤ (Set.range g)) :=
            LinearMap.finrank_le_finrank_of_injective hφ
        _ = ρ := by rw [finrank_span_eq_card hg, Fintype.card_fin]
    · have hg' : LinearIndependent ℤ fun i => (⟨g i, hgG i⟩ : G) :=
        LinearIndependent.of_comp G.subtype hg
      simpa using hg'.fintype_card_le_finrank
  let B := Module.finBasisOfFinrankEq ℤ G hrank
  refine ⟨fun i => B i, fun i => (B i).2, B.linearIndependent.map' G.subtype G.ker_subtype,
    fun a ha => ?_⟩
  refine (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨B.repr ⟨a, ha⟩, ?_⟩
  have h := congrArg Subtype.val (B.sum_repr ⟨a, ha⟩)
  rw [Submodule.coe_sum] at h
  simpa only [Submodule.coe_smul] using h

end Lattice

/-! ### Values written additively -/

section Values

variable {Ω : Type*} [Field Ω] (W : ValuationSubring Ω)

open Classical in
/-- The value `v(x)` of a nonzero `x`, as an element of the group of units of the value group of `W`, written additively. The value of `0` is set to `0`. -/
noncomputable def addValue (x : Ω) : Additive W.ValueGroupˣ :=
  if hx : x = 0 then 0
  else Additive.ofMul (Units.mk0 (W.valuation x) ((Valuation.ne_zero_iff _).2 hx))

variable {W}

theorem coe_toMul_addValue {x : Ω} (hx : x ≠ 0) :
    ((Additive.toMul (addValue W x) : W.ValueGroupˣ) : W.ValueGroup) = W.valuation x := by
  rw [addValue, dite_eq_right hx, toMul_ofMul, Units.val_mk0]

theorem addValue_eq_iff {x y : Ω} (hx : x ≠ 0) (hy : y ≠ 0) :
    addValue W x = addValue W y ↔ W.valuation x = W.valuation y := by
  rw [← coe_toMul_addValue hx, ← coe_toMul_addValue hy]
  exact ⟨fun h => by rw [h], fun h => Additive.toMul.injective (Units.ext h)⟩

theorem addValue_one : addValue W (1 : Ω) = 0 :=
  Additive.toMul.injective (Units.ext (by
    rw [coe_toMul_addValue one_ne_zero, map_one, toMul_zero, Units.val_one]))

theorem addValue_eq_zero_iff {x : Ω} (hx : x ≠ 0) : addValue W x = 0 ↔ W.valuation x = 1 := by
  rw [← addValue_one, addValue_eq_iff hx one_ne_zero, map_one]

theorem addValue_div {x y : Ω} (hx : x ≠ 0) (hy : y ≠ 0) :
    addValue W (x / y) = addValue W x - addValue W y :=
  Additive.toMul.injective (Units.ext (by
    rw [coe_toMul_addValue (div_ne_zero hx hy), toMul_sub, Units.val_div_eq_div_val,
      coe_toMul_addValue hx, coe_toMul_addValue hy, map_div₀]))

/-- The value of the Laurent monomial `z ^ a` is `Σ_i a_i v(z_i)`. -/
theorem addValue_laurentMonomial {n : ℕ} {z : Fin n → Ω} (hz : ∀ i, z i ≠ 0) (a : Fin n → ℤ) :
    addValue W (laurentMonomial z a) = ∑ i, a i • addValue W (z i) := by
  refine Additive.toMul.injective (Units.ext ?_)
  rw [coe_toMul_addValue (laurentMonomial_ne_zero hz a), toMul_sum, Units.coe_prod, laurentMonomial,
    map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [toMul_zsmul, Units.val_zpow_eq_zpow_val, coe_toMul_addValue (hz i), map_zpow₀]

/-- **Free values** (the hypothesis of Theorem 7.4.14 of the handbook). The values of the nonzero elements `z_1, ..., z_n` are free in the sense of `HasFreeValues` if and only if they are linearly independent over `ℤ` in the value group, written additively. -/
theorem hasFreeValues_iff {n : ℕ} {z : Fin n → Ω} (hz : ∀ i, z i ≠ 0) :
    HasFreeValues W z ↔ LinearIndependent ℤ fun i => addValue W (z i) := by
  unfold HasFreeValues
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h c hc
    have h0 := h c (by
      rw [← addValue_eq_zero_iff (laurentMonomial_ne_zero hz c), addValue_laurentMonomial hz]
      exact hc)
    exact fun i => congrFun h0 i
  · intro h a ha
    funext i
    exact h a (by
      rw [← addValue_laurentMonomial hz, addValue_eq_zero_iff (laurentMonomial_ne_zero hz a)]
      exact ha) i

theorem addValue_mem_valueGroup {S : Subfield Ω} {x : Ω} (hx : x ∈ S) :
    addValue W x ∈ UnionLevels.valueGroup W S := by
  by_cases h0 : x = 0
  · rw [addValue, dite_eq_left h0]
    exact zero_mem _
  · exact ⟨x, hx, (coe_toMul_addValue h0).symm⟩

theorem exists_addValue_eq {S : Subfield Ω} {a : Additive W.ValueGroupˣ}
    (ha : a ∈ UnionLevels.valueGroup W S) : ∃ x ∈ S, x ≠ 0 ∧ addValue W x = a := by
  obtain ⟨x, hx, hxa⟩ := ha
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hxa
    exact Units.ne_zero _ hxa.symm
  exact ⟨x, hx, hx0, Additive.toMul.injective (Units.ext (by rw [coe_toMul_addValue hx0, hxa]))⟩

end Values

/-! ### Fields with free values -/

section Fields

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}

/-- **The value group of `k(z)`** (Volume 9, Section 3.53 of the handbook, the dominant monomial). Let the valuation be trivial on `k`, and let the values of `z` be free. Then each value of `k(z)` is in the subgroup that the values `v(z_i)` generate. A nonzero polynomial in `z` has the value of its dominant monomial, and each element of `k(z)` is a quotient of two polynomials. -/
theorem mem_span_of_mem_valueGroup_adjoin
    (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1) {n : ℕ} {z : Fin n → Ω}
    (hz : ∀ i, z i ≠ 0) (hfree : HasFreeValues W z) {a : Additive W.ValueGroupˣ}
    (ha : a ∈ UnionLevels.valueGroup W (adjoin k (Set.range z)).toSubfield) :
    a ∈ Submodule.span ℤ (Set.range fun i => addValue W (z i)) := by
  have hpoly : ∀ r ∈ Algebra.adjoin k (Set.range z), r ≠ 0 →
      addValue W r ∈ Submodule.span ℤ (Set.range fun i => addValue W (z i)) := by
    intro r hr hr0
    rw [Algebra.adjoin_range_eq_range_aeval] at hr
    obtain ⟨f, rfl⟩ := (AlgHom.mem_range _).1 hr
    have hf : f ≠ 0 := by
      rintro rfl
      exact hr0 (map_zero _)
    obtain ⟨d, -, -, hd⟩ := exists_valuation_aeval_eq_dominant W hz hk hfree hf
    rw [(addValue_eq_iff hr0 (laurentMonomial_ne_zero hz _)).2 hd, addValue_laurentMonomial hz]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨x, hx, hx0, rfl⟩ := exists_addValue_eq ha
  have hx' : x ∈ adjoin k (Set.range z) := hx
  obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.mp hx'
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hx0 (zero_div s)
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hx0 (div_zero r)
  rw [addValue_div hr0 hs0]
  exact Submodule.sub_mem _ (hpoly r hr hr0) (hpoly s hs hs0)

/-- **A transcendence basis** (the count of Theorem 7.4.14 of the handbook). Let `F` have the transcendence degree `ρ` over `k`, and let `x_1, ..., x_ρ ∈ F` be algebraically independent over `k`. Then each `a ∈ F` is integral over `k(x)`. Otherwise `a, x_1, ..., x_ρ` are `ρ + 1` algebraically independent elements of `F`. -/
theorem isIntegral_of_trdeg {F : IntermediateField k Ω} {ρ : ℕ} (htr : Algebra.trdeg k F = ρ)
    {x : Fin ρ → Ω} (hxF : ∀ i, x i ∈ F) (hx : AlgebraicIndependent k x) {a : Ω} (ha : a ∈ F) :
    IsIntegral (adjoin k (Set.range x)) a := by
  refine IsAlgebraic.isIntegral (isAlgebraic_adjoin_iff.2 ?_)
  by_contra htrans
  have hopt : AlgebraicIndependent k fun o : Option (Fin ρ) => o.elim a x :=
    AlgebraicIndependent.option_iff.2 ⟨hx, htrans⟩
  let y : Option (Fin ρ) → F := fun o => ⟨o.elim a x, by
    cases o with
    | none => exact ha
    | some i => exact hxF i⟩
  have hy : AlgebraicIndependent k y := AlgebraicIndependent.of_comp F.val hopt
  have hcard := hy.lift_cardinalMk_le_trdeg
  rw [htr] at hcard
  simp at hcard

/-- If `E ≤ E'`, then an element integral over `E` is integral over `E'`. -/
theorem isIntegral_of_le {E E' : IntermediateField k Ω} (h : E ≤ E') {x : Ω}
    (hx : IsIntegral E x) : IsIntegral E' x := by
  let : Algebra E E' := (inclusion h).toRingHom.toAlgebra
  have : IsScalarTower E E' Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hx.tower_top

/-- The field `K(T)`, for a finite set `T` of elements integral over `K`, is finite over `K`. -/
theorem le_and_relfinrank_ne_zero {K : IntermediateField k Ω} {T : Finset Ω}
    (hT : ∀ s ∈ (T : Set Ω), IsIntegral K s) :
    K.toSubfield ≤ ((adjoin K (T : Set Ω)).restrictScalars k).toSubfield ∧
      K.toSubfield.relfinrank ((adjoin K (T : Set Ω)).restrictScalars k).toSubfield ≠ 0 := by
  have hle : K ≤ (adjoin K (T : Set Ω)).restrictScalars k := fun x hx =>
    (adjoin K (T : Set Ω)).algebraMap_mem ⟨x, hx⟩
  refine ⟨fun x hx => hle hx, ?_⟩
  have : FiniteDimensional K (adjoin K (T : Set Ω)) := finiteDimensional_adjoin hT
  have heq : extendScalars hle = adjoin K (T : Set Ω) := IntermediateField.ext fun _ => Iff.rfl
  change IntermediateField.relfinrank K ((adjoin K (T : Set Ω)).restrictScalars k) ≠ 0
  rw [IntermediateField.relfinrank_eq_finrank_of_le hle, heq]
  exact Module.finrank_pos.ne'

/-- **A basis of the value group** (Volume 9, Theorem 7.4.14 of the handbook, the first half of the proof). Let the valuation be trivial on `k`, let `F = k(T)` have the transcendence degree `ρ` over `k`, and let `z_1, ..., z_ρ ∈ F` be nonzero with free values. Then there are nonzero `y_1, ..., y_ρ ∈ F` with free values such that the value group of `F` is the value group of `k(y)`.

By the fundamental inequality (Volume 3, Corollary 2.1.3), the index `n` of `Γ_{k(z)}` in `Γ_{k(z)(T)}` is finite. So `n Γ_F ⊆ Γ_{k(z)} = ⊕ ℤ v(z_i)`, and `Γ_F` is free of rank `ρ` (`exists_basis_of_nsmul_mem_span`). The elements `y_i` have the values of a basis of `Γ_F`. -/
theorem exists_valueBasis (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1)
    {F : IntermediateField k Ω} {T : Finset Ω} (hT : adjoin k (T : Set Ω) = F) {ρ : ℕ}
    (htr : Algebra.trdeg k F = ρ) {z : Fin ρ → Ω} (hzF : ∀ i, z i ∈ F) (hz0 : ∀ i, z i ≠ 0)
    (hzfree : HasFreeValues W z) :
    ∃ y : Fin ρ → Ω, (∀ i, y i ∈ F) ∧ (∀ i, y i ≠ 0) ∧ HasFreeValues W y ∧
      UnionLevels.valueGroup W F.toSubfield ≤
        UnionLevels.valueGroup W (adjoin k (Set.range y)).toSubfield := by
  have hzind := algebraicIndependent_of_valuation_laurentMonomial W hz0 hk hzfree
  have hTF : ∀ s ∈ (T : Set Ω), s ∈ F := by
    rw [← hT]
    exact fun s hs => subset_adjoin k (T : Set Ω) hs
  obtain ⟨hK0M, hfin0⟩ := le_and_relfinrank_ne_zero (K := adjoin k (Set.range z)) (T := T)
    fun s hs => isIntegral_of_trdeg htr hzF hzind (hTF s hs)
  have hFM0 : F ≤ (adjoin (adjoin k (Set.range z)) (T : Set Ω)).restrictScalars k := by
    rw [← hT, adjoin_le_iff]
    intro s hs
    exact (mem_restrictScalars k).2 (subset_adjoin (adjoin k (Set.range z)) (T : Set Ω) hs)
  obtain ⟨b, hbG, hbind, hbspan⟩ := exists_basis_of_nsmul_mem_span ((hasFreeValues_iff hz0).1 hzfree)
    (G := (UnionLevels.valueGroup W F.toSubfield).toIntSubmodule)
    (fun i => addValue_mem_valueGroup (hzF i))
    (UnionLevels.relIndex_le_relfinrank (V := W) hK0M hfin0).2
    fun a ha => mem_span_of_mem_valueGroup_adjoin hk hz0 hzfree
      (AddSubgroup.nsmul_relIndex_mem _ (UnionLevels.valueGroup_mono (fun _ h => hFM0 h) ha))
  choose y hyF hy0 hyb using fun i => exists_addValue_eq (hbG i)
  have hyb' : (fun i => addValue W (y i)) = b := funext hyb
  have hle : Submodule.span ℤ (Set.range b) ≤
      (UnionLevels.valueGroup W (adjoin k (Set.range y)).toSubfield).toIntSubmodule := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [← hyb i]
    exact addValue_mem_valueGroup (subset_adjoin k (Set.range y) ⟨i, rfl⟩)
  refine ⟨y, hyF, hy0, ?_, fun a ha => hle (hbspan a ha)⟩
  rw [hasFreeValues_iff hy0, hyb']
  exact hbind

variable [IsAlgClosed Ω]

/-- **The field is in the henselization** (Volume 9, Theorem 7.4.14 of the handbook, the second half of the proof). Let the residue field of `W` be `k`, let `K ⊆ F = k(T)` with each element of `T` integral over `K`, let the value group of `F` be in the value group of `K`, and let the henselization `H = h_Ω(K)` be defectless. Then `F ⊆ H`.

The field `M = H(T)` is finite over `H` and contains `F`. It is in `h_Ω(F)`, which has the value group of `F` (Volume 3, Theorem 3.4.11), so `e = (Γ_M : Γ_H) = 1`. The residue field of `M` is `k`, so `f = 1`. As `H` is defectless, `[M : H] = e f = 1`. -/
theorem le_henselization_of_isDefectlessIn
    (hres : ∀ a ∈ W, ∃ c : k, W.valuation (a - algebraMap k Ω c) < 1)
    {F : IntermediateField k Ω} {T : Finset Ω} (hT : adjoin k (T : Set Ω) = F)
    {K : IntermediateField k Ω} (hKF : K ≤ F) (hint : ∀ s ∈ (T : Set Ω), IsIntegral K s)
    (hΓ : UnionLevels.valueGroup W F.toSubfield ≤ UnionLevels.valueGroup W K.toSubfield)
    (hdef : UnionLevels.IsDefectlessIn W (henselization W.valuation K).toSubfield) :
    F ≤ henselization W.valuation K := by
  have hKH := isHenselizationIn_henselization W.valuation K
  have hFh := isHenselizationIn_henselization W.valuation F
  obtain ⟨hHM, hfin⟩ := le_and_relfinrank_ne_zero (K := henselization W.valuation K) (T := T)
    fun s hs => isIntegral_of_le hKH.le (hint s hs)
  have hFM : F ≤ (adjoin (henselization W.valuation K) (T : Set Ω)).restrictScalars k := by
    rw [← hT, adjoin_le_iff]
    intro s hs
    exact (mem_restrictScalars k).2 (subset_adjoin (henselization W.valuation K) (T : Set Ω) hs)
  have hHFh : henselization W.valuation K ≤ henselization W.valuation F :=
    hKH.le_of_isHenselianIn _ hFh.isHenselianIn (hKF.trans hFh.le)
  have hMFh : (adjoin (henselization W.valuation K) (T : Set Ω)).restrictScalars k ≤
      henselization W.valuation F := by
    have h1 : adjoin (henselization W.valuation K) (T : Set Ω) ≤ extendScalars hHFh := by
      rw [adjoin_le_iff]
      intro s hs
      exact hFh.le (by rw [← hT]; exact subset_adjoin k (T : Set Ω) hs)
    exact fun x hx => h1 hx
  have hΓH : UnionLevels.valueGroup W F.toSubfield ≤
      UnionLevels.valueGroup W (henselization W.valuation K).toSubfield :=
    hΓ.trans (UnionLevels.valueGroup_mono fun _ h => hKH.le h)
  have hval : UnionLevels.valueGroup W
      ((adjoin (henselization W.valuation K) (T : Set Ω)).restrictScalars k).toSubfield ≤
      UnionLevels.valueGroup W (henselization W.valuation K).toSubfield := by
    rintro a ⟨x, hx, hxa⟩
    have hx' : x ∈ henselizationOver (F := F) W := by
      have h2 := hMFh hx
      rwa [henselization, mem_restrictScalars, ValuationSubring.valuationSubring_valuation] at h2
    obtain ⟨c, hc⟩ := exists_valuation_algebraMap_eq_of_mem_henselizationOver W hx'
    exact hΓH (show a ∈ UnionLevels.valueGroup W F.toSubfield from
      ⟨algebraMap F Ω c, c.2, hc.trans hxa⟩)
  have hresM : UnionLevels.ResidueOver W (henselization W.valuation K).toSubfield
      ((adjoin (henselization W.valuation K) (T : Set Ω)).restrictScalars k).toSubfield := by
    intro y _ hy1
    obtain ⟨c, hc⟩ := hres y ((W.valuation_le_one_iff y).1 hy1.le)
    exact ⟨algebraMap k Ω c, (henselization W.valuation K).algebraMap_mem c, hc⟩
  have hd := hdef _ hHM hfin
  rw [AddSubgroup.relIndex_eq_one.2 hval,
    Subfield.relfinrank_eq_one_iff.2 (UnionLevels.residueSubfield_le_of_residueOver hresM),
    one_mul, Subfield.relfinrank_eq_one_iff] at hd
  exact fun x hx => hd (hFM hx)

end Fields

/-! ### The theorem of Knaf and Kuhlmann -/

/-- **The conclusion of Theorem 7.4.14 for one valuation ring** (Volume 9, Theorem 7.4.14 of the handbook, [KK05, Theorem 3.4], from Corollary 5.12.4, part 1). Let `W` be trivial on `k` with the residue field `k`, and let the henselization `h_Ω(k(z))` be defectless for each `z` with free values. Let `F` be finitely generated over `k`, of transcendence degree `ρ`, with `ρ` elements with free values. Then `F` has a transcendence basis `x` with free values such that `F ⊆ h_Ω(k(x))`.

Let `F = k(T)`. `exists_valueBasis` gives `y_1, ..., y_ρ ∈ F` with free values and `Γ_F = Γ_{k(y)}`. The elements `y_i` are algebraically independent, so `F` is algebraic over `k(y)`. The henselization `h_Ω(k(y))` is defectless, and `le_henselization_of_isDefectlessIn` gives `F ⊆ h_Ω(k(y))`. -/
theorem exists_free_basis_of_isDefectlessIn {k Ω : Type*} [Field k] [Field Ω] [IsAlgClosed Ω]
    [Algebra k Ω] {W : ValuationSubring Ω}
    (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1)
    (hres : ∀ a ∈ W, ∃ c : k, W.valuation (a - algebraMap k Ω c) < 1)
    (hdef : ∀ (m : ℕ) (z : Fin m → Ω), (∀ i, z i ≠ 0) → HasFreeValues W z →
      UnionLevels.IsDefectlessIn W (henselization W.valuation (adjoin k (Set.range z))).toSubfield)
    {F : IntermediateField k Ω} {ρ : ℕ} (hFG : F.FG) (htr : Algebra.trdeg k F = ρ)
    (hz : ∃ z : Fin ρ → Ω, (∀ i, z i ∈ F) ∧ (∀ i, z i ≠ 0) ∧ HasFreeValues W z) :
    ∃ x : Fin ρ → Ω, (∀ i, x i ∈ F) ∧ AlgebraicIndependent k x ∧ (∀ i, x i ≠ 0) ∧
      HasFreeValues W x ∧ ∀ a ∈ F, a ∈ henselization W.valuation (adjoin k (Set.range x)) := by
  obtain ⟨z, hzF, hz0, hzfree⟩ := hz
  obtain ⟨T, hT⟩ := hFG
  obtain ⟨y, hyF, hy0, hyfree, hΓ⟩ := exists_valueBasis hk hT htr hzF hz0 hzfree
  have hyind := algebraicIndependent_of_valuation_laurentMonomial W hy0 hk hyfree
  have hKF : adjoin k (Set.range y) ≤ F := by
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact hyF i
  have hTF : ∀ s ∈ (T : Set Ω), s ∈ F := by
    rw [← hT]
    exact fun s hs => subset_adjoin k (T : Set Ω) hs
  have hle := le_henselization_of_isDefectlessIn hres hT hKF
    (fun s hs => isIntegral_of_trdeg htr hyF hyind (hTF s hs)) hΓ (hdef ρ y hy0 hyfree)
  exact ⟨y, hyF, hyind, hy0, hyfree, fun a ha => hle ha⟩

/-- **The theorem of Knaf and Kuhlmann from the stability theorem** (Volume 9, Theorem 7.4.14 of the handbook, [KK05, Theorem 3.4], from Corollary 5.12.4, part 1, and [Kuh10, Theorem 1.1]). The named hypothesis `AbhyankarDefectless` gives the quoted input `KnafKuhlmannTrivialBase`.

Let `F = k(T)` have the transcendence degree `ρ` and `ρ` elements with free values. `exists_valueBasis` gives `y_1, ..., y_ρ ∈ F` with free values and `Γ_F = Γ_{k(y)}`. The elements `y_i` are algebraically independent, so `F` is algebraic over `k(y)`. `AbhyankarDefectless` says that `h_Ω(k(y))` is defectless, and `le_henselization_of_isDefectlessIn` gives `F ⊆ h_Ω(k(y))`. -/
theorem knafKuhlmannTrivialBase_of_abhyankarDefectless (hAD : AbhyankarDefectless.{u}) :
    KnafKuhlmannTrivialBase.{u} := by
  intro k Ω _ _ _ _ _ W hk hres F ρ hFG htr hz
  exact exists_free_basis_of_isDefectlessIn hk hres (hAD k Ω W hk hres) hFG htr hz

/-- **The theorem of Knaf and Kuhlmann in rank one** (Volume 9, Theorem 7.4.14 of the handbook, [KK05, Theorem 3.4], from Corollary 5.12.4, part 1). The statement `AbhyankarDefectlessRankOne` gives `KnafKuhlmannTrivialBaseRankOne`. The proof is the proof of `knafKuhlmannTrivialBase_of_abhyankarDefectless`, at a valuation ring with an archimedean value group. -/
theorem knafKuhlmannTrivialBaseRankOne_of_abhyankarDefectlessRankOne
    (hAD : AbhyankarDefectlessRankOne.{u}) : KnafKuhlmannTrivialBaseRankOne.{u} := by
  intro k Ω _ _ _ _ _ W hW hk hres F ρ hFG htr hz
  exact exists_free_basis_of_isDefectlessIn hk hres (hAD k Ω W hW hk hres) hFG htr hz

end T3KnafKuhlmannFromStability

end Singularity
