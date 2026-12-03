/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7ClassGeneral
import Singularity.Valuation.T7MonomialJacobian
import Singularity.Threefold.InseparableStep.PurelyInseparableStepStatement
import Singularity.Threefold.InseparableStep.Equation

/-!
# The tower of Target T7 inside the class C(n, k)

This file is part of the Lean work on Target T7 (milestone S14, issue #685). It proves the box B5 of Level 5: the tower of Volume 9, Theorem 2.8.3 of the handbook (Proposition 11.1.6 and Theorem 11.1.8 of the textbook), in the form where each field of the tower is in the class `C(n, k)` (Proposition 2.8.4, part 1).

## The setting

Let `k` be an algebraically closed field of characteristic `p`, and let `(F, ν)` be in the class `C(n, k)` (`Singularity.IsInT7Class k n V`). The theorem of Temkin is the hypothesis `Singularity.localUniformization_inseparable`, as in `Singularity.hasLocalUniformization_of_regularCenterInseparableStep`. The library does not prove it.

Target T7 (`Singularity.LocalUniformizationPthRootStep p n`) asks that local uniformization of `ν` on `K` passes to `K(a ^ (1/p))`. The tower needs a step with a regular center: if `ν` has a regular center on an affine model of `K/k` that contains `s`, then the extension of `ν` has a regular center on an affine model of `K(a ^ (1/p))/k` that contains `s`. This is Target T7 with a regular center (Definition 11.1.3 of the textbook), the statement `Singularity.RegularCenterPthRootStep p n` of this file. The class `C(n, k)` is a hypothesis on the field below the step, as in Target T7.

## Main definitions

* `Singularity.RegularCenterPthRootStep p n`: Target T7 with a regular center (Definition 11.1.3 of the textbook). It is a `Prop`, not an axiom.

## Main results

* `Singularity.localUniformizationPthRootStep_of_regularCenterPthRootStep`: Target T7 with a regular center gives Target T7 (Exercise 11.1.2 of the textbook).
* `Singularity.IsInT7Class.exists_pthRoot_tower`: **Theorem 2.8.3, parts 1 to 3, and Proposition 2.8.4, part 1.** The theorem of Temkin gives `q = p ^ N`, a field `K₀` with `F ^ q ⊆ K₀ ⊆ F` and a regular center of `ν` on `K₀` that contains `s ^ q`, and a tower `K₀ = M₀ ⊆ M₁ ⊆ ... ⊆ M_r = F` of steps `M_{i+1} = M_i(θ_i)` with `θ_i ^ p ∈ M_i`, `θ_i ∉ M_i` and `[M_{i+1} : M_i] = p`. Each field `M_i` with the restriction of `ν` is in `C(n, k)`.
* `Singularity.IsInT7Class.hasRegularCenter_step_of_regularCenterPthRootStep`: one step of degree `p` inside `F`.
* `Singularity.IsInT7Class.hasRegularCenter_of_regularCenterPthRootStep`: **Theorem 2.8.3, part 4, in the class.** Target T7 with a regular center moves a regular center up each finite purely inseparable tower inside `F`.
* `Singularity.hasLocalUniformization_of_regularCenterPthRootStep`: **Theorem 11.1.8, part 1, of the textbook.** The theorem of Temkin and Target T7 with a regular center give local uniformization for each pair of `C(n, k)`.
* `Singularity.IsInT7Class.hasLocalUniformization_of_localUniformizationPthRootStep`: Target T7 moves local uniformization up each finite purely inseparable tower inside `F`.
* `Singularity.hasLocalUniformization_of_monomialJacobianInDim`: **Corollary 2.8.15 in the class.** The theorem of Temkin and `MJ(n, k)` give local uniformization for each pair of `C(n, k)`. For `n = 4` these are the pairs of the open case of local uniformization in dimension 4.

## The proof

Let `s ⊆ V` be finite. The theorem of Temkin gives a finite purely inseparable extension `L` of `F` and a regular center of the extension of `ν` on `L` that contains `s`. The Frobenius descent (`Singularity.exists_intermediateField_hasRegularCenter_of_isPurelyInseparable`) gives `q = p ^ N`, the field `K₀ = L ^ q` with `F ^ q ⊆ K₀` and a regular center of `ν` on `K₀` that contains `s ^ q`. The extension `F/K₀` is finite and purely inseparable, so it is a tower of steps of degree `p` (`Singularity.exists_purelyInseparable_tower_from`). Each field `M` with `K₀ ⊆ M ⊆ F` has `[F : M] < ∞`, so `(M, ν)` is in `C(n, k)` (`Singularity.IsInT7Class.comap_of_finiteDimensional`).

A step `K ⊆ M` of degree `p` is `M = K(θ)` with `θ ^ p = a ∈ K` and `a ∉ K ^ p` (`Singularity.exists_adjoin_eq_top_of_finrank_eq_prime` and `Singularity.not_exists_pow_eq_of_pow_eq`). The pair `(K, ν)` is in the class, so Target T7 with a regular center for this step moves the regular center from `K` to `M`. An induction on `[F : K]` gives a regular center of `ν` on `F` that contains `s ^ q`. A regular local ring is integrally closed, so the center also takes in `s` (`Singularity.HasRegularCenter.union_of_pow_mem`).

For Exercise 11.1.2, let `L = K(z)` with `z ^ p = a`, and let `t ⊆ W` be finite. Then `y ^ p ∈ K` for each `y ∈ L`, and `y ^ p ∈ V` for `y ∈ t`. Local uniformization of `ν` gives a regular center on `K` that contains these elements. Target T7 with a regular center moves it to `L`, and the center takes in `t` because a regular local ring is integrally closed.

## What is not proved

* The theorem of Temkin and Target T7 with a regular center are hypotheses. The library proves neither of them for `n ≥ 4`.
* The file does not prove that Target T7 (`Singularity.LocalUniformizationPthRootStep p n`) and the theorem of Temkin give local uniformization in `C(n, k)`. Remark 11.1.9 of the textbook explains why the tower does not give this: the tower starts at the field `K₀ = L ^ q`, which depends on `s`, and there it has only one regular center, not local uniformization. The pair `(L, w)` is again in `C(n, k)`, so the argument is circular. The file proves the two parts that are true: Target T7 moves local uniformization up each finite purely inseparable tower in the class, and Target T7 with a regular center gives local uniformization in the class.
* Corollary 2.8.15, part 1, also needs Theorem 2.7.5 of the handbook for the valuations of rank at least 2 or with a residue field of positive transcendence degree. That theorem is not in Lean. The file proves the part for the pairs of `C(n, k)`.
* Part 3 of Proposition 2.8.4 (the ramification index of each step is `1` or `p`) is not in this file.

## References

* The handbook, Volume 9, Section 2.8 (Theorem 2.8.3, Proposition 2.8.4, Corollary 2.8.15).
* The textbook, Section 11.1 (Definition 11.1.3, Proposition 11.1.6, Theorem 11.1.8, Remark 11.1.9, Exercise 11.1.2).
* [Tem13] M. Temkin, *Inseparable local uniformization*, J. Algebra 373 (2013).
-/

open IntermediateField Module

universe u

namespace Singularity

section Statement

/-- **Target T7 with a regular center** (Definition 11.1.3 of the textbook), for the transcendence degree `n`. Let `k` be an algebraically closed field with `CharP k p`, let `K` be a function field over `k` with `trdeg_k K = n`, and let `V` be a valuation of `K/k` of rank 1 with residue field `k`. Let `a ∈ K` not be a `p`-th power, let `L` be an extension of `K` and of `k` with `z ∈ L`, `z ^ p = a` and `L = K[z]`, and let `W` be a valuation subring of `L` over `V`. Let `s ⊆ K` be finite. If `V` has a regular center on an affine model of `K/k` that contains `s`, then `W` has a regular center on an affine model of `L/k` that contains the image of `s`.

The hypotheses on `K`, `V`, `a`, `L`, `z` and `W` are the hypotheses of `Singularity.LocalUniformizationPthRootStep`. This is a definition of a proposition, not an axiom. It gives Target T7 (`Singularity.localUniformizationPthRootStep_of_regularCenterPthRootStep`). It is open for `n ≥ 4` and `p` prime. -/
def RegularCenterPthRootStep (p n : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = n →
      ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
        ringKrullDim V = 1 → Function.Surjective (algebraMap k (ResidueField V)) →
          ∀ a : K, (∀ b : K, b ^ p ≠ a) →
            ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (z : L),
              z ^ p = algebraMap K L a → Algebra.adjoin K {z} = ⊤ →
                ∀ W : ValuationSubring L, W.comap (algebraMap K L) = V →
                  ∀ s : Finset K, HasRegularCenter k V (s : Set K) →
                    HasRegularCenter k W (algebraMap K L '' (s : Set K))

end Statement

section Exercise

/-- **Target T7 with a regular center gives Target T7** (Exercise 11.1.2 of the textbook). Let `L = K(z)` with `z ^ p = a`, and let `t ⊆ W` be finite. Each `y ∈ L` has `y ^ p ∈ K` (`Singularity.T7ClassClosure.pow_mem_fieldRange_of_adjoin_eq_top`), and `y ^ p ∈ V` for `y ∈ t`. Local uniformization of `V` gives a regular center on `K` that contains these `p`-th powers. The step moves it to `L`, and the center takes in `t`, because a regular local ring is integrally closed. -/
theorem localUniformizationPthRootStep_of_regularCenterPthRootStep (p n : ℕ) [hp : Fact p.Prime]
    (h : RegularCenterPthRootStep.{u} p n) : LocalUniformizationPthRootStep.{u} p n := by
  classical
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hLU a ha L _ _ _ _ z hz hL W hW t ht
  have : ExpChar k p := ExpChar.prime hp.out
  have : ExpChar L p := expChar_of_injective_algebraMap (algebraMap k L).injective p
  have hq := T7ClassClosure.pow_mem_fieldRange_of_adjoin_eq_top hz hL
  choose c hc using fun y => RingHom.mem_fieldRange.1 (hq y)
  have hsV : ∀ x ∈ t.image c, x ∈ V := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rw [← hW, ValuationSubring.mem_comap, hc y]
    exact pow_mem (ht y hy) _
  have h1 := h k K hK htr V hV hres a ha L z hz hL W hW _ (hLU _ hsV)
  have h2 := h1.union_of_pow_mem t fun y hy =>
    ⟨p ^ 1, pow_ne_zero _ hp.out.ne_zero, c y, Finset.mem_coe.2 (Finset.mem_image_of_mem c hy),
      hc y⟩
  exact h2.mono Set.subset_union_right

end Exercise

namespace T7Tower

section Helpers

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {V : ValuationSubring F} [Algebra k V]
  [IsScalarTower k V F]

/-- The image of `k` in a field `K` between `k` and `F` lies in the restriction of `V`. -/
theorem algebraMap_mem_comap_of_isScalarTower {K : Type*} [Field K] [Algebra k K] [Algebra K F]
    [IsScalarTower k K F] (c : k) : algebraMap k K c ∈ V.comap (algebraMap K F) := by
  rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply k V F]
  exact (algebraMap k V c).2

/-- The structure of `k`-algebra on the restriction of `V` to a field `K` between `k` and `F`. -/
noncomputable abbrev comapAlgebra (K : Type*) [Field K] [Algebra k K] [Algebra K F]
    [IsScalarTower k K F] : Algebra k (V.comap (algebraMap K F)) :=
  ((algebraMap k K).codRestrict _ (algebraMap_mem_comap_of_isScalarTower (V := V))).toAlgebra

/-- **A step of degree `p` is a step `z ^ p = a`.** Let `M/K` be purely inseparable of degree `p` in characteristic `p`. Then `M = K[θ]` with `θ ^ p = a ∈ K`, and `a` is not a `p`-th power in `K`. -/
theorem exists_adjoin_eq_top_not_pow_of_finrank_eq {p : ℕ} [hp : Fact p.Prime] {K M : Type*} [Field K] [Field M] [Algebra K M]
    [CharP K p] [IsPurelyInseparable K M] (hfin : finrank K M = p) :
    ∃ (a : K) (θ : M), (∀ b : K, b ^ p ≠ a) ∧ θ ^ p = algebraMap K M a ∧
      Algebra.adjoin K {θ} = ⊤ := by
  have : FiniteDimensional K M := Module.finite_of_finrank_pos (by rw [hfin]; exact hp.out.pos)
  have : CharP M p := charP_of_injective_algebraMap (algebraMap K M).injective p
  have : ExpChar M p := ExpChar.prime hp.out
  obtain ⟨-, θ, a, -, -, hθ, hθK, htop, -⟩ := exists_adjoin_eq_top_of_finrank_eq_prime p ⊥ hfin
  refine ⟨a, θ, fun b hb => not_exists_pow_eq_of_pow_eq hθK hθ.symm ⟨b, hb⟩, hθ, ?_⟩
  exact (adjoin_simple_eq_top_iff_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic θ)).1 htop

/-- Local uniformization moves along a bijection `K → F`. -/
theorem hasLocalUniformization_of_bot_eq_top {K : Type*} [Field K] [Algebra k K] [Algebra K F]
    [IsScalarTower k K F] (hbot : (⊥ : IntermediateField K F) = ⊤)
    (h : HasLocalUniformization k (V.comap (algebraMap K F))) : HasLocalUniformization k V := by
  classical
  have hsurj : Function.Surjective (algebraMap K F) := fun x => by
    have hx : x ∈ (⊥ : IntermediateField K F) := hbot ▸ IntermediateField.mem_top
    exact IntermediateField.mem_bot.1 hx
  choose g hg using hsurj
  intro t ht
  have h1 := hasRegularCenter_of_bot_eq_top hbot V (h (t.image g) fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rw [ValuationSubring.mem_comap, hg]
    exact ht y hy)
  refine h1.mono fun y hy => ⟨g y, Finset.mem_coe.2 (Finset.mem_image_of_mem g hy), hg y⟩

end Helpers

end T7Tower

open T7Tower

section Tower

attribute [local instance] isScalarTower_intermediateField

variable {p n : ℕ} [hp : Fact p.Prime] {k F : Type u} [Field k] [IsAlgClosed k] [CharP k p]
  [Field F] [Algebra k F] {V : ValuationSubring F} [Algebra k V] [IsScalarTower k V F]

/-- **One step of degree `p` inside `F`** (Theorem 2.8.3, part 4, one step). Let `(F, V)` be in the class `C(n, k)`, and let `K ⊆ M` be fields between `k` and `F` with `[F : K] < ∞`, where `M/K` is purely inseparable of degree `p`. Assume Target T7 with a regular center. If `V ∩ K` has a regular center on an affine model of `K/k` that contains `s`, then `V ∩ M` has a regular center on an affine model of `M/k` that contains the image of `s`. The pair `(K, V ∩ K)` is in the class (`Singularity.IsInT7Class.comap_of_finiteDimensional`), and `M = K(θ)` with `θ ^ p ∈ K`. -/
theorem IsInT7Class.hasRegularCenter_step_of_regularCenterPthRootStep
    (hstep : RegularCenterPthRootStep.{u} p n) (hV : IsInT7Class k n V) {K M : Type u} [Field K]
    [Field M] [Algebra k K] [Algebra k M] [Algebra K M] [IsScalarTower k K M] [Algebra K F]
    [Algebra M F] [IsScalarTower k K F] [IsScalarTower K M F] [FiniteDimensional K F]
    [IsPurelyInseparable K M] (hfin : finrank K M = p) {s : Finset K}
    (h : HasRegularCenter k (V.comap (algebraMap K F)) (s : Set K)) :
    HasRegularCenter k (V.comap (algebraMap M F)) (algebraMap K M '' (s : Set K)) := by
  letI := comapAlgebra (V := V) K
  have : IsScalarTower k (V.comap (algebraMap K F)) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hK : IsInT7Class k n (V.comap (algebraMap K F)) := hV.comap_of_finiteDimensional rfl
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨a, θ, ha, hθ, hadj⟩ := exists_adjoin_eq_top_not_pow_of_finrank_eq (p := p) hfin
  have hW : (V.comap (algebraMap M F)).comap (algebraMap K M) = V.comap (algebraMap K F) := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  exact hstep k K hK.isFunctionField hK.trdeg_eq _ hK.ringKrullDim_eq
    hK.surjective_algebraMap_residueField a ha M θ hθ hadj _ hW s h

/-- **Theorem 2.8.3, part 4, in the class.** Let `k` be algebraically closed of characteristic `p`, let `(F, V)` be in the class `C(n, k)`, and let `K` be a field between `k` and `F` such that `F/K` is finite and purely inseparable. Assume Target T7 with a regular center (`Singularity.RegularCenterPthRootStep p n`). If `V ∩ K` has a regular center on an affine model of `K/k` that contains `s`, then `V` has a regular center on an affine model of `F/k` that contains the image of `s`.

The proof is an induction on `[F : K]`. Each step `K ⊆ M` of the tower has degree `p`, and the pair `(K, V ∩ K)` is in the class, because `[F : K] < ∞`. -/
theorem IsInT7Class.hasRegularCenter_of_regularCenterPthRootStep
    (hstep : RegularCenterPthRootStep.{u} p n) (hV : IsInT7Class k n V) {K : Type u} [Field K]
    [Algebra k K] [Algebra K F] [IsScalarTower k K F] [FiniteDimensional K F]
    [IsPurelyInseparable K F] (s : Finset K)
    (h : HasRegularCenter k (V.comap (algebraMap K F)) (s : Set K)) :
    HasRegularCenter k V (algebraMap K F '' (s : Set K)) := by
  classical
  suffices H : ∀ d : ℕ, ∀ (K : Type u) [Field K] [Algebra k K] [Algebra K F]
      [IsScalarTower k K F] [FiniteDimensional K F] [IsPurelyInseparable K F], finrank K F = d →
        ∀ s : Finset K, HasRegularCenter k (V.comap (algebraMap K F)) (s : Set K) →
          HasRegularCenter k V (algebraMap K F '' (s : Set K)) from H _ K rfl s h
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro K _ _ _ _ _ _ hd s h
  by_cases hbot : (⊥ : IntermediateField K F) = ⊤
  · exact hasRegularCenter_of_bot_eq_top hbot V h
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨r, E, θ, hE0, hEr, hstepE⟩ := exists_purelyInseparable_tower_from (K := K) p V ⊥
  have hr : r ≠ 0 := by
    rintro rfl
    exact hbot (hE0.symm.trans hEr)
  set M := E 1
  have hM : finrank K M = p := by
    obtain ⟨-, -, -, hrel, -⟩ := hstepE 0 (by omega)
    rwa [hE0, IntermediateField.relfinrank_bot_left] at hrel
  have hlt : finrank M F < d := by
    rw [← hd, ← Module.finrank_mul_finrank K M F, hM]
    exact lt_mul_of_one_lt_left Module.finrank_pos hp.out.one_lt
  have hWM := hV.hasRegularCenter_step_of_regularCenterPthRootStep hstep hM h
  rw [← Finset.coe_image] at hWM
  have h' := ih _ hlt M rfl _ hWM
  have hcomp : (fun x => algebraMap M F (algebraMap K M x)) = algebraMap K F :=
    funext fun x => (IsScalarTower.algebraMap_apply K M F x).symm
  rwa [Finset.coe_image, Set.image_image, hcomp] at h'

/-- **Theorem 2.8.3, parts 1 to 3, and Proposition 2.8.4, part 1: the tower stays in the class.** Let `k` be algebraically closed of characteristic `p`, let `(F, V)` be in the class `C(n, k)`, and let `s ⊆ V` be finite. Assume the theorem of Temkin (`Singularity.localUniformization_inseparable`), an explicit hypothesis that the library does not prove. Then there are `N` and a field `K₀` between `k` and `F` with these properties, where `q = p ^ N`.

1. `y ^ q ∈ K₀` for each `y ∈ F`, and `F/K₀` is finite and purely inseparable.
2. `V ∩ K₀` has a regular center on an affine model of `K₀/k` that contains the elements `y ^ q` for `y ∈ s`.
3. There is a tower `K₀ = E 0 ⊆ E 1 ⊆ ... ⊆ E r = F` with `E (i + 1) = E i (θ i)`, `θ i ∉ E i`, `θ i ^ p ∈ E i`, `[E (i + 1) : E i] = p` and `θ i ∈ V` (`Singularity.IsInseparableStep`).
4. Each field `M` between `K₀` and `F`, in particular each `E i`, is in the class `C(n, k)` with the restriction of `V`.

The field `K₀` is the image of `L` under `y ↦ y ^ q` for the field `L` of Temkin (`Singularity.exists_intermediateField_hasRegularCenter_of_isPurelyInseparable`). -/
theorem IsInT7Class.exists_pthRoot_tower (htem : localUniformization_inseparable.{u})
    (hV : IsInT7Class k n V) (s : Finset F) (hs : ∀ x ∈ s, x ∈ V) :
    ∃ (N : ℕ) (K₀ : IntermediateField k F) (hK₀ : ∀ y : F, y ^ p ^ N ∈ K₀),
      FiniteDimensional K₀ F ∧ IsPurelyInseparable K₀ F ∧
      HasRegularCenter k (V.comap (algebraMap K₀ F))
        ((s.image fun y => (⟨y ^ p ^ N, hK₀ y⟩ : K₀)) : Set K₀) ∧
      (∃ (r : ℕ) (E : ℕ → IntermediateField K₀ F) (θ : ℕ → F), E 0 = ⊥ ∧ E r = ⊤ ∧
        ∀ i < r, IsInseparableStep p V (E i) (E (i + 1)) (θ i)) ∧
      ∀ (M : IntermediateField K₀ F) [Algebra k (V.comap (algebraMap M F))]
        [IsScalarTower k (V.comap (algebraMap M F)) M], IsInT7Class k n (V.comap (algebraMap M F)) := by
  classical
  obtain ⟨L, _, _, _, _, hfin, hpi, W, hWV, h⟩ := htem k F hV.isFunctionField V s hs
  obtain ⟨N, K₀, hK₀, h₀⟩ := exists_intermediateField_hasRegularCenter_of_isPurelyInseparable p h
  rw [hWV] at h₀
  have : CharP K₀ p := charP_of_injective_algebraMap (algebraMap k K₀).injective p
  have : ExpChar K₀ p := ExpChar.prime hp.out
  have hpi₀ : IsPurelyInseparable K₀ F :=
    (isPurelyInseparable_iff_pow_mem K₀ p).2 fun x => ⟨N, ⟨⟨_, hK₀ x⟩, rfl⟩⟩
  have : FiniteDimensional K₀ F := finiteDimensional_of_isFunctionField hV.isFunctionField K₀
  refine ⟨N, K₀, hK₀, inferInstance, hpi₀, h₀, ?_, fun M _ _ => hV.comap_of_finiteDimensional rfl⟩
  obtain ⟨r, E, θ, hE0, hEr, hstepE⟩ := exists_purelyInseparable_tower_from (K := K₀) p V ⊥
  exact ⟨r, E, θ, hE0, hEr, hstepE⟩

/-- **Theorem 11.1.8, part 1, of the textbook: the theorem of Temkin and Target T7 with a regular center give local uniformization in the class.** Let `k` be algebraically closed of characteristic `p`, and let `(F, V)` be in the class `C(n, k)`. Assume the theorem of Temkin (`Singularity.localUniformization_inseparable`) and Target T7 with a regular center (`Singularity.RegularCenterPthRootStep p n`). These are explicit hypotheses that the library does not prove. Then `V` has local uniformization over `k`.

Let `s ⊆ V` be finite. The tower of `Singularity.IsInT7Class.exists_pthRoot_tower` starts at `K₀` with a regular center that contains `s ^ q`. The step moves it up to `F` (`Singularity.IsInT7Class.hasRegularCenter_of_regularCenterPthRootStep`), and then the center takes in `s`, because a regular local ring is integrally closed. -/
theorem hasLocalUniformization_of_regularCenterPthRootStep
    (htem : localUniformization_inseparable.{u}) (hstep : RegularCenterPthRootStep.{u} p n)
    (hV : IsInT7Class k n V) : HasLocalUniformization k V := by
  classical
  intro s hs
  obtain ⟨N, K₀, hK₀, _, _, h₀, -, -⟩ := hV.exists_pthRoot_tower htem s hs
  have h₁ := hV.hasRegularCenter_of_regularCenterPthRootStep hstep _ h₀
  have h₂ := h₁.union_of_pow_mem s fun x hx => ⟨p ^ N, pow_ne_zero _ hp.out.ne_zero, by
    rw [Finset.coe_image, Set.image_image]
    exact ⟨x, hx, rfl⟩⟩
  exact h₂.mono Set.subset_union_right

/-- **Target T7 moves local uniformization up a purely inseparable tower in the class.** Let `k` be algebraically closed of characteristic `p`, let `(F, V)` be in the class `C(n, k)`, and let `K` be a field between `k` and `F` such that `F/K` is finite and purely inseparable. Assume Target T7 (`Singularity.LocalUniformizationPthRootStep p n`). If `V ∩ K` has local uniformization, then `V` has local uniformization.

The proof is an induction on `[F : K]`, with one step `M = K(θ)` of degree `p` at a time. Each field of the tower is in the class, because it has finite index in `F`. Remark 11.1.9 of the textbook explains why this does not give local uniformization of `V` from the theorem of Temkin: the bottom field `K₀` of the tower has only one regular center. -/
theorem IsInT7Class.hasLocalUniformization_of_localUniformizationPthRootStep
    (hstep : LocalUniformizationPthRootStep.{u} p n) (hV : IsInT7Class k n V) {K : Type u}
    [Field K] [Algebra k K] [Algebra K F] [IsScalarTower k K F] [FiniteDimensional K F]
    [IsPurelyInseparable K F] (h : HasLocalUniformization k (V.comap (algebraMap K F))) :
    HasLocalUniformization k V := by
  classical
  suffices H : ∀ d : ℕ, ∀ (K : Type u) [Field K] [Algebra k K] [Algebra K F]
      [IsScalarTower k K F] [FiniteDimensional K F] [IsPurelyInseparable K F], finrank K F = d →
        HasLocalUniformization k (V.comap (algebraMap K F)) → HasLocalUniformization k V from
    H _ K rfl h
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro K _ _ _ _ _ _ hd h
  by_cases hbot : (⊥ : IntermediateField K F) = ⊤
  · exact hasLocalUniformization_of_bot_eq_top hbot h
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨r, E, θ, hE0, hEr, hstepE⟩ := exists_purelyInseparable_tower_from (K := K) p V ⊥
  have hr : r ≠ 0 := by
    rintro rfl
    exact hbot (hE0.symm.trans hEr)
  set M := E 1
  have hM : finrank K M = p := by
    obtain ⟨-, -, -, hrel, -⟩ := hstepE 0 (by omega)
    rwa [hE0, IntermediateField.relfinrank_bot_left] at hrel
  have hlt : finrank M F < d := by
    rw [← hd, ← Module.finrank_mul_finrank K M F, hM]
    exact lt_mul_of_one_lt_left Module.finrank_pos hp.out.one_lt
  refine ih _ hlt M rfl ?_
  letI := comapAlgebra (V := V) K
  have : IsScalarTower k (V.comap (algebraMap K F)) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hK : IsInT7Class k n (V.comap (algebraMap K F)) := hV.comap_of_finiteDimensional rfl
  obtain ⟨a, z, ha, hz, hadj⟩ := exists_adjoin_eq_top_not_pow_of_finrank_eq (p := p) hM
  have hW : (V.comap (algebraMap M F)).comap (algebraMap K M) = V.comap (algebraMap K F) := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  exact hstep k K hK.isFunctionField hK.trdeg_eq _ hK.ringKrullDim_eq
    hK.surjective_algebraMap_residueField h a ha M z hz hadj _ hW

/-- **Corollary 2.8.15 in the class: `MJ(n, k)` and the theorem of Temkin give local uniformization of each pair of `C(n, k)`.** Let `k` be algebraically closed of characteristic `p`, and let `(F, V)` be in the class `C(n, k)`. Assume the theorem of Temkin (`Singularity.localUniformization_inseparable`) and `MJ(n, k)` (`Singularity.MonomialJacobianInDim p n k`). Then `V` has local uniformization over `k`. This is Proposition 2.8.13 (`Singularity.hasLocalUniformization_of_monomialJacobian`) for the pairs of the class. For `n = 4` these are the pairs of the open case of local uniformization in dimension 4. -/
theorem hasLocalUniformization_of_monomialJacobianInDim
    (htem : localUniformization_inseparable.{u}) (hMJ : MonomialJacobianInDim.{u, u} p n k)
    (hV : IsInT7Class k n V) : HasLocalUniformization k V :=
  hasLocalUniformization_of_monomialJacobian p V htem hV.isFunctionField
    (hMJ F hV.isFunctionField hV.trdeg_eq V hV.ringKrullDim_eq hV.surjective_algebraMap_residueField)

end Tower

end Singularity
