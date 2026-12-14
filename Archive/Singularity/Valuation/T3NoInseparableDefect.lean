/-
Copyright (c) 2026 Singularity Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Singularity.Valuation.T3CaseDAtMostM
import Singularity.Valuation.T2UnionBase

/-!
# Target T3: no inseparable defect

This file is a part of the proof of Target T3 (issue #673, box B4). It proves Lemma 3.55.6, part 1, for the value group of a valued field of rank one, and Corollary 7.3.13 (Theorem 6.6.7) of Volume 9 of the handbook. Let `(F, ν)` be in the Setting, and let `s = dim Γ_F / pΓ_F` and `[F̂ : F̂^p] = p ^ d`. If `d = s`, then there is `x` as in Theorem 7.3.12 such that the classes of `ν(x_1), ..., ν(x_s)` are a basis of `Γ_F / pΓ_F`, and HR(`F`) holds. In particular HR(`F`) holds when `F̂` is perfect, and then `s = d = 0`.

## Main results

* `Singularity.T3NoInseparableDefect.linearIndependent_logValue_of_isIndependentModP`: Lemma 3.55.6, part 1, for `Γ_F`. Values that are independent modulo `p` are linearly independent over `ℚ`.
* `Singularity.T3NoInseparableDefect.card_le_rank_of_isIndependentModP`: Lemma 3.55.6, part 1, for a group without torsion. A family that is independent modulo `p` has at most `rank G` elements.
* `Singularity.T3NoInseparableDefect.card_le_of_isIndependentModP`: Lemma 3.55.6, part 1, the bound `s ≤ m` for `Γ_F`.
* `Singularity.T3NoInseparableDefect.noInseparableDefect`: Corollary 7.3.13 (Theorem 6.6.7).
* `Singularity.T3NoInseparableDefect.perfectCompletion`: the last claim of Corollary 7.3.13. If `F̂` is perfect, then `s = 0` and HR(`F`) holds.

## The proof

Lemma 3.55.6, part 1: the group `Γ_F` has no torsion, so a family that is independent modulo `p` is linearly independent over `ℤ` (`Singularity.UnionBase.linearIndependent_of_isIndependentModP`). The map `log : Γ_F → ℝ` is injective, so the additive values are linearly independent over `ℤ`, and so over `ℚ`. The rational rank of `Γ_F` is `m`, so there are at most `m` of them.

Corollary 7.3.13: the hypothesis `d = s` is the hypothesis that `d` values `ν(y_1), ..., ν(y_d)` are independent modulo `p`. Lemma 7.2.3, part 3 (`Singularity.T3CompletionDegree.card_le_of_pDegree_completion_eq`), gives `s ≤ d`, so their classes are a basis of `Γ_F / pΓ_F`. Lemma 3.55.6, part 1, gives `d = s ≤ m`. Lemma 7.3.10, part 2 (`Singularity.T3PBasisChoice.exists_good_family_of_isIndependentModP`), gives `x` with `x_i = y_i w_i^p` for `i ≤ d`, so the classes of the values do not change. The proof of Theorem 7.3.12 applies to this `x` (`Singularity.T3CaseDAtMostM.forall_mem_fieldClosure_of_good_family` and `Singularity.T3CaseDAtMostM.isHRFamily_of_forall_mem`).

## The scope

* The Setting enters as hypotheses, as in `Singularity.T3CaseDAtMostM.caseDAtMostM`.
* The hypothesis `d = s` enters as a family of `d` values that are independent modulo `p`.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 3.55: Lemma 3.55.6.
* The handbook, Volume 9, Section 7.3: Lemma 7.3.10, Theorem 7.3.12 and Corollary 7.3.13 (Theorem 6.6.7).
-/

open scoped NNReal

open Module Singularity.Algebra Singularity.T3CompletionEmbedding Singularity.T3PBasisChoice
  Singularity.T3CompletionDegree Singularity.T3DenseGenerator Singularity.T3ActionClosure
  Singularity.T3CaseDAtMostM Singularity.T3ClosurePDegree Singularity.T3ClosureAction

namespace Singularity

namespace T3NoInseparableDefect

/-! ### Lemma 3.55.6, part 1 -/

section Group

/-- **Lemma 3.55.6, part 1, for a group without torsion** (Volume 9 of the handbook). Let `p ≥ 2` and let `G` have no torsion. If the classes of `g_1, ..., g_r` in `G / pG` are linearly independent over `F_p`, then `r ≤ rank G`. -/
theorem card_le_rank_of_isIndependentModP {G : Type*} [AddCommGroup G] [HasUniqueDiv G] {p : ℕ}
    (hp : 2 ≤ p) {ι : Type*} [Fintype ι] {g : ι → G} (hg : IsIndependentModP p g) :
    (Fintype.card ι : Cardinal) ≤ Module.rank ℤ G := by
  have h := (UnionBase.linearIndependent_of_isIndependentModP hp hg).cardinal_lift_le_rank
  simpa using h

variable {F : Type*} [Field F] [Valued F ℝ≥0] {p : ℕ}

/-- **Lemma 3.55.6, part 1, for `Γ_F`** (Volume 9 of the handbook). Let `p ≥ 2`. If the values of `y_1, ..., y_r ∈ F^×` are independent modulo `p` in `Γ_F`, then their additive values `log v(y_i)` are linearly independent over `ℚ`. -/
theorem linearIndependent_logValue_of_isIndependentModP (hp : 2 ≤ p) {ι : Type*} [Fintype ι]
    (y : ι → Fˣ) (hy : IsIndependentModP p fun i => Additive.ofMul (valuationUnits F (y i))) :
    LinearIndependent ℚ fun i => logValue (y i : F) := by
  have h1 := UnionBase.linearIndependent_of_isIndependentModP hp hy
  let φ : Additive (valueGroup F) →+ ℝ :=
    { toFun := fun u => Real.log ((((Additive.toMul u : valueGroup F) : ℝ≥0ˣ) : ℝ≥0) : ℝ)
      map_zero' := by simp
      map_add' := fun a b => by
        rw [toMul_add, Subgroup.coe_mul, Units.val_mul, NNReal.coe_mul,
          Real.log_mul (NNReal.coe_ne_zero.2 (Units.ne_zero _))
            (NNReal.coe_ne_zero.2 (Units.ne_zero _))] }
  have hpos : ∀ u : Additive (valueGroup F),
      (0 : ℝ) < ((((Additive.toMul u : valueGroup F) : ℝ≥0ˣ) : ℝ≥0) : ℝ) := fun u =>
    NNReal.coe_pos.2 (pos_iff_ne_zero.2 (Units.ne_zero _))
  have hφ : Function.Injective φ := by
    intro a b hab
    have h := Real.log_injOn_pos (Set.mem_Ioi.2 (hpos a)) (Set.mem_Ioi.2 (hpos b)) hab
    apply Additive.toMul.injective
    exact Subtype.ext (Units.ext (NNReal.coe_injective h))
  have h2 := h1.map' φ.toIntLinearMap (LinearMap.ker_eq_bot.2 hφ)
  have h3 : (fun i => logValue (y i : F)) =
      φ.toIntLinearMap ∘ fun i => Additive.ofMul (valuationUnits F (y i)) :=
    funext fun i => rfl
  rw [h3]
  exact (LinearIndependent.iff_fractionRing ℤ ℚ).1 h2

/-- **Lemma 3.55.6, part 1: the bound `s ≤ m`** (Volume 9 of the handbook). Let `p ≥ 2`, and let no `m + 1` values of `F` be linearly independent over `ℚ`. If the values of `y_1, ..., y_r ∈ F^×` are independent modulo `p`, then `r ≤ m`. For a basis of `Γ_F / pΓ_F` this is `s ≤ m`. -/
theorem card_le_of_isIndependentModP (hp : 2 ≤ p) {m : ℕ}
    (hrank : ∀ e : Fin (m + 1) → F, ¬ LinearIndependent ℚ fun i => logValue (e i))
    {ι : Type*} [Fintype ι] (y : ι → Fˣ)
    (hy : IsIndependentModP p fun i => Additive.ofMul (valuationUnits F (y i))) :
    Fintype.card ι ≤ m := by
  by_contra h
  obtain ⟨f⟩ : Nonempty (Fin (m + 1) ↪ ι) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
  exact hrank (fun i => (y (f i) : F))
    ((linearIndependent_logValue_of_isIndependentModP hp y hy).comp f f.injective)

end Group

/-! ### Corollary 7.3.13 -/

section Main

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Valued F ℝ≥0]
  [(Valued.v : Valuation F ℝ≥0).IsNontrivial] {p : ℕ} [hp : Fact p.Prime] [CharP F p]
  [DecidableEq F] {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [CompleteSpace Ω] [IsAlgClosed Ω]
  [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω]

/-- **Corollary 7.3.13** (Volume 9 of the handbook, which is Theorem 6.6.7: no inseparable defect). Let `(F, ν)` be in the Setting, as in `Singularity.T3CaseDAtMostM.caseDAtMostM`, with `[F̂ : F̂^p] = p ^ d`. Let `d = s`, that is, let the values of `y_1, ..., y_d ∈ F^×` be independent modulo `p`. Then `d ≤ m`, each family of values that is independent modulo `p` has at most `d` elements (so the classes of `ν(y_1), ..., ν(y_d)` are a basis of `Γ_F / pΓ_F`), and there is `x` as in Theorem 7.3.12 with `x_i = y_i w_i^p` for `i ≤ d`. So the classes of `ν(x_1), ..., ν(x_d)` are a basis of `Γ_F / pΓ_F`, `F ⊆ C_x`, and `x` gives the coordinates of HR(`F`). -/
theorem noInseparableDefect [Algebra.EssFiniteType k F] {m d : ℕ}
    (hkp : ∀ c : k, ∃ c' : k, c' ^ p = c)
    (hv : ∀ y : F, Valued.v (algebraMap F Ω y) = Valued.v y)
    (hk : ∀ c : k, c ≠ 0 → Valued.v (algebraMap k F c) = 1)
    (hfg : ∃ T : Finset F, IntermediateField.adjoin k (T : Set F) = ⊤)
    (htrdeg : Algebra.trdeg k F ≤ m + 1) (hm : IsAnalyticRegime F p m)
    (hd : pDegree (UniformSpace.Completion F) p = p ^ d)
    (hrk : ∃ e : Fin m → F, (∀ i, e i ≠ 0) ∧ LinearIndependent ℚ fun i => logValue (e i))
    (hrank : ∀ e : Fin (m + 1) → F, ¬ LinearIndependent ℚ fun i => logValue (e i))
    (hΩval : ∀ y : Ω, y ≠ 0 → ∃ n : ℕ, 0 < n ∧ ∃ z : F, Valued.v y ^ n = Valued.v z)
    (hΩres : ∀ y : Ω, Valued.v y = 1 → ∃ c : k, Valued.v (y - algebraMap k Ω c) < 1)
    (y₀ : Fin d → Fˣ)
    (hy₀ : IsIndependentModP p fun i => Additive.ofMul (valuationUnits F (y₀ i))) :
    ∃ hdm : d ≤ m,
      (∀ (ι : Type) [Fintype ι] (g : ι → Additive (valueGroup F)), IsIndependentModP p g →
        Fintype.card ι ≤ d) ∧
      ∃ x : Fin m → F, LinearIndependent ℚ (fun i => logValue (x i)) ∧ Function.Injective x ∧
        (∃ t : F, t ∉ Finset.univ.image x ∧ IsPBasis k p (insert t (Finset.univ.image x))) ∧
        (∀ i : Fin d, ∃ w : F, w ≠ 0 ∧ x (Fin.castLE hdm i) = y₀ i * w ^ p) ∧
        (∀ y : F, algebraMap F Ω y ∈ fieldClosure (Valued.v : Valuation Ω ℝ≥0)
          (algebraicClosure (imageField (Ω := Ω)
            (IntermediateField.adjoin k ((Finset.univ.image x : Finset F) : Set F))) Ω)) ∧
        IsHRFamily k Ω p x := by
  classical
  have hdm : d ≤ m := by
    simpa using card_le_of_isIndependentModP hp.out.two_le hrank y₀ hy₀
  have : FiniteDimensional (pthPowers F p) F :=
    Module.finite_of_finrank_pos (hm.symm ▸ pow_pos hp.out.pos _)
  obtain ⟨x, t, hli, hinj, ht, hpb, hpbN, hw⟩ :=
    exists_good_family_of_isIndependentModP hm hd hdm hrk y₀ hy₀
  have hC := forall_mem_fieldClosure_of_good_family hdm hv hk hfg htrdeg hrank hΩval hΩres hli hpbN
  exact ⟨hdm, fun ι _ g hg => card_le_of_pDegree_completion_eq hd hg, x, hli, hinj,
    ⟨t, ht, (isPBasis_iff_bot hkp _).2 hpb⟩, hw, hC, isHRFamily_of_forall_mem hv hk hC⟩

/-- **Corollary 7.3.13, the perfect case** (Volume 9 of the handbook, the last claim of Theorem 6.6.7). Let `(F, ν)` be in the Setting, as in `Singularity.T3CaseDAtMostM.caseDAtMostM`, and let `F̂` be perfect, that is, `[F̂ : F̂^p] = 1`. Then `s = d = 0`: no nonempty family of values is independent modulo `p`. There is `x` as in Theorem 7.3.12, and `x` gives the coordinates of HR(`F`). -/
theorem perfectCompletion [Algebra.EssFiniteType k F] {m : ℕ}
    (hkp : ∀ c : k, ∃ c' : k, c' ^ p = c)
    (hv : ∀ y : F, Valued.v (algebraMap F Ω y) = Valued.v y)
    (hk : ∀ c : k, c ≠ 0 → Valued.v (algebraMap k F c) = 1)
    (hfg : ∃ T : Finset F, IntermediateField.adjoin k (T : Set F) = ⊤)
    (htrdeg : Algebra.trdeg k F ≤ m + 1) (hm : IsAnalyticRegime F p m)
    (hd : pDegree (UniformSpace.Completion F) p = 1)
    (hrk : ∃ e : Fin m → F, (∀ i, e i ≠ 0) ∧ LinearIndependent ℚ fun i => logValue (e i))
    (hrank : ∀ e : Fin (m + 1) → F, ¬ LinearIndependent ℚ fun i => logValue (e i))
    (hΩval : ∀ y : Ω, y ≠ 0 → ∃ n : ℕ, 0 < n ∧ ∃ z : F, Valued.v y ^ n = Valued.v z)
    (hΩres : ∀ y : Ω, Valued.v y = 1 → ∃ c : k, Valued.v (y - algebraMap k Ω c) < 1) :
    (∀ (ι : Type) [Fintype ι] (g : ι → Additive (valueGroup F)), IsIndependentModP p g →
        IsEmpty ι) ∧
      ∃ x : Fin m → F, LinearIndependent ℚ (fun i => logValue (x i)) ∧ Function.Injective x ∧
        (∃ t : F, t ∉ Finset.univ.image x ∧ IsPBasis k p (insert t (Finset.univ.image x))) ∧
        (∀ y : F, algebraMap F Ω y ∈ fieldClosure (Valued.v : Valuation Ω ℝ≥0)
          (algebraicClosure (imageField (Ω := Ω)
            (IntermediateField.adjoin k ((Finset.univ.image x : Finset F) : Set F))) Ω)) ∧
        IsHRFamily k Ω p x := by
  obtain ⟨_, hs, x, hli, hinj, ht, _, hC, hHR⟩ :=
    noInseparableDefect (d := 0) hkp hv hk hfg htrdeg hm (by rw [hd, pow_zero]) hrk hrank hΩval
      hΩres Fin.elim0 (by intro _ _ _ i; exact i.elim0)
  exact ⟨fun ι _ g hg => Fintype.card_eq_zero_iff.1 (Nat.le_zero.1 (hs ι g hg)),
    x, hli, hinj, ht, hC, hHR⟩

end Main

end T3NoInseparableDefect

end Singularity
