/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Additive.GenericRange
import Singularity.Charts.Letter.Additive.PolyEval

/-!
# The value word at a family with entries in the base field

Statement C, issue #1435 (R1 block B3.3), step (10) of the proof of the existence of additive
covers. Let `(u, h)` be a word family and `β` a family of `e` tuples with entries in `L` at which
`u` does not vanish. Write `Θ` for the value word `z ↦ valueWord h 1 β z`.

The maps `h (β j)` are additive with commuting values, so `Θ` is additive. Every automorphism over
`L` fixes the entries of `β`, so it moves `Θ z` to `Θ` of the moved vector. If `h` at a generic
family `α` is parametrized by `Θ` through additive polynomials `P i ≠ 0`, then moving `α i` to any
generic tuple puts every generic value in the range of `Θ`. That range is connected of dimension
at most `e`, the generic values subgroup is connected of dimension the frame length `e`, so the two
are equal. When the range has dimension `e`, the kernel of `Θ` lies in the closure of the entries
of `β`, which is the set of elements algebraic over `L`.

* `IsWordFamily.valueWord_one_map_add`: the value word is additive.
* `dim_genericValuesSubgroup`: the generic values subgroup has dimension the frame length.
* `range_valueWord_eq_genericValuesSubgroup`: the range of `Θ` is the generic values subgroup.
* `isAlgebraic_of_valueWord_eq_one`: the kernel of `Θ` consists of vectors algebraic over `L`.
-/

namespace Singularity.Charts.Letter

open Set Polynomial Dimension

universe u v w

section CoverValueWord

variable (p : ℕ) {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]
  {N : ℕ} {G : Type w} [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G]
  {u : MvPolynomial (Fin N) L} {h : (Fin N → κ) → κ → G}

/-- The value word at a family where `u` does not vanish is additive. -/
theorem IsWordFamily.valueWord_one_map_add
    (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) (hu : IsWordFamily L u h)
    {m : ℕ} {β : Fin m → Fin N → κ} (hβ : ∀ j, MvPolynomial.aeval (β j) u ≠ 0)
    (s t : Fin m → κ) :
    valueWord h (fun _ => 1) β (s + t) =
      valueWord h (fun _ => 1) β s * valueWord h (fun _ => 1) β t :=
  valueWord_one_add (fun j => IsWordFamily.map_add_of_aeval_ne_zero hinf hu (hβ j))
    (fun i j => IsWordFamily.commute_of_aeval_ne_zero hinf hu (hβ i) (hβ j)) s t

/-- The generic values subgroup has dimension the frame length `e`. The hypotheses `he` and
`hcons` are the second and the third conjuncts of `exists_frameLength`. -/
theorem dim_genericValuesSubgroup
    (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) (hu : IsWordFamily L u h)
    {n : ℕ} (hF : HasBoundedSupport (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) G n) {e : ℕ}
    (he : ∀ β : Fin e → Fin N → κ, Words.IsGenericFamilyOver L ∅ β →
      dim (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ)
        (Subgroup.closure (range (valueWord h (fun _ => 1) β))) = e)
    (hcons : ∀ (α : Fin N → κ) (β : Fin e → Fin N → κ),
      Words.IsGenericFamilyOver L ∅ (Fin.cons α β : Fin (e + 1) → Fin N → κ) →
      ∀ s, ∃ z, valueWord h (fun _ => 1) β z = h α s) :
    dim (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) (genericValuesSubgroup L h) = e := by
  obtain ⟨β, hβ⟩ := Words.exists_isGenericFamilyOver_of_not_isRkFinite hinf
    ((AlgebraicIndependent.matroid L κ).isRkFinite_of_finite finite_empty) (Fin e) N
  rw [← valueWordRange_eq_genericValuesSubgroup hinf hu hF he hcons hβ, he β hβ]

/-- At a family `β` with entries in `L` where `u` does not vanish, if `h` at a generic family `α`
is parametrized by the value word at `β`, the range of the value word is the generic values
subgroup. -/
theorem range_valueWord_eq_genericValuesSubgroup [Fact p.Prime]
    (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) (hu : IsWordFamily L u h)
    {n : ℕ} (hF : HasBoundedSupport (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) G n) {e : ℕ}
    (he : ∀ β : Fin e → Fin N → κ, Words.IsGenericFamilyOver L ∅ β →
      dim (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ)
        (Subgroup.closure (range (valueWord h (fun _ => 1) β))) = e)
    (hcons : ∀ (α : Fin N → κ) (β : Fin e → Fin N → κ),
      Words.IsGenericFamilyOver L ∅ (Fin.cons α β : Fin (e + 1) → Fin N → κ) →
      ∀ s, ∃ z, valueWord h (fun _ => 1) β z = h α s)
    (he1 : 1 ≤ e) {β : Fin e → Fin N → κ} (hβL : ∀ j i, β j i ∈ range (algebraMap L κ))
    (hβ : ∀ j, MvPolynomial.aeval (β j) u ≠ 0)
    {α : Fin e → Fin N → κ} (hα : Words.IsGenericFamilyOver L ∅ α)
    {P : Fin e → κ[X]} {Q : Fin e → Fin e → κ[X]} (hP : ∀ i, P i ≠ 0)
    (hPQ : ∀ i t, h (α i) (additivePolyEval p (P i) t) =
      valueWord h (fun _ => 1) β fun l => additivePolyEval p (Q i l) t) :
    range (valueWord h (fun _ => 1) β) = (genericValuesSubgroup L h : Set G) := by
  have hR : (Subgroup.closure (range (valueWord h (fun _ => 1) β)) : Set G) =
      range (valueWord h (fun _ => 1) β) :=
    Set.ext fun x => mem_valueWordRange_iff hinf hu hβ x
  have hfix : ∀ (σ : κ ≃ₐ[L] κ) j i, σ (β j i) = β j i := fun σ j i => by
    obtain ⟨c, hc⟩ := hβL j i
    rw [← hc, AlgEquiv.commutes]
  -- every generic value is a value of the value word
  have hle : genericValuesSubgroup L h ≤ Subgroup.closure (range (valueWord h (fun _ => 1) β)) := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨γ, s, hγ, rfl⟩
    obtain ⟨σ, -, hσ⟩ := (hα.apply ⟨0, he1⟩).exists_algEquiv_map_eq hγ
    obtain ⟨t, ht⟩ := additivePolyEval_surjective p (hP ⟨0, he1⟩) (σ.symm s)
    have h0 : MvPolynomial.aeval (α ⟨0, he1⟩) u ≠ 0 :=
      aeval_ne_zero_of_isGenericTupleOver hu.ne_zero (hα.apply ⟨0, he1⟩)
    have key : h γ s = σ • h (α ⟨0, he1⟩) (σ.symm s) := by
      rw [hu.smul_eq σ _ _ h0, AlgEquiv.apply_symm_apply]
      congr 1
      funext i
      exact (hσ i).symm
    rw [SetLike.mem_coe, key, ← ht, hPQ, hu.smul_valueWord σ _ β hβ]
    simp only [hfix]
    exact Subgroup.subset_closure ⟨_, rfl⟩
  -- the two subgroups are connected, and the dimensions force equality
  obtain ⟨β₂, hβ₂⟩ := Words.exists_isGenericFamilyOver_of_not_isRkFinite hinf
    ((AlgebraicIndependent.matroid L κ).isRkFinite_of_finite finite_empty) (Fin e) N
  have hgen := valueWordRange_eq_genericValuesSubgroup hinf hu hF he hcons hβ₂
  have hconn : IsConnectedSubgroup (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ)
      (genericValuesSubgroup L h) := by
    rw [← hgen]
    exact isConnectedSubgroup_valueWordRange hinf hu fun j =>
      aeval_ne_zero_of_isGenericTupleOver hu.ne_zero (hβ₂.apply j)
  have heq := eq_of_le_of_dim_le (isHomogeneousAction_algebraicMatroid hinf) hF
    (isConnectedSubgroup_valueWordRange hinf hu hβ) hconn hle (by
      rw [dim_genericValuesSubgroup hinf hu hF he hcons]
      exact dim_valueWordRange_le hinf hu hF hβ)
  rw [← hR, ← heq]

/-- At a family `β` with entries in `L` where `u` does not vanish, if the value words generate a
subgroup of dimension at least `m`, every vector in the kernel of the value word has entries
algebraic over `L`. -/
theorem isAlgebraic_of_valueWord_eq_one
    (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) (hu : IsWordFamily L u h)
    {n : ℕ} (hF : HasBoundedSupport (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) G n)
    {m : ℕ} {β : Fin m → Fin N → κ} (hβL : ∀ j i, β j i ∈ range (algebraMap L κ))
    (hβ : ∀ j, MvPolynomial.aeval (β j) u ≠ 0)
    (hdim : (m : ℕ∞) ≤ dim (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ)
      (Subgroup.closure (range (valueWord h (fun _ => 1) β))))
    {z : Fin m → κ} (hz : valueWord h (fun _ => 1) β z = 1) (l : Fin m) :
    IsAlgebraic L (z l) := by
  have hsub : (range fun q : Fin m × Fin N => β q.1 q.2) ⊆
      (AlgebraicIndependent.matroid L κ).closure ∅ := by
    rintro _ ⟨q, rfl⟩
    obtain ⟨c, hc⟩ := hβL q.1 q.2
    rw [mem_closure_algebraicMatroid_iff, ← hc]
    exact isAlgebraic_algebraMap
      (⟨_, Subalgebra.algebraMap_mem _ c⟩ : Algebra.adjoin L (∅ : Set κ))
  have hz' := (AlgebraicIndependent.matroid L κ).closure_subset_closure_of_subset_closure hsub
    (mem_closure_of_valueWord_eq_one hinf hu hF hβ hdim hz l)
  rw [mem_closure_algebraicMatroid_iff, Algebra.adjoin_empty] at hz'
  exact isAlgebraic_of_isAlgebraic_bot hz'

end CoverValueWord

end Singularity.Charts.Letter
