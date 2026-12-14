/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Additive.VectorParam

/-!
# A cover parametrizes an equivariant additive map

Statement C, issue #1435 (R1 block B3.3). Let `Θ : (Fin e → κ) → G` be additive, commute with the
automorphisms fixing a set `S` of finite rank, and have its kernel in the closure of `S`. Let
`f : κ → G` be additive, commute with the same automorphisms, and take values in the range of `Θ`.
Then `f (P t) = Θ (Q t)` for all `t`, for a nonzero p-polynomial `P` and a vector `Q` of
p-polynomials, all with coefficients in the field `F` fixed by the automorphisms fixing `S`.

The graph `T` of the pairs `(s, z)` with `f s = Θ z` is a subgroup kept by these automorphisms.
On `T` the coordinates of `z` lie in the closure of `S` and `s`, so the identity component `C` of
`T` has dimension at most one. The coordinate `s` maps `C` onto `κ`: for `s` outside the closure of
`S` and `t`, an automorphism fixing `S` and `t` with `s ↦ s + t` moves a point of `T` over `s` by a
point of `C` over `t`. The parametrization of `C` then gives `P` and `Q`.

* `mem_of_forall_apply_sub_mem`: an element that every automorphism fixing a flat `B` of finite
  rank moves by an element of `B` lies in `B`.
* `exists_param_of_equivariant`: the parametrization `f ∘ P = Θ ∘ Q` over `F`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Charts.Letter

open Set Polynomial Dimension

universe u v w

section CoverParam

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]
  (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
include hinf

/-- An element that every automorphism fixing a flat `B` of finite rank moves by an element of `B`
lies in `B`. -/
theorem mem_of_forall_apply_sub_mem {B : Set κ}
    (hB : IsFinFlat (AlgebraicIndependent.matroid L κ) B) {x : κ}
    (h : ∀ τ ∈ fixingSubgroup (κ ≃ₐ[L] κ) B, τ x - x ∈ B) : x ∈ B := by
  by_contra hx
  have hxB : x ∉ (AlgebraicIndependent.matroid L κ).closure B := by rwa [hB.1.closure]
  obtain ⟨y, hy⟩ : ∃ y, y ∉ (AlgebraicIndependent.matroid L κ).closure (insert x B) := by
    by_contra hall
    push Not at hall
    exact hinf ((hB.2.insert x).closure.subset fun y _ => hall y)
  have hxy : x ∉ (AlgebraicIndependent.matroid L κ).closure (insert y B) := fun h =>
    hy ((AlgebraicIndependent.matroid L κ).mem_closure_insert hxB h)
  obtain ⟨τ, hτ, e⟩ := exists_algEquiv_apply_eq_add
    ((AlgebraicIndependent.matroid L κ).mem_closure_of_mem (mem_insert y B) (subset_univ _)) hxy
  have hyB := h τ (mem_fixingSubgroup_of_subset hτ ((subset_insert y B).trans
    ((AlgebraicIndependent.matroid L κ).subset_closure _ (subset_univ _))))
  rw [e, add_sub_cancel_left] at hyB
  exact hy ((AlgebraicIndependent.matroid L κ).mem_closure_of_mem (mem_insert_of_mem x hyB)
    (subset_univ _))

variable (p : ℕ) [Fact p.Prime] [CharP κ p] {G : Type w} [Group G]
  [MulDistribMulAction (κ ≃ₐ[L] κ) G] {e : ℕ}

/-- An additive map `f : κ → G` with values in the range of an additive map `Θ`, both commuting
with the automorphisms fixing a set `S` of finite rank, and `Θ` with kernel in the closure of `S`,
satisfies `f (P t) = Θ (Q t)` for a nonzero p-polynomial `P` and p-polynomials `Q l`, all with
coefficients in the field fixed by the automorphisms fixing `S`. -/
theorem exists_param_of_equivariant {Θ : (Fin e → κ) → G} (hadd : ∀ s t, Θ (s + t) = Θ s * Θ t)
    {S : Set κ} (hS : (AlgebraicIndependent.matroid L κ).IsRkFinite S)
    (hΘ : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S, ∀ z, σ • Θ z = Θ fun l => σ (z l))
    (hk : ∀ z, Θ z = 1 → ∀ l, z l ∈ (AlgebraicIndependent.matroid L κ).closure S)
    {f : κ → G} (hf : ∀ s t, f (s + t) = f s * f t)
    (hfσ : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S, ∀ s, σ • f s = f (σ s))
    (hr : ∀ s, ∃ z, Θ z = f s) :
    ∃ (P : κ[X]) (Q : Fin e → κ[X]), P ≠ 0 ∧
      CoeffsMem (IntermediateField.fixedField (fixingSubgroup (κ ≃ₐ[L] κ) S) : Set κ) P ∧
      (∀ l, CoeffsMem (IntermediateField.fixedField (fixingSubgroup (κ ≃ₐ[L] κ) S) : Set κ)
        (Q l)) ∧ ∀ t, f (additivePolyEval p P t) = Θ fun l => additivePolyEval p (Q l) t := by
  set M := AlgebraicIndependent.matroid L κ with hM
  have f0 : f 0 = 1 := mul_eq_left.1 (show f 0 * f 0 = f 0 by rw [← hf, add_zero])
  have Θ0 : Θ 0 = 1 := mul_eq_left.1 (show Θ 0 * Θ 0 = Θ 0 by rw [← hadd, add_zero])
  have fneg : ∀ s, f (-s) = (f s)⁻¹ := fun s =>
    eq_inv_of_mul_eq_one_left (by rw [← hf, neg_add_cancel, f0])
  have Θneg : ∀ z, Θ (-z) = (Θ z)⁻¹ := fun z =>
    eq_inv_of_mul_eq_one_left (by rw [← hadd, neg_add_cancel, Θ0])
  let T : Subgroup (Multiplicative (Option (Fin e) → κ)) :=
    { carrier := {c | f (c.toAdd none) = Θ fun l => c.toAdd (some l)}
      mul_mem' := fun {a b} ha hb => by
        change f (a.toAdd none + b.toAdd none) =
          Θ ((fun l => a.toAdd (some l)) + fun l => b.toAdd (some l))
        rw [hf, hadd, show f (a.toAdd none) = Θ fun l => a.toAdd (some l) from ha,
          show f (b.toAdd none) = Θ fun l => b.toAdd (some l) from hb]
      one_mem' := by
        change f 0 = Θ 0
        rw [f0, Θ0]
      inv_mem' := fun {a} ha => by
        change f (-a.toAdd none) = Θ (-fun l => a.toAdd (some l))
        rw [fneg, Θneg, show f (a.toAdd none) = Θ fun l => a.toAdd (some l) from ha] }
  have hT : ∀ c, c ∈ T ↔ f (c.toAdd none) = Θ fun l => c.toAdd (some l) := fun _ => Iff.rfl
  have hTσ : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S, ∀ c ∈ T, σ • c ∈ T := fun σ hσ c hc => by
    rw [hT] at hc ⊢
    change f (σ (c.toAdd none)) = Θ fun l => σ (c.toAdd (some l))
    rw [← hfσ σ hσ, ← hΘ σ hσ, hc]
  set A := M.closure S with hA
  have hAf : IsFinFlat M A := isFinFlat_closure hS
  have hSA : S ⊆ A := M.subset_closure S (subset_univ _)
  have hG := isHomogeneousAction_algebraicMatroid hinf
  set C := identityComponent (κ ≃ₐ[L] κ) M T with hCdef
  have hC : IsConnectedSubgroup (κ ≃ₐ[L] κ) M C :=
    isConnectedSubgroup_identityComponent hG hasBoundedSupport_pi T
  have hd : dim (κ ≃ₐ[L] κ) M C ≤ 1 := by
    suffices h : ∀ c ∈ C, ∃ s : Unit → κ, ∀ o, Multiplicative.toAdd c o ∈ M.closure (A ∪ range s) by
      simpa using dim_le_card_of_forall_mem_closure hinf hAf h
    intro c hc
    refine ⟨fun _ => c.toAdd none, fun o => ?_⟩
    have hsub : A ∪ range (fun _ : Unit => c.toAdd none) ⊆
        M.closure (A ∪ range fun _ : Unit => c.toAdd none) := M.subset_closure _ (subset_univ _)
    cases o with
    | none => exact hsub (Or.inr ⟨(), rfl⟩)
    | some l =>
      refine mem_of_forall_apply_sub_mem hinf (isFinFlat_closure (hAf.2.union
        (M.isRkFinite_of_finite (finite_range _)))) fun τ hτ => ?_
      have hτS : τ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S :=
        mem_fixingSubgroup_of_subset hτ (hSA.trans (subset_union_left.trans hsub))
      have hs : τ (c.toAdd none) = c.toAdd none :=
        (mem_fixingSubgroup_iff _).1 hτ _ (hsub (Or.inr ⟨(), rfl⟩))
      have hcT := (hT c).1 (identityComponent_le T hc)
      have e1 : Θ ((fun l => τ (c.toAdd (some l)) - c.toAdd (some l)) +
          fun l => c.toAdd (some l)) = Θ fun l => c.toAdd (some l) := by
        rw [show ((fun l => τ (c.toAdd (some l)) - c.toAdd (some l)) +
          fun l => c.toAdd (some l)) = fun l => τ (c.toAdd (some l)) by funext l; simp,
          ← hΘ τ hτS, ← hcT, hfσ τ hτS, hs]
      rw [hadd] at e1
      exact M.closure_subset_closure (hSA.trans subset_union_left) (hk _ (mul_eq_right.1 e1) l)
  have hCS : ∀ τ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S, ∀ c ∈ C, τ • c ∈ C := fun τ hτ _ hc =>
    smul_mem_identityComponent hG hasBoundedSupport_pi (hTσ τ hτ) hc
  have onto : ∀ t, ∃ c ∈ C, Multiplicative.toAdd c none = t := by
    intro t
    obtain ⟨s, hs⟩ : ∃ s, s ∉ M.closure (insert t A) := by
      by_contra hall
      push Not at hall
      exact hinf ((hAf.2.insert t).closure.subset fun y _ => hall y)
    obtain ⟨z, hz⟩ := hr s
    let c : Multiplicative (Option (Fin e) → κ) := Multiplicative.ofAdd fun o => o.elim s z
    have hc : c ∈ T := (hT c).2 hz.symm
    obtain ⟨τ, hτ, hτs⟩ := exists_algEquiv_apply_eq_add
      (M.mem_closure_of_mem (mem_insert t A) (subset_univ _)) hs
    have hτA : τ ∈ fixingSubgroup (κ ≃ₐ[L] κ) A :=
      mem_fixingSubgroup_of_subset hτ
        ((subset_insert t A).trans (M.subset_closure _ (subset_univ _)))
    refine ⟨τ • c * c⁻¹, smul_mul_inv_mem_identityComponent hAf (fun σ hσ x hx =>
      hTσ σ (mem_fixingSubgroup_of_subset hσ hSA) x hx) hc hτA, ?_⟩
    change τ s + -s = t
    rw [hτs]
    ring
  obtain ⟨P, Q, hP0, hP, hQ, hPQ⟩ :=
    exists_param_option_of_surjective_none p hinf hC hd hS hCS onto
  refine ⟨P, Q, hP0, hP, hQ, fun t => (hT _).1 (identityComponent_le T ((hPQ
    (Multiplicative.ofAdd fun o => o.elim (additivePolyEval p P t)
      fun l => additivePolyEval p (Q l) t)).2 ⟨t, rfl, fun l => rfl⟩))⟩

end CoverParam

end Singularity.Charts.Letter
