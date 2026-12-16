/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.OrthogonalPBasis
import Singularity.Flows.Proof.Model.InitialDefs
import Singularity.Flows.Proof.PBasis.Graded
import Singularity.Monomialization.PBasis.Perfect

/-!
# The state frame of the initial model

Item F19 of the plan for Statement F (issue #1434), part 1. This file proves step 1 of the initial
model, `Singularity.Model.ExistsInitialStateFrame k p`: over a perfect field `k` of
characteristic `p`, a function field `K` with a thick valuation `v` that is trivial on `k` has a
state frame `t`, `s` with `s ≤ rr(v) + trdeg_k(κ_v)`.

## Proof

Take an initial-form `p`-basis `τ, T` of `(K, v)` (Proposition 19.3.2(a)) and lifts `ℓ(y)`,
`y ∈ T`, of the residues. Its members `τ_i, ℓ(y)` are the graded part `t_0, ..., t_{s-1}`:

* their monomials are orthogonal by Proposition 19.3.2(b),
* they approximate every nonzero element by Proposition 19.3.2(d),
* there are at most `rr(v) + trdeg_k(κ_v)` of them (`Singularity.IsInitialFormPBasis.card_le`).

Their monomials are linearly independent over `K^p` (Proposition 19.3.2(c)), so they form a
`p`-independent set, which lies in a finite `p`-basis `B` of `K`. Over the perfect field `k` a
`p`-basis is a separating transcendence basis (Proposition 3.2.5). The family `t` lists the graded
part first and then the rest of `B`.

## Main results

* `Singularity.Model.isGradedPBasis_of_isInitialFormPBasis`: a family whose first `s` members are
  the members of an initial-form `p`-basis is graded.
* `Singularity.Model.existsInitialStateFrame`: step 1 of the initial model.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal IsLocalRing Singularity.Algebra

universe u

noncomputable section

namespace Singularity

namespace Model

section Graded

variable {K : Type*} [Field K] {v : Valuation K ℝ≥0} {p : ℕ} {ι : Type*} [Fintype ι]

/-- The monomials of a family `t` whose first `s` members are `τ_i` and `ℓ(y)`, listed by
`φ : BaseIndex n s ≃ ι ⊕ T`, are the monomials `initialMonomial` of the initial-form `p`-basis. -/
theorem prod_pow_eq_initialMonomial {τ : ι → K} {T : Finset (ResidueField v.valuationSubring)}
    {ℓ : ResidueField v.valuationSubring → v.valuationSubring} {n s : ℕ} {t : Fin n → K}
    (φ : BaseIndex n s ≃ ι ⊕ T)
    (ht : ∀ m : BaseIndex n s, t m = Sum.elim τ (fun y : T => (ℓ y : K)) (φ m))
    (I : BaseIndex n s → Fin p) :
    ∏ m : BaseIndex n s, t m.1 ^ (I m : ℕ) = initialMonomial τ ℓ
      (((φ.arrowCongr (Equiv.refl (Fin p))).trans (Equiv.sumArrowEquivProdArrow ι T (Fin p))) I) := by
  rw [Equiv.trans_apply, ← prod_sumElim_pow τ ℓ]
  refine Fintype.prod_equiv φ _ _ fun m => ?_
  rw [ht m, Equiv.arrowCongr_apply]
  simp only [Function.comp_apply, Equiv.refl_apply, Equiv.symm_apply_apply]

open scoped Classical in
/-- **The graded part of the state frame.** Let `τ, T` be an initial-form `p`-basis and `ℓ` a
lift of the residues. A family `t : Fin n → K` whose first `s` members are the `τ_i` and the
`ℓ(y)`, `y ∈ T`, is a graded `p`-basis: its monomials are orthogonal (Proposition 19.3.2(b)) and
approximate every nonzero element (Proposition 19.3.2(d)). -/
theorem isGradedPBasis_of_isInitialFormPBasis [Fact p.Prime] [CharP K p] {τ : ι → K}
    {T : Finset (ResidueField v.valuationSubring)} (h : IsInitialFormPBasis v p τ T)
    {ℓ : ResidueField v.valuationSubring → v.valuationSubring}
    (hℓ : ∀ y, residue v.valuationSubring (ℓ y) = y) {n s : ℕ} {t : Fin n → K}
    (φ : BaseIndex n s ≃ ι ⊕ T)
    (ht : ∀ m : BaseIndex n s, t m = Sum.elim τ (fun y : T => (ℓ y : K)) (φ m)) :
    IsGradedPBasis p v t s := by
  set Ψ := (φ.arrowCongr (Equiv.refl (Fin p))).trans (Equiv.sumArrowEquivProdArrow ι T (Fin p))
  have hmono := prod_pow_eq_initialMonomial (p := p) φ ht
  -- A combination of the monomials of `t` is a combination of the initial monomials.
  have hsum : ∀ a : (BaseIndex n s → Fin p) → K,
      ∑ I, (∏ m : BaseIndex n s, t m.1 ^ (I m : ℕ)) * a I ^ p =
        ∑ j, a (Ψ.symm j) ^ p * initialMonomial τ ℓ j := fun a => by
    refine Fintype.sum_equiv Ψ _ _ fun I => ?_
    rw [hmono, Equiv.symm_apply_apply, mul_comm]
  refine ⟨fun m => ?_, fun a J => ?_, fun g hg => ?_⟩
  · rw [ht m]
    rcases φ m with i | y
    · exact h.1 i
    · intro h0
      have hy : (y : ResidueField v.valuationSubring) = 0 := by
        rw [← hℓ y, show ℓ y = 0 from Subtype.ext h0, map_zero]
      exact zero_notMem_of_isPIndependent h.2.2.2.1 (hy ▸ y.2)
  · rw [hsum, valuation_sum_initialMonomial h.1 h.2.1 h.2.2.2.1 hℓ, hmono, mul_comm]
    refine le_of_eq_of_le ?_ (Finset.le_sup (f := fun j => v (a (Ψ.symm j) ^ p *
      initialMonomial τ ℓ j)) (Finset.mem_univ (Ψ J)))
    rw [Equiv.symm_apply_apply]
  · obtain ⟨b, hb⟩ := exists_valuation_sub_sum_initialMonomial_lt h.1 h.2.2.1 h.2.2.2 hℓ hg
    refine ⟨fun I => b (Ψ I), ?_⟩
    rw [hsum]
    simpa only [Equiv.apply_symm_apply] using hb

end Graded

section Frame

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ}

/-- The members of `Fin s` and of `Fin (s + r)` below `s` correspond. -/
def baseIndexEquiv (s r : ℕ) : BaseIndex (s + r) s ≃ Fin s where
  toFun m := ⟨m.1, m.2⟩
  invFun i := ⟨Fin.castAdd r i, i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The range of `Fin.append u w` is the union of the ranges. -/
theorem range_append {α : Type*} {s r : ℕ} (u : Fin s → α) (w : Fin r → α) :
    Set.range (Fin.append u w) = Set.range u ∪ Set.range w := by
  ext y
  constructor
  · rintro ⟨m, rfl⟩
    induction m using Fin.addCases with
    | left i => exact Or.inl ⟨i, (Fin.append_left u w i).symm⟩
    | right j => exact Or.inr ⟨j, (Fin.append_right u w j).symm⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd r i, Fin.append_left u w i⟩
    · exact ⟨Fin.natAdd s j, Fin.append_right u w j⟩

/-- **A frame from a `p`-independent family.** Let `k` be perfect of characteristic `p` and `K / k`
a function field. A finite injective family `x : Fin s → K` with `p`-independent set of members
extends to a family `t : Fin (s + r) → K`, `t_m = x_m` for `m < s`, whose members form a
separating transcendence basis of `K / k`. -/
theorem exists_isTranscendenceBasis_append [hp : Fact p.Prime] [PerfectField k] [CharP K p]
    [Algebra.EssFiniteType k K] [DecidableEq K] {s : ℕ} {x : Fin s → K} (hx : Function.Injective x)
    (hS : IsPIndependent (⊥ : Subfield K) p (Finset.univ.image x)) :
    ∃ (r : ℕ) (w : Fin r → K), IsTranscendenceBasis k (Fin.append x w) ∧
      Algebra.IsSeparable (IntermediateField.adjoin k (Set.range (Fin.append x w))) K := by
  classical
  obtain ⟨B₀, hB₀, -⟩ := exists_isPBasis_card_eq_trdeg (k := k) (L := K) (p := p)
  have : FiniteDimensional (pSubring (K := K) (⊥ : Subfield K) p) K := by
    refine ⟨?_⟩
    rw [← top_le_iff.mp hB₀.2]
    exact Submodule.fg_span (Set.finite_range _)
  obtain ⟨B, hSB, hB⟩ := hS.exists_isPBasis_superset
  set S := Finset.univ.image x
  set e := (B \ S).equivFin.symm
  set w : Fin (B \ S).card → K := fun j => (e j : K)
  have hrange : Set.range (Fin.append x w) = (B : Set K) := by
    rw [range_append]
    have hw : Set.range w = ((B \ S : Finset K) : Set K) := by
      ext y
      refine ⟨?_, fun hy => ⟨e.symm ⟨y, hy⟩, by simp [w]⟩⟩
      rintro ⟨j, rfl⟩
      exact (e j).2
    have hx' : Set.range x = (S : Set K) := by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rw [hw, hx', ← Finset.coe_union, Finset.union_sdiff_of_subset hSB]
  have hinj : Function.Injective (Fin.append x w) := by
    refine Fin.append_injective_iff.2 ⟨hx, fun i j hij => e.injective (Subtype.ext hij), ?_⟩
    intro i j hij
    have hj := (e j).2
    rw [Finset.mem_sdiff] at hj
    refine hj.2 ?_
    rw [show (e j : K) = x i from hij.symm]
    exact Finset.mem_image_of_mem x (Finset.mem_univ i)
  refine ⟨(B \ S).card, w, (isTranscendenceBasis_subtype_range hinj).1 ?_, ?_⟩
  · rw [hrange]
    exact isTranscendenceBasis_of_isPBasis (k := k) hB
  · have h := isSeparable_of_isPBasis (k := k) hB
    rw [← hrange] at h
    exact h

end Frame

/-- **Step 1 of the initial model: the state frame.** Let `k` be a perfect field of
characteristic `p`, `K / k` a function field and `v` a nontrivial valuation of `K`, trivial on `k`
and thick over `k`. Then there is a state frame `t`, `s` with `s ≤ rr(v) + trdeg_k(κ_v)`. -/
theorem existsInitialStateFrame (k : Type u) [Field k] (p : ℕ) : ExistsInitialStateFrame k p := by
  intro hp _ _ K _ _ _ v _ _ hK hv hk hthick
  classical
  have : ExpChar k p := .prime hp.out
  have : PerfectField k := PerfectRing.toPerfectField k p
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hK
  obtain ⟨τ, T, h⟩ := exists_isInitialFormPBasis (isFFiniteField_of_perfectRing k p) hK v
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ResidueField v.valuationSubring → v.valuationSubring,
      ∀ y, residue v.valuationSubring (ℓ y) = y :=
    ⟨Function.surjInv residue_surjective, Function.surjInv_eq _⟩
  have hlin := linearIndependent_prod_sumElim h.1 h.2.1 h.2.2.2.1 hℓ
  obtain ⟨s, ⟨e₁⟩⟩ : ∃ s, Nonempty (Fin s ≃ Fin (frobeniusValueNumber p v.valuationSubring) ⊕ T) :=
    ⟨_, ⟨(Fintype.equivFin _).symm⟩⟩
  have hx := (injective_of_linearIndependent_prod_pow hlin).comp e₁.injective
  have hS : IsPIndependent (⊥ : Subfield K) p
      (Finset.univ.image (Sum.elim τ (fun y : T => (ℓ y : K)) ∘ e₁)) := by
    rw [← isPIndependentSet_coe_iff, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      e₁.surjective.range_comp]
    exact isPIndependentSet_range_of_linearIndependent hlin
  obtain ⟨r, w, htr, hsep⟩ := exists_isTranscendenceBasis_append (k := k) hx hS
  refine ⟨s + r, _, s, ⟨hK, hv, hk, hthick, htr, hsep, ?_, Nat.le_add_right _ _⟩, ?_⟩
  · refine isGradedPBasis_of_isInitialFormPBasis h hℓ ((baseIndexEquiv s r).trans e₁) fun m => ?_
    rw [show m.1 = Fin.castAdd r (baseIndexEquiv s r m) from rfl, Fin.append_left]
    rfl
  · have hs : s = Fintype.card (Fin (frobeniusValueNumber p v.valuationSubring)) + T.card := by
      rw [← Fintype.card_fin s, Fintype.card_congr e₁, Fintype.card_sum, Fintype.card_coe]
    rw [hs]
    exact h.card_le (k := k)

end Model

end Singularity
