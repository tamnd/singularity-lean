/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.Words.ConjugateMembership
import Singularity.Charts.Proof.Words.ShapeInstantiate

/-!
# Commutator shapes

Item Θ2e-2 of issue #1435.

A commutator shape of depth `j` is a shape `sh` such that, at every class `y` and for block
constants `α` generic over the defining field of `y`, there are a family `ν s` in the generic
conjugate subgroup `N` of the additive move, additive in `s`, and `j` elements `z₁, …, zⱼ` of the
generic conjugate subgroup `W` of all the moves that keep the graded data, such that the legal
loop of `sh(α, s)` is the iterated commutator `⁅⁅ν s, z₁⁆, …, zⱼ⁆` for every `s`.

The slot form. Words run from left to right, and the loop of `w ++ w'` is `γ' * γ`. With `γ` the
loop of `sh` and `γ'` the generic conjugate loop `C ⬝ (i, true) ⬝ C⁻¹` of a move `i` that keeps
the graded data, the commutator shape `shapeInv c ++ shapeInv sh ++ c ++ sh` has the loop
`γ * γ' * γ⁻¹ * γ'⁻¹ = ⁅γ, γ'⁆`. So one step adds one slot on the right:
`⁅⁅ν s, z₁⁆, …, zⱼ⁆ ↦ ⁅⁅⁅ν s, z₁⁆, …, zⱼ⁆, γ'⁆`, depth `j + 1`.

Depth `0` is the conjugate shape `C ⬝ ρ s ⬝ C⁻¹` itself, whose loop is `ν s ∈ N`. A loop of depth
`j` lies in `[N, W, …, W]` with `j` copies of `W`, so in `γ_{j+1}(W)`, the `(j+1)`-st term of the
lower central series with `γ₁(W) = W`.

## Main definitions

* `Words.MoveSystem.IsCommutatorShape`, `Words.MoveSystem.HasNontrivialLoop`.

## Main results

* `Words.MoveSystem.isCommutatorShape_zero`: depth `0`.
* `Words.MoveSystem.isCommutatorShape_commutatorShape_succ`: one more slot.
* `Words.MoveSystem.isCommutatorShape_conjugateShape`: conjugating keeps depth and nontriviality.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Set
open scoped commutatorElement

namespace Singularity.Words

variable {I J J' κ : Type*} {N r : ℕ}

namespace MoveSystem

open Charts

variable {F 𝒜 Y Ξ : Type*} [Field F] [Field κ] [Algebra F κ] [Group 𝒜] [MulAction 𝒜 Y]
  [MulAction 𝒜 Ξ] {n : ℕ} {S : MoveSystem F κ 𝒜 Y Ξ I N n} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {y₀ : Y} {x : Ξ} {γ γ' : Equiv.Perm Y} {ℓ : Fin r → I × Bool}
  {i : I}

local notation "𝔸" => AlgebraicIndependent.matroid F κ

/-- The generic conjugate subgroup of the additive move lies in the one of all the moves that keep
the graded data. -/
theorem genericConjugateSubgroup_singleton_le :
    genericConjugateSubgroup R {i₀} x ≤ genericConjugateSubgroup R {i | S.MovePreservesIndex i} x :=
  genericConjugateSubgroup_mono (by rintro _ rfl; exact movePreservesIndex_of_additiveFamily R)

variable (R) in
/-- A commutator shape of depth `j`: at every class `y` and for block constants `α` generic over
the defining field of `y`, the loop of `sh(α, s)` is `⁅⁅ν s, z₁⁆, …, zⱼ⁆` for every `s`, with
`ν s` in the generic conjugate subgroup of the additive move, additive in `s`, and the `zₖ` in the
generic conjugate subgroup of all the moves that keep the graded data. -/
def IsCommutatorShape (sh : List (ShapeLetter I J)) (j : ℕ) : Prop :=
  ∀ y (α : J → Fin N → κ), IsGenericFamilyOver F (S.defField (S.grade y) : Set κ) α →
    ∃ (φ : κ → Equiv.Perm Y) (zs : List (Equiv.Perm Y)), zs.length = j ∧
      (∀ z ∈ zs, z ∈ genericConjugateSubgroup R {i | S.MovePreservesIndex i} (S.grade y)) ∧
      (∀ t, φ t ∈ genericConjugateSubgroup R {i₀} (S.grade y)) ∧
      (∀ t t', φ (t + t') = φ t * φ t') ∧
      ∀ t, IsLegalLoop R (S.grade y) (sh.map (instantiate α t)) (iterCommutator (φ t) zs)

variable (R) in
/-- At every class and for generic block constants, some value of `s` gives a nontrivial loop. -/
def HasNontrivialLoop (sh : List (ShapeLetter I J)) : Prop :=
  ∀ y (α : J → Fin N → κ), IsGenericFamilyOver F (S.defField (S.grade y) : Set κ) α →
    ∃ s γ, IsLegalLoop R (S.grade y) (sh.map (instantiate α s)) γ ∧ γ ≠ 1

/-- The commutator of two legal loops is the legal loop of `w'⁻¹ ⬝ w⁻¹ ⬝ w' ⬝ w`. -/
theorem IsLegalLoop.commutator {w w' : List (Letter I κ N)} (h : IsLegalLoop R x w γ)
    (h' : IsLegalLoop R x w' γ') :
    IsLegalLoop R x (Words.wordInv w' ++ Words.wordInv w ++ w' ++ w) ⁅γ, γ'⁆ := by
  rw [commutatorElement_def]
  simpa only [mul_assoc] using ((h'.inv.append h.inv).append h').append h

/-- The commutator shape of `sh` along a move `i`, instantiated at block constants, gives the
commutator of the loop of `sh` with the generic conjugate loop of `i`. -/
theorem isLegalLoop_commutatorShape {sh : List (ShapeLetter I J)}
    {α : J ⊕ (Fin r ⊕ Unit) → Fin N → κ} {s : κ}
    (h : IsLegalLoop R x (sh.map (instantiate (fun j => α (.inl j)) s)) γ)
    (h' : IsLegalLoop R x (conjugateWord ℓ (fun j => α (.inr (.inl j)))
      (.inl ((i, true), α (.inr (.inr ()))))) γ') :
    IsLegalLoop R x ((commutatorShape sh ℓ i).map (instantiate α s)) ⁅γ, γ'⁆ := by
  simp only [commutatorShape, List.map_append, map_instantiate_shapeInv, map_instantiate_reindex,
    map_instantiate_conjugateShape]
  exact IsLegalLoop.commutator h h'

/-- **Depth `0`.** The conjugate shape `C ⬝ ρ s ⬝ C⁻¹`. -/
theorem isCommutatorShape_zero [IsAlgClosed κ] (hinf : ¬ (𝔸).IsRkFinite univ)
    (ℓ : Fin r → I × Bool) :
    IsCommutatorShape R (blockWord ℓ id ++ ([.inr true] ++ shapeInv (blockWord ℓ id))) 0 := by
  intro y α h
  choose ν hν using fun s => exists_isLegalLoop_conjugateWord (R := R) (ℓ := ℓ) (t := .inr s) h
    trivial (R.rho_grade _ _)
  refine ⟨ν, [], rfl, by simp, fun s => ?_, fun s t => ?_, fun s => ?_⟩
  · exact mem_genericConjugateSubgroup_of_isLegalLoop_conjugateWord hinf h (hν s)
  · exact (mul_eq_of_isLegalLoop_conjugateWord (hν s) (hν t) (hν (s + t)) (R.rho_grade _ _)
      (R.rho_add _ _ _).symm).symm
  · simp only [List.map_append, map_instantiate_shapeInv, map_instantiate_blockWord, List.map_cons,
      List.map_nil, iterCommutator_nil]
    exact hν s

/-- **One more slot.** The commutator shape along a move that keeps the graded data raises the
depth by one. -/
theorem isCommutatorShape_commutatorShape_succ [Fintype J] {sh : List (ShapeLetter I J)} {j : ℕ}
    (h : IsCommutatorShape R sh j) (hi : S.MovePreservesIndex i) :
    IsCommutatorShape R (commutatorShape sh ℓ i) (j + 1) := by
  intro y α hα
  rcases h y _ (hα.comp Sum.inl_injective) with ⟨φ, zs, k1, k2, k3, k4, k5⟩
  rcases isGenericFamilyOver_sum_iff.1 (hα.comp Sum.inr_injective) with ⟨ha, hb⟩
  rcases exists_isLegalLoop_conjugateWord_of_isGenericOver (R := R) (ℓ := ℓ) (y₀ := y)
    hi ((𝔸).subset_closure _ (subset_univ _)) ha (hb.apply ()) with ⟨δ, hδ⟩
  refine ⟨φ, zs ++ [δ], by simp [k1], ?_, k3, k4, ?_⟩
  · intro z hz
    obtain hz | hz := List.mem_append.1 hz
    · exact k2 z hz
    · obtain rfl := List.mem_singleton.1 hz
      exact Subgroup.subset_closure ⟨r, ℓ, i, hi, _, _, ha, hb.apply (), hδ⟩
  · intro t
    rw [iterCommutator_concat]
    exact isLegalLoop_commutatorShape (k5 t) hδ

/-- **Conjugating keeps the depth and nontriviality.** -/
theorem isCommutatorShape_conjugateShape [IsAlgClosed κ] [Fintype J]
    (hinf : ¬ (𝔸).IsRkFinite univ) (hG : ∀ i, S.MovesCompose i) {sh : List (ShapeLetter I J)}
    {j : ℕ} (h : IsCommutatorShape R sh j) (h' : HasNontrivialLoop R sh) (ℓ : Fin r → I × Bool) :
    IsCommutatorShape R (conjugateShape ℓ sh) j ∧ HasNontrivialLoop R (conjugateShape ℓ sh) := by
  have key : ∀ y (α : Fin r ⊕ J → Fin N → κ),
      IsGenericFamilyOver F (S.defField (S.grade y) : Set κ) α →
      IsLegalWord R (conjugatingWord ℓ fun j => α (.inl j)) y ∧
      IsGenericFamilyOver F (S.defField (S.grade (runWord R (conjugatingWord ℓ fun j => α (.inl j))
        y)) : Set κ) fun j => α (.inr j) := by
    intro y α hα
    obtain ⟨ha, hb⟩ := isGenericFamilyOver_sum_iff.1 hα
    exact ⟨(isLegalWord_conjugatingWord (R := R) (ℓ := ℓ) ha).1,
      hb.of_subset_closure (isLegalWord_conjugatingWord (R := R) (ℓ := ℓ) ha).2⟩
  have hc : ∀ Q z : Equiv.Perm Y, MulAut.conj Q⁻¹ z = Q⁻¹ * z * Q := fun Q z => by simp
  constructor
  · intro y α hα
    rcases key y α hα with ⟨hw, hgen⟩
    rcases exists_agreesOnFiber hw with ⟨Q, hQ, -⟩
    rcases h _ _ hgen with ⟨φ, zs, k1, k2, k3, k4, k5⟩
    have hm : ∀ x, MulAut.conj Q⁻¹ (iterCommutator x zs) =
        iterCommutator (MulAut.conj Q⁻¹ x) (zs.map (MulAut.conj Q⁻¹)) := fun x => by
      simpa using map_iterCommutator (MulAut.conj Q⁻¹).toMonoidHom x zs
    refine ⟨fun t => MulAut.conj Q⁻¹ (φ t), zs.map (MulAut.conj Q⁻¹), by simp [k1], ?_, ?_, ?_, ?_⟩
    · intro z hz
      rcases List.mem_map.1 hz with ⟨z', hz', rfl⟩
      rw [hc]
      exact inv_mul_mul_mem_genericConjugateSubgroup_of_isLegalWord hinf hG (fun _ h => h)
        (allMoves_conjugatingWord _ _) hw hQ (k2 z' hz')
    · intro t
      beta_reduce
      rw [hc]
      exact inv_mul_mul_mem_genericConjugateSubgroup_of_isLegalWord hinf hG
        (by rintro _ rfl; exact movePreservesIndex_of_additiveFamily R)
        (allMoves_conjugatingWord _ _) hw hQ (k3 t)
    · intro t t'
      beta_reduce
      rw [k4, map_mul]
    · intro t
      beta_reduce
      rw [← hm, hc, map_instantiate_conjugateShape]
      exact (k5 t).conj hw hQ
  · intro y α hα
    rcases key y α hα with ⟨hw, hgen⟩
    rcases exists_agreesOnFiber hw with ⟨Q, hQ, -⟩
    rcases h' _ _ hgen with ⟨t, δ, k1, k2⟩
    refine ⟨t, Q⁻¹ * δ * Q, ?_, fun he => k2 ?_⟩
    · rw [map_instantiate_conjugateShape]
      exact k1.conj hw hQ
    · simpa [mul_assoc] using congrArg (fun z => Q * z * Q⁻¹) he

/-- One nontrivial loop at one class gives nontrivial loops at every class. -/
theorem hasNontrivialLoop_of_ne_one [IsAlgClosed κ] [Finite J] {sh : List (ShapeLetter I J)}
    {α : J → Fin N → κ} {s : κ} {γ : Equiv.Perm Y}
    (h : IsGenericFamilyOver F (S.defField (S.grade y₀) : Set κ) α)
    (hγ : IsLegalLoop R (S.grade y₀) (sh.map (instantiate α s)) γ) (hne : γ ≠ 1) :
    HasNontrivialLoop R sh := by
  have hw : ∀ (σ : κ ≃ₐ[F] κ) (α : J → Fin N → κ) s,
      (sh.map (instantiate α s)).map (Letter.map σ) =
        sh.map (instantiate (fun j k => σ (α j k)) (σ s)) := fun σ α s => by
    rw [List.map_map]
    exact List.map_congr_left fun t _ => Letter.map_instantiate σ α s t
  intro y β hβ
  rcases S.trans y₀ y with ⟨g, rfl⟩
  have h1 := h.image (S.res g)
  rw [← S.coe_defField_smul, ← S.grade_smul] at h1
  obtain ⟨τ, e1, e2⟩ := h1.exists_algEquiv_map_eq hβ
  obtain ⟨g', hg, hres⟩ := S.lift _ τ fun c hc => e1 c ((𝔸).subset_closure _ (subset_univ _) hc)
  have hmv := (hγ.smul g).smul g'
  rw [hw, hw, ← S.grade_smul, ← S.grade_smul, hg, hres,
    show (fun j k => τ (S.res g (α j k))) = β from funext₂ e2] at hmv
  exact ⟨_, _, hmv, by simpa using hne⟩

/-- Renaming the block constants along a bijection keeps the depth and nontriviality. -/
theorem isCommutatorShape_and_hasNontrivialLoop_reindex {sh : List (ShapeLetter I J)} {j : ℕ}
    (h : IsCommutatorShape R sh j) (h' : HasNontrivialLoop R sh) (e : J ≃ J') :
    IsCommutatorShape R (sh.map (ShapeLetter.reindex e)) j ∧
      HasNontrivialLoop R (sh.map (ShapeLetter.reindex e)) := by
  constructor
  · intro y α hα
    rcases h y _ (hα.comp e.injective) with ⟨φ, zs, k1, k2, k3, k4, k5⟩
    exact ⟨φ, zs, k1, k2, k3, k4, fun t => by simpa only [map_instantiate_reindex] using k5 t⟩
  · intro y α hα
    rcases h' y _ (hα.comp e.injective) with ⟨t, δ, k1, k2⟩
    exact ⟨t, δ, by simpa only [map_instantiate_reindex] using k1, k2⟩

end MoveSystem

end Singularity.Words
