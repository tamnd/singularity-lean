/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# No canonical normal subgroup of order `p` in `(ℤ/p)^2`

This file is issue G9-2 (#1352) of milestone "G9. Descent and alterations". It proves the finite part of note 41, Proposition 1.12. Let `P = (𝔽_{p^2}, +) ≅ (ℤ/p)^2` act on `𝔸^3` as in Example 1.13, and let `ζ` generate `𝔽_{p^2}^*`. The automorphism `φ` of Example 1.13 fixes the origin and acts on the stabilizer `P` by multiplication by `ζ`. So the fibre at the origin of a rule `𝒩` that is compatible with automorphisms is a `ζ`-stable subgroup of `𝔽_{p^2}`. This file proves that such a subgroup is `0` or `𝔽_{p^2}`. So the fibre is `1` or `P`, and no canonical step of order `p` exists at the origin.

* Target: G9.6 (the wild quotient statement FWQ), note 41, Section 1.5.
* Handbook: the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Section 9.1 (the wild-tame splitting), Proposition 9.1.17 (this is Proposition 1.12 of note 41) and Example 9.1.16 (this is Example 1.13 of note 41).
* Status: proved.
* Source: note 41 of the target tree, Proposition 1.12, Example 1.13 and Section 6.4, item 2; tracking issue #1240.

## Main definitions

* `mulLeftAddEquiv ζ hζ`: multiplication by a nonzero `ζ`, as an automorphism of the additive group of a field.
* `IsIsoInvariantRule 𝒩`: a rule `𝒩` that picks a subgroup of each additive commutative group is compatible with isomorphisms.

## Main results

* `eq_bot_or_top_of_mul_mem`: let `F` be a field with `𝔽_p[ζ] = F`. A subgroup `N` of `(F, +)` with `ζ N ⊆ N` is `0` or `F`. It is an `𝔽_p[ζ]`-subspace, so an ideal of `F`.
* `adjoin_eq_top_of_generator`: a generator `ζ` of the group of units of a finite field `F` has `𝔽_p[ζ] = F`.
* `fibre_eq_bot_or_top`: the fibre at the origin in Proposition 1.12. A subgroup `N` of `(𝔽_{p^2}, +)` with `ζ N = N`, for a generator `ζ` of `𝔽_{p^2}^*`, is `0` or `𝔽_{p^2}`.
* `eq_bot_or_top_of_forall_map_eq`: a subgroup of `(ℤ/p)^2` that each automorphism maps to itself is `0` or `(ℤ/p)^2`.
* `rule_eq_bot_or_top`, `card_rule_ne`: a rule that picks a subgroup of each additive commutative group, compatible with isomorphisms, picks `0` or all of `(ℤ/p)^2`. So it never picks a subgroup of order `p` of `(ℤ/p)^2`.

## Comparison with note 41

Note 41 states Proposition 1.12 for a rule on the wild stacks of dimension 3, compatible with inert étale morphisms. Mathlib has no stacks. The proof in note 41 has two steps: the fibre at the origin is a `ζ`-stable subgroup of `P` (a geometric step), and a `ζ`-stable subgroup is `1` or `P` (an algebraic step). This file proves the algebraic step, in `fibre_eq_bot_or_top`. It also proves the form for a rule on groups (`rule_eq_bot_or_top`): a rule compatible with isomorphisms of groups is compatible with the automorphism of `(ℤ/p)^2` that is multiplication by `ζ` on `𝔽_{p^2}`.

## References

* Note 41 of the target tree, Section 1.5.
-/

namespace Singularity.General.G9Descent

section Field

variable {F : Type*} [Field F] {p : ℕ} [Algebra (ZMod p) F]

/-- A subgroup `N` of `(F, +)` with `ζ N ⊆ N` is stable under multiplication by each element of `𝔽_p[ζ]`. -/
theorem mul_mem_of_mem_adjoin {ζ : F} {N : AddSubgroup F} (hN : ∀ x ∈ N, ζ * x ∈ N) {a : F}
    (ha : a ∈ Algebra.adjoin (ZMod p) {ζ}) {x : F} (hx : x ∈ N) : a * x ∈ N := by
  induction ha using Algebra.adjoin_induction generalizing x with
  | mem y hy =>
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact hN x hx
  | algebraMap r =>
    have : algebraMap (ZMod p) F r = ((r.cast : ℤ) : F) := by
      rw [← map_intCast (algebraMap (ZMod p) F), ZMod.intCast_zmod_cast]
    rw [this, ← zsmul_eq_mul]
    exact AddSubgroup.zsmul_mem N hx _
  | add y z _ _ hy hz =>
    rw [add_mul]
    exact N.add_mem (hy hx) (hz hx)
  | mul y z _ _ hy hz =>
    rw [mul_assoc]
    exact hy (hz hx)

/-- **The algebraic step of Proposition 1.12 of note 41.** Let `F` be a field with `𝔽_p[ζ] = F`. A subgroup `N` of `(F, +)` with `ζ N ⊆ N` is `0` or `F`. -/
theorem eq_bot_or_top_of_mul_mem {ζ : F} (hζ : Algebra.adjoin (ZMod p) {ζ} = ⊤)
    {N : AddSubgroup F} (hN : ∀ x ∈ N, ζ * x ∈ N) : N = ⊥ ∨ N = ⊤ := by
  let I : Ideal F :=
    { carrier := N
      add_mem' := N.add_mem
      zero_mem' := N.zero_mem
      smul_mem' := fun a x hx => mul_mem_of_mem_adjoin hN (hζ ▸ Algebra.mem_top) hx }
  rcases Ideal.eq_bot_or_top I with h | h
  · left
    ext x
    have := SetLike.ext_iff.1 h x
    simpa [I] using this
  · right
    ext x
    have := SetLike.ext_iff.1 h x
    simpa [I] using this

/-- A generator `ζ` of the group of units of a finite field `F` has `𝔽_p[ζ] = F`. -/
theorem adjoin_eq_top_of_generator [Finite F] {ζ : Fˣ} (hζ : ∀ u : Fˣ, u ∈ Subgroup.zpowers ζ) :
    Algebra.adjoin (ZMod p) {(ζ : F)} = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  by_cases hx : x = 0
  · rw [hx]
    exact Subalgebra.zero_mem _
  · have hu := hζ (Units.mk0 x hx)
    rw [← mem_powers_iff_mem_zpowers] at hu
    obtain ⟨n, hn⟩ := hu
    have hn' : ζ ^ n = Units.mk0 x hx := hn
    have : x = (ζ : F) ^ n := by
      rw [← Units.val_pow_eq_pow_val, hn', Units.val_mk0]
    rw [this]
    exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) n

/-- Multiplication by a nonzero `ζ`, as an automorphism of the additive group of the field `F`. In Example 1.13 of note 41 this is the action of `φ` on the stabilizer `P = (𝔽_{p^2}, +)` of the origin. -/
def mulLeftAddEquiv (ζ : F) (hζ : ζ ≠ 0) : F ≃+ F where
  toFun x := ζ * x
  invFun x := ζ⁻¹ * x
  left_inv x := by simp [hζ]
  right_inv x := by simp [hζ]
  map_add' x y := mul_add ζ x y

end Field

section GaloisField

variable (p : ℕ) [Fact p.Prime]

/-- **The fibre at the origin in Proposition 1.12 of note 41.** Let `ζ` generate `𝔽_{p^2}^*`. A subgroup `N` of `P = (𝔽_{p^2}, +)` that multiplication by `ζ` maps to itself is `0` or `P`. -/
theorem fibre_eq_bot_or_top {ζ : (GaloisField p 2)ˣ}
    (hζ : ∀ u : (GaloisField p 2)ˣ, u ∈ Subgroup.zpowers ζ) (N : AddSubgroup (GaloisField p 2))
    (hN : N.map (mulLeftAddEquiv (ζ : GaloisField p 2) ζ.ne_zero).toAddMonoidHom = N) :
    N = ⊥ ∨ N = ⊤ := by
  refine eq_bot_or_top_of_mul_mem (p := p) (adjoin_eq_top_of_generator hζ) fun x hx => ?_
  rw [← hN]
  exact ⟨x, hx, rfl⟩

/-- The group `(ℤ/p)^2` and the additive group of `𝔽_{p^2}` are isomorphic, as vector spaces over `𝔽_p`. -/
noncomputable def zmodSqLinearEquiv : (ZMod p × ZMod p) ≃ₗ[ZMod p] GaloisField p 2 :=
  LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_prod, Module.finrank_self, GaloisField.finrank p two_ne_zero])

/-- A subgroup of `(ℤ/p)^2` that each automorphism of `(ℤ/p)^2` maps to itself is `0` or `(ℤ/p)^2`. -/
theorem eq_bot_or_top_of_forall_map_eq (N : AddSubgroup (ZMod p × ZMod p))
    (hN : ∀ e : (ZMod p × ZMod p) ≃+ (ZMod p × ZMod p), N.map e.toAddMonoidHom = N) :
    N = ⊥ ∨ N = ⊤ := by
  set e₀ := (zmodSqLinearEquiv p).toAddEquiv
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := (GaloisField p 2)ˣ)
  set m := mulLeftAddEquiv (ζ : GaloisField p 2) ζ.ne_zero
  set α : (ZMod p × ZMod p) ≃+ (ZMod p × ZMod p) := (e₀.trans m).trans e₀.symm
  set M := N.map e₀.toAddMonoidHom
  have hM : ∀ y ∈ M, (ζ : GaloisField p 2) * y ∈ M := by
    rintro _ ⟨x, hx, rfl⟩
    have hαx : α x ∈ N := by
      rw [← hN α]
      exact ⟨x, hx, rfl⟩
    refine ⟨α x, hαx, ?_⟩
    simp [α, m, mulLeftAddEquiv]
  rcases eq_bot_or_top_of_mul_mem (p := p) (adjoin_eq_top_of_generator hζ) hM with h | h
  · left
    rw [eq_bot_iff]
    intro x hx
    have : e₀ x ∈ M := ⟨x, hx, rfl⟩
    rw [h, AddSubgroup.mem_bot] at this
    rw [AddSubgroup.mem_bot]
    exact e₀.map_eq_zero_iff.1 this
  · right
    rw [eq_top_iff]
    intro x _
    have : e₀ x ∈ M := h ▸ AddSubgroup.mem_top _
    obtain ⟨x', hx', hxx'⟩ := this
    rw [← e₀.injective hxx']
    exact hx'

/-- **No subgroup of order `p` of `(ℤ/p)^2` is invariant.** For each subgroup `N` of order `p` of `(ℤ/p)^2` there is an automorphism of `(ℤ/p)^2` that does not map `N` to itself. -/
theorem exists_map_ne_of_card_eq (N : AddSubgroup (ZMod p × ZMod p)) (hN : Nat.card N = p) :
    ∃ e : (ZMod p × ZMod p) ≃+ (ZMod p × ZMod p), N.map e.toAddMonoidHom ≠ N := by
  by_contra h
  push_neg at h
  have hp := (Fact.out : p.Prime)
  rcases eq_bot_or_top_of_forall_map_eq p N h with h' | h'
  · rw [h', AddSubgroup.card_bot] at hN
    exact hp.one_lt.ne hN
  · rw [h', AddSubgroup.card_top, Nat.card_prod, Nat.card_zmod] at hN
    have : p * p = p * 1 := by rw [hN, mul_one]
    exact hp.one_lt.ne' (Nat.eq_of_mul_eq_mul_left hp.pos this)

/-- **A rule that picks a subgroup** of each additive commutative group is compatible with isomorphisms: an isomorphism `A ≃ B` maps `𝒩 A` to `𝒩 B`. In Proposition 1.12 of note 41 the rule picks an open and closed normal subgroup of the inertia of each wild stack, compatible with inert étale morphisms. -/
def IsIsoInvariantRule (𝒩 : ∀ (A : Type) [AddCommGroup A], AddSubgroup A) : Prop :=
  ∀ (A B : Type) [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B),
    (𝒩 A).map e.toAddMonoidHom = 𝒩 B

/-- **Proposition 1.12 of note 41, group form.** A rule that picks a subgroup of each additive commutative group, compatible with isomorphisms, picks `0` or all of `(ℤ/p)^2`. -/
theorem rule_eq_bot_or_top {𝒩 : ∀ (A : Type) [AddCommGroup A], AddSubgroup A}
    (h𝒩 : IsIsoInvariantRule 𝒩) :
    𝒩 (ZMod p × ZMod p) = ⊥ ∨ 𝒩 (ZMod p × ZMod p) = ⊤ :=
  eq_bot_or_top_of_forall_map_eq p _ fun e => h𝒩 _ _ e

/-- **No canonical step of order `p`** (note 41, Proposition 1.12). A rule that picks a subgroup of each additive commutative group, compatible with isomorphisms, does not pick a subgroup of order `p` of `(ℤ/p)^2`. -/
theorem card_rule_ne {𝒩 : ∀ (A : Type) [AddCommGroup A], AddSubgroup A}
    (h𝒩 : IsIsoInvariantRule 𝒩) : Nat.card (𝒩 (ZMod p × ZMod p)) ≠ p := by
  intro hN
  obtain ⟨e, he⟩ := exists_map_ne_of_card_eq p _ hN
  exact he (h𝒩 _ _ e)

end GaloisField

end Singularity.General.G9Descent
