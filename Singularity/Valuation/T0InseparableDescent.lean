/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T0GroundRoutes
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.Basic

/-!
# The inseparable descent: the elementary lemmas

This file is part of the Lean work on Target T0 (milestone S17, issue #702). It formalizes some elementary results of Section 14.12 of the handbook, "The inseparable descent". The descent `D^ins` is one half of the smallest open form of the kernel G (`Singularity.LocalUniformizationOfAlgClosedFour`). The kernel G is open. This file does not prove it, and it does not prove a layer of it.

We use the setting of `Singularity.T0GroundRoutes`: a field `F'` of characteristic `p`, a subfield `F`, an element `α` such that each element of `F'` is `∑_{j < p} c_j α^j` with `c_j ∈ F` (that is, `F' = F(α)`), and a derivation `D` of `F'` with `D(F) = 0`. The derivation `D'` of the step, with `D'(α) = 1`, is an example.

## Main results

* Lemma 14.12.1, part 2 (a separable residue field makes the step inert).
  * `pow_ne_of_isSeparable`: if `a ∈ k` is not a `p`-th power in `k`, and each element of `K` that is algebraic over `k` is separable over `k`, then `a` is not a `p`-th power in `K`.
  * `inert_of_isSeparable`: the same for `K = κ_ν`, the subfield `residueImage O' F` of `κ_{ν'}`. The result is the hypothesis `hinert` of the inert case in `Singularity.T0GroundRoutes`.
* Lemma 14.12.3 (a tower meets a step that is not inert), the last step of the proof.
  * `not_pow_eq_of_finrank_eq`: let `φ : L → K` be a `k`-algebra map, and let `K₀ ⊆ K` be fields with `k ⊆ K₀`. If the `K₀`-span of `φ(L)` is `K` and `[L : k] = [K : K₀]`, then no `c ∈ L ∖ k` has `c^p ∈ k` and `c^p ∈ K₀^p`.
* Lemma 14.12.4, parts 1 and 2 (the foliation ideal). `foliationIdeal D R'` is the `R'`-submodule `M = R' · D(R')` of `F'`.
  * `mem_foliationIdeal_of_mem`: part 1, last claim, `R' ⊆ M`.
  * `mul_derivation_mem_of_frac`: if `gD(A') ⊆ R'` and `R'` is a ring of fractions of `A'`, then `gD(R') ⊆ R'`.
  * `foliationIdeal_eq_span_inv`, `exists_mem_of_isPrincipal`, `exists_iff_isPrincipal`, `exists_iff_isPrincipal_of_frac`: part 2. For a local subring `R'`, a scaled vector field `gD` with `gD(R') ⊆ R'` and `gD(x)` a unit of `R'` exists if and only if `M` is principal. Then `M = g^{-1} R'`, and one can take `g ∈ R'`.
* Facts (F1) and (F2) of Section 14.12.
  * `iterate_leibniz`, `iterate_prime_mul`: the rule of Leibniz for `E^n`, and `E^p(ab) = a E^p(b) + b E^p(a)` in characteristic `p`.
  * `iterate_prime_eq_zero`: (F1), if `E(F) = 0` and `E(x) = 1`, then `E^p = 0`.
  * `restrict`, `exists_sum_of_stable`, `exists_basis_of_stable`: (F2), a subring `B` with `E(B) ⊆ B` and `x ∈ B` with `E(x) = 1` is a free module over `B ∩ F` with the basis `1, x, ..., x^(p-1)`. The basis comes from `Singularity.T0GroundRoutes.sliceBasis`.
* Proposition 14.12.6, the implication 1 ⇒ 2 (the valuation test).
  * `exists_sum_of_nonsingular`, `exists_basis_of_nonsingular`, `free_of_nonsingular`: if `gD(𝒪_{ν'}) ⊆ 𝒪_{ν'}` and `gD(y)` is a unit of `𝒪_{ν'}` for some `y`, then `𝒪_{ν'} = 𝒪_ν[y]`, with the basis `1, y, ..., y^(p-1)` over `𝒪_ν = 𝒪_{ν'} ∩ F`. The freeness comes from `Singularity.T0GroundRoutes.free_of_slice`.
* Lemma 14.12.7, parts 1 and 2, the algebraic claims (the Euler field). `eulerField D β` is `E = β D(β)⁻¹ D`.
  * `eulerField_apply_sum`: part 1, `E(∑_j c_j β^j) = ∑_j j c_j β^j`.
  * `iterate_eulerField`: part 2, `E^p = E`.
  * `eq_mul_eulerField`: part 2, each derivation `G` of `F'` with `G(F) = 0` is `λE` with `λ = G(β)/β`.
* Theorem 14.12.8, part 1, the equivalence of (b) and (c) (the monogenic steps).
  * `stable_iff_exists_sum`: for a subring `R'` with `β ∈ R'` and `β ∉ F`, `E_β(R') ⊆ R'` with `E_β = D(β)⁻¹ D` if and only if each element of `R'` is `∑_{j < p} c_j β^j` with `c_j ∈ R' ∩ F`.

## What is not formalized

Lemma 14.12.1, parts 1 and 3, Lemma 14.12.2, Lemma 14.12.4, parts 3 and 4, Proposition 14.12.5, the implications 2 ⇒ 1, 2 ⇒ 3 and 3 ⇒ 2 of Proposition 14.12.6, the valuation claims of Lemma 14.12.7 (part 1, first claim, part 2, `E(𝒪_{ν'}) ⊆ 𝔪_{ν'}`, and part 3), the rest of Theorem 14.12.8, and the later results of Section 14.12 are not in this file. In Lemma 14.12.3, the tower of valuations, the inert steps and Proposition 14.10.11 give the hypotheses of `not_pow_eq_of_finrank_eq`. This part is not in this file. In Lemma 14.12.1, part 2, the hypothesis "`κ/k` is separable" is the weaker hypothesis that each element of `κ` that is algebraic over `k` is separable over `k`. Mathlib's `Algebra.IsSeparable` is for algebraic extensions, and `inert_of_isSeparable'` uses it. The models over `k'` and the regular local rings are not used. The results are stated for a subring `R'` of `F'`, and for a valuation subring `𝒪_{ν'}` of `F'`. The hypothesis `F' = F(α)` is the hypothesis that each element of `F'` is `∑_{j < p} c_j α^j` with `c_j ∈ F`, and the hypothesis that the kernel of `D` is `F` is explicit.

## References

* Volume 9, Section 14.12 of the handbook (Lemmas 14.12.1, 14.12.3, 14.12.4 and 14.12.7, Proposition 14.12.6 and Theorem 14.12.8).
-/

namespace Singularity.T0InseparableDescent

open Finset Polynomial IsLocalRing Singularity.T0GroundRoutes

/-! ### Lemma 14.12.1, part 2 -/

section Separable

variable {p : ℕ}

/-- **Lemma 14.12.1, part 2, the field theory.** Let `a ∈ k` be not a `p`-th power in `k`, with `p = 0` in `k`. If each element of `K` that is algebraic over `k` is separable over `k`, then `a` is not a `p`-th power in `K`. -/
theorem pow_ne_of_isSeparable {k K : Type*} [Field k] [Field K] [Algebra k K] (hp : p.Prime)
    (hpk : (p : k) = 0) (hsep : ∀ c : K, IsIntegral k c → IsSeparable k c) {a : k}
    (ha : ∀ b : k, b ^ p ≠ a) (c : K) : c ^ p ≠ algebraMap k K a := by
  intro hc
  have hmon : (X ^ p - C a : k[X]).Monic := monic_X_pow_sub_C a hp.ne_zero
  have hroot : aeval c (X ^ p - C a : k[X]) = 0 := by simp [hc]
  have hint : IsIntegral k c := ⟨X ^ p - C a, hmon, by simpa [aeval_def] using hroot⟩
  have hmin : minpoly k c = X ^ p - C a :=
    (minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime hp ha) hroot hmon).symm
  have h := hsep c hint
  have hpX : (p : k[X]) = 0 := by rw [← map_natCast C, hpk, map_zero]
  have hder : derivative (X ^ p - C a : k[X]) = 0 := by
    simp [derivative_X_pow, hpX]
  rw [IsSeparable, hmin, Polynomial.Separable, hder, isCoprime_zero_right] at h
  exact minpoly.not_isUnit k c (hmin ▸ h)

variable {F' : Type*} [Field F'] (O' : ValuationSubring F') (F : Subfield F')

/-- **Lemma 14.12.1, part 2.** Let `k` be a field that maps into `𝒪_{ν'}`, with a compatible map into `κ_ν = residueImage O' F`. If each element of `κ_ν` that is algebraic over `k` is separable over `k`, and `a ∈ k` is not a `p`-th power in `k`, then the residue of `a` is not a `p`-th power in `κ_ν`. This is the hypothesis `hinert` of the inert case of Proposition 14.10.11 in `Singularity.T0GroundRoutes`. -/
theorem inert_of_isSeparable {k : Type*} [Field k] [Algebra k F'] [Algebra k (residueImage O' F)]
    (hkO : ∀ x : k, algebraMap k F' x ∈ O')
    (hcomp : ∀ x : k, (algebraMap k (residueImage O' F) x : ResidueField O') =
      residue O' ⟨algebraMap k F' x, hkO x⟩)
    (hp : p.Prime) (hpk : (p : k) = 0)
    (hsep : ∀ c : residueImage O' F, IsIntegral k c → IsSeparable k c) {a : k}
    (ha : ∀ b : k, b ^ p ≠ a) :
    ∀ b : O', (b : F') ∈ F → residue O' b ^ p ≠ residue O' ⟨algebraMap k F' a, hkO a⟩ := by
  intro b hb h
  apply pow_ne_of_isSeparable hp hpk hsep ha ⟨residue O' b, b, hb, rfl⟩
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow, hcomp]
  exact h

/-- **Lemma 14.12.1, part 2**, for an algebraic separable extension `κ_ν / k` in the sense of Mathlib. -/
theorem inert_of_isSeparable' {k : Type*} [Field k] [Algebra k F']
    [Algebra k (residueImage O' F)] [Algebra.IsSeparable k (residueImage O' F)]
    (hkO : ∀ x : k, algebraMap k F' x ∈ O')
    (hcomp : ∀ x : k, (algebraMap k (residueImage O' F) x : ResidueField O') =
      residue O' ⟨algebraMap k F' x, hkO x⟩)
    (hp : p.Prime) (hpk : (p : k) = 0) {a : k} (ha : ∀ b : k, b ^ p ≠ a) :
    ∀ b : O', (b : F') ∈ F → residue O' b ^ p ≠ residue O' ⟨algebraMap k F' a, hkO a⟩ :=
  inert_of_isSeparable O' F hkO hcomp hp hpk (fun c _ => Algebra.IsSeparable.isSeparable k c) ha

end Separable

/-! ### Lemma 14.12.3, the last step -/

section Tower

variable {p : ℕ}

/-- In a field with `p = 0`, `x^p = y^p` gives `x = y`. -/
theorem eq_of_pow_eq {K : Type*} [Field K] (hp : p.Prime) (hpK : (p : K) = 0) {x y : K}
    (h : x ^ p = y ^ p) : x = y := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := (CharP.charP_iff_prime_eq_zero hp).2 hpK
  have h0 : (x - y) ^ p = 0 := by rw [sub_pow_char, h, sub_self]
  exact sub_eq_zero.1 (pow_eq_zero_iff hp.ne_zero |>.1 h0)

/-- **Lemma 14.12.3, the last step of the proof.** Let `k ⊆ K₀ ⊆ K` be fields with `p = 0` in `K`, and let `φ : L → K` be a map of `k`-algebras from a finite extension `L` of `k`. Assume that the `K₀`-span of `φ(L)` is `K`, and that `[L : k] = [K : K₀]`. Then no `c ∈ L ∖ k` has `c^p = a ∈ k` and `a = y^p` in `K₀`. In the handbook, `L = L_N`, `K₀ = κ_0`, `K = κ_N`, and `φ` is the residue map. -/
theorem not_pow_eq_of_finrank_eq {k K₀ K L : Type*} [Field k] [Field K₀] [Field K] [Field L]
    [Algebra k K₀] [Algebra K₀ K] [Algebra k K] [IsScalarTower k K₀ K] [Algebra k L]
    [FiniteDimensional k L] [FiniteDimensional K₀ K] (hp : p.Prime) (hpK : (p : K) = 0)
    (φ : L →ₐ[k] K) (hspan : ⊤ ≤ Submodule.span K₀ (Set.range φ))
    (hdim : Module.finrank k L = Module.finrank K₀ K) {c : L}
    (hc : c ∉ Set.range (algebraMap k L)) {a : k} (hca : c ^ p = algebraMap k L a) {y : K₀}
    (hya : y ^ p = algebraMap k K₀ a) : False := by
  let b := Module.finBasis k L
  let v : Fin (Module.finrank k L) → K := fun i => φ (b i)
  have hexp : ∀ x : L, ∑ i, algebraMap k K₀ (b.repr x i) • v i = φ x := by
    intro x
    conv_rhs => rw [← b.sum_repr x]
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, algebraMap_smul]
  have hspan' : ⊤ ≤ Submodule.span K₀ (Set.range v) := by
    refine hspan.trans (Submodule.span_le.2 ?_)
    rintro _ ⟨x, rfl⟩
    rw [← hexp x]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hli : LinearIndependent K₀ v :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan' (by simp [hdim])
  have hφc : φ c = algebraMap K₀ K y := by
    refine eq_of_pow_eq hp hpK ?_
    rw [← map_pow, hca, AlgHom.commutes, ← map_pow, hya, ← IsScalarTower.algebraMap_apply]
  have hsum : ∑ i, (algebraMap k K₀ (b.repr c i) - y * algebraMap k K₀ (b.repr 1 i)) • v i
      = 0 := by
    simp only [sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, hexp]
    rw [map_one, hφc, Algebra.smul_def, mul_one, sub_self]
  have hcoef := (Fintype.linearIndependent_iff.1 hli) _ hsum
  obtain ⟨i, hi⟩ : ∃ i, b.repr 1 i ≠ 0 := by
    by_contra h
    push Not at h
    have h1 : b.repr 1 = 0 := Finsupp.ext h
    exact one_ne_zero (b.repr.map_eq_zero_iff.1 h1)
  have hy : y = algebraMap k K₀ (b.repr c i / b.repr 1 i) := by
    have := hcoef i
    rw [sub_eq_zero] at this
    rw [map_div₀, this, _root_.mul_div_cancel_right₀ _ ((_root_.map_ne_zero _).2 hi)]
  apply hc ⟨b.repr c i / b.repr 1 i, ?_⟩
  apply φ.toRingHom.injective
  change φ _ = φ c
  rw [AlgHom.commutes, hφc, hy, ← IsScalarTower.algebraMap_apply]

end Tower

/-! ### Lemma 14.12.4, parts 1 and 2 -/

section Foliation

variable {F' : Type*} [Field F'] {R : Type*} [CommRing R] [Algebra R F']

/-- The foliation ideal `M = R' · D(R')` of Section 14.12: the `R'`-submodule of `F'` generated by the image of `D` on `R'`. -/
def foliationIdeal (D : Derivation R F' F') (R' : Subring F') : Submodule R' F' :=
  Submodule.span R' (D '' (R' : Set F'))

theorem derivation_mem_foliationIdeal (D : Derivation R F' F') (R' : Subring F') {y : F'}
    (hy : y ∈ R') : D y ∈ foliationIdeal D R' :=
  Submodule.subset_span ⟨y, hy, rfl⟩

/-- **Lemma 14.12.4, part 1, last claim.** If `D(α) = 1` for some `α ∈ R'`, then `R' ⊆ M`. -/
theorem mem_foliationIdeal_of_mem (D : Derivation R F' F') (R' : Subring F') {α : F'}
    (hα : α ∈ R') (hDα : D α = 1) {z : F'} (hz : z ∈ R') : z ∈ foliationIdeal D R' := by
  have h := (foliationIdeal D R').smul_mem (⟨z, hz⟩ : R') (derivation_mem_foliationIdeal D R' hα)
  rwa [hDα, Subring.smul_def, smul_eq_mul, mul_one] at h

/-- The hypothesis of Proposition 14.10.10, part 2, at `R'`: `gD(R') ⊆ R'`, and `gD(x)` is a unit of `R'` for some `x ∈ R'`. The unit is given by an inverse `v ∈ R'`. -/
def IsNonsingularScaling (D : Derivation R F' F') (R' : Subring F') (g : F') : Prop :=
  (∀ y ∈ R', g * D y ∈ R') ∧ ∃ x ∈ R', ∃ v ∈ R', g * D x * v = 1

/-- **Lemma 14.12.4, part 2, the passage from `A'` to `R'`** (from the proof of Proposition 14.10.10, part 2). Let `A' ⊆ R'` be subrings of `F'`, and assume that each element of `R'` is `a/s` with `a, s ∈ A'` and `s⁻¹ ∈ R'`. If `gD(A') ⊆ R'`, then `gD(R') ⊆ R'`. -/
theorem mul_derivation_mem_of_frac (D : Derivation R F' F') {A' R' : Subring F'} (hAR : A' ≤ R')
    (hfrac : ∀ y ∈ R', ∃ a ∈ A', ∃ s ∈ A', s⁻¹ ∈ R' ∧ y = a * s⁻¹) {g : F'}
    (hg : ∀ y ∈ A', g * D y ∈ R') : ∀ y ∈ R', g * D y ∈ R' := by
  intro y hy
  obtain ⟨a, ha, s, hs, hsR, rfl⟩ := hfrac y hy
  have h : g * D (a * s⁻¹) = s⁻¹ * (g * D a) - a * s⁻¹ ^ 2 * (g * D s) := by
    rw [Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  rw [h]
  exact R'.sub_mem (R'.mul_mem hsR (hg a ha))
    (R'.mul_mem (R'.mul_mem (hAR ha) (R'.pow_mem hsR 2)) (hg s hs))

/-- **Lemma 14.12.4, part 2, first direction.** If `gD(R') ⊆ R'` and `gD(x)` is a unit of `R'`, then `M = g^{-1} R'`. -/
theorem foliationIdeal_eq_span_inv (D : Derivation R F' F') (R' : Subring F') {g : F'}
    (hg : IsNonsingularScaling D R' g) : foliationIdeal D R' = Submodule.span R' {g⁻¹} := by
  obtain ⟨hgR, x, hx, v, hv, hxv⟩ := hg
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hxv
  have hDx0 : D x ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_mul] at hxv
    exact zero_ne_one hxv
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    refine Submodule.mem_span_singleton.2 ⟨⟨g * D y, hgR y hy⟩, ?_⟩
    rw [Subring.smul_def, smul_eq_mul]
    field_simp
  · refine Submodule.span_le.2 ?_
    rintro _ rfl
    have hinv : g⁻¹ = v * D x :=
      (eq_inv_of_mul_eq_one_right (by linear_combination hxv)).symm
    rw [SetLike.mem_coe, hinv]
    have h := (foliationIdeal D R').smul_mem (⟨v, hv⟩ : R') (derivation_mem_foliationIdeal D R' hx)
    rwa [Subring.smul_def, smul_eq_mul] at h

/-- **Lemma 14.12.4, part 2, second direction.** Let `R'` be a local subring of `F'`, and let `α ∈ R'` with `D(α) = 1`. If `M` is principal, then there is `g ∈ R'` with `gD(R') ⊆ R'` and `gD(x)` a unit of `R'` for some `x ∈ R'`. -/
theorem exists_mem_of_isPrincipal (D : Derivation R F' F') (R' : Subring F') [IsLocalRing R']
    {α : F'} (hα : α ∈ R') (hDα : D α = 1) (h : (foliationIdeal D R').IsPrincipal) :
    ∃ g ∈ R', IsNonsingularScaling D R' g := by
  obtain ⟨h0, hM⟩ := h
  have h1 : (1 : F') ∈ foliationIdeal D R' := mem_foliationIdeal_of_mem D R' hα hDα R'.one_mem
  rw [hM, Submodule.mem_span_singleton] at h1
  obtain ⟨r, hr⟩ := h1
  rw [Subring.smul_def, smul_eq_mul] at hr
  have hh0 : h0 ≠ 0 := right_ne_zero_of_mul_eq_one hr
  have hrinv : (r : F') = h0⁻¹ := eq_inv_of_mul_eq_one_left hr
  have hgR : ∀ y ∈ R', h0⁻¹ * D y ∈ R' := by
    intro y hy
    have hy' := derivation_mem_foliationIdeal D R' hy
    rw [hM, Submodule.mem_span_singleton] at hy'
    obtain ⟨s, hs⟩ := hy'
    rw [Subring.smul_def, smul_eq_mul] at hs
    rw [← hs, mul_comm, mul_assoc, mul_inv_cancel₀ hh0, mul_one]
    exact s.2
  refine ⟨h0⁻¹, hrinv ▸ r.2, hgR, ?_⟩
  by_contra hcon
  push Not at hcon
  -- The `R'`-submodule of the `z` with `g z` in the maximal ideal of `R'`.
  let N : Submodule R' F' :=
    { carrier := {z | ∃ m ∈ maximalIdeal R', (m : F') = h0⁻¹ * z}
      add_mem' := by
        rintro _ _ ⟨m, hm, hm'⟩ ⟨n, hn, hn'⟩
        exact ⟨m + n, Ideal.add_mem _ hm hn, by
          rw [Subring.coe_add, hm', hn', mul_add]⟩
      zero_mem' := ⟨0, Ideal.zero_mem _, by simp⟩
      smul_mem' := by
        rintro c _ ⟨m, hm, hm'⟩
        exact ⟨c * m, Ideal.mul_mem_left _ c hm, by
          rw [Subring.coe_mul, hm', Subring.smul_def, smul_eq_mul]
          ring⟩ }
  have hMN : foliationIdeal D R' ≤ N := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨⟨h0⁻¹ * D y, hgR y hy⟩, ?_, rfl⟩
    refine (mem_maximalIdeal _).2 (mem_nonunits_iff.2 fun hu => ?_)
    obtain ⟨w, hw⟩ := hu.exists_right_inv
    exact hcon y hy w w.2 (by simpa using congrArg Subtype.val hw)
  have hh0M : h0 ∈ foliationIdeal D R' := by
    rw [hM]
    exact Submodule.mem_span_singleton_self h0
  obtain ⟨m, hm, hm'⟩ := hMN hh0M
  rw [inv_mul_cancel₀ hh0] at hm'
  have hm1 : m = 1 := Subtype.ext hm'
  rw [hm1] at hm
  exact (mem_maximalIdeal _).1 hm isUnit_one

/-- **Lemma 14.12.4, part 2.** Let `R'` be a local subring of `F'`, and let `α ∈ R'` with `D(α) = 1`. There is `g ∈ F'` with `gD(R') ⊆ R'` and `gD(x)` a unit of `R'` for some `x ∈ R'` if and only if the foliation ideal `M` is a principal `R'`-module. -/
theorem exists_iff_isPrincipal (D : Derivation R F' F') (R' : Subring F') [IsLocalRing R']
    {α : F'} (hα : α ∈ R') (hDα : D α = 1) :
    (∃ g, IsNonsingularScaling D R' g) ↔ (foliationIdeal D R').IsPrincipal := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨⟨g⁻¹, foliationIdeal_eq_span_inv D R' hg⟩⟩
  · intro h
    obtain ⟨g, -, hg⟩ := exists_mem_of_isPrincipal D R' hα hDα h
    exact ⟨g, hg⟩

/-- **Lemma 14.12.4, part 2**, in the form of the handbook. Let `A' ⊆ R'` be subrings of `F'`, with `R'` local, and assume that each element of `R'` is `a/s` with `a, s ∈ A'` and `s⁻¹ ∈ R'`. Let `α ∈ A'` with `D(α) = 1`. There are `g ∈ F'` and `x ∈ R'` with `gD(A') ⊆ R'` and `gD(x)` a unit of `R'` if and only if `M` is principal. -/
theorem exists_iff_isPrincipal_of_frac (D : Derivation R F' F') {A' R' : Subring F'}
    [IsLocalRing R'] (hAR : A' ≤ R')
    (hfrac : ∀ y ∈ R', ∃ a ∈ A', ∃ s ∈ A', s⁻¹ ∈ R' ∧ y = a * s⁻¹) {α : F'} (hα : α ∈ A')
    (hDα : D α = 1) :
    (∃ g, (∀ y ∈ A', g * D y ∈ R') ∧ ∃ x ∈ R', ∃ v ∈ R', g * D x * v = 1) ↔
      (foliationIdeal D R').IsPrincipal := by
  rw [← exists_iff_isPrincipal D R' (hAR hα) hDα]
  constructor
  · rintro ⟨g, hg, hx⟩
    exact ⟨g, mul_derivation_mem_of_frac D hAR hfrac hg, hx⟩
  · rintro ⟨g, hg, hx⟩
    exact ⟨g, fun y hy => hg y (hAR hy), hx⟩

end Foliation

/-! ### Facts (F1) and (F2) -/

section Slice

variable {p : ℕ} {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

/-- The rule of Leibniz for the iterates of a derivation. -/
theorem iterate_leibniz (E : Derivation R B B) (n : ℕ) (a b : B) :
    (⇑E)^[n] (a * b) =
      ∑ ij ∈ antidiagonal n, n.choose ij.1 • ((⇑E)^[ij.1] a * (⇑E)^[ij.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := B) (fun i j => (⇑E)^[i] a * (⇑E)^[j] b) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, Derivation.leibniz,
      smul_eq_mul, smul_add, sum_add_distrib]
    congr 1
    refine sum_congr rfl fun ij hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm, mul_comm]

/-- In characteristic `p`, the map `E^p` satisfies the rule of Leibniz. -/
theorem iterate_prime_mul (hp : p.Prime) (hpB : (p : B) = 0) (E : Derivation R B B) (a b : B) :
    (⇑E)^[p] (a * b) = a * (⇑E)^[p] b + b * (⇑E)^[p] a := by
  rw [iterate_leibniz, sum_eq_add_of_mem (0, p) (p, 0) (by simp) (by simp)
    (by simp [hp.ne_zero])]
  · simp only [Nat.choose_zero_right, Nat.choose_self, one_smul, Function.iterate_zero, id]
    ring
  · rintro ⟨i, j⟩ hij ⟨h1, h2⟩
    rw [mem_antidiagonal] at hij
    have hi0 : i ≠ 0 := by
      rintro rfl
      exact h1 (by rw [Prod.mk.injEq]; omega)
    have hip : i < p := by
      by_contra hc
      exact h2 (by rw [Prod.mk.injEq]; omega)
    obtain ⟨m, hm⟩ := Nat.Prime.dvd_choose_self hp hi0 hip
    simp only [hm, nsmul_eq_mul, Nat.cast_mul, hpB, zero_mul]

end Slice

section Field

variable {p : ℕ} {F' : Type*} [Field F'] {R : Type*} [CommRing R] [Algebra R F']

/-- **Fact (F1).** Let `p` be a prime with `p = 0` in `F'`, let `F` be a subfield of `F'` with `F' = F(α)`, and let `E` be a derivation of `F'` with `E(F) = 0` and `E(x) = 1` for some `x`. Then `E^p = 0`. -/
theorem iterate_prime_eq_zero (hp : p.Prime) (hpF : (p : F') = 0) (F : Subfield F')
    (E : Derivation R F' F') (hEF : ∀ c ∈ F, E c = 0) {α : F'}
    (hspan : ∀ z : F', ∃ c : Fin p → F', (∀ j, c j ∈ F) ∧ z = ∑ j, c j * α ^ (j : ℕ))
    {x : F'} (hx : E x = 1) (z : F') : (⇑E)^[p] z = 0 := by
  obtain ⟨r, hr⟩ : ∃ r, p = r + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  have hGconst : ∀ c, E c = 0 → (⇑E)^[p] c = 0 := by
    intro c hc
    rw [hr, Function.iterate_succ_apply, hc]
    exact Function.iterate_fixed (map_zero E) _
  have hGx : (⇑E)^[p] x = 0 := by
    rw [hr, Function.iterate_succ_apply, hx, Function.iterate_succ_apply, E.map_one_eq_zero]
    exact Function.iterate_fixed (map_zero E) _
  have hGmul := iterate_prime_mul hp hpF E
  have hGsum : ∀ c : Fin p → F', (∀ j, c j ∈ F) →
      (⇑E)^[p] (∑ j, c j * α ^ (j : ℕ)) = ∑ j, c j * (⇑E)^[p] (α ^ (j : ℕ)) := by
    intro c hc
    rw [show (⇑E)^[p] (∑ j, c j * α ^ (j : ℕ)) =
      (⇑(derivationHom E))^[p] (∑ j, c j * α ^ (j : ℕ)) from rfl, iterate_sum]
    refine sum_congr rfl fun j _ => ?_
    show (⇑E)^[p] (c j * α ^ (j : ℕ)) = _
    rw [hGmul, hGconst _ (hEF _ (hc j)), mul_zero, add_zero]
  have hEsum : ∀ c : Fin p → F', (∀ j, c j ∈ F) →
      E (∑ j, c j * α ^ (j : ℕ)) = ∑ j, c j * E (α ^ (j : ℕ)) := by
    intro c hc
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Derivation.leibniz, hEF _ (hc j), smul_zero, add_zero, smul_eq_mul]
  have hpow : ∀ j : ℕ, (⇑E)^[p] (α ^ j) * E α = E (α ^ j) * (⇑E)^[p] α := by
    intro j
    induction j with
    | zero =>
      rw [pow_zero, hGconst 1 E.map_one_eq_zero, E.map_one_eq_zero, zero_mul, zero_mul]
    | succ j ih =>
      rw [pow_succ, hGmul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      linear_combination α * ih
  have hkey : ∀ w, (⇑E)^[p] w * E α = E w * (⇑E)^[p] α := by
    intro w
    obtain ⟨c, hc, rfl⟩ := hspan w
    rw [hGsum c hc, hEsum c hc, sum_mul, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_assoc, hpow, ← mul_assoc]
  have hGα : (⇑E)^[p] α = 0 := by
    have := hkey x
    rw [hGx, hx, zero_mul, one_mul] at this
    exact this.symm
  have hEα : E α ≠ 0 := by
    intro h0
    obtain ⟨c, hc, hxc⟩ := hspan x
    have : E x = 0 := by
      rw [hxc, hEsum c hc]
      refine sum_eq_zero fun j _ => ?_
      rw [Derivation.leibniz_pow, h0, smul_zero, smul_zero, mul_zero]
    rw [hx] at this
    exact one_ne_zero this
  have := hkey z
  rw [hGα, mul_zero] at this
  exact (mul_eq_zero.1 this).resolve_right hEα

/-- The restriction of a derivation `E` of `F'` to a subring `B` with `E(B) ⊆ B`. -/
def restrict (E : Derivation R F' F') (B : Subring F') (hB : ∀ z ∈ B, E z ∈ B) :
    Derivation ℤ B B where
  toFun z := ⟨E z, hB z z.2⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' n x := Subtype.ext (by simp)
  map_one_eq_zero' := Subtype.ext (by simp)
  leibniz' x y := Subtype.ext (by simp [Derivation.leibniz])

theorem coe_restrict_apply (E : Derivation R F' F') (B : Subring F') (hB : ∀ z ∈ B, E z ∈ B)
    (z : B) : ((restrict E B hB z : B) : F') = E z := rfl

theorem coe_iterate_restrict (E : Derivation R F' F') (B : Subring F') (hB : ∀ z ∈ B, E z ∈ B)
    (n : ℕ) (z : B) : (((⇑(restrict E B hB))^[n] z : B) : F') = (⇑E)^[n] z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    rfl

theorem mem_constants_restrict (E : Derivation R F' F') (B : Subring F')
    (hB : ∀ z ∈ B, E z ∈ B) (z : B) : z ∈ constants (restrict E B hB) ↔ E z = 0 := by
  rw [mem_constants, ← coe_restrict_apply E B hB z]
  exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩

/-- **Fact (F2), the expansion.** With the hypotheses of (F1), let `B` be a subring of `F'` with `E(B) ⊆ B`, and let `x ∈ B` with `E(x) = 1`. Then each `z ∈ B` is `∑_{j < p} c_j x^j` with `c_j ∈ B` and `E(c_j) = 0`. -/
theorem exists_sum_of_stable (hp : p.Prime) (hpF : (p : F') = 0) (F : Subfield F')
    (E : Derivation R F' F') (hEF : ∀ c ∈ F, E c = 0) {α : F'}
    (hspan : ∀ z : F', ∃ c : Fin p → F', (∀ j, c j ∈ F) ∧ z = ∑ j, c j * α ^ (j : ℕ))
    (B : Subring F') (hB : ∀ z ∈ B, E z ∈ B) {x : F'} (hxB : x ∈ B) (hx : E x = 1) {z : F'}
    (hz : z ∈ B) : ∃ c : Fin p → F', (∀ j, c j ∈ B ∧ E (c j) = 0) ∧
      z = ∑ j, c j * x ^ (j : ℕ) := by
  have hpB : (p : B) = 0 := Subtype.ext (by simpa using hpF)
  have hEp : ∀ b : B, (⇑(derivationHom (restrict E B hB)))^[p] b = 0 := fun b =>
    Subtype.ext (by
      rw [show (⇑(derivationHom (restrict E B hB)))^[p] b = (⇑(restrict E B hB))^[p] b from rfl,
        coe_iterate_restrict]
      exact iterate_prime_eq_zero hp hpF F E hEF hspan hx b)
  have hx' : restrict E B hB ⟨x, hxB⟩ = 1 := Subtype.ext hx
  obtain ⟨c, ⟨hc, hzc⟩, -⟩ := existsUnique_expansion hp hpB
    (derivationHom_leibniz (restrict E B hB)) hEp hx' ⟨z, hz⟩
  refine ⟨fun j => c j, fun j => ⟨(c j).2, ?_⟩, ?_⟩
  · rw [← coe_restrict_apply E B hB (c j)]
    exact congrArg Subtype.val (hc j)
  · have h := congrArg B.subtype hzc
    rw [map_sum] at h
    rw [show z = B.subtype ⟨z, hz⟩ from rfl, h]
    refine sum_congr rfl fun j _ => ?_
    rw [smul_eq_mul, map_mul, map_pow, mul_comm]
    rfl

/-- **Fact (F2), the basis.** With the hypotheses of `exists_sum_of_stable`, `B` is a free module over the ring of constants of `E` on `B` with the basis `1, x, ..., x^(p-1)`. -/
theorem exists_basis_of_stable (hp : p.Prime) (hpF : (p : F') = 0) (F : Subfield F')
    (E : Derivation R F' F') (hEF : ∀ c ∈ F, E c = 0) {α : F'}
    (hspan : ∀ z : F', ∃ c : Fin p → F', (∀ j, c j ∈ F) ∧ z = ∑ j, c j * α ^ (j : ℕ))
    (B : Subring F') (hB : ∀ z ∈ B, E z ∈ B) {x : F'} (hxB : x ∈ B) (hx : E x = 1) :
    ∃ bs : Module.Basis (Fin p) (constants (restrict E B hB)) B,
      ∀ j, ((bs j : B) : F') = x ^ (j : ℕ) := by
  have hpB : (p : B) = 0 := Subtype.ext (by simpa using hpF)
  have hEp : ∀ b : B, (⇑(restrict E B hB))^[p] b = 0 := fun b =>
    Subtype.ext (by
      rw [coe_iterate_restrict]
      exact iterate_prime_eq_zero hp hpF F E hEF hspan hx b)
  have hx' : restrict E B hB ⟨x, hxB⟩ = 1 := Subtype.ext hx
  refine ⟨sliceBasis hp hpB hEp hx', fun j => ?_⟩
  rw [sliceBasis_apply]
  rfl

end Field

/-! ### Proposition 14.12.6, the implication 1 ⇒ 2 -/

section ValuationTest

variable {p : ℕ} {F' : Type*} [Field F'] {R : Type*} [CommRing R] [Algebra R F']

/-- The scaled derivation `E = (gD(x))⁻¹ gD` of the proof of Proposition 14.12.6. It maps `R'` into `R'`, maps `x` to `1`, and has the same kernel as `D`. -/
theorem exists_normalized (D : Derivation R F' F') (R' : Subring F') {g : F'}
    (hg : IsNonsingularScaling D R' g) :
    ∃ x ∈ R', ∃ E : Derivation R F' F', (∀ z ∈ R', E z ∈ R') ∧ E x = 1 ∧
      ∀ z, E z = 0 ↔ D z = 0 := by
  obtain ⟨hgR, x, hx, v, hv, hxv⟩ := hg
  have hvg : v * g ≠ 0 := by
    intro h
    have h' : g * D x * v = v * g * D x := by ring
    rw [h', h, zero_mul] at hxv
    exact zero_ne_one hxv
  refine ⟨x, hx, (v * g) • D, fun z hz => ?_, ?_, fun z => ?_⟩
  · rw [Derivation.smul_apply, smul_eq_mul, mul_assoc]
    exact R'.mul_mem hv (hgR z hz)
  · rw [Derivation.smul_apply, smul_eq_mul, ← hxv]
    ring
  · rw [Derivation.smul_apply, smul_eq_mul]
    exact ⟨fun h => (mul_eq_zero.1 h).resolve_left hvg, fun h => by rw [h, mul_zero]⟩

/-- **Proposition 14.12.6, 1 ⇒ 2, the expansion.** Assume `F' = F(α)` with `p = 0` in `F'`, and let `D` be a derivation of `F'` with kernel `F`. If there are `g ∈ F'` and `x ∈ 𝒪_{ν'}` with `gD(𝒪_{ν'}) ⊆ 𝒪_{ν'}` and `gD(x)` a unit of `𝒪_{ν'}`, then there is `y ∈ 𝒪_{ν'}` with `𝒪_{ν'} = 𝒪_ν[y]`: each `z ∈ 𝒪_{ν'}` is `∑_{j < p} c_j y^j` with `c_j ∈ 𝒪_ν = 𝒪_{ν'} ∩ F`. -/
theorem exists_sum_of_nonsingular (hp : p.Prime) (hpF : (p : F') = 0) (O' : ValuationSubring F')
    (F : Subfield F') (D : Derivation R F' F') (hDF : ∀ c ∈ F, D c = 0)
    (hker : ∀ z, D z = 0 → z ∈ F) {α : F'}
    (hspan : ∀ z : F', ∃ c : Fin p → F', (∀ j, c j ∈ F) ∧ z = ∑ j, c j * α ^ (j : ℕ))
    {g : F'} (hg : IsNonsingularScaling D O'.toSubring g) :
    ∃ y ∈ O', ∀ z ∈ O', ∃ c : Fin p → F', (∀ j, c j ∈ F ∧ c j ∈ O') ∧
      z = ∑ j, c j * y ^ (j : ℕ) := by
  obtain ⟨y, hy, E, hE, hEy, hEker⟩ := exists_normalized D O'.toSubring hg
  have hEF : ∀ c ∈ F, E c = 0 := fun c hc => (hEker c).2 (hDF c hc)
  refine ⟨y, hy, fun z hz => ?_⟩
  obtain ⟨c, hc, hzc⟩ :=
    exists_sum_of_stable hp hpF F E hEF hspan O'.toSubring hE hy hEy (z := z) hz
  exact ⟨c, fun j => ⟨hker _ ((hEker _).1 (hc j).2), (hc j).1⟩, hzc⟩

/-- **Proposition 14.12.6, 1 ⇒ 2, the basis.** With the hypotheses of `exists_sum_of_nonsingular`, there are `y ∈ 𝒪_{ν'}` and a derivation `E` of `𝒪_{ν'}` with ring of constants `𝒪_ν = 𝒪_{ν'} ∩ F`, such that `1, y, ..., y^(p-1)` is a basis of `𝒪_{ν'}` over `𝒪_ν`. It uses `Singularity.T0GroundRoutes.sliceBasis`. -/
theorem exists_basis_of_nonsingular (hp : p.Prime) (hpF : (p : F') = 0)
    (O' : ValuationSubring F') (F : Subfield F') (D : Derivation R F' F')
    (hDF : ∀ c ∈ F, D c = 0) (hker : ∀ z, D z = 0 → z ∈ F) {α : F'}
    (hspan : ∀ z : F', ∃ c : Fin p → F', (∀ j, c j ∈ F) ∧ z = ∑ j, c j * α ^ (j : ℕ))
    {g : F'} (hg : IsNonsingularScaling D O'.toSubring g) :
    ∃ y ∈ O', ∃ E : Derivation ℤ O'.toSubring O'.toSubring,
      (∀ b, b ∈ constants E ↔ (b : F') ∈ F) ∧
      ∃ bs : Module.Basis (Fin p) (constants E) O'.toSubring,
        ∀ j, ((bs j : O'.toSubring) : F') = y ^ (j : ℕ) := by
  obtain ⟨y, hy, E, hE, hEy, hEker⟩ := exists_normalized D O'.toSubring hg
  have hEF : ∀ c ∈ F, E c = 0 := fun c hc => (hEker c).2 (hDF c hc)
  refine ⟨y, hy, restrict E O'.toSubring hE, fun b => ?_,
    exists_basis_of_stable hp hpF F E hEF hspan O'.toSubring hE hy hEy⟩
  rw [mem_constants_restrict]
  exact ⟨fun h => hker _ ((hEker _).1 h), fun h => hEF _ h⟩

/-- **Proposition 14.12.6, 1 ⇒ 2, the freeness.** With the hypotheses of `exists_sum_of_nonsingular`, `𝒪_{ν'}` is a free module over the ring of constants of a derivation, and this ring is `𝒪_ν`. This applies `Singularity.T0GroundRoutes.free_of_slice` to `𝒪_{ν'}`. -/
theorem free_of_nonsingular (hp : p.Prime) (hpF : (p : F') = 0)
    (O' : ValuationSubring F') (F : Subfield F') (D : Derivation R F' F')
    (hDF : ∀ c ∈ F, D c = 0) (hker : ∀ z, D z = 0 → z ∈ F) {α : F'}
    (hspan : ∀ z : F', ∃ c : Fin p → F', (∀ j, c j ∈ F) ∧ z = ∑ j, c j * α ^ (j : ℕ))
    {g : F'} (hg : IsNonsingularScaling D O'.toSubring g) :
    ∃ E : Derivation ℤ O'.toSubring O'.toSubring,
      (∀ b, b ∈ constants E ↔ (b : F') ∈ F) ∧ Module.Free (constants E) O'.toSubring := by
  obtain ⟨y, hy, E, hE, hEy, hEker⟩ := exists_normalized D O'.toSubring hg
  have hEF : ∀ c ∈ F, E c = 0 := fun c hc => (hEker c).2 (hDF c hc)
  have hpB : (p : O'.toSubring) = 0 := Subtype.ext (by simpa using hpF)
  have hEp : ∀ b : O'.toSubring, (⇑(restrict E O'.toSubring hE))^[p] b = 0 := fun b =>
    Subtype.ext (by
      rw [coe_iterate_restrict]
      exact iterate_prime_eq_zero hp hpF F E hEF hspan hEy b)
  have hy' : restrict E O'.toSubring hE ⟨y, hy⟩ = 1 := Subtype.ext hEy
  refine ⟨restrict E O'.toSubring hE, fun b => ?_, free_of_slice hp hpB hEp hy'⟩
  rw [mem_constants_restrict]
  exact ⟨fun h => hker _ ((hEker _).1 h), fun h => hEF _ h⟩

end ValuationTest

/-! ### Lemma 14.12.7, the Euler field -/

section Euler

variable {p : ℕ} {F' : Type*} [Field F'] {R : Type*} [CommRing R] [Algebra R F']

/-- The Euler field `E = β D(β)⁻¹ D` of Lemma 14.12.7. -/
noncomputable def eulerField (D : Derivation R F' F') (β : F') : Derivation R F' F' :=
  (β * (D β)⁻¹) • D

theorem eulerField_apply (D : Derivation R F' F') (β z : F') :
    eulerField D β z = β * (D β)⁻¹ * D z := by
  rw [eulerField, Derivation.smul_apply, smul_eq_mul]

/-- `E(β^k) = k β^k`. -/
theorem eulerField_pow (D : Derivation R F' F') {β : F'} (hβ : D β ≠ 0) (k : ℕ) :
    eulerField D β (β ^ k) = (k : F') * β ^ k := by
  rw [eulerField_apply, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  rcases k with _ | k
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    have h1 : (D β)⁻¹ * D β = 1 := inv_mul_cancel₀ hβ
    linear_combination (β * β ^ k * ((k + 1 : ℕ) : F')) * h1

/-- **Lemma 14.12.7, part 1, second claim.** `E(∑_j c_j β^j) = ∑_j j c_j β^j` for `c_j ∈ F`. -/
theorem eulerField_apply_sum (D : Derivation R F' F') (F : Subfield F')
    (hDF : ∀ c ∈ F, D c = 0) {β : F'} (hβ : D β ≠ 0) {n : ℕ} (c : Fin n → F')
    (hc : ∀ j, c j ∈ F) :
    eulerField D β (∑ j, c j * β ^ (j : ℕ)) = ∑ j : Fin n, ((j : ℕ) : F') * c j * β ^ (j : ℕ) := by
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, eulerField_pow D hβ, smul_eq_mul, smul_eq_mul, eulerField_apply,
    hDF _ (hc j), mul_zero, mul_zero, add_zero]
  ring

/-- `E^m(∑_j c_j β^j) = ∑_j j^m c_j β^j` for `c_j ∈ F`. -/
theorem iterate_eulerField_sum (D : Derivation R F' F') (F : Subfield F')
    (hDF : ∀ c ∈ F, D c = 0) {β : F'} (hβ : D β ≠ 0) {n : ℕ} (c : Fin n → F')
    (hc : ∀ j, c j ∈ F) (m : ℕ) :
    (⇑(eulerField D β))^[m] (∑ j, c j * β ^ (j : ℕ)) =
      ∑ j : Fin n, (((j : ℕ) : F') ^ m * c j) * β ^ (j : ℕ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, eulerField_apply_sum D F hDF hβ _
      (fun j => F.mul_mem (F.pow_mem (natCast_mem F _) _) (hc j))]
    refine sum_congr rfl fun j _ => ?_
    ring

/-- In a field with `p = 0`, `n^p = n` for each natural number `n`. -/
theorem natCast_pow_prime (hp : p.Prime) (hpF : (p : F') = 0) (n : ℕ) :
    (n : F') ^ p = n := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP F' p := (CharP.charP_iff_prime_eq_zero hp).2 hpF
  have h := congrArg (ZMod.castHom (dvd_refl p) F') (ZMod.pow_card (n : ZMod p))
  simpa only [map_pow, map_natCast] using h

/-- **Lemma 14.12.7, part 2, first claim.** If `F' = F(β)` with `p = 0` in `F'`, `D(F) = 0` and `D(β) ≠ 0`, then the Euler field satisfies `E^p = E`. -/
theorem iterate_eulerField (hp : p.Prime) (hpF : (p : F') = 0) (D : Derivation R F' F')
    (F : Subfield F') (hDF : ∀ c ∈ F, D c = 0) {β : F'} (hβ : D β ≠ 0)
    (hspan : ∀ z : F', ∃ c : Fin p → F', (∀ j, c j ∈ F) ∧ z = ∑ j, c j * β ^ (j : ℕ))
    (z : F') : (⇑(eulerField D β))^[p] z = eulerField D β z := by
  obtain ⟨c, hc, rfl⟩ := hspan z
  rw [iterate_eulerField_sum D F hDF hβ c hc, eulerField_apply_sum D F hDF hβ c hc]
  refine sum_congr rfl fun j _ => ?_
  rw [natCast_pow_prime hp hpF]

/-- **Lemma 14.12.7, part 2, last claim.** If `F' = F(β)`, `D(F) = 0` and `D(β) ≠ 0`, then each derivation `G` of `F'` with `G(F) = 0` is `G = λE` with `λ = G(β)/β`. -/
theorem eq_mul_eulerField (D : Derivation R F' F') (F : Subfield F') (hDF : ∀ c ∈ F, D c = 0)
    {β : F'} (hβ : D β ≠ 0)
    (hspan : ∀ z : F', ∃ c : Fin p → F', (∀ j, c j ∈ F) ∧ z = ∑ j, c j * β ^ (j : ℕ))
    (G : Derivation R F' F') (hGF : ∀ c ∈ F, G c = 0) (z : F') :
    G z = G β / β * eulerField D β z := by
  have hβ0 : β ≠ 0 := by
    rintro rfl
    exact hβ (map_zero D)
  have hpow : ∀ k : ℕ, G (β ^ k) = G β / β * ((k : F') * β ^ k) := by
    intro k
    rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    rcases k with _ | k
    · simp
    · rw [Nat.add_sub_cancel, pow_succ, div_mul_eq_mul_div, eq_div_iff hβ0]
      ring
  obtain ⟨c, hc, rfl⟩ := hspan z
  rw [eulerField_apply_sum D F hDF hβ c hc, map_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, hpow, hGF _ (hc j), smul_zero, add_zero, smul_eq_mul]
  ring

end Euler

/-! ### Theorem 14.12.8, part 1, (b) ⟺ (c) -/

section Monogenic

variable {p : ℕ} {F' : Type*} [Field F'] {R : Type*} [CommRing R] [Algebra R F']

/-- **Theorem 14.12.8, part 1, (b) ⟺ (c).** Assume `F' = F(α)` with `p = 0` in `F'`, and let `D` be a derivation of `F'` with kernel `F`. Let `R'` be a subring of `F'` and `β ∈ R'` with `β ∉ F`, and put `E = D(β)⁻¹ D`. Then `E(R') ⊆ R'` (statement (c)) if and only if each element of `R'` is `∑_{j < p} c_j β^j` with `c_j ∈ R_0 = R' ∩ F` (statement (b), `R' = R_0[β]`). -/
theorem stable_iff_exists_sum (hp : p.Prime) (hpF : (p : F') = 0) (F : Subfield F')
    (D : Derivation R F' F') (hDF : ∀ c ∈ F, D c = 0) (hker : ∀ z, D z = 0 → z ∈ F)
    {α : F'}
    (hspan : ∀ z : F', ∃ c : Fin p → F', (∀ j, c j ∈ F) ∧ z = ∑ j, c j * α ^ (j : ℕ))
    (R' : Subring F') {β : F'} (hβR : β ∈ R') (hβF : β ∉ F) :
    (∀ z ∈ R', (D β)⁻¹ * D z ∈ R') ↔
      ∀ z ∈ R', ∃ c : Fin p → F', (∀ j, c j ∈ F ∧ c j ∈ R') ∧ z = ∑ j, c j * β ^ (j : ℕ) := by
  have hβ : D β ≠ 0 := fun h => hβF (hker β h)
  constructor
  · intro hE z hz
    let E : Derivation R F' F' := (D β)⁻¹ • D
    have hEapp : ∀ w, E w = (D β)⁻¹ * D w := fun w => by
      rw [Derivation.smul_apply, smul_eq_mul]
    have hEF : ∀ c ∈ F, E c = 0 := fun c hc => by rw [hEapp, hDF c hc, mul_zero]
    have hEβ : E β = 1 := by rw [hEapp, inv_mul_cancel₀ hβ]
    obtain ⟨c, hc, hzc⟩ := exists_sum_of_stable hp hpF F E hEF hspan R'
      (fun w hw => by rw [hEapp]; exact hE w hw) hβR hEβ hz
    refine ⟨c, fun j => ⟨hker _ ?_, (hc j).1⟩, hzc⟩
    have h := (hc j).2
    rw [hEapp] at h
    exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero hβ)
  · intro hb z hz
    obtain ⟨c, hc, rfl⟩ := hb z hz
    rw [map_sum, mul_sum]
    refine R'.sum_mem fun j _ => ?_
    rw [Derivation.leibniz, Derivation.leibniz_pow, hDF _ (hc j).1, smul_zero, add_zero,
      smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
    have h : (D β)⁻¹ * (c j * ((j : ℕ) * (β ^ ((j : ℕ) - 1) * D β))) =
        c j * ((j : ℕ) * β ^ ((j : ℕ) - 1)) := by
      field_simp
    rw [h]
    exact R'.mul_mem (hc j).2 (R'.mul_mem (natCast_mem R' _) (R'.pow_mem hβR _))

end Monogenic

end Singularity.T0InseparableDescent
