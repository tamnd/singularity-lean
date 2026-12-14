/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.General.G5DegreeP.Statements
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.RingTheory.MvPowerSeries.Equiv

/-!
# The linear part of a `p`-closed derivation

This file proves the linear algebra of `p`-closed derivations that note 43 (Section 1.1, from note 30, Lemma 1.2) and note 46 (Theorem 3.1, steps (2) and (4)) use. Let `k` be a field of characteristic `p`, let `A` be a commutative `k`-algebra and let `D` be a `k`-derivation of `A` with `D ^ p = c D` (`IsPClosedDerivation`). Let `I` and `J` be ideals of `A` with `D(I) ⊆ I` and `D(J) ⊆ J`. Then `D` maps `J I` into `J I`, so it gives a `k`-linear map `L` of `I / J I` (`linearPart`). For `I = J = m` this is the linear part of `D` on `m / m ^ 2`. For `J = m` and a `D`-stable ideal `I` it is the action of `D` on the conormal space `I / m I`.

If `c ≡ c₀` modulo `J` for a scalar `c₀ ∈ k`, then `L ^ p = c₀ L` (`linearPart_pow`). So each eigenvalue `μ` of `L` in a field extension of `k` (a root of the characteristic polynomial) has `μ ^ p = c₀ μ` (`pow_eq_of_isRoot_charpoly_linearPart`). Then the nonzero eigenvalues are `𝔽_p^*` multiples of each other (`exists_zmod_mul_of_isRoot_charpoly_linearPart`): if `c₀ ≠ 0`, each eigenvalue is an `𝔽_p` multiple of a fixed root `ρ` of `ρ ^ (p - 1) = c₀`, and if `c₀ = 0`, each eigenvalue is `0`. For the rings `k[x₁, ..., x_n]` and `k[[x₁, ..., x_n]]` with the maximal ideal `m = (x₁, ..., x_n)`, the scalar is `c₀ = c(0)` (`linearPart_pow_mvPolynomial`, `linearPart_pow_mvPowerSeries`).

The file also proves the linear algebra of the fix F1 of the referee report 46a (to note 46, Theorem 3.1, step (1)): a field `h D''` with `h ∈ m` has a linear part of rank at most `1` (`finrank_range_linearPart_smul_le_one`). So a derivation whose linear part has rank at least `2` is not of the form `h D''` with `h ∈ m` (`not_exists_smul_of_two_le_finrank_range`).

* Target: G5.2 (sub-target of G5).
* Handbook: the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Chapter 5 (The degree p step).
* Status: proved. The axioms are `propext`, `Classical.choice` and `Quot.sound`.
* Source: note 43, Section 1.1; note 46, Theorem 3.1; referee report 46a, Section 6.1; tracking issue #1236.

## Main definitions

* `conormalSpace k I J`: the `k`-vector space `I / J I`.
* `linearPart D I J hI hJ`: the `k`-linear map of `I / J I` that `D` gives.

## Main results

* `linearPart_pow`: `L ^ p = c₀ L` for a `p`-closed `D` with `D ^ p = c D` and `c ≡ c₀` modulo `J`.
* `pow_eq_mul_of_isRoot_charpoly`: if `L ^ p = g L` for an endomorphism `L` of a free module of finite rank over a commutative ring `R`, then each root `μ` of the characteristic polynomial in a field `Ω` over `R` has `μ ^ p = g μ`.
* `exists_zmod_eq_of_pow_eq_self`, `exists_zmod_mul_of_pow_eq_mul`, `exists_zmod_mul_of_pow_eq_mul_of_ne_zero`: in a field of characteristic `p`, the roots of `X ^ p = X` are the elements of `𝔽_p`, and two nonzero roots of `X ^ p = c X` have a ratio in `𝔽_p^*`.
* `pow_eq_of_isRoot_charpoly_linearPart`, `exists_zmod_mul_of_isRoot_charpoly_linearPart`, `eq_zero_of_isRoot_charpoly_linearPart`: the eigenvalues of the linear part of a `p`-closed derivation.
* `finiteDimensional_conormalSpace`: `I / J I` has finite dimension if `I` is finitely generated and `A = k + J`.
* `linearPart_pow_mvPolynomial`, `linearPart_pow_mvPowerSeries`: the polynomial ring and the power series ring, with `c₀ = c(0)`.
* `finrank_range_linearPart_smul_le_one`, `not_exists_smul_of_two_le_finrank_range`: the rank of the linear part of `h D''` with `h ∈ m`.

## References

* Note 30, Lemma 1.2; note 43, Section 1.1 and Lemma 1.3; note 46, Theorem 3.1; referee report 46a, Section 6.1.
-/

universe u

open Polynomial

namespace Singularity.General.G5DegreeP

section LinearPart

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- An iterate of a derivation maps a `D`-stable set into itself. -/
theorem iterate_mem {D : Derivation k A A} {I : Ideal A} (hI : ∀ a ∈ I, D a ∈ I) (n : ℕ) {a : A}
    (ha : a ∈ I) : (⇑D)^[n] a ∈ I := by
  induction n with
  | zero => exact ha
  | succ n ih => rw [Function.iterate_succ_apply']; exact hI _ ih

/-- **A derivation maps `J I` into `J I`** if it maps `I` into `I` and `J` into `J`, by the Leibniz rule `D(a b) = a D(b) + b D(a)`. -/
theorem map_mem_mul {D : Derivation k A A} {I J : Ideal A} (hI : ∀ a ∈ I, D a ∈ I)
    (hJ : ∀ a ∈ J, D a ∈ J) {a : A} (ha : a ∈ J * I) : D a ∈ J * I := by
  refine Submodule.mul_induction_on ha (fun x hx y hy => ?_) (fun x y hx hy => ?_)
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine add_mem (Ideal.mul_mem_mul hx (hI y hy)) ?_
    rw [mul_comm y]
    exact Ideal.mul_mem_mul (hJ x hx) hy
  · rw [map_add]
    exact add_mem hx hy

variable (k) in
/-- **The space `I / J I`**, as a `k`-vector space. For `I = J = m` it is the cotangent space `m / m ^ 2`. For `J = m` it is the conormal space `I / m I`. -/
abbrev conormalSpace (I J : Ideal A) : Type _ :=
  ↥(I.restrictScalars k) ⧸ ((J * I).restrictScalars k).comap (I.restrictScalars k).subtype

/-- **The linear part of a derivation on `I / J I`**: the class of `a ∈ I` goes to the class of `D(a)`. For `I = J = m` this is the linear part `L : m / m ^ 2 → m / m ^ 2` of note 43, Section 1.1. -/
def linearPart (D : Derivation k A A) (I J : Ideal A) (hI : ∀ a ∈ I, D a ∈ I)
    (hJ : ∀ a ∈ J, D a ∈ J) : Module.End k (conormalSpace k I J) :=
  Submodule.mapQ _ _ ((D : A →ₗ[k] A).restrict (p := I.restrictScalars k)
    (q := I.restrictScalars k) hI) (fun _ hx => map_mem_mul hI hJ hx)

theorem linearPart_mk {D : Derivation k A A} {I J : Ideal A} (hI : ∀ a ∈ I, D a ∈ I)
    (hJ : ∀ a ∈ J, D a ∈ J) (x : I.restrictScalars k) :
    linearPart D I J hI hJ (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨D x, hI x x.2⟩ :=
  rfl

/-- The `n`-th power of the linear part is the class of the `n`-th iterate of `D`. -/
theorem linearPart_pow_mk {D : Derivation k A A} {I J : Ideal A} (hI : ∀ a ∈ I, D a ∈ I)
    (hJ : ∀ a ∈ J, D a ∈ J) (n : ℕ) (x : I.restrictScalars k) :
    (linearPart D I J hI hJ ^ n) (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨(⇑D)^[n] x, iterate_mem hI n x.2⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, linearPart_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (Function.iterate_succ_apply' _ _ _).symm)

/-- **`L ^ p = c₀ L`** (note 30, Lemma 1.2; note 43, Section 1.1; note 46, Theorem 3.1, step (2)). Let `D ^ p = c D`, and let `c₀ ∈ k` with `c ≡ c₀` modulo `J`. Then the linear part `L` of `D` on `I / J I` has `L ^ p = c₀ L`. The class of `D ^ p (a) = c D(a)` is `c₀` times the class of `D(a)`, because `(c - c₀) D(a) ∈ J I`. -/
theorem linearPart_pow {p : ℕ} {D : Derivation k A A} {I J : Ideal A} (hI : ∀ a ∈ I, D a ∈ I)
    (hJ : ∀ a ∈ J, D a ∈ J) {c : A} (hc : ∀ a : A, (⇑D)^[p] a = c * D a) {c₀ : k}
    (hc₀ : c - algebraMap k A c₀ ∈ J) :
    linearPart D I J hI hJ ^ p = c₀ • linearPart D I J hI hJ := by
  refine LinearMap.ext fun q => Submodule.Quotient.induction_on _ q fun x => ?_
  rw [linearPart_pow_mk, LinearMap.smul_apply, linearPart_mk, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.eq]
  change ((⇑D)^[p] x - c₀ • D x : A) ∈ J * I
  rw [hc, Algebra.smul_def, ← sub_mul]
  exact Ideal.mul_mem_mul hc₀ (hI x x.2)

/-- **`L ^ p = c₀ L` for a `p`-closed derivation** (`IsPClosedDerivation`), when each element of `A` is congruent modulo `J` to an element of `k`. -/
theorem exists_linearPart_pow {p : ℕ} {D : Derivation k A A} (hD : IsPClosedDerivation p D)
    {I J : Ideal A} (hI : ∀ a ∈ I, D a ∈ I) (hJ : ∀ a ∈ J, D a ∈ J)
    (hres : ∀ a : A, ∃ c₀ : k, a - algebraMap k A c₀ ∈ J) :
    ∃ c₀ : k, linearPart D I J hI hJ ^ p = c₀ • linearPart D I J hI hJ := by
  obtain ⟨c, hc⟩ := hD
  obtain ⟨c₀, hc₀⟩ := hres c
  exact ⟨c₀, linearPart_pow hI hJ hc hc₀⟩

/-- **`I / J I` has finite dimension** if `I` is finitely generated and each element of `A` is congruent modulo `J` to an element of `k`. The classes of the generators of `I` span `I / J I` over `k`. -/
theorem finiteDimensional_conormalSpace {I J : Ideal A} (hfg : I.FG)
    (hres : ∀ a : A, ∃ c₀ : k, a - algebraMap k A c₀ ∈ J) :
    FiniteDimensional k (conormalSpace k I J) := by
  classical
  obtain ⟨s, hs⟩ := hfg
  have hsI : ∀ x ∈ s, x ∈ I := fun x hx => hs ▸ Ideal.subset_span hx
  let g : s → conormalSpace k I J := fun x =>
    Submodule.Quotient.mk (⟨x, hsI x x.2⟩ : I.restrictScalars k)
  suffices h : ∀ a ∈ Submodule.span A s, ∀ ha : a ∈ I,
      Submodule.Quotient.mk (⟨a, ha⟩ : I.restrictScalars k) ∈ Submodule.span k (Set.range g) by
    refine ⟨⟨Finset.univ.image g, ?_⟩⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, eq_top_iff]
    rintro q -
    obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact h a (hs.symm ▸ ha : a ∈ Ideal.span (s : Set A)) ha
  intro a ha
  induction ha using Submodule.span_induction with
  | mem x hx => exact fun _ => Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
  | zero => exact fun _ => zero_mem _
  | add x y hx hy ihx ihy =>
    intro _
    have hxI : x ∈ I := hs ▸ hx
    have hyI : y ∈ I := hs ▸ hy
    have : (Submodule.Quotient.mk (⟨x + y, add_mem hxI hyI⟩ : I.restrictScalars k) :
        conormalSpace k I J) = Submodule.Quotient.mk (⟨x, hxI⟩ : I.restrictScalars k) +
          Submodule.Quotient.mk (⟨y, hyI⟩ : I.restrictScalars k) := rfl
    rw [this]
    exact add_mem (ihx hxI) (ihy hyI)
  | smul a x hx ihx =>
    intro _
    have hxI : x ∈ I := hs ▸ hx
    obtain ⟨c₀, hc₀⟩ := hres a
    have : (Submodule.Quotient.mk (⟨a • x, Submodule.smul_mem _ a hxI⟩ :
        I.restrictScalars k) : conormalSpace k I J) =
          c₀ • Submodule.Quotient.mk (⟨x, hxI⟩ : I.restrictScalars k) := by
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
      change (a • x - c₀ • x : A) ∈ J * I
      rw [smul_eq_mul, Algebra.smul_def, ← sub_mul]
      exact Ideal.mul_mem_mul hc₀ hxI
    rw [this]
    exact Submodule.smul_mem _ c₀ (ihx hxI)

end LinearPart

section Eigenvalues

/-- **The roots of the characteristic polynomial satisfy `μ ^ p = g μ`** (note 46, Theorem 3.1, step (4)). Let `L` be an endomorphism of a free module of finite rank over a commutative ring `R` with `L ^ p = g L`. Then each root `μ` of the characteristic polynomial of `L` in a field `Ω` over `R` has `μ ^ p = g μ`. The root `μ` is an eigenvalue of the base change of `L` to `Ω`. -/
theorem pow_eq_mul_of_isRoot_charpoly {R V Ω : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [Module.Free R V] [Module.Finite R V] [Field Ω] [Algebra R Ω] {p : ℕ} {L : Module.End R V}
    {g : R} (hL : L ^ p = g • L) {μ : Ω} (hμ : (L.charpoly.map (algebraMap R Ω)).IsRoot μ) :
    μ ^ p = algebraMap R Ω g * μ := by
  rw [← LinearMap.charpoly_baseChange] at hμ
  obtain ⟨v, hv⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ μ).2 hμ).exists_hasEigenvector
  have h1 := hv.pow_apply p
  rw [← LinearMap.baseChange_pow, hL, LinearMap.baseChange_smul, LinearMap.smul_apply,
    hv.apply_eq_smul, ← algebraMap_smul Ω g, smul_smul] at h1
  exact (smul_left_injective Ω (Module.End.hasEigenvector_iff.1 hv).2 h1).symm

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- **The roots of `X ^ p = X` in a field of characteristic `p` are the elements of `𝔽_p`.** The `p` elements of `𝔽_p` are roots, and the polynomial `X ^ p - X` has at most `p` roots. -/
theorem exists_zmod_eq_of_pow_eq_self {x : K} (hx : x ^ p = x) : ∃ a : ZMod p, (ZMod.cast a : K) = x := by
  classical
  by_contra h
  push Not at h
  let f : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
  have hP : (X ^ p - X : K[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hp.out.one_lt
  have hroot : ∀ y : K, y ^ p = y → y ∈ (X ^ p - X : K[X]).roots.toFinset := fun y hy => by
    rw [Multiset.mem_toFinset, mem_roots hP]
    simp [hy]
  have hsub : insert x (Finset.univ.image f) ⊆ (X ^ p - X : K[X]).roots.toFinset := by
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hroot _ hx
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hy
      exact hroot _ (by rw [← map_pow, ZMod.pow_card])
  have hnot : x ∉ Finset.univ.image f := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro a ha
    exact h a (by rw [← ha, ZMod.castHom_apply])
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ f.injective,
    Finset.card_univ, ZMod.card] at hcard
  have h2 := (Multiset.toFinset_card_le _).trans (card_roots' (X ^ p - X : K[X]))
  rw [FiniteField.X_pow_card_sub_X_natDegree_eq K hp.out.one_lt] at h2
  omega

/-- **The roots of `X ^ p = c X` are `𝔽_p` multiples of a root `ρ` of `ρ ^ (p - 1) = c`**, for `ρ ≠ 0`. With `y = x / ρ` one has `y ^ p = y`. -/
theorem exists_zmod_mul_of_pow_eq_mul {x c ρ : K} (hx : x ^ p = c * x) (hρ : ρ ^ (p - 1) = c)
    (hρ0 : ρ ≠ 0) : ∃ a : ZMod p, x = ZMod.cast a * ρ := by
  have hc : c ≠ 0 := hρ ▸ pow_ne_zero _ hρ0
  have hρp : ρ ^ p = c * ρ := by rw [← hρ, ← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le]
  obtain ⟨a, ha⟩ := exists_zmod_eq_of_pow_eq_self (x := x / ρ) (by
    rw [div_pow, hx, hρp, mul_div_mul_left _ _ hc])
  exact ⟨a, by rw [ha, div_mul_cancel₀ _ hρ0]⟩

/-- **Two nonzero roots of `X ^ p = c X` have a ratio in `𝔽_p^*`.** -/
theorem exists_zmod_mul_of_pow_eq_mul_of_ne_zero {x y c : K} (hx : x ^ p = c * x)
    (hy : y ^ p = c * y) (hx0 : x ≠ 0) (hy0 : y ≠ 0) : ∃ a : ZMod p, a ≠ 0 ∧ x = ZMod.cast a * y := by
  have hρ : y ^ (p - 1) = c := by
    apply mul_right_cancel₀ hy0
    rw [← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le, hy]
  obtain ⟨a, ha⟩ := exists_zmod_mul_of_pow_eq_mul hx hρ hy0
  refine ⟨a, fun h => hx0 ?_, ha⟩
  rw [ha, h, ZMod.cast_zero, zero_mul]

omit [CharP K p] in
/-- The roots of `X ^ p = 0 X` are `0`. -/
theorem eq_zero_of_pow_eq_zero_mul {x : K} (hx : x ^ p = 0 * x) : x = 0 := by
  rw [zero_mul] at hx
  exact pow_eq_zero_iff hp.out.ne_zero |>.1 hx

end Eigenvalues

section DerivationEigenvalues

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] {p : ℕ}

/-- **The eigenvalues of the linear part of a `p`-closed derivation** (note 30, Lemma 1.2; note 43, Section 1.1). Let `D ^ p = c D`, `c ≡ c₀` modulo `J`, and let `I / J I` have finite dimension. Then each eigenvalue `μ` of the linear part `L` in a field `Ω` over `k` (a root of the characteristic polynomial of `L`) has `μ ^ p = c₀ μ`. -/
theorem pow_eq_of_isRoot_charpoly_linearPart {D : Derivation k A A} {I J : Ideal A}
    (hI : ∀ a ∈ I, D a ∈ I) (hJ : ∀ a ∈ J, D a ∈ J) {c : A} (hc : ∀ a : A, (⇑D)^[p] a = c * D a)
    {c₀ : k} (hc₀ : c - algebraMap k A c₀ ∈ J) [FiniteDimensional k (conormalSpace k I J)]
    {Ω : Type*} [Field Ω] [Algebra k Ω] {μ : Ω}
    (hμ : ((linearPart D I J hI hJ).charpoly.map (algebraMap k Ω)).IsRoot μ) :
    μ ^ p = algebraMap k Ω c₀ * μ :=
  pow_eq_mul_of_isRoot_charpoly (linearPart_pow hI hJ hc hc₀) hμ

/-- **The eigenvalues of the linear part of a `p`-closed derivation are `𝔽_p` multiples of one root `ρ` of `ρ ^ (p - 1) = c₀`** (note 46, Theorem 3.1, step (4)). Here `k` has characteristic `p`, `D ^ p = c D`, `c ≡ c₀` modulo `J`, and `ρ ≠ 0` lies in a field `Ω` over `k` with `ρ ^ (p - 1) = c₀`. So if `c₀ ≠ 0`, the nonzero eigenvalues are `𝔽_p^*` multiples of each other. -/
theorem exists_zmod_mul_of_isRoot_charpoly_linearPart [hp : Fact p.Prime] [CharP k p]
    {D : Derivation k A A} {I J : Ideal A} (hI : ∀ a ∈ I, D a ∈ I) (hJ : ∀ a ∈ J, D a ∈ J)
    {c : A} (hc : ∀ a : A, (⇑D)^[p] a = c * D a) {c₀ : k} (hc₀ : c - algebraMap k A c₀ ∈ J)
    [FiniteDimensional k (conormalSpace k I J)] {Ω : Type*} [Field Ω] [Algebra k Ω] {μ ρ : Ω}
    (hμ : ((linearPart D I J hI hJ).charpoly.map (algebraMap k Ω)).IsRoot μ)
    (hρ : ρ ^ (p - 1) = algebraMap k Ω c₀) (hρ0 : ρ ≠ 0) : ∃ a : ZMod p, μ = ZMod.cast a * ρ := by
  have := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  exact exists_zmod_mul_of_pow_eq_mul (pow_eq_of_isRoot_charpoly_linearPart hI hJ hc hc₀ hμ) hρ hρ0

/-- **Two nonzero eigenvalues of the linear part of a `p`-closed derivation have a ratio in `𝔽_p^*`.** -/
theorem exists_zmod_mul_of_isRoot_charpoly_linearPart_of_ne_zero [hp : Fact p.Prime] [CharP k p]
    {D : Derivation k A A} {I J : Ideal A} (hI : ∀ a ∈ I, D a ∈ I) (hJ : ∀ a ∈ J, D a ∈ J)
    {c : A} (hc : ∀ a : A, (⇑D)^[p] a = c * D a) {c₀ : k} (hc₀ : c - algebraMap k A c₀ ∈ J)
    [FiniteDimensional k (conormalSpace k I J)] {Ω : Type*} [Field Ω] [Algebra k Ω] {μ ν : Ω}
    (hμ : ((linearPart D I J hI hJ).charpoly.map (algebraMap k Ω)).IsRoot μ)
    (hν : ((linearPart D I J hI hJ).charpoly.map (algebraMap k Ω)).IsRoot ν) (hμ0 : μ ≠ 0)
    (hν0 : ν ≠ 0) : ∃ a : ZMod p, a ≠ 0 ∧ μ = ZMod.cast a * ν := by
  have := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  exact exists_zmod_mul_of_pow_eq_mul_of_ne_zero (pow_eq_of_isRoot_charpoly_linearPart hI hJ hc hc₀ hμ)
    (pow_eq_of_isRoot_charpoly_linearPart hI hJ hc hc₀ hν) hμ0 hν0

/-- **If `c₀ = 0`, each eigenvalue of the linear part is `0`**, so the linear part is nilpotent. -/
theorem eq_zero_of_isRoot_charpoly_linearPart [hp : Fact p.Prime] {D : Derivation k A A}
    {I J : Ideal A} (hI : ∀ a ∈ I, D a ∈ I) (hJ : ∀ a ∈ J, D a ∈ J) {c : A}
    (hc : ∀ a : A, (⇑D)^[p] a = c * D a) (hc₀ : c ∈ J) [FiniteDimensional k (conormalSpace k I J)]
    {Ω : Type*} [Field Ω] [Algebra k Ω] {μ : Ω}
    (hμ : ((linearPart D I J hI hJ).charpoly.map (algebraMap k Ω)).IsRoot μ) : μ = 0 := by
  have h := pow_eq_of_isRoot_charpoly_linearPart hI hJ hc (c₀ := 0) (by simpa using hc₀) hμ
  rw [map_zero, zero_mul] at h
  exact pow_eq_zero_iff hp.out.ne_zero |>.1 h

end DerivationEigenvalues

section Rings

variable {k : Type*} [Field k] {σ : Type*} {p : ℕ}

/-- **The polynomial ring `k[x₁, ..., x_n]`.** Let `D` be a `p`-closed `k`-derivation of `k[x_i]` with `D ^ p = c D`, let `m = (x_i)` be the ideal of the polynomials with constant coefficient `0`, and let `D(I) ⊆ I`, `D(m) ⊆ m`. Then the linear part of `D` on `I / m I` has `L ^ p = c(0) L`. For `I = m` this is the linear part on `m / m ^ 2`. -/
theorem linearPart_pow_mvPolynomial {D : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)}
    {c : MvPolynomial σ k} (hc : ∀ a, (⇑D)^[p] a = c * D a) {I : Ideal (MvPolynomial σ k)}
    (hI : ∀ a ∈ I, D a ∈ I) (hm : ∀ a ∈ RingHom.ker (MvPolynomial.constantCoeff (R := k) (σ := σ)),
      D a ∈ RingHom.ker (MvPolynomial.constantCoeff (R := k) (σ := σ))) :
    linearPart D I _ hI hm ^ p = MvPolynomial.constantCoeff c • linearPart D I _ hI hm := by
  refine linearPart_pow hI hm hc ?_
  rw [RingHom.mem_ker, map_sub, MvPolynomial.algebraMap_eq, MvPolynomial.constantCoeff_C, sub_self]

/-- **The power series ring `k[[x₁, ..., x_n]]`.** Let `D` be a `p`-closed `k`-derivation of `k[[x_i]]` with `D ^ p = c D`, let `m = (x_i)` be the ideal of the power series with constant coefficient `0`, and let `D(I) ⊆ I`, `D(m) ⊆ m`. Then the linear part of `D` on `I / m I` has `L ^ p = c(0) L`. For `I = m` this is the linear part on `m / m ^ 2`. -/
theorem linearPart_pow_mvPowerSeries {D : Derivation k (MvPowerSeries σ k) (MvPowerSeries σ k)}
    {c : MvPowerSeries σ k} (hc : ∀ a, (⇑D)^[p] a = c * D a) {I : Ideal (MvPowerSeries σ k)}
    (hI : ∀ a ∈ I, D a ∈ I) (hm : ∀ a ∈ RingHom.ker (MvPowerSeries.constantCoeff (R := k) (σ := σ)),
      D a ∈ RingHom.ker (MvPowerSeries.constantCoeff (R := k) (σ := σ))) :
    linearPart D I _ hI hm ^ p = MvPowerSeries.constantCoeff c • linearPart D I _ hI hm := by
  refine linearPart_pow hI hm hc ?_
  rw [RingHom.mem_ker, map_sub, ← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.constantCoeff_C,
    sub_self]

/-- Each power series is congruent to its constant coefficient modulo `m = (x_i)`. -/
theorem sub_constantCoeff_mem_ker_mvPowerSeries (a : MvPowerSeries σ k) :
    a - algebraMap k (MvPowerSeries σ k) (MvPowerSeries.constantCoeff a) ∈
      RingHom.ker (MvPowerSeries.constantCoeff (R := k) (σ := σ)) := by
  rw [RingHom.mem_ker, map_sub, ← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.constantCoeff_C,
    sub_self]

/-- **The eigenvalues for `k[[x₁, ..., x_n]]`** (the setting of note 43, Section 1.1, and note 46, Theorem 3.1). Let `k` have characteristic `p`, let `σ` be finite, and let `D` be a `k`-derivation of `k[[x_i]]` with `D ^ p = c D` and `D(m) ⊆ m`, `D(I) ⊆ I`. Then `I / m I` has finite dimension, and each eigenvalue `μ` of the linear part of `D` on `I / m I` in a field `Ω` over `k` is an `𝔽_p` multiple of each root `ρ ≠ 0` of `ρ ^ (p - 1) = c(0)`. -/
theorem exists_zmod_mul_mvPowerSeries [Finite σ] [Fact p.Prime] [CharP k p]
    {D : Derivation k (MvPowerSeries σ k) (MvPowerSeries σ k)} {c : MvPowerSeries σ k}
    (hc : ∀ a, (⇑D)^[p] a = c * D a) {I : Ideal (MvPowerSeries σ k)} (hI : ∀ a ∈ I, D a ∈ I)
    (hm : ∀ a ∈ RingHom.ker (MvPowerSeries.constantCoeff (R := k) (σ := σ)),
      D a ∈ RingHom.ker (MvPowerSeries.constantCoeff (R := k) (σ := σ)))
    {Ω : Type*} [Field Ω] [Algebra k Ω] {μ ρ : Ω} (hρ : ρ ^ (p - 1) =
      algebraMap k Ω (MvPowerSeries.constantCoeff c)) (hρ0 : ρ ≠ 0) :
    ∃ _ : FiniteDimensional k (conormalSpace k I (RingHom.ker MvPowerSeries.constantCoeff)),
      ((linearPart D I _ hI hm).charpoly.map (algebraMap k Ω)).IsRoot μ →
        ∃ a : ZMod p, μ = ZMod.cast a * ρ := by
  have : FiniteDimensional k (conormalSpace k I (RingHom.ker MvPowerSeries.constantCoeff)) :=
    finiteDimensional_conormalSpace (IsNoetherian.noetherian I)
      fun a => ⟨_, sub_constantCoeff_mem_ker_mvPowerSeries a⟩
  exact ⟨inferInstance, fun hμ => exists_zmod_mul_of_isRoot_charpoly_linearPart hI hm hc
    (sub_constantCoeff_mem_ker_mvPowerSeries c) hμ hρ hρ0⟩

end Rings

section Rank

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- **The linear part of `h D''` with `h ∈ m` has its image in the line `k h̄`** (referee report 46a, Section 6.1, fix of note 46, Theorem 3.1, step (1)). Let `m` be an ideal with `A = k + m`, let `h ∈ m`, and let `D''` be any derivation. Then `h D''` maps `A` into `m`, and its linear part on `m / m ^ 2` maps each class into the line spanned by the class of `h`: for `z ∈ m`, `h D''(z) ≡ D''(z)(0) h` modulo `m ^ 2`. -/
theorem range_linearPart_smul_le {m : Ideal A} (hres : ∀ a : A, ∃ c₀ : k, a - algebraMap k A c₀ ∈ m)
    {h : A} (hh : h ∈ m) (D'' : Derivation k A A) (hI : ∀ a ∈ m, (h • D'') a ∈ m)
    (hJ : ∀ a ∈ m, (h • D'') a ∈ m) :
    LinearMap.range (linearPart (h • D'') m m hI hJ) ≤
      Submodule.span k {(Submodule.Quotient.mk (⟨h, hh⟩ : m.restrictScalars k) :
        conormalSpace k m m)} := by
  rintro _ ⟨q, rfl⟩
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨c₀, hc₀⟩ := hres (D'' z)
  rw [Submodule.mem_span_singleton]
  refine ⟨c₀, ?_⟩
  rw [linearPart_mk, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  change (c₀ • h - (h • D'') z : A) ∈ m * m
  rw [Derivation.smul_apply, smul_eq_mul, Algebra.smul_def, mul_comm h, ← sub_mul, ← neg_sub,
    neg_mul]
  exact neg_mem (Ideal.mul_mem_mul hc₀ hh)

/-- **The linear part of `h D''` with `h ∈ m` has rank at most `1`** (referee report 46a, Section 6.1). -/
theorem finrank_range_linearPart_smul_le_one {m : Ideal A}
    (hres : ∀ a : A, ∃ c₀ : k, a - algebraMap k A c₀ ∈ m) {h : A} (hh : h ∈ m)
    (D'' : Derivation k A A) (hI : ∀ a ∈ m, (h • D'') a ∈ m) (hJ : ∀ a ∈ m, (h • D'') a ∈ m) :
    Module.finrank k (LinearMap.range (linearPart (h • D'') m m hI hJ)) ≤ 1 :=
  (Submodule.finrank_mono (range_linearPart_smul_le hres hh D'' hI hJ)).trans
    ((finrank_span_le_card _).trans (Finset.card_le_one.2 fun a ha b hb => by
      rw [Set.mem_toFinset, Set.mem_singleton_iff] at ha hb
      rw [ha, hb]))

/-- **A derivation whose linear part has rank at least `2` is not `h D''` with `h ∈ m`** (referee report 46a, Section 6.1, the fix of note 46, Theorem 3.1, step (1)). In case (iii) of note 37, Theorem 4.2, the linear part of the tie field `H` contains `diag(t) C_K`, of rank `2`. So `H` has no factor in `m`: `H` is saturated. A linear part that is only nonzero does not give this (the field `x ∂_y` has a nonzero linear part). -/
theorem not_exists_smul_of_two_le_finrank_range {m : Ideal A}
    (hres : ∀ a : A, ∃ c₀ : k, a - algebraMap k A c₀ ∈ m) {D : Derivation k A A}
    (hI : ∀ a ∈ m, D a ∈ m) (hJ : ∀ a ∈ m, D a ∈ m)
    (h2 : 2 ≤ Module.finrank k (LinearMap.range (linearPart D m m hI hJ))) :
    ¬ ∃ h ∈ m, ∃ D'' : Derivation k A A, D = h • D'' := by
  rintro ⟨h, hh, D'', rfl⟩
  have := finrank_range_linearPart_smul_le_one hres hh D'' hI hJ
  omega

end Rank

end Singularity.General.G5DegreeP
