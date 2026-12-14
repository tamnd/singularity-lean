/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.PIndependence
import Singularity.Statements.Flow

/-!
# The Frobenius, `p`-bases, the `p`-degree and F-finite rings

This file sets up the vocabulary of Sections 3.1 to 3.4 of Volume 10 of the handbook. Let `p` be a prime and `K` a field of characteristic `p`.

## Section 3.1, from Mathlib

* Definition 3.1.1: the Frobenius is `frobenius A p`, its iterates are `iterateFrobenius A p e`, and a perfect ring is `PerfectRing A p`.
* Definition 3.1.2: the perfection of a field is `perfectClosure K L` inside an extension `L`, and `PerfectClosure K p` as a direct limit.
* Definition 3.1.3: purely inseparable extensions are `IsPurelyInseparable K L`, and the exponent is `IsPurelyInseparable.exponent K L` under `IsPurelyInseparable.HasExponent K L`.
* Proposition 3.1.4: (a) is `Singularity.Algebra.injective_frobenius_iff_isReduced`; (b) is `PerfectField` with `X_pow_sub_C_irreducible_of_prime`; (c) is `perfectClosure.perfectRing` with `PerfectClosure.lift`; (d) is `IsPurelyInseparable.minpoly_eq`.

## Section 3.2: absolute `p`-bases

Definition 3.2.1 is `Singularity.Algebra.IsPBasis k p B`, a finite set `B` whose `p`-monomials are a basis of `K` over `k K^p`. The absolute notion of the book is the case where `k` is the prime field `⊥`, since `⊥ K^p = K^p` (`pSubring_bot`). The family form `IsAbsolutePBasis` of `Singularity/Statements/Flow.lean` is the same notion (`isAbsolutePBasis_iff_isPBasis`).

* `Singularity.IsAbsolutePBasis.comp_equiv`: a finite `p`-basis can be reindexed along a bijection.
* `Singularity.IsAbsolutePBasis.ne_zero`, `Singularity.IsAbsolutePBasis.injective`: the members of a finite `p`-basis are nonzero and distinct.
* `Singularity.HasPBasis K p`: `K` has a finite `p`-basis.
* `Singularity.pDegree K p`: the `p`-degree `pdeg K`, the number of elements of a finite `p`-basis, and `⊤` if there is none.
* `Singularity.IsPBasis.pDegree_eq`: every finite `p`-basis has `pdeg K` elements (Theorem 3.2.3(b) for finite bases).
* `Singularity.finrank_frobenius_range_eq`: `[K : K^p] = p ^ |B|` (Theorem 3.2.3(c) for `e = 1`).
* `Singularity.isFFiniteField_iff_hasPBasis`: `K` is F-finite if and only if it has a finite `p`-basis (Theorem 3.2.3(a) for F-finite fields), and `Singularity.pDegree_lt_top_iff`.
* `Singularity.pDegree_eq_zero_iff`: `pdeg K = 0` if and only if `K` is perfect, if and only if the empty set is a `p`-basis (`isPBasis_empty_iff`, Proposition 3.2.5, first claim).

## Section 3.3: absolute derivations

Definition 3.3.1: an absolute derivation of `A` into `M` is an additive derivation, `Derivation ℤ A M`, and the absolute differentials are `Ω[A⁄ℤ]`. They are the `𝔽_p`-derivations and the `𝔽_p`-differentials, because an additive map of `𝔽_p`-modules is `𝔽_p`-linear.

* `Singularity.Derivation.map_pow_char`: a derivation kills `A^p`.
* `Singularity.Derivation.map_pow_char_mul`: a derivation is `A^p`-linear, `D (c^p a) = c^p D a`.

## Section 3.4: F-finite rings

* `Singularity.IsFFinite A p`: the Frobenius of `A` is a finite ring map (Definition 3.4.1). For a field it is `Singularity.IsFFiniteField` (`isFFiniteField_iff_isFFinite`).
* `Singularity.IsFFinite.of_surjective`, `Singularity.IsFFinite.quotient`: a quotient of an F-finite ring is F-finite (Proposition 3.4.2(a)).
* `Singularity.IsFFinite.of_finite`: an algebra that is finite as a module over an F-finite ring is F-finite (Proposition 3.4.2(d)).
* `Singularity.IsFFinite.of_finiteType`: a finitely generated algebra over an F-finite ring is F-finite, and `Singularity.IsFFinite.polynomial`: so is `A[x]` (Proposition 3.4.2(c)). The Frobenius of any ring is integral, since `x` is a root of `T^p - x^p`, so it is finite once it is of finite type.

## What is not here

All `p`-bases here are finite, which is the case of the F-finite fields of the book. Infinite `p`-bases and Theorem 3.2.3(a) and (b) for them are in `Singularity/Monomialization/PBasis/Infinite.lean`, and Theorem 3.2.3(c) for every `e` and every `p`-basis is in `Singularity/Monomialization/PBasis/FrobeniusPower.lean`. Part (b) of Proposition 3.4.2 is `Singularity.IsFFinite.localization` in `Singularity/AllFields/RegularMap.lean`, and part (e) is `Singularity.IsFFinite.adicCompletion` in `Singularity/Algebra/FFiniteCompletion.lean`.
-/

open Module Singularity.Algebra

namespace Singularity

section PBasis

variable {K : Type*} [Field K] (p : ℕ)

/-- The ring `k K^p` for the prime field `k = ⊥` is the ring `K^p` of the `p`-th powers: the elements of the prime field are `p`-th powers. -/
theorem pSubring_bot [Fact p.Prime] [CharP K p] :
    pSubring (⊥ : Subfield K) p = (frobenius K p).range := by
  refine le_antisymm (Subring.closure_le.mpr ?_) ?_
  · rintro _ (⟨c, rfl⟩ | ⟨a, rfl⟩)
    · have hc : (c : K) ∈ (frobenius K p).fieldRange := (bot_le : ⊥ ≤ (frobenius K p).fieldRange) c.2
      obtain ⟨a, ha⟩ := hc
      exact ⟨a, ha⟩
    · exact ⟨a, rfl⟩
  · rintro _ ⟨a, rfl⟩
    exact Subring.subset_closure (Or.inr ⟨a, rfl⟩)

/-- Two equal subrings give the same linear independence. -/
theorem linearIndependent_subring_congr {S T : Subring K} (h : S = T) {ι : Type*}
    (v : ι → K) : LinearIndependent S v ↔ LinearIndependent T v := by
  subst h; rfl

/-- Two equal subrings give the same span. -/
theorem span_subring_eq_top_congr {S T : Subring K} (h : S = T) (s : Set K) :
    ⊤ ≤ Submodule.span S s ↔ ⊤ ≤ Submodule.span T s := by
  subst h; rfl

/-- The family form and the set form of a finite absolute `p`-basis agree: the family `B → K` of the elements of a finite set `B` is a `p`-basis in the sense of `IsAbsolutePBasis` if and only if `B` is a `p`-basis over the prime field. -/
theorem isAbsolutePBasis_iff_isPBasis [Fact p.Prime] [CharP K p] (B : Finset K) :
    IsAbsolutePBasis p ((↑) : B → K) ↔ IsPBasis (⊥ : Subfield K) p B := by
  rw [IsPBasis, linearIndependent_subring_congr (pSubring_bot p),
    span_subring_eq_top_congr (pSubring_bot p), top_le_iff]
  rfl

/-- The field `K` has a finite `p`-basis (Definition 3.2.1). -/
def HasPBasis (K : Type*) [Field K] (p : ℕ) : Prop :=
  ∃ B : Finset K, IsPBasis (⊥ : Subfield K) p B

open Classical in
/-- The `p`-degree `pdeg K` (Definition 3.2.1): the number of elements of a finite `p`-basis of `K`, and `⊤` if `K` has no finite `p`-basis. It does not depend on the basis (`IsPBasis.pDegree_eq`). -/
noncomputable def pDegree (K : Type*) [Field K] (p : ℕ) : ℕ∞ :=
  if h : HasPBasis K p then (h.choose.card : ℕ∞) else ⊤

variable {p}

/-- Every finite `p`-basis of `K` has `pdeg K` elements (Theorem 3.2.3(b) for finite bases). -/
theorem IsPBasis.pDegree_eq [hp : Fact p.Prime] {B : Finset K} (hB : IsPBasis (⊥ : Subfield K) p B) :
    pDegree K p = B.card := by
  rw [pDegree]
  split_ifs with h
  · rw [h.choose_spec.card_eq hp.out.two_le hB]
  · exact absurd ⟨B, hB⟩ h

/-- For a finite `p`-basis `B`, `[K : K^p] = p ^ |B|` (Theorem 3.2.3(c) for `e = 1`). -/
theorem finrank_frobenius_range_eq [Fact p.Prime] [CharP K p] {B : Finset K}
    (hB : IsPBasis (⊥ : Subfield K) p B) : finrank (frobenius K p).range K = p ^ B.card := by
  rw [← finrank_pSubring_eq hB, pSubring_bot]

/-- The field `K` is F-finite if and only if `K` is a finite dimensional vector space over `K^p`. -/
theorem isFFiniteField_iff_finite [Fact p.Prime] [CharP K p] :
    IsFFiniteField K p ↔ Module.Finite (frobenius K p).range K := by
  have hcomp : frobenius K p = (frobenius K p).range.subtype.comp (frobenius K p).rangeRestrict :=
    rfl
  rw [← RingHom.finite_algebraMap]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [IsFFiniteField, hcomp] at h
    exact RingHom.Finite.of_comp_finite h
  · rw [IsFFiniteField, hcomp]
    exact RingHom.Finite.comp h (.of_surjective _ (frobenius K p).rangeRestrict_surjective)

/-- An F-finite field has a finite `p`-basis, and a field with a finite `p`-basis is F-finite (Theorem 3.2.3(a) for F-finite fields). -/
theorem isFFiniteField_iff_hasPBasis [Fact p.Prime] [CharP K p] :
    IsFFiniteField K p ↔ HasPBasis K p := by
  rw [isFFiniteField_iff_finite, ← pSubring_bot p (K := K)]
  refine ⟨fun h => exists_isPBasis, fun ⟨B, hB⟩ => .of_basis (Basis.mk hB.1 hB.2)⟩

/-- The `p`-degree of `K` is finite if and only if `K` is F-finite. -/
theorem pDegree_lt_top_iff [Fact p.Prime] [CharP K p] : pDegree K p < ⊤ ↔ IsFFiniteField K p := by
  rw [isFFiniteField_iff_hasPBasis, pDegree]
  split_ifs with h
  · exact iff_of_true (ENat.natCast_lt_top _) h
  · exact iff_of_false (lt_irrefl _) h

/-- The empty set is a `p`-basis of `K` if and only if `K` is perfect. -/
theorem isPBasis_empty_iff [Fact p.Prime] [CharP K p] :
    IsPBasis (⊥ : Subfield K) p (∅ : Finset K) ↔ PerfectRing K p := by
  have : IsEmpty (∅ : Finset K) := ⟨fun x => Finset.notMem_empty _ x.2⟩
  rw [← isAbsolutePBasis_iff_isPBasis, IsAbsolutePBasis, linearIndependent_unique_iff]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, ne_eq, one_ne_zero, not_false_eq_true,
    true_and, Set.range_const, Submodule.eq_top_iff', Submodule.mem_span_singleton]
  refine ⟨fun h => PerfectRing.ofSurjective K p fun x => ?_, fun h x => ?_⟩
  · obtain ⟨⟨_, y, rfl⟩, hy⟩ := h x
    exact ⟨y, by rw [← hy]; exact (mul_one _).symm⟩
  · obtain ⟨y, rfl⟩ := surjective_frobenius K p x
    exact ⟨⟨_, (frobenius K p).mem_fieldRange.mpr ⟨y, rfl⟩⟩, mul_one _⟩

/-- The `p`-degree of `K` is `0` if and only if `K` is perfect (Proposition 3.2.5, first claim). -/
theorem pDegree_eq_zero_iff [Fact p.Prime] [CharP K p] : pDegree K p = 0 ↔ PerfectRing K p := by
  refine ⟨fun h0 => ?_, fun h => IsPBasis.pDegree_eq (isPBasis_empty_iff.mpr h)⟩
  rw [pDegree] at h0
  split_ifs at h0 with h
  · rw [Nat.cast_eq_zero, Finset.card_eq_zero] at h0
    exact isPBasis_empty_iff.mp (h0 ▸ h.choose_spec)
  · exact absurd h0 ENat.top_ne_zero

/-- A `p`-basis stays a `p`-basis when the index set is changed along a bijection. -/
theorem IsAbsolutePBasis.comp_equiv [ExpChar K p] {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {τ : ι → K} (h : IsAbsolutePBasis p τ) (e : ι' ≃ ι) : IsAbsolutePBasis p (τ ∘ e) := by
  have hfun : (fun α : ι' → Fin p => ∏ i, (τ ∘ e) i ^ (α i : ℕ)) =
      (fun α : ι → Fin p => ∏ i, τ i ^ (α i : ℕ)) ∘ e.arrowCongr (Equiv.refl (Fin p)) := by
    funext α
    simp only [Function.comp_apply, Equiv.arrowCongr_apply, Equiv.coe_refl]
    exact Fintype.prod_equiv e _ _ fun i => by simp
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact (linearIndependent_equiv _).2 h.1
  · rw [hfun, EquivLike.range_comp]
    exact h.2

/-- The monomial `τ^α` for the exponent `α` with `α_i = 1` and `α_l = 0` for `l ≠ i` is `τ_i`. -/
private theorem prod_pow_fin_ite_eq [hp : Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : ι → K) (i : ι) :
    ∏ l, τ l ^ ((if l = i then ⟨1, hp.out.one_lt⟩ else ⟨0, hp.out.pos⟩ : Fin p) : ℕ) = τ i := by
  rw [Finset.prod_eq_single i (fun l _ hl => by simp [hl]) (by simp)]
  simp

/-- The members of a finite `p`-basis are nonzero, since `τ_i` is one of the monomials. -/
theorem IsAbsolutePBasis.ne_zero [hp : Fact p.Prime] [ExpChar K p] {ι : Type*} [Fintype ι]
    {τ : ι → K} (h : IsAbsolutePBasis p τ) (i : ι) : τ i ≠ 0 := by
  classical
  simpa only [prod_pow_fin_ite_eq] using
    h.1.ne_zero fun l => if l = i then ⟨1, hp.out.one_lt⟩ else ⟨0, hp.out.pos⟩

/-- The members of a finite `p`-basis are distinct: `τ_i = τ_j` with `i ≠ j` would make two monomials with different exponents equal. -/
theorem IsAbsolutePBasis.injective [hp : Fact p.Prime] [ExpChar K p] {ι : Type*} [Fintype ι]
    {τ : ι → K} (h : IsAbsolutePBasis p τ) : Function.Injective τ := by
  classical
  intro i j hij
  by_contra hne
  have := congrFun (h.1.injective (a₁ := fun l => if l = i then ⟨1, hp.out.one_lt⟩ else
    ⟨0, hp.out.pos⟩) (a₂ := fun l => if l = j then ⟨1, hp.out.one_lt⟩ else ⟨0, hp.out.pos⟩)
    (by simp only [prod_pow_fin_ite_eq, hij])) i
  simp [hne] at this

end PBasis

section Derivation

variable {R A M : Type*} [CommSemiring R] [CommRing A] [AddCommGroup M] [Algebra R A]
  [Module A M] [Module R M] (D : Derivation R A M) (p : ℕ) [CharP A p]

/-- A derivation in characteristic `p` kills the `p`-th powers. -/
theorem Derivation.map_pow_char (a : A) : D (a ^ p) = 0 := by
  rw [D.leibniz_pow, ← Nat.cast_smul_eq_nsmul A, CharP.cast_eq_zero, zero_smul]

/-- A derivation in characteristic `p` is linear over the `p`-th powers: `D (c ^ p * a) = c ^ p • D a`. -/
theorem Derivation.map_pow_char_mul (c a : A) : D (c ^ p * a) = c ^ p • D a := by
  rw [D.leibniz, Derivation.map_pow_char D p, smul_zero, add_zero]

end Derivation

section FFinite

/-- A ring `A` of characteristic `p` is F-finite if its Frobenius `A → A` is a finite ring map (Definition 3.4.1). -/
def IsFFinite (A : Type*) [CommRing A] (p : ℕ) [ExpChar A p] : Prop :=
  (frobenius A p).Finite

/-- For a field, `IsFFinite` is `IsFFiniteField`. -/
theorem isFFiniteField_iff_isFFinite (k : Type*) [Field k] (p : ℕ) [ExpChar k p] :
    IsFFiniteField k p ↔ IsFFinite k p :=
  Iff.rfl

variable {A : Type*} [CommRing A] {p : ℕ} [ExpChar A p]

/-- The image of an F-finite ring under a surjective ring map is F-finite. -/
theorem IsFFinite.of_surjective {B : Type*} [CommRing B] [ExpChar B p] (h : IsFFinite A p)
    (g : A →+* B) (hg : Function.Surjective g) : IsFFinite B p := by
  have hcomm : (frobenius B p).comp g = g.comp (frobenius A p) :=
    RingHom.ext fun x => (g.map_frobenius p x).symm
  refine RingHom.Finite.of_comp_finite (f := g) ?_
  rw [hcomm]
  exact (RingHom.Finite.of_surjective _ hg).comp h

/-- A quotient of an F-finite ring is F-finite (Proposition 3.4.2(a)). -/
theorem IsFFinite.quotient (h : IsFFinite A p) (I : Ideal A) [ExpChar (A ⧸ I) p] :
    IsFFinite (A ⧸ I) p :=
  h.of_surjective _ Ideal.Quotient.mk_surjective

/-- An algebra that is finite as a module over an F-finite ring is F-finite (Proposition 3.4.2(d)). -/
theorem IsFFinite.of_finite {B : Type*} [CommRing B] [Algebra A B] [Module.Finite A B]
    [ExpChar B p] (h : IsFFinite A p) : IsFFinite B p := by
  have hcomm : (frobenius B p).comp (algebraMap A B) = (algebraMap A B).comp (frobenius A p) :=
    RingHom.ext fun x => ((algebraMap A B).map_frobenius p x).symm
  refine RingHom.Finite.of_comp_finite (f := algebraMap A B) ?_
  rw [hcomm]
  exact (RingHom.finite_algebraMap.mpr inferInstance).comp h

/-- The Frobenius of any ring of exponential characteristic `p` is integral: `x` is a root of the
monic polynomial `T^p - x`, read through the Frobenius. -/
theorem isIntegral_frobenius : (frobenius A p).IsIntegral := fun x =>
  ⟨Polynomial.X ^ p - Polynomial.C x, Polynomial.monic_X_pow_sub_C x (expChar_ne_zero A p),
    by simp [frobenius_def]⟩

/-- A finitely generated algebra over an F-finite ring is F-finite (Proposition 3.4.2(c)). The
Frobenius of `B` is of finite type because its composite with `A → B` is, and it is integral. -/
theorem IsFFinite.of_finiteType {B : Type*} [CommRing B] [Algebra A B] [Algebra.FiniteType A B]
    [ExpChar B p] (h : IsFFinite A p) : IsFFinite B p := by
  have hcomm : (frobenius B p).comp (algebraMap A B) = (algebraMap A B).comp (frobenius A p) :=
    RingHom.ext fun x => ((algebraMap A B).map_frobenius p x).symm
  have hft : ((frobenius B p).comp (algebraMap A B)).FiniteType := by
    rw [hcomm]
    exact (RingHom.finiteType_algebraMap.mpr inferInstance).comp h.finiteType
  exact (isIntegral_frobenius (A := B) (p := p)).to_finite hft.of_comp_finiteType

/-- The polynomial ring over an F-finite ring is F-finite (Proposition 3.4.2(c)). -/
theorem IsFFinite.polynomial (h : IsFFinite A p) : IsFFinite (Polynomial A) p :=
  h.of_finiteType

end FFinite

end Singularity
