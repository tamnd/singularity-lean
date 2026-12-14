/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.Regular
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-!
# A gluing lemma for regular local rings

Let `R` be a ring and let `𝔭` be a prime ideal of `R` such that `R/𝔭` is a regular local ring. Let `(S, 𝔫)` be a Noetherian local ring, let `φ : R →+* S` be a ring homomorphism and let `J ⊆ 𝔫` be an ideal of `S` with at most `r` generators. Assume that `φ(𝔭) ⊆ J`, that the map `R → S/J` is surjective, and that `dim R/𝔭 + r ≤ dim S`. This file proves that the kernel of `R → S/J` is `𝔭`, that `S` is regular, and that `dim S = dim R/𝔭 + r`. This is the commutative algebra in Steps 2 to 4 of the proof of the gluing lemma, Volume 9, Lemma 3.43.5 of the handbook.

## Main results

* `Singularity.Algebra.spanFinrank_maximalIdeal_le_spanFinrank_maximalIdeal_quotient_add_spanFinrank`: for an ideal `J` of a Noetherian local ring `S` with `S/J` local, the maximal ideal of `S` needs at most `μ(𝔫/J) + μ(J)` generators.
* `Singularity.Algebra.isRegularLocalRing_of_quotient`: if `J` has at most `r` generators, `S/J` is regular and `dim S/J + r ≤ dim S`, then `S` is regular and `dim S = dim S/J + r`.
* `Singularity.Algebra.ringKrullDim_quotient_add_one_le_of_ne_bot` and `Singularity.Algebra.ringKrullDim_quotient_lt_of_ne_bot`: the quotient of a domain by a nonzero ideal has a smaller dimension.
* `Singularity.Algebra.isRegularLocalRing_of_gluing`: the gluing lemma.
* `Singularity.Algebra.isRegularLocalRing_of_gluing_span`: the same lemma for `J = (y_1, ..., y_r)`.

## The proof

Let `I` be the kernel of `R → S/J`. Then `𝔭 ⊆ I` and `R/I ≅ S/J`. By the theorem of Krull, `dim S ≤ dim S/J + r` (`ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank`). With the hypothesis on the dimensions, this gives `dim R/𝔭 ≤ dim S/J = dim R/I`. The ring `R/𝔭` is a domain, because it is regular. If `I ≠ 𝔭`, then `I/𝔭` is a nonzero ideal of `R/𝔭`, and `dim R/I + 1 ≤ dim R/𝔭`. This is a contradiction, so `I = 𝔭` and `S/J ≅ R/𝔭` is regular. Let `e = dim R/𝔭`. The lifts of `e` generators of the maximal ideal of `S/J`, together with the generators of `J`, generate `𝔫`. So `𝔫` has at most `e + r ≤ dim S` generators, and `S` is regular.

## What is not proved

The module has no valuation. It does not construct the ring `R[y_1/a, ..., y_r/a]` of the handbook lemma and does not prove the hypotheses for it: the inclusion `φ(𝔭) ⊆ J`, the surjectivity of `R → S/J` and the inequality of dimensions. The inequality of dimensions comes from the dimension formula for local domains essentially of finite type over a field, which is not in this module. The module does not prove local uniformization or resolution of singularities in positive characteristic.

## References

* The handbook, Volume 9, Section 3.43, Lemma 3.43.5 (Steps 2 to 4 of the proof).
* [Mat89] H. Matsumura, Commutative Ring Theory, Theorem 14.3 (a regular local ring is a domain).
-/

open IsLocalRing Ideal

namespace Singularity.Algebra

section Generators

variable {S : Type*} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]

/-- Let `S` be a Noetherian local ring and let `J` be an ideal of `S` such that `S/J` is local. Then the maximal ideal of `S` needs at most `μ(𝔫/J) + μ(J)` generators. The lifts of a set of generators of the maximal ideal of `S/J`, together with a set of generators of `J`, generate the maximal ideal of `S`. -/
theorem spanFinrank_maximalIdeal_le_spanFinrank_maximalIdeal_quotient_add_spanFinrank
    (J : Ideal S) [IsLocalRing (S ⧸ J)] :
    (maximalIdeal S).spanFinrank ≤ (maximalIdeal (S ⧸ J)).spanFinrank + J.spanFinrank := by
  classical
  obtain ⟨t, htcard, htspan⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank
      (maximalIdeal (S ⧸ J)).fg_of_isNoetherianRing
  have htspan : span (t : Set (S ⧸ J)) = maximalIdeal (S ⧸ J) := htspan
  obtain ⟨u, hucard, huspan⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank J.fg_of_isNoetherianRing
  have huspan : span (u : Set S) = J := huspan
  set t' : Set S := Function.surjInv Ideal.Quotient.mk_surjective '' (t : Set (S ⧸ J))
    with ht'
  have himg : Ideal.Quotient.mk J '' t' = t := by
    rw [ht', ← Set.image_comp, Function.comp_surjInv, Set.image_id]
  have ht'fin : t'.Finite := t.finite_toSet.image _
  have hsub : span t' ≤ maximalIdeal S := by
    rw [Ideal.span_le]
    rintro y ⟨q, hq, rfl⟩
    have hmkq : Ideal.Quotient.mk J (Function.surjInv Ideal.Quotient.mk_surjective q) = q :=
      Function.surjInv_eq _ _
    by_contra hnot
    have hu : IsUnit (Function.surjInv Ideal.Quotient.mk_surjective q) :=
      IsLocalRing.notMem_maximalIdeal.mp hnot
    have hqm : q ∈ maximalIdeal (S ⧸ J) := htspan ▸ Ideal.subset_span hq
    exact IsLocalRing.notMem_maximalIdeal.mpr (hmkq ▸ hu.map (Ideal.Quotient.mk J)) hqm
  have hJm : J ≤ maximalIdeal S :=
    IsLocalRing.le_maximalIdeal (Ideal.Quotient.nontrivial_iff.mp inferInstance)
  have heq : maximalIdeal S = span (t' ∪ (u : Set S)) := by
    rw [Ideal.span_union, huspan]
    refine le_antisymm (fun y hy => ?_) (sup_le hsub hJm)
    have hy' : Ideal.Quotient.mk J y ∈ span (Ideal.Quotient.mk J '' t') := by
      rw [himg, htspan, maximalIdeal_quotient_eq_map]
      exact Ideal.mem_map_of_mem _ hy
    rw [← Ideal.map_span, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hy'
    obtain ⟨y', hy'mem, hyy'⟩ := hy'
    have hd : y - y' ∈ J := Ideal.Quotient.eq.mp hyy'.symm
    rw [show y = y' + (y - y') by ring]
    exact Submodule.add_mem_sup hy'mem hd
  rw [heq]
  calc (span (t' ∪ (u : Set S))).spanFinrank
      ≤ (t' ∪ (u : Set S)).ncard :=
        Submodule.spanFinrank_span_le_ncard_of_finite (ht'fin.union u.finite_toSet)
    _ ≤ t'.ncard + (u : Set S).ncard := Set.ncard_union_le _ _
    _ ≤ (t : Set (S ⧸ J)).ncard + (u : Set S).ncard := by
        gcongr
        exact Set.ncard_image_le t.finite_toSet
    _ = (maximalIdeal (S ⧸ J)).spanFinrank + J.spanFinrank := by
        rw [Set.ncard_coe_finset, Set.ncard_coe_finset, htcard, hucard]

/-- Step 4 of the gluing lemma (Volume 9, Lemma 3.43.5 of the handbook). Let `S` be a Noetherian local ring and let `J` be an ideal of `S` with at most `r` generators. If `S/J` is a regular local ring and `dim S/J + r ≤ dim S`, then `S` is a regular local ring and `dim S = dim S/J + r`. -/
theorem isRegularLocalRing_of_quotient {J : Ideal S} [IsRegularLocalRing (S ⧸ J)] {r : ℕ}
    (hr : J.spanFinrank ≤ r) (hdim : ringKrullDim (S ⧸ J) + r ≤ ringKrullDim S) :
    IsRegularLocalRing S ∧ ringKrullDim S = ringKrullDim (S ⧸ J) + r := by
  have hgen := spanFinrank_maximalIdeal_le_spanFinrank_maximalIdeal_quotient_add_spanFinrank J
  have hreg : ((maximalIdeal (S ⧸ J)).spanFinrank : WithBot ℕ∞) = ringKrullDim (S ⧸ J) :=
    IsRegularLocalRing.spanFinrank_maximalIdeal (R := S ⧸ J)
  have hle : ((maximalIdeal S).spanFinrank : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ J) + r := by
    rw [← hreg]
    exact_mod_cast hgen.trans (Nat.add_le_add_left hr _)
  have hS : IsRegularLocalRing S := IsRegularLocalRing.of_spanFinrank_maximalIdeal_le S
    (hle.trans hdim)
  refine ⟨hS, le_antisymm ?_ hdim⟩
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)]
  exact hle

end Generators

section Domain

variable {D : Type*} [CommRing D] [IsDomain D]

/-- Let `D` be a domain and let `I` be a nonzero ideal of `D`. Then `dim D/I + 1 ≤ dim D`. A nonzero element of `I` is a nonzerodivisor. -/
theorem ringKrullDim_quotient_add_one_le_of_ne_bot {I : Ideal D} (hI : I ≠ ⊥) :
    ringKrullDim (D ⧸ I) + 1 ≤ ringKrullDim D := by
  obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  exact ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    (mem_nonZeroDivisors_of_ne_zero hx0) (Ideal.Quotient.eq_zero_iff_mem.mpr hxI)

/-- Step 3 of the gluing lemma (Volume 9, Lemma 3.43.5 of the handbook). Let `D` be a domain of finite Krull dimension and let `I` be a nonzero ideal of `D`. Then `dim D/I < dim D`. -/
theorem ringKrullDim_quotient_lt_of_ne_bot [FiniteRingKrullDim D] {I : Ideal D} (hI : I ≠ ⊥) :
    ringKrullDim (D ⧸ I) < ringKrullDim D := by
  have h := ringKrullDim_quotient_add_one_le_of_ne_bot hI
  obtain ⟨n, hn⟩ := exists_ringKrullDim_eq_natCast D
  rw [hn] at h ⊢
  induction h' : ringKrullDim (D ⧸ I) using WithBot.recBotCoe with
  | bot => exact WithBot.bot_lt_coe _
  | coe a =>
    rw [h'] at h
    induction a using ENat.recTopCoe with
    | top =>
      have hc : ((n : ℕ∞) : WithBot ℕ∞) = (n : WithBot ℕ∞) := rfl
      rw [← hc, ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_le_coe, top_add] at h
      exact absurd (top_le_iff.mp h) (ENat.natCast_ne_top n)
    | coe m =>
      have : m + 1 ≤ n := by exact_mod_cast h
      exact_mod_cast Nat.lt_of_succ_le this

end Domain

section Gluing

variable {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing S] [IsNoetherianRing S]

/-- The gluing lemma, Steps 2 to 4 of the proof of Volume 9, Lemma 3.43.5 of the handbook. Let `𝔭` be an ideal of `R` such that `R/𝔭` is a regular local ring. Let `S` be a Noetherian local ring, let `φ : R →+* S` and let `J` be an ideal in the maximal ideal of `S` with at most `r` generators. Assume that `φ(𝔭) ⊆ J`, that `R → S/J` is surjective and that `dim R/𝔭 + r ≤ dim S`. Then the kernel `φ⁻¹(J)` of `R → S/J` is `𝔭`, the ring `S` is regular, and `dim S = dim R/𝔭 + r`. -/
theorem isRegularLocalRing_of_gluing (p : Ideal R) [IsRegularLocalRing (R ⧸ p)] (φ : R →+* S)
    {J : Ideal S} (hJ : J ≤ maximalIdeal S) {r : ℕ} (hr : J.spanFinrank ≤ r)
    (hpJ : p.map φ ≤ J) (hsurj : Function.Surjective ((Ideal.Quotient.mk J).comp φ))
    (hdim : ringKrullDim (R ⧸ p) + r ≤ ringKrullDim S) :
    J.comap φ = p ∧ IsRegularLocalRing S ∧ ringKrullDim S = ringKrullDim (R ⧸ p) + r := by
  have : IsLocalRing (S ⧸ J) := isLocalRing_quotient_of_le_maximalIdeal hJ
  have : IsDomain (R ⧸ p) := isDomain_of_isRegularLocalRing (R ⧸ p)
  have hpI : p ≤ J.comap φ := Ideal.map_le_iff_le_comap.mp hpJ
  have hker : RingHom.ker ((Ideal.Quotient.mk J).comp φ) = J.comap φ := by
    rw [← RingHom.comap_ker, Ideal.mk_ker]
  let e₁ : R ⧸ J.comap φ ≃+* S ⧸ J :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  obtain ⟨e, he⟩ := exists_ringKrullDim_eq_natCast (R ⧸ p)
  obtain ⟨m, hm⟩ := exists_ringKrullDim_eq_natCast (S ⧸ J)
  obtain ⟨n, hn⟩ := exists_ringKrullDim_eq_natCast S
  have hA : ringKrullDim S ≤ ringKrullDim (S ⧸ J) + J.spanFinrank :=
    ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank J
      (hJ.trans (IsLocalRing.ringJacobson_eq_maximalIdeal S).ge)
  rw [he, hn] at hdim
  rw [hm, hn] at hA
  have hdim' : e + r ≤ n := by exact_mod_cast hdim
  have hA' : n ≤ m + J.spanFinrank := by exact_mod_cast hA
  have hcomap : J.comap φ = p := by
    by_contra hne
    have hbot : (J.comap φ).map (Ideal.Quotient.mk p) ≠ ⊥ := by
      rw [Ne, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
      exact fun h => hne (le_antisymm h hpI)
    have hC := ringKrullDim_quotient_add_one_le_of_ne_bot hbot
    rw [ringKrullDim_eq_of_ringEquiv ((DoubleQuot.quotQuotEquivQuotOfLE hpI).trans e₁), hm,
      he] at hC
    have hC' : m + 1 ≤ e := by exact_mod_cast hC
    omega
  let e₂ : R ⧸ p ≃+* S ⧸ J := (Ideal.quotEquivOfEq hcomap.symm).trans e₁
  have : IsRegularLocalRing (S ⧸ J) := IsRegularLocalRing.of_ringEquiv e₂
  have hdimSJ : ringKrullDim (S ⧸ J) = ringKrullDim (R ⧸ p) :=
    (ringKrullDim_eq_of_ringEquiv e₂).symm
  have hdim'' : ringKrullDim (S ⧸ J) + r ≤ ringKrullDim S := by
    rw [hdimSJ, he, hn]
    exact_mod_cast hdim'
  obtain ⟨hS, hSdim⟩ := isRegularLocalRing_of_quotient hr hdim''
  exact ⟨hcomap, hS, hSdim.trans (by rw [hdimSJ])⟩

/-- The gluing lemma (Volume 9, Lemma 3.43.5 of the handbook) for an ideal `J = (y_1, ..., y_r)` in the maximal ideal of `S`. If `φ(𝔭) ⊆ J`, `R → S/J` is surjective and `dim R/𝔭 + r ≤ dim S`, then `φ⁻¹(J) = 𝔭`, `S` is regular and `dim S = dim R/𝔭 + r`. -/
theorem isRegularLocalRing_of_gluing_span (p : Ideal R) [IsRegularLocalRing (R ⧸ p)]
    (φ : R →+* S) {r : ℕ} (y : Fin r → S) (hy : ∀ i, y i ∈ maximalIdeal S)
    (hpJ : p.map φ ≤ span (Set.range y))
    (hsurj : Function.Surjective ((Ideal.Quotient.mk (span (Set.range y))).comp φ))
    (hdim : ringKrullDim (R ⧸ p) + r ≤ ringKrullDim S) :
    (span (Set.range y)).comap φ = p ∧ IsRegularLocalRing S ∧
      ringKrullDim S = ringKrullDim (R ⧸ p) + r := by
  have hJ : span (Set.range y) ≤ maximalIdeal S := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hy i
  have hcard : (Set.range y).ncard ≤ r := by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans (by simp)
  have hr : (span (Set.range y)).spanFinrank ≤ r :=
    (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range y)).trans hcard
  exact isRegularLocalRing_of_gluing p φ hJ hr hpJ hsurj hdim

end Gluing

end Singularity.Algebra
