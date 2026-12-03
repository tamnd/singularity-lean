/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Smooth.Flat
import Singularity.Algebra.Regular

/-!
# The toric step: the quotient of a polynomial local ring by the binomials is regular

This file is part of the milestone of Target T7 (tamnd/singularity-lean#685, item B4.3). It proves Steps 4b to 6 of the toric step (Volume 5, Lemma 4.3.12 of the handbook) for a general Noetherian local ring. The hypotheses below make `R` a regular local ring. Let `R` be a Noetherian local ring of dimension `d`, and let `x_1, ..., x_d` generate the maximal ideal `m` of `R`. Let `P = R[Y_1, ..., Y_d]`, let `c_i ∈ ℕ ^ d`, and let `Q` be a prime of `P` with `Q ∩ R = m` and `g_i = x_i - Y ^ (c_i) ∈ Q`. Then the ring `D = P_Q / (g_1, ..., g_d)` is a regular local ring (`Singularity.Algebra.isRegularLocalRing_quotient_binomials`).

## The proof

Put `P' = P / m P` and `Q' = Q / m P`. The ring `P'` is a polynomial ring over the field `R / m`, so it is a regular ring, and `F = P'_{Q'}` is a regular local ring of dimension `h = ht Q'`. The going-down formula gives `ht Q = d + h`.

Let `J` be the set of the `j` with `Y_j ∈ Q`. The classes of the `Y_j` with `j ∈ J` in the cotangent space of `F` are linearly independent (`Singularity.Algebra.linearIndependent_cotangent_X`). The proof applies the derivation `∂ / ∂ Y_j`: it maps `Q ^ 2` into `Q` and `m P` into `m P`, which is in `Q`. Extend this family to a basis of the cotangent space with elements of `Q`. By Nakayama's lemma these `h` elements generate the maximal ideal of `F`, and with the `x_i` they generate the maximal ideal of `P_Q`.

In `D` each `x_i` is equal to `Y ^ (c_i)`. Since `Y ^ (c_i) ∈ Q` and `Q` is prime, there is a `j ∈ J` with `c_i j > 0`. So the maximal ideal of `D` has at most `h` generators. Krull's height theorem gives `dim P_Q ≤ dim D + d`, so `dim D ≥ h`. Thus `D` is regular.

## Main results

* `Singularity.Algebra.pderiv_mem_of_mem_sq`: a partial derivative maps `I ^ 2` into `I`.
* `Singularity.Algebra.mem_of_mul_sum_mem_sq_sup`: the derivative trick of Step 5.
* `Singularity.Algebra.linearIndependent_cotangent_X`: the variables in `Q` are linearly independent in the cotangent space of `P'_{Q'}`.
* `Singularity.Algebra.isRegularLocalRing_quotient_binomials`: the main result.

## References

* Volume 5, Lemma 4.3.12, Steps 4 to 6 of the handbook.
-/

open IsLocalRing MvPolynomial

namespace Singularity.Algebra

section Derivative

variable {R σ : Type*} [CommRing R]

/-- **A partial derivative maps `I ^ 2` into `I`.** This is the Leibniz rule. -/
theorem pderiv_mem_of_mem_sq {I : Ideal (MvPolynomial σ R)} (i : σ) {f : MvPolynomial σ R}
    (hf : f ∈ I ^ 2) : pderiv i f ∈ I := by
  rw [pow_two] at hf
  refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) (fun a b ha hb => ?_)
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact I.add_mem (I.mul_mem_right _ ha) (I.mul_mem_right _ hb)
  · rw [map_add]
    exact I.add_mem ha hb

/-- **A partial derivative maps `m P` into `Q`** if `m P ⊆ Q`. A partial derivative of a constant is zero. -/
theorem pderiv_mem_of_mem_map_C {Q : Ideal (MvPolynomial σ R)} {m : Ideal R}
    (hmQ : m.map (C : R →+* MvPolynomial σ R) ≤ Q) (i : σ) {f : MvPolynomial σ R}
    (hf : f ∈ m.map (C : R →+* MvPolynomial σ R)) : pderiv i f ∈ Q := by
  change f ∈ Submodule.span _ _ at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, -, rfl⟩ := hx
    rw [pderiv_C]
    exact Q.zero_mem
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Q.add_mem hx hy
  | smul a x hx' hx =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Q.add_mem (Q.mul_mem_left _ hx) (Q.mul_mem_right _ (hmQ hx'))

/-- **The derivative trick of Step 5.** Let `Q` be a prime of `P = R[Y]` with `m P ⊆ Q`, let `Y_{e k} ∈ Q` for `k ∈ s` with `e` injective, and let `t ∉ Q`. If `t * ∑_{k ∈ s} f_k Y_{e k} ∈ Q ^ 2 + m P`, then each `f_k ∈ Q`. Apply `∂ / ∂ Y_{e k}`: the result is `t f_k` plus terms in `Q`. -/
theorem mem_of_mul_sum_mem_sq_sup {Q : Ideal (MvPolynomial σ R)} [Q.IsPrime] {m : Ideal R}
    (hmQ : m.map (C : R →+* MvPolynomial σ R) ≤ Q) {ι : Type*} {e : ι → σ}
    (he : Function.Injective e) {s : Finset ι} (hs : ∀ k ∈ s, X (e k) ∈ Q)
    {t : MvPolynomial σ R} (ht : t ∉ Q) (f : ι → MvPolynomial σ R)
    (h : t * ∑ k ∈ s, f k * X (e k) ∈ Q ^ 2 ⊔ m.map (C : R →+* MvPolynomial σ R)) {j : ι}
    (hj : j ∈ s) : f j ∈ Q := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h
  have h1 : pderiv (e j) (t * ∑ k ∈ s, f k * X (e k)) ∈ Q := by
    rw [← hab, map_add]
    exact Q.add_mem (pderiv_mem_of_mem_sq _ ha) (pderiv_mem_of_mem_map_C hmQ _ hb)
  have hterm : ∀ k, pderiv (e j) (t * f k * X (e k)) =
      (if k = j then t * f k else 0) + X (e k) * pderiv (e j) (t * f k) := by
    intro k
    rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, Pi.single_apply, he.eq_iff,
      mul_ite, mul_one, mul_zero]
  have h2 : pderiv (e j) (t * ∑ k ∈ s, f k * X (e k)) =
      t * f j + ∑ k ∈ s, X (e k) * pderiv (e j) (t * f k) := by
    rw [Finset.mul_sum]
    simp_rw [← mul_assoc]
    rw [map_sum]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' s j]
    simp only [hj, ↓reduceIte]
  have h3 : ∑ k ∈ s, X (e k) * pderiv (e j) (t * f k) ∈ Q :=
    Q.sum_mem fun k hk => Q.mul_mem_right _ (hs k hk)
  have h4 : t * f j ∈ Q := by
    have := Q.sub_mem (h2 ▸ h1) h3
    rwa [add_sub_cancel_right] at this
  exact ((Ideal.IsPrime.mem_or_mem ‹_› h4).resolve_left ht)

end Derivative

section Mod

variable {R σ : Type*} [CommRing R] (m : Ideal R) (Q : Ideal (MvPolynomial σ R))

/-- The prime `Q' = Q / m P` of `P / m P`, where `P = R[Y]`. -/
noncomputable abbrev toricPrimeMod :
    Ideal (MvPolynomial σ R ⧸ m.map (C : R →+* MvPolynomial σ R)) :=
  Q.map (Ideal.Quotient.mk (m.map (C : R →+* MvPolynomial σ R)))

/-- The map `P → F = (P / m P)_{Q'}`. -/
noncomputable abbrev toricModMap [(toricPrimeMod m Q).IsPrime] :
    MvPolynomial σ R →+* Localization.AtPrime (toricPrimeMod m Q) :=
  (algebraMap (MvPolynomial σ R ⧸ m.map (C : R →+* MvPolynomial σ R))
    (Localization.AtPrime (toricPrimeMod m Q))).comp
      (Ideal.Quotient.mk (m.map (C : R →+* MvPolynomial σ R)))

variable {m Q}

theorem comap_toricPrimeMod (hmQ : m.map (C : R →+* MvPolynomial σ R) ≤ Q) :
    (toricPrimeMod m Q).comap (Ideal.Quotient.mk _) = Q := by
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker, sup_eq_left.2 hmQ]

theorem toricPrimeMod_isPrime [Q.IsPrime] (hmQ : m.map (C : R →+* MvPolynomial σ R) ≤ Q) :
    (toricPrimeMod m Q).IsPrime :=
  Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hmQ)

theorem toricModMap_mem_maximalIdeal_iff (hmQ : m.map (C : R →+* MvPolynomial σ R) ≤ Q)
    [(toricPrimeMod m Q).IsPrime] (f : MvPolynomial σ R) :
    toricModMap m Q f ∈ maximalIdeal (Localization.AtPrime (toricPrimeMod m Q)) ↔ f ∈ Q := by
  rw [toricModMap, RingHom.comp_apply,
    IsLocalization.AtPrime.to_map_mem_maximal_iff _ (toricPrimeMod m Q),
    ← Ideal.mem_comap, comap_toricPrimeMod hmQ]

/-- **The variables in `Q` are linearly independent in the cotangent space** of `F = (P / m P)_{Q'}` (Step 5 of the toric step). A relation `∑ λ_j Y_j ∈ 𝔪_F ^ 2` gives `t * ∑ f_j Y_j ∈ Q ^ 2 + m P` with `t ∉ Q`, and then each `f_j ∈ Q` by `Singularity.Algebra.mem_of_mul_sum_mem_sq_sup`. -/
theorem linearIndependent_cotangent_X [Q.IsPrime] (hmQ : m.map (C : R →+* MvPolynomial σ R) ≤ Q)
    [(toricPrimeMod m Q).IsPrime] :
    LinearIndependent (ResidueField (Localization.AtPrime (toricPrimeMod m Q)))
      (fun j : {j : σ // X j ∈ Q} => (maximalIdeal _).toCotangent
        ⟨toricModMap m Q (X j), (toricModMap_mem_maximalIdeal_iff hmQ _).2 j.2⟩) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg j hj
  choose a ha using fun i =>
    residue_surjective (R := Localization.AtPrime (toricPrimeMod m Q)) (g i)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (toricPrimeMod m Q).primeCompl s a
  have hb' : ∀ i ∈ s, ∃ y, algebraMap _ (Localization.AtPrime (toricPrimeMod m Q)) y =
      (b : MvPolynomial σ R ⧸ m.map C) • a i :=
    fun i hi => hb i hi
  choose! f' hf' using hb'
  choose f hf using fun i =>
    Ideal.Quotient.mk_surjective (I := m.map (C : R →+* MvPolynomial σ R)) (f' i)
  have hbu : IsUnit (algebraMap _ (Localization.AtPrime (toricPrimeMod m Q))
      (b : MvPolynomial σ R ⧸ m.map C)) :=
    IsLocalization.map_units _ b
  -- the relation in `𝔪_F ^ 2`
  have hrel : (∑ i ∈ s, a i * toricModMap m Q (X i.1)) ∈
      maximalIdeal (Localization.AtPrime (toricPrimeMod m Q)) ^ 2 := by
    have hg' : ∑ i ∈ s, g i • (maximalIdeal _).toCotangent
        ⟨toricModMap m Q (X i.1), (toricModMap_mem_maximalIdeal_iff hmQ _).2 i.2⟩ =
        (maximalIdeal _).toCotangent (∑ i ∈ s, a i •
          ⟨toricModMap m Q (X i.1), (toricModMap_mem_maximalIdeal_iff hmQ _).2 i.2⟩) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, ← ha i, ← ResidueField.algebraMap_eq, algebraMap_smul]
    rw [hg', Ideal.toCotangent_eq_zero] at hg
    simpa using hg
  have hw : toricModMap m Q (∑ i ∈ s, f i * X i.1) =
      algebraMap _ (Localization.AtPrime (toricPrimeMod m Q)) (b : MvPolynomial σ R ⧸ m.map C) *
        ∑ i ∈ s, a i * toricModMap m Q (X i.1) := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul, ← mul_assoc]
    congr 1
    rw [toricModMap, RingHom.comp_apply, hf i, hf' i hi]
    exact Algebra.smul_def (R := MvPolynomial σ R ⧸ m.map (C : R →+* MvPolynomial σ R))
      (A := Localization.AtPrime (toricPrimeMod m Q)) _ _
  have hw2 : algebraMap (MvPolynomial σ R ⧸ m.map (C : R →+* MvPolynomial σ R))
      (Localization.AtPrime (toricPrimeMod m Q))
      (Ideal.Quotient.mk (m.map (C : R →+* MvPolynomial σ R)) (∑ i ∈ s, f i * X i.1)) ∈
      ((toricPrimeMod m Q) ^ 2).map (algebraMap (MvPolynomial σ R ⧸ m.map (C : R →+* MvPolynomial σ R))
        (Localization.AtPrime (toricPrimeMod m Q))) := by
    rw [Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal]
    have : toricModMap m Q (∑ i ∈ s, f i * X i.1) ∈
        maximalIdeal (Localization.AtPrime (toricPrimeMod m Q)) ^ 2 := by
      rw [hw]
      exact Ideal.mul_mem_left _ _ hrel
    exact this
  obtain ⟨⟨q, c⟩, hqc⟩ := (IsLocalization.mem_map_algebraMap_iff (toricPrimeMod m Q).primeCompl
    (Localization.AtPrime (toricPrimeMod m Q))).1 hw2
  rw [← map_mul, IsLocalization.eq_iff_exists (toricPrimeMod m Q).primeCompl
    (Localization.AtPrime (toricPrimeMod m Q))] at hqc
  obtain ⟨c', hc'⟩ := hqc
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (I := m.map (C : R →+* MvPolynomial σ R))
    ((c' : MvPolynomial σ R ⧸ m.map C) * c)
  have htQ : t ∉ Q := by
    intro htQ
    have : Ideal.Quotient.mk _ t ∈ toricPrimeMod m Q := Ideal.mem_map_of_mem _ htQ
    rw [ht] at this
    exact ((toricPrimeMod m Q).primeCompl.mul_mem c'.2 c.2) this
  have hmem : t * ∑ i ∈ s, f i * X i.1 ∈ Q ^ 2 ⊔ m.map (C : R →+* MvPolynomial σ R) := by
    have h1 : Ideal.Quotient.mk (m.map (C : R →+* MvPolynomial σ R)) (t * ∑ i ∈ s, f i * X i.1) ∈
        (Q ^ 2).map (Ideal.Quotient.mk (m.map (C : R →+* MvPolynomial σ R))) := by
      rw [Ideal.map_pow, map_mul, ht, mul_assoc,
        mul_comm (c : MvPolynomial σ R ⧸ m.map (C : R →+* MvPolynomial σ R)), hc']
      exact Ideal.mul_mem_left _ _ q.2
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at h1
    exact h1
  have hfj : f j ∈ Q := mem_of_mul_sum_mem_sq_sup hmQ Subtype.val_injective
    (fun k _ => k.2) htQ f hmem hj
  have hfj' : algebraMap _ (Localization.AtPrime (toricPrimeMod m Q))
      (b : MvPolynomial σ R ⧸ m.map C) * a j ∈
      maximalIdeal (Localization.AtPrime (toricPrimeMod m Q)) := by
    rw [← Algebra.smul_def, ← hf' j hj, ← hf j]
    exact (toricModMap_mem_maximalIdeal_iff hmQ _).2 hfj
  rw [← ha j, residue_eq_zero_iff]
  exact (Ideal.unit_mul_mem_iff_mem _ hbu).1 hfj'

/-- **Generators of the maximal ideal from a linearly independent family** (Nakayama's lemma). Let `F` be a Noetherian local ring, let `φ : A → F` be a map, and let `Q ⊆ A` be a set such that `φ` maps `Q` into the maximal ideal of `F` and each element of the maximal ideal is a multiple of an element of `φ(Q)`. Let `y : ι → Q` have linearly independent classes in the cotangent space. Then there is a finite set `G ⊆ Q` that contains each `y i`, such that `φ(G)` generates the maximal ideal and `G` has at most `dim (𝔪_F / 𝔪_F ^ 2)` elements. -/
theorem exists_generators_of_linearIndependent {F A : Type*} [CommRing F] [IsLocalRing F]
    [IsNoetherianRing F] (φ : A → F) (Q : Set A) (hφ : ∀ a ∈ Q, φ a ∈ maximalIdeal F)
    (hgen : ∀ e ∈ maximalIdeal F, ∃ q ∈ Q, ∃ u : F, e = u * φ q)
    {ι : Type*} (y : ι → A) (hyQ : ∀ i, y i ∈ Q)
    (hli : LinearIndependent (ResidueField F)
      fun i => (maximalIdeal F).toCotangent ⟨φ (y i), hφ _ (hyQ i)⟩) :
    ∃ G : Set A, G.Finite ∧ G ⊆ Q ∧ (∀ i, y i ∈ G) ∧ Ideal.span (φ '' G) = maximalIdeal F ∧
      G.ncard ≤ Module.finrank (ResidueField F) (CotangentSpace F) := by
  classical
  let yF : ι → maximalIdeal F := fun i => ⟨φ (y i), hφ _ (hyQ i)⟩
  have hyinj : Function.Injective yF :=
    Function.Injective.of_comp (f := (maximalIdeal F).toCotangent) (g := yF) hli.injective
  have hs0 : LinearIndepOn (ResidueField F) (maximalIdeal F).toCotangent (Set.range yF) :=
    (linearIndepOn_range_iff hyinj _).2 hli
  let T : Set (maximalIdeal F) := {e | ∃ q ∈ Q, φ q = (e : F)}
  have hst : Set.range yF ⊆ T := by
    rintro _ ⟨i, rfl⟩
    exact ⟨y i, hyQ i, rfl⟩
  obtain ⟨b, hbt, hsb, hspan, hbli⟩ := exists_linearIndepOn_extension hs0 hst
  -- the elements of `T` span `𝔪_F`
  have htop : Submodule.span F T = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨e, he⟩ -
    obtain ⟨q, hq, u, rfl⟩ := hgen e he
    have heq : (⟨u * φ q, he⟩ : maximalIdeal F) = u • (⟨φ q, hφ q hq⟩ : maximalIdeal F) :=
      Subtype.ext rfl
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, hq, rfl⟩)
  have htop' := (CotangentSpace.span_image_eq_top_iff (R := F)).2 htop
  have hbspan : Submodule.span (ResidueField F) ((maximalIdeal F).toCotangent '' b) = ⊤ :=
    eq_top_iff.2 (htop'.symm.le.trans (Submodule.span_le.2 hspan))
  have hb' := (CotangentSpace.span_image_eq_top_iff (R := F)).1 hbspan
  have hbideal : Ideal.span (Subtype.val '' b) = maximalIdeal F := by
    have := congrArg (Submodule.map (maximalIdeal F).subtype) hb'
    rw [Submodule.map_span, Submodule.map_subtype_top] at this
    exact this
  have hbfin : b.Finite := Set.finite_coe_iff.1 hbli.linearIndependent.finite_of_isNoetherian
  have hbcard : b.ncard = Module.finrank (ResidueField F) (CotangentSpace F) := by
    rw [← hbli.injOn.ncard_image, ← finrank_span_set_eq_ncard hbli.id_image, hbspan,
      finrank_top]
  -- a preimage in `Q` of each element of `b`, equal to `y i` on `yF i`
  have hex : ∀ e : b, ∃ a, a ∈ Q ∧ φ a = (e : F) ∧ ∀ i, yF i = e → a = y i := by
    rintro ⟨e, he⟩
    by_cases h : ∃ i, yF i = e
    · obtain ⟨i, rfl⟩ := h
      exact ⟨y i, hyQ i, rfl, fun j hj => by rw [hyinj hj]⟩
    · obtain ⟨q, hq, hqe⟩ := hbt he
      exact ⟨q, hq, hqe, fun i hi => absurd ⟨i, hi⟩ h⟩
  choose pre hpreQ hpreφ hprey using hex
  have : Finite b := hbfin.to_subtype
  refine ⟨Set.range pre, Set.finite_range pre, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨e, rfl⟩
    exact hpreQ e
  · intro i
    exact ⟨⟨yF i, hsb ⟨i, rfl⟩⟩, hprey _ i rfl⟩
  · have hcomp : φ ∘ pre = fun e : b => ((e : maximalIdeal F) : F) := funext hpreφ
    rw [Set.image_eq_range] at hbideal
    rw [← Set.range_comp, hcomp]
    exact hbideal
  · rw [← hbcard, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Finite.card_range_le pre

/-- **Generators of the maximal ideal of `F` in `Q`** (Step 5 of the toric step). There is a finite set `G ⊆ Q` that contains each variable `Y_j ∈ Q`, such that the images of `G` generate the maximal ideal of `F = (P / m P)_{Q'}` and `G` has at most `dim (𝔪_F / 𝔪_F ^ 2)` elements. The proof extends the linearly independent family of `Singularity.Algebra.linearIndependent_cotangent_X` to a basis of the cotangent space and applies Nakayama's lemma (`Singularity.Algebra.exists_generators_of_linearIndependent`). -/
theorem exists_generators_toricModMap [Q.IsPrime] (hmQ : m.map (C : R →+* MvPolynomial σ R) ≤ Q)
    [(toricPrimeMod m Q).IsPrime] [IsNoetherianRing (Localization.AtPrime (toricPrimeMod m Q))] :
    ∃ G : Set (MvPolynomial σ R), G.Finite ∧ G ⊆ Q ∧ (∀ j, X j ∈ Q → X j ∈ G) ∧
      Ideal.span (toricModMap m Q '' G) = maximalIdeal (Localization.AtPrime (toricPrimeMod m Q)) ∧
      G.ncard ≤ Module.finrank (ResidueField (Localization.AtPrime (toricPrimeMod m Q)))
        (CotangentSpace (Localization.AtPrime (toricPrimeMod m Q))) := by
  have hgen : ∀ e ∈ maximalIdeal (Localization.AtPrime (toricPrimeMod m Q)),
      ∃ q ∈ (Q : Set (MvPolynomial σ R)), ∃ u, e = u * toricModMap m Q q := by
    intro e he
    rw [← Localization.AtPrime.map_eq_maximalIdeal] at he
    obtain ⟨⟨⟨q', hq'⟩, c⟩, hqc⟩ := (IsLocalization.mem_map_algebraMap_iff
      (toricPrimeMod m Q).primeCompl (Localization.AtPrime (toricPrimeMod m Q))).1 he
    obtain ⟨q, hq, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hq'
    have hu : IsUnit (algebraMap _ (Localization.AtPrime (toricPrimeMod m Q))
        (c : MvPolynomial σ R ⧸ m.map (C : R →+* MvPolynomial σ R))) :=
      IsLocalization.map_units _ c
    refine ⟨q, hq, (hu.unit⁻¹ : (Localization.AtPrime (toricPrimeMod m Q))ˣ).val, ?_⟩
    have hqc' : e * algebraMap _ (Localization.AtPrime (toricPrimeMod m Q))
        (c : MvPolynomial σ R ⧸ m.map (C : R →+* MvPolynomial σ R)) = toricModMap m Q q := hqc
    rw [← hqc', mul_comm e, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
  obtain ⟨G, hGfin, hGQ, hXG, hGspan, hGcard⟩ := exists_generators_of_linearIndependent
    (toricModMap m Q) (Q : Set (MvPolynomial σ R))
    (fun a ha => (toricModMap_mem_maximalIdeal_iff hmQ a).2 ha) hgen
    (fun j : {j : σ // X j ∈ Q} => X j.1) (fun j => j.2) (linearIndependent_cotangent_X hmQ)
  exact ⟨G, hGfin, hGQ, fun j hj => hXG ⟨j, hj⟩, hGspan, hGcard⟩

/-- **Generators of the maximal ideal of `P_Q`** (Step 5 of the toric step). If `X0` generates `m P` and the images of `G ⊆ Q` generate the maximal ideal of `F = (P / m P)_{Q'}`, then the images of `X0 ∪ G` generate the maximal ideal of `P_Q`. -/
theorem span_algebraMap_union_eq_maximalIdeal [Q.IsPrime]
    (hmQ : m.map (C : R →+* MvPolynomial σ R) ≤ Q) [(toricPrimeMod m Q).IsPrime]
    {X0 G : Set (MvPolynomial σ R)} (hX0 : Ideal.span X0 = m.map (C : R →+* MvPolynomial σ R))
    (hG : G ⊆ Q)
    (hGspan : Ideal.span (toricModMap m Q '' G) =
      maximalIdeal (Localization.AtPrime (toricPrimeMod m Q))) :
    Ideal.span (algebraMap _ (Localization.AtPrime Q) '' (X0 ∪ G)) =
      maximalIdeal (Localization.AtPrime Q) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨f, hf, rfl⟩
    rw [SetLike.mem_coe, IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q]
    rcases hf with hf | hf
    · exact hmQ (hX0 ▸ Ideal.subset_span hf)
    · exact hG hf
  · rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
    intro f hf
    rw [Ideal.mem_comap]
    have h1 : toricModMap m Q f ∈ ((Ideal.span G).map
        (Ideal.Quotient.mk (m.map (C : R →+* MvPolynomial σ R)))).map
          (algebraMap _ (Localization.AtPrime (toricPrimeMod m Q))) := by
      rw [Ideal.map_map, Ideal.map_span]
      change toricModMap m Q f ∈ Ideal.span (toricModMap m Q '' G)
      rw [hGspan, toricModMap_mem_maximalIdeal_iff hmQ]
      exact hf
    obtain ⟨⟨⟨a0, ha0⟩, c0⟩, hac⟩ := (IsLocalization.mem_map_algebraMap_iff
      (toricPrimeMod m Q).primeCompl (Localization.AtPrime (toricPrimeMod m Q))).1 h1
    have hac' : algebraMap _ (Localization.AtPrime (toricPrimeMod m Q))
        (Ideal.Quotient.mk (m.map (C : R →+* MvPolynomial σ R)) f *
          (c0 : MvPolynomial σ R ⧸ m.map (C : R →+* MvPolynomial σ R))) =
        algebraMap _ (Localization.AtPrime (toricPrimeMod m Q)) a0 := by
      rw [map_mul]
      exact hac
    rw [IsLocalization.eq_iff_exists (toricPrimeMod m Q).primeCompl] at hac'
    obtain ⟨c1, hc1⟩ := hac'
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 ha0
    obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (I := m.map (C : R →+* MvPolynomial σ R))
      ((c1 : MvPolynomial σ R ⧸ m.map (C : R →+* MvPolynomial σ R)) * c0)
    obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (I := m.map (C : R →+* MvPolynomial σ R))
      (c1 : MvPolynomial σ R ⧸ m.map (C : R →+* MvPolynomial σ R))
    have htQ : t ∉ Q := by
      intro htQ
      have : Ideal.Quotient.mk _ t ∈ toricPrimeMod m Q := Ideal.mem_map_of_mem _ htQ
      rw [ht] at this
      exact ((toricPrimeMod m Q).primeCompl.mul_mem c1.2 c0.2) this
    have hdiff : t * f - u * a ∈ m.map (C : R →+* MvPolynomial σ R) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul, ht, hu, sub_eq_zero,
        mul_assoc, mul_comm (c0 : MvPolynomial σ R ⧸ m.map (C : R →+* MvPolynomial σ R)), hc1]
    have htf : t * f ∈ Ideal.span (X0 ∪ G) := by
      rw [Ideal.span_union, hX0]
      have := Submodule.add_mem_sup hdiff (Ideal.mul_mem_left _ u ha)
      rwa [sub_add_cancel] at this
    have hu' : IsUnit (algebraMap _ (Localization.AtPrime Q) t) :=
      IsLocalization.map_units _ (⟨t, htQ⟩ : Q.primeCompl)
    refine (Ideal.unit_mul_mem_iff_mem _ hu').1 ?_
    rw [← map_mul, ← Ideal.map_span]
    exact Ideal.mem_map_of_mem _ htf

end Mod

section Main

/-- **The quotient of `P_Q` by the binomials is a regular local ring** (Steps 4b to 6 of the toric step, Volume 5, Lemma 4.3.12 of the handbook). Let `R` be a Noetherian local ring of dimension `d`, let `x_1, ..., x_d` generate the maximal ideal of `R`, let `c_i ∈ ℕ ^ d`, and let `Q` be a prime of `P = R[Y_1, ..., Y_d]` with `Q ∩ R = m` and `x_i - Y ^ (c_i) ∈ Q`. Then `P_Q / (x_i - Y ^ (c_i))` is a regular local ring. -/
theorem isRegularLocalRing_quotient_binomials {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {d : ℕ} (x : Fin d → R)
    (hx : Ideal.span (Set.range x) = maximalIdeal R) (hd : ringKrullDim R = d)
    (c : Fin d → Fin d →₀ ℕ) (Q : Ideal (MvPolynomial (Fin d) R)) [Q.IsPrime]
    (hQ : Q.comap C = maximalIdeal R) (hg : ∀ i, C (x i) - monomial (c i) 1 ∈ Q) :
    IsRegularLocalRing (Localization.AtPrime Q ⧸ Ideal.span (Set.range fun i =>
      algebraMap (MvPolynomial (Fin d) R) (Localization.AtPrime Q)
        (C (x i) - monomial (c i) 1))) := by
  classical
  have hmQ : (maximalIdeal R).map (C : R →+* MvPolynomial (Fin d) R) ≤ Q :=
    Ideal.map_le_iff_le_comap.2 hQ.ge
  have := toricPrimeMod_isPrime hmQ
  let _ : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
  have : IsRegularRing
      (MvPolynomial (Fin d) R ⧸ (maximalIdeal R).map (C : R →+* MvPolynomial (Fin d) R)) :=
    IsRegularRing.of_ringEquiv
      (MvPolynomial.quotientEquivQuotientMvPolynomial (σ := Fin d) (maximalIdeal R)).toRingEquiv
  have hF := (IsRegularLocalRing.iff_finrank_cotangentSpace _).1
    (inferInstance : IsRegularLocalRing (Localization.AtPrime (toricPrimeMod (maximalIdeal R) Q)))
  obtain ⟨G, hGfin, hGQ, hXG, hGspan, hGcard⟩ :=
    exists_generators_toricModMap (m := maximalIdeal R) (Q := Q) hmQ
  obtain ⟨h, hh⟩ : ∃ h : ℕ, Module.finrank
      (ResidueField (Localization.AtPrime (toricPrimeMod (maximalIdeal R) Q)))
      (CotangentSpace (Localization.AtPrime (toricPrimeMod (maximalIdeal R) Q))) = h := ⟨_, rfl⟩
  rw [hh] at hF hGcard
  -- the dimension of `P_Q`
  have : Q.LiesOver (maximalIdeal R) := ⟨by rw [Ideal.under, MvPolynomial.algebraMap_eq]; exact hQ.symm⟩
  have hgd := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal R) Q
  rw [MvPolynomial.algebraMap_eq] at hgd
  have hFdim : ringKrullDim (Localization.AtPrime (toricPrimeMod (maximalIdeal R) Q)) =
      ((toricPrimeMod (maximalIdeal R) Q).height : WithBot ℕ∞) :=
    IsLocalization.AtPrime.ringKrullDim_eq_height (toricPrimeMod (maximalIdeal R) Q)
      (Localization.AtPrime (toricPrimeMod (maximalIdeal R) Q))
  have hLdim : ringKrullDim (Localization.AtPrime Q) = (d : WithBot ℕ∞) + (h : WithBot ℕ∞) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q (Localization.AtPrime Q), hgd, WithBot.coe_add,
      IsLocalRing.maximalIdeal_height_eq_ringKrullDim, hd, hF, hFdim]
  -- the generators of the maximal ideal of `P_Q`
  have hX0 : Ideal.span (Set.range (C ∘ x)) =
      (maximalIdeal R).map (C : R →+* MvPolynomial (Fin d) R) := by
    rw [← hx, Ideal.map_span, ← Set.range_comp]
  have hmL := span_algebraMap_union_eq_maximalIdeal hmQ hX0 hGQ hGspan
  -- the quotient `D`
  obtain ⟨I, hI⟩ : ∃ I : Ideal (Localization.AtPrime Q), I = Ideal.span (Set.range fun i =>
      algebraMap (MvPolynomial (Fin d) R) (Localization.AtPrime Q)
        (C (x i) - monomial (c i) 1)) := ⟨_, rfl⟩
  rw [← hI]
  have hgm : I ≤ maximalIdeal (Localization.AtPrime Q) := by
    rw [hI, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q]
    exact hg i
  have : IsLocalRing (Localization.AtPrime Q ⧸ I) := isLocalRing_quotient_of_le_maximalIdeal hgm
  -- each `Y ^ (c_i)` is in the ideal that `G` generates
  have hmono : ∀ i, (monomial (c i) (1 : R) : MvPolynomial (Fin d) R) ∈ Ideal.span G := by
    intro i
    have hxQ : C (x i) ∈ Q := by
      rw [← Ideal.mem_comap, hQ, ← hx]
      exact Ideal.subset_span ⟨i, rfl⟩
    have hmQ' : (monomial (c i) (1 : R) : MvPolynomial (Fin d) R) ∈ Q := by
      have := Q.sub_mem hxQ (hg i)
      rwa [sub_sub_cancel] at this
    have hprod := hmQ'
    rw [monomial_eq, C_1, one_mul, Finsupp.prod] at hprod
    obtain ⟨j, hj, hjQ⟩ := Ideal.IsPrime.prod_mem_iff.1 hprod
    have hXj : X j ∈ Q := Ideal.IsPrime.mem_of_pow_mem ‹_› _ hjQ
    have hle : Finsupp.single j 1 ≤ c i := by
      rw [Finsupp.single_le_iff]
      exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hj)
    have heq : (monomial (c i) (1 : R) : MvPolynomial (Fin d) R) =
        X j * monomial (c i - Finsupp.single j 1) 1 := by
      rw [X, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le hle]
    rw [heq]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (hXG j hXj))
  -- the maximal ideal of `D`
  have hxD : ∀ i, Ideal.Quotient.mk I (algebraMap (MvPolynomial (Fin d) R) (Localization.AtPrime Q) (C (x i))) ∈
      Ideal.span ((Ideal.Quotient.mk I).comp
        (algebraMap (MvPolynomial (Fin d) R) (Localization.AtPrime Q)) '' G) := by
    intro i
    have h1 : Ideal.Quotient.mk I (algebraMap (MvPolynomial (Fin d) R) (Localization.AtPrime Q) (C (x i))) =
        Ideal.Quotient.mk I (algebraMap (MvPolynomial (Fin d) R) (Localization.AtPrime Q) (monomial (c i) 1)) := by
      rw [Ideal.Quotient.eq, ← map_sub, hI]
      exact Ideal.subset_span ⟨i, rfl⟩
    rw [h1, ← Ideal.map_span]
    exact Ideal.mem_map_of_mem ((Ideal.Quotient.mk I).comp
      (algebraMap (MvPolynomial (Fin d) R) (Localization.AtPrime Q))) (hmono i)
  have hmD : maximalIdeal (Localization.AtPrime Q ⧸ I) = Ideal.span ((Ideal.Quotient.mk I).comp
      (algebraMap (MvPolynomial (Fin d) R) (Localization.AtPrime Q)) '' G) := by
    rw [maximalIdeal_quotient_eq_map, ← hmL, Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      rcases hf with ⟨i, rfl⟩ | hf
      · exact hxD i
      · exact Ideal.subset_span ⟨f, hf, rfl⟩
    · apply Ideal.span_mono
      rintro _ ⟨f, hf, rfl⟩
      exact ⟨_, ⟨f, Or.inr hf, rfl⟩, rfl⟩
  have hspan : (maximalIdeal (Localization.AtPrime Q ⧸ I)).spanFinrank ≤ h := by
    rw [hmD]
    calc (Ideal.span ((Ideal.Quotient.mk I).comp
            (algebraMap (MvPolynomial (Fin d) R) (Localization.AtPrime Q)) '' G)).spanFinrank
        ≤ ((Ideal.Quotient.mk I).comp
            (algebraMap (MvPolynomial (Fin d) R) (Localization.AtPrime Q)) '' G).ncard :=
          Submodule.spanFinrank_span_le_ncard_of_finite (hGfin.image _)
      _ ≤ G.ncard := Set.ncard_image_le hGfin
      _ ≤ h := hGcard
  -- Krull's height theorem
  have hK : ringKrullDim (Localization.AtPrime Q) ≤
      ringKrullDim (Localization.AtPrime Q ⧸ I) + d := by
    have := ringKrullDim_le_ringKrullDim_quotient_add_card (Finset.univ.image fun i =>
      algebraMap (MvPolynomial (Fin d) R) (Localization.AtPrime Q)
        (C (x i) - monomial (c i) 1)) ?_
    · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← hI] at this
      refine this.trans (add_le_add le_rfl ?_)
      have hc : (Finset.univ.image fun i =>
          algebraMap (MvPolynomial (Fin d) R) (Localization.AtPrime Q)
            (C (x i) - monomial (c i) 1)).card ≤ d :=
        Finset.card_image_le.trans (by simp)
      exact_mod_cast hc
    · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, IsLocalRing.ringJacobson_eq_maximalIdeal,
        IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q]
      exact hg i
  have hdimD : (h : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime Q ⧸ I) := by
    have h1 := hLdim ▸ hK
    have h0 : (0 : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime Q ⧸ I) :=
      ringKrullDim_nonneg_of_nontrivial
    revert h0 h1
    generalize ringKrullDim (Localization.AtPrime Q ⧸ I) = D
    intro h1 h0
    induction D using WithBot.recBotCoe with
    | bot => exact absurd h0 (by simp)
    | coe n =>
      induction n using ENat.recTopCoe with
      | top => exact WithBot.coe_le_coe.2 le_top
      | coe k =>
        have : d + h ≤ k + d := by exact_mod_cast h1
        exact_mod_cast (by omega : h ≤ k)
  exact IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ (le_trans (by exact_mod_cast hspan) hdimD)

end Main

end Singularity.Algebra
