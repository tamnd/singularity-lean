/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet
import Singularity.Algebra.ExcellenceCores
import Singularity.Algebra.T6DimensionFormula

/-!
# Openness of the good locus of a log chart

This file proves the ring and topology facts behind the openness step in the proof of Appendix A.3.2 of Volume 10 of the handbook (`Singularity.KatoChartNear`) for schemes of finite type over a field of characteristic `p`. On the spectrum of a ring of finite type over a field, the bad set of each face of a log chart is constructible, and a constructible set that contains every generization of a point is a neighbourhood of that point (EGA IV 1.10.1).

## Main results

* `Singularity.mem_nhds_of_isConstructible_of_forall_specializes`: a constructible subset `E` of `Spec R` that contains every generization of `x` is a neighbourhood of `x`.
* `Singularity.isConstructible_image_regularLocus_inter_basicOpen`: for `A` of finite type over a field, an ideal `I` and `f ∈ A`, the primes `𝔭 ⊇ I` with `f ∉ 𝔭` and `(A / I)_𝔭` regular form a constructible set. This uses the J-2 property of `A / I`.
* `Singularity.mem_image_regularLocus_iff`: the membership condition of that set at a prime `𝔭 ⊇ I`.
* `Singularity.height_map_mk_le_of_le`, `Singularity.exists_mem_minimalPrimes_height_map_mk_eq`: for `I ⊆ 𝔭` in a Noetherian ring, the height of `𝔭 / I` is the largest height of `𝔭 / 𝔮` over the minimal primes `𝔮 ⊆ 𝔭` of `I`.
* `Singularity.isConstructible_setOf_height_eq_height_map_add`: for a domain `A` of finite type over a field, an ideal `I` and `r ∈ ℕ`, the primes `𝔭 ⊇ I` with `ht 𝔭 = ht (𝔭 / I) + r` form a constructible set. This uses the dimension formula `ht 𝔭 + dim A / 𝔭 = dim A`.
-/

namespace Singularity

open PrimeSpectrum Topology TopologicalSpace Singularity.Algebra

universe u

section Nhds

variable {R : Type u} [CommRing R]

/-- **EGA IV 1.10.1.** A constructible subset `E` of `Spec R` that contains every generization of a point `x` is a neighbourhood of `x`. The complement of `E` is the image of `Spec S` for a ring map `R → S`, so its closure is `V(ker)`; a point of `V(ker)` is a specialization of a point of the image. -/
theorem mem_nhds_of_isConstructible_of_forall_specializes {E : Set (PrimeSpectrum R)}
    (hE : IsConstructible E) (x : PrimeSpectrum R) (hx : ∀ y, y ⤳ x → y ∈ E) : E ∈ 𝓝 x := by
  obtain ⟨S, _, f, hf⟩ := exists_range_eq_of_isConstructible hE.compl
  rw [← mem_interior_iff_mem_nhds, ← compl_compl (interior E), ← closure_compl, ← hf,
    closure_range_comap, Set.mem_compl_iff]
  intro hxker
  rw [mem_zeroLocus, SetLike.coe_subset_coe, RingHom.ker_eq_comap_bot] at hxker
  obtain ⟨q, -, hq, hqle⟩ := x.asIdeal.exists_ideal_comap_le_prime ⊥ hxker
  have hmem : comap f ⟨q, hq⟩ ∈ Set.range (comap f) := ⟨_, rfl⟩
  rw [hf] at hmem
  exact hmem (hx _ ((le_iff_specializes _ _).1 hqle))

end Nhds

section Regular

variable {A : Type u} [CommRing A]

private lemma isRegularLocalRing_atPrime_of_eq {P Q : Ideal A} [P.IsPrime] [Q.IsPrime] (h : P = Q)
    [IsRegularLocalRing (Localization.AtPrime P)] :
    IsRegularLocalRing (Localization.AtPrime Q) := by
  subst h
  infer_instance

/-- A prime `𝔭 ⊇ I` lies in the image of the regular locus of `A / I` exactly when the local ring `(A / I)_𝔭` is regular. -/
theorem mem_image_regularLocus_iff {I : Ideal A} {𝔭 : PrimeSpectrum A} (h : I ≤ 𝔭.asIdeal)
    [(𝔭.asIdeal.map (Ideal.Quotient.mk I)).IsPrime] :
    𝔭 ∈ comap (Ideal.Quotient.mk I) '' Algebra.regularLocus (A ⧸ I) ↔
      IsRegularLocalRing (Localization.AtPrime (𝔭.asIdeal.map (Ideal.Quotient.mk I))) := by
  have hc : (𝔭.asIdeal.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = 𝔭.asIdeal := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.2 h]
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    have hQ' : (Q.asIdeal.comap (Ideal.Quotient.mk I)).map (Ideal.Quotient.mk I) = Q.asIdeal :=
      Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _
    have : IsRegularLocalRing (Localization.AtPrime Q.asIdeal) := hQ
    exact isRegularLocalRing_atPrime_of_eq hQ'.symm
  · intro hreg
    exact ⟨⟨_, ‹_›⟩, hreg, PrimeSpectrum.ext hc⟩

variable (k : Type u) [Field k] [Algebra k A] [Algebra.FiniteType k A]

include k

/-- For `A` of finite type over a field and an ideal `I`, the primes `𝔭 ⊇ I` of `A` with `(A / I)_𝔭` regular form a constructible set: the regular locus of `A / I` is open because `A / I` is J-2, and `Spec (A / I) → Spec A` is a closed embedding. -/
theorem isConstructible_image_regularLocus (I : Ideal A) :
    IsConstructible (comap (Ideal.Quotient.mk I) '' Algebra.regularLocus (A ⧸ I)) := by
  obtain ⟨hN, hJ2⟩ := isJ2_of_finiteType_field k (A ⧸ I)
  have hNA := (isJ2_of_finiteType_field k A).1
  have hemb := isClosedEmbedding_comap_of_surjective _ _ (Ideal.Quotient.mk_surjective (I := I))
  exact ((NoetherianSpace.isCompact _).isConstructible hJ2.isJ1).image_of_isClosedEmbedding hemb
    ((NoetherianSpace.isCompact _).isRetrocompact hemb.isClosed_range.isOpen_compl)

/-- For `A` of finite type over a field, an ideal `I` and `f ∈ A`, the primes `𝔭 ⊇ I` of `A` with `f ∉ 𝔭` and `(A / I)_𝔭` regular form a constructible set. -/
theorem isConstructible_image_regularLocus_inter_basicOpen (I : Ideal A) (f : A) :
    IsConstructible
      (comap (Ideal.Quotient.mk I) '' Algebra.regularLocus (A ⧸ I) ∩ basicOpen f) := by
  have hNA := (isJ2_of_finiteType_field k A).1
  exact (isConstructible_image_regularLocus k I).inter
    ((NoetherianSpace.isCompact _).isConstructible (basicOpen f).isOpen)

end Regular

section Height

variable {A : Type u} [CommRing A]

/-- For `I ⊆ 𝔭`, the height of `𝔭 / I` in `A / I` is the height of `𝔭` in the poset `V(I)`. -/
private lemma height_map_mk_eq_height (I : Ideal A) (P : PrimeSpectrum A) (h : I ≤ P.asIdeal) :
    (P.asIdeal.map (Ideal.Quotient.mk I)).height =
      Order.height (⟨P, show (I : Set A) ⊆ P.asIdeal from h⟩ : zeroLocus (I : Set A)) := by
  have hP : (P.asIdeal.map (Ideal.Quotient.mk I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  refine ((PrimeSpectrum.height_eq_orderHeight ⟨_, hP⟩).trans
    (Order.height_orderIso I.primeSpectrumQuotientOrderIsoZeroLocus ⟨_, hP⟩).symm).trans
    (congrArg _ (Subtype.ext (PrimeSpectrum.ext ?_)))
  change (P.asIdeal.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = P.asIdeal
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker, sup_eq_left.2 h]

/-- For ideals `I ⊆ 𝔮 ⊆ 𝔭` with `𝔮` and `𝔭` prime, `ht (𝔭 / 𝔮) ≤ ht (𝔭 / I)`. -/
theorem height_map_mk_le_of_le {I q P : Ideal A} [q.IsPrime] [P.IsPrime] (hIq : I ≤ q)
    (hqP : q ≤ P) :
    (P.map (Ideal.Quotient.mk q)).height ≤ (P.map (Ideal.Quotient.mk I)).height := by
  rw [height_map_mk_eq_height q ⟨P, ‹_›⟩ hqP,
    height_map_mk_eq_height I ⟨P, ‹_›⟩ (hIq.trans hqP)]
  exact Order.height_le_height_apply_of_strictMono
    (fun x : zeroLocus (q : Set A) =>
      (⟨x.1, (show (I : Set A) ⊆ q from hIq).trans x.2⟩ : zeroLocus (I : Set A)))
    (fun _ _ h => h) _

/-- In a Noetherian ring, for `I ⊆ 𝔭` with `𝔭` prime, some minimal prime `𝔮 ⊆ 𝔭` of `I` has `ht (𝔭 / I) = ht (𝔭 / 𝔮)`. Together with `height_map_mk_le_of_le`, the height of `𝔭 / I` is the largest height of `𝔭 / 𝔮` over the minimal primes `𝔮 ⊆ 𝔭` of `I`. -/
theorem exists_mem_minimalPrimes_height_map_mk_eq [IsNoetherianRing A] {I P : Ideal A} [P.IsPrime]
    (hIP : I ≤ P) :
    ∃ q ∈ I.minimalPrimes, q ≤ P ∧
      (P.map (Ideal.Quotient.mk I)).height = (P.map (Ideal.Quotient.mk q)).height := by
  have hP : (P.map (Ideal.Quotient.mk I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have hfin : (P.map (Ideal.Quotient.mk I)).height ≠ ⊤ := Ideal.height_ne_top_of_isPrime
  rw [height_map_mk_eq_height I ⟨P, ‹_›⟩ hIP] at hfin
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hfin
  obtain ⟨c, hlast, hlen⟩ := Order.exists_series_of_le_height _ hn.le
  obtain ⟨q, hq, hqle⟩ := Ideal.exists_minimalPrimes_le (show I ≤ c.head.1.asIdeal from c.head.2)
  have hmem : ∀ i, q ≤ (c i).1.asIdeal := fun i => hqle.trans (c.monotone (Fin.zero_le i))
  have hqP : q ≤ P := by
    have := hmem (Fin.last _)
    rwa [show c (Fin.last _) = c.last from rfl, hlast] at this
  have := hq.1.1
  refine ⟨q, hq, hqP, le_antisymm ?_ (height_map_mk_le_of_le hq.1.2 hqP)⟩
  let c' : LTSeries (zeroLocus (q : Set A)) :=
    { length := c.length
      toFun := fun i => ⟨(c i).1, show (q : Set A) ⊆ (c i).1.asIdeal from hmem i⟩
      step := fun i => c.step i }
  have hl : c'.last = ⟨⟨P, ‹_›⟩, show (q : Set A) ⊆ P from hqP⟩ := by
    apply Subtype.ext
    have := congrArg Subtype.val hlast
    exact this
  rw [height_map_mk_eq_height I ⟨P, ‹_›⟩ hIP, height_map_mk_eq_height q ⟨P, ‹_›⟩ hqP, ← hn,
    ← hl, ← hlen]
  exact Order.length_le_height_last (p := c')

end Height

private lemma natCast_height_iff {a b : ℕ∞} {c d e r : ℕ} (ha : (a : WithBot ℕ∞) + c = d)
    (hb : (b : WithBot ℕ∞) + c = e) :
    (a = b + r ↔ (d : WithBot ℕ∞) = e + r) ∧ (b + r ≤ a ↔ (e : WithBot ℕ∞) + r ≤ d) := by
  induction a using ENat.recTopCoe with
  | top =>
    have h : ((⊤ : ℕ∞) : WithBot ℕ∞) = ((d : ℕ∞) : WithBot ℕ∞) := by simpa using ha
    exact absurd (WithBot.coe_inj.1 h).symm (ENat.natCast_ne_top d)
  | coe a =>
    induction b using ENat.recTopCoe with
    | top =>
      have h : ((⊤ : ℕ∞) : WithBot ℕ∞) = ((e : ℕ∞) : WithBot ℕ∞) := by simpa using hb
      exact absurd (WithBot.coe_inj.1 h).symm (ENat.natCast_ne_top e)
    | coe b =>
      norm_cast at ha hb ⊢
      constructor <;> constructor <;> intro <;> omega

section Dimension

variable (k : Type u) [Field k] {A : Type u} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]

include k

/-- For primes `𝔮 ⊆ 𝔭` of `A` of finite type over a field, `ht (𝔭 / 𝔮) + dim A / 𝔭 = dim A / 𝔮`. -/
private lemma height_map_add_ringKrullDim (q P : Ideal A) [q.IsPrime] [P.IsPrime] (h : q ≤ P) :
    ((P.map (Ideal.Quotient.mk q)).height : WithBot ℕ∞) + ringKrullDim (A ⧸ P) =
      ringKrullDim (A ⧸ q) := by
  have hQ : (P.map (Ideal.Quotient.mk q)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  rw [← ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE h)]
  exact hasHeightDimFormula_of_finiteType k (A ⧸ q) _ hQ

/-- For primes `𝔮 ⊆ 𝔭` of a domain `A` of finite type over a field, `ht 𝔭 - ht (𝔭 / 𝔮)` is `dim A - dim A / 𝔮`, which does not depend on `𝔭`. -/
private lemma height_eq_iff [IsDomain A] (q P : Ideal A) [q.IsPrime] [P.IsPrime] (h : q ≤ P)
    (r : ℕ) :
    (P.height = (P.map (Ideal.Quotient.mk q)).height + r ↔
        ringKrullDim A = ringKrullDim (A ⧸ q) + r) ∧
      ((P.map (Ideal.Quotient.mk q)).height + r ≤ P.height ↔
        ringKrullDim (A ⧸ q) + r ≤ ringKrullDim A) := by
  have hA := hasHeightDimFormula_of_finiteType k A P inferInstance
  have hq := height_map_add_ringKrullDim k q P h
  obtain ⟨n, hn, -⟩ := exists_ringKrullDim_eq_and_trdeg_eq k (A ⧸ P)
  obtain ⟨d, hd, -⟩ := exists_ringKrullDim_eq_and_trdeg_eq k A
  obtain ⟨e, he, -⟩ := exists_ringKrullDim_eq_and_trdeg_eq k (A ⧸ q)
  rw [hn, hd] at hA
  rw [hn, he] at hq
  rw [hd, he]
  exact natCast_height_iff hA hq

/-- For a domain `A` of finite type over a field, an ideal `I` and `r ∈ ℕ`, the primes `𝔭 ⊇ I` with `ht 𝔭 = ht (𝔭 / I) + r` form a constructible set. By the dimension formula, `ht 𝔭 - ht (𝔭 / 𝔮) = dim A - dim A / 𝔮` for each minimal prime `𝔮 ⊆ 𝔭` of `I`, and `ht (𝔭 / I)` is the largest `ht (𝔭 / 𝔮)`; so the set is a Boolean combination of the finitely many closed sets `V(𝔮)`. -/
theorem isConstructible_setOf_height_eq_height_map_add [IsDomain A] (I : Ideal A) (r : ℕ) :
    IsConstructible {𝔭 : PrimeSpectrum A | I ≤ 𝔭.asIdeal ∧
      𝔭.asIdeal.height = (𝔭.asIdeal.map (Ideal.Quotient.mk I)).height + r} := by
  have hN := (isJ2_of_finiteType_field k A).1
  have hM := I.finite_minimalPrimes_of_isNoetherianRing A
  have hV : ∀ q : Ideal A, IsConstructible (zeroLocus (q : Set A)) := fun q =>
    ((NoetherianSpace.isCompact _).isConstructible (isClosed_zeroLocus _).isOpen_compl).of_compl
  have heq : {𝔭 : PrimeSpectrum A | I ≤ 𝔭.asIdeal ∧
      𝔭.asIdeal.height = (𝔭.asIdeal.map (Ideal.Quotient.mk I)).height + r} =
      (⋃ q ∈ {q ∈ I.minimalPrimes | ringKrullDim A = ringKrullDim (A ⧸ q) + r},
          zeroLocus (q : Set A)) ∩
        ⋂ q ∈ {q ∈ I.minimalPrimes | ¬ ringKrullDim (A ⧸ q) + r ≤ ringKrullDim A},
          (zeroLocus (q : Set A))ᶜ := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter,
      Set.mem_compl_iff, mem_zeroLocus, SetLike.coe_subset_coe, exists_prop]
    constructor
    · rintro ⟨hIP, hht⟩
      obtain ⟨q₀, hq₀, hq₀P, hq₀h⟩ := exists_mem_minimalPrimes_height_map_mk_eq hIP
      have := hq₀.1.1
      refine ⟨⟨q₀, ⟨hq₀, (height_eq_iff k q₀ P.asIdeal hq₀P r).1.1 (hq₀h ▸ hht)⟩, hq₀P⟩, ?_⟩
      rintro q ⟨hq, hdim⟩ hqP
      have := hq.1.1
      refine hdim ((height_eq_iff k q P.asIdeal hqP r).2.1 ?_)
      rw [hht]
      exact add_le_add_left (height_map_mk_le_of_le hq.1.2 hqP) _
    · rintro ⟨⟨q₁, ⟨hq₁, hdim₁⟩, hq₁P⟩, hM₂⟩
      have hIP : I ≤ P.asIdeal := hq₁.1.2.trans hq₁P
      obtain ⟨q₀, hq₀, hq₀P, hq₀h⟩ := exists_mem_minimalPrimes_height_map_mk_eq hIP
      have := hq₀.1.1
      have := hq₁.1.1
      have h₀ : ringKrullDim (A ⧸ q₀) + r ≤ ringKrullDim A :=
        not_not.1 fun h => hM₂ q₀ ⟨hq₀, h⟩ hq₀P
      refine ⟨hIP, le_antisymm ?_ ?_⟩
      · rw [(height_eq_iff k q₁ P.asIdeal hq₁P r).1.2 hdim₁]
        exact add_le_add_left (height_map_mk_le_of_le hq₁.1.2 hq₁P) _
      · rw [hq₀h]
        exact (height_eq_iff k q₀ P.asIdeal hq₀P r).2.2 h₀
  rw [heq]
  exact (IsConstructible.biUnion (hM.subset fun q hq => hq.1) fun q _ => hV q).inter
    (IsConstructible.biInter (hM.subset fun q hq => hq.1) fun q _ => (hV q).compl)

end Dimension

end Singularity
