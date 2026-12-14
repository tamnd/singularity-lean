/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.CohenMacaulayCatenary
import Singularity.Control.LogChartNear

/-!
# Openness of the good locus of a log chart over a quasi-excellent catenary domain

The openness step in the proof of Appendix A.3.2 of Volume 10 of the handbook
(`Singularity.KatoChartNear`) uses two facts about a domain `A` of finite type over a field: the
image in `Spec A` of the regular locus of each quotient `A / I` is constructible, by J-2, and the
primes `𝔭 ⊇ I` with `ht 𝔭 = ht (𝔭 / I) + r` form a constructible set, by the dimension formula
`ht 𝔭 + dim A / 𝔭 = dim A`. This file proves both for a quasi-excellent catenary domain, such as
an excellent domain, so that the good set of a log chart is constructible over such a ring.

The regular sets need only that `A / I` is quasi-excellent, hence J-1. For the height sets, the
dimension formula is replaced by the additivity of heights in a catenary Noetherian domain: for
primes `𝔮 ⊆ 𝔭`, `ht 𝔭 = ht 𝔮 + ht (𝔭 / 𝔮)` (`height_eq_height_add_height_map_of_isCatenary`). A
chain of primes ending at `𝔭` whose length is `ht 𝔭` is maximal and starts at `0`; prolonging such
a chain at `𝔮` by a covering prime and comparing it with a maximal chain at that prime shows that
the height goes up by `1` along each covering relation
(`height_eq_height_add_one_of_covBy_of_isCatenary`), so it goes up by the length along a maximal
chain from `𝔮` to `𝔭` in `V(𝔮)`.

## Main results

* `Singularity.LTSeries.covBy_of_length_eq_height`,
  `Singularity.LTSeries.isMin_head_of_length_eq_height`: a series of length `height x` ending
  at `x` is maximal and starts at a minimal element.
* `Singularity.height_eq_height_add_one_of_covBy_of_isCatenary`: in a catenary Noetherian domain,
  `ht 𝔭 = ht 𝔮 + 1` when `𝔭` covers `𝔮`.
* `Singularity.height_eq_height_add_height_map_of_isCatenary`: in a catenary Noetherian domain,
  `ht 𝔭 = ht 𝔮 + ht (𝔭 / 𝔮)` for primes `𝔮 ⊆ 𝔭`.
* `Singularity.isConstructible_image_regularLocus_inter_basicOpen_of_isQuasiExcellent`: the regular
  sets are constructible over a quasi-excellent ring.
* `Singularity.isConstructible_setOf_height_eq_height_map_add_of_isCatenary`: the height sets are
  constructible over a catenary Noetherian domain.
* `Singularity.Face.isConstructible_goodSet_of_isQuasiExcellent`,
  `Singularity.Face.goodSet_mem_nhds_of_isExcellent`: the good set of a multiplicative map is
  constructible over a quasi-excellent catenary domain, and a neighbourhood of every prime all of
  whose generizations are good over an excellent domain.
-/

namespace Singularity

open PrimeSpectrum Topology TopologicalSpace Singularity.Algebra

universe u

/-! ### Maximal series -/

/-- In a series of length `height x` ending at `x`, each step is a covering relation. -/
theorem LTSeries.covBy_of_length_eq_height {α : Type*} [Preorder α] {s : LTSeries α}
    (h : s.length = Order.height s.last) (i : Fin s.length) :
    s.toFun i.castSucc ⋖ s.toFun i.succ := by
  refine ⟨s.step i, fun z h1 h2 => ?_⟩
  have e1 := Order.height_eq_index_of_length_eq_height_last h i.castSucc
  have e2 := Order.height_eq_index_of_length_eq_height_last h i.succ
  have a1 := Order.height_add_one_le h1
  have a2 := Order.height_add_one_le h2
  have h3 := (add_le_add a1 (le_refl (1 : ℕ∞))).trans a2
  change Order.height (s i.castSucc) + 1 + 1 ≤ Order.height (s i.succ) at h3
  rw [e1, e2, Fin.val_castSucc, Fin.val_succ] at h3
  have h4 : ((i : ℕ) + 1 + 1 : ℕ) ≤ (i : ℕ) + 1 := by exact_mod_cast h3
  omega

/-- A series of length `height x` ending at `x` starts at a minimal element. -/
theorem LTSeries.isMin_head_of_length_eq_height {α : Type*} [Preorder α] {s : LTSeries α}
    (h : s.length = Order.height s.last) : IsMin s.head := by
  rw [← Order.height_eq_zero]
  exact (Order.height_eq_index_of_length_eq_height_last h 0).trans (by simp)

/-! ### Heights in a catenary domain -/

section Catenary

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsDomain A]

omit [IsNoetherianRing A] in
/-- In a domain, a minimal point of the spectrum is the prime `0`. -/
private lemma eq_bot_of_isMin {x : PrimeSpectrum A} (hx : IsMin x) : x = ⊥ :=
  le_antisymm (hx bot_le) bot_le

/-- **Heights go up by `1` along covering relations** in a catenary Noetherian domain. Let `𝔭`
cover `𝔮`. A maximal chain at `𝔮`, prolonged by `𝔭`, and a maximal chain at `𝔭` are maximal chains
from `0` to `𝔭`, so they have the same length. -/
theorem height_eq_height_add_one_of_covBy_of_isCatenary (hc : IsCatenary A)
    {p q : PrimeSpectrum A} (hpq : p ⋖ q) : q.asIdeal.height = p.asIdeal.height + 1 := by
  rw [PrimeSpectrum.height_eq_orderHeight, PrimeSpectrum.height_eq_orderHeight]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp
    ((PrimeSpectrum.height_eq_orderHeight p) ▸ Ideal.height_ne_top_of_isPrime (I := p.asIdeal))
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp
    ((PrimeSpectrum.height_eq_orderHeight q) ▸ Ideal.height_ne_top_of_isPrime (I := q.asIdeal))
  obtain ⟨t, htl, htn⟩ := Order.exists_series_of_le_height p (n := n) hn.le
  obtain ⟨u, hul, hum⟩ := Order.exists_series_of_le_height q (n := m) hm.le
  have ht : t.length = Order.height t.last := by rw [htl, htn, hn]
  have hu : u.length = Order.height u.last := by rw [hul, hum, hm]
  have hlt : t.last < q := htl ▸ hpq.lt
  have hcov : ∀ i : Fin (t.snoc q hlt).length,
      (t.snoc q hlt).toFun i.castSucc ⋖ (t.snoc q hlt).toFun i.succ := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      change t.snoc q hlt (Fin.castSucc (Fin.last t.length)) ⋖
        t.snoc q hlt (Fin.last (t.length + 1))
      rw [RelSeries.snoc_castSucc, RelSeries.last_snoc']
      rw [← htl] at hpq
      exact hpq
    | cast j =>
      convert LTSeries.covBy_of_length_eq_height ht j using 1
      · exact RelSeries.snoc_castSucc _ _ _ _
      · exact (congrArg (t.snoc q hlt).toFun (Fin.succ_castSucc j)).trans
          (RelSeries.snoc_castSucc _ _ _ _)
  have hlen := hc (t.snoc q hlt) u hcov (LTSeries.covBy_of_length_eq_height hu)
    (by rw [RelSeries.head_snoc, eq_bot_of_isMin (LTSeries.isMin_head_of_length_eq_height ht),
      eq_bot_of_isMin (LTSeries.isMin_head_of_length_eq_height hu)])
    (by rw [RelSeries.last_snoc, hul])
  change t.length + 1 = u.length at hlen
  rw [← hn, ← hm, ← htn, ← hum, ← hlen]
  norm_cast

/-- **Additivity of heights** in a catenary Noetherian domain: for primes `𝔮 ⊆ 𝔭`,
`ht 𝔭 = ht 𝔮 + ht (𝔭 / 𝔮)`. A chain of length `ht (𝔭 / 𝔮)` from `𝔮` to `𝔭` of maximal length is a
maximal chain, and the height goes up by `1` at each of its steps. -/
theorem height_eq_height_add_height_map_of_isCatenary (hc : IsCatenary A) {q P : Ideal A}
    [q.IsPrime] [P.IsPrime] (h : q ≤ P) :
    P.height = q.height + (P.map (Ideal.Quotient.mk q)).height := by
  have hP : (P.map (Ideal.Quotient.mk q)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have hfin : (P.map (Ideal.Quotient.mk q)).height ≠ ⊤ := Ideal.height_ne_top_of_isPrime
  rw [height_map_mk_eq_height q ⟨P, ‹_›⟩ h] at hfin ⊢
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
  obtain ⟨s, hsl, hsn⟩ := Order.exists_series_of_le_height _ (n := n) hn.le
  have hs : s.length = Order.height s.last := by rw [hsl, hsn, hn]
  have hle : (⟨⟨q, ‹_›⟩, show (q : Set A) ⊆ q from le_rfl⟩ : zeroLocus (q : Set A)) ≤ s.head :=
    s.head.2
  have hq : s.head = ⟨⟨q, ‹_›⟩, show (q : Set A) ⊆ q from le_rfl⟩ :=
    le_antisymm (LTSeries.isMin_head_of_length_eq_height hs hle) hle
  let s' := s.map Subtype.val (fun _ _ h => h)
  have hcov : ∀ i : Fin s'.length, s'.toFun i.castSucc ⋖ s'.toFun i.succ := fun i =>
    ⟨s'.step i, fun z h1 h2 => (LTSeries.covBy_of_length_eq_height hs i).2
      (c := ⟨z, show (q : Set A) ⊆ z.asIdeal from fun a ha =>
        (PrimeSpectrum.asIdeal_le_asIdeal _ _).2 h1.le ((s.toFun i.castSucc).2 ha)⟩) h1 h2⟩
  have key := LTSeries.height_last_of_covBy (fun p : PrimeSpectrum A => p.asIdeal.height)
    (fun _ _ hab => height_eq_height_add_one_of_covBy_of_isCatenary hc hab) s' hcov
  change (s.last.1).asIdeal.height = (s.head.1).asIdeal.height + s.length at key
  rw [hsl, hq, hsn, hn] at key
  exact key

end Catenary

/-! ### Constructible sets -/

section Constructible

variable {A : Type u} [CommRing A]

/-- For a quasi-excellent ring `A` and an ideal `I`, the primes `𝔭 ⊇ I` of `A` with `(A / I)_𝔭`
regular form a constructible set: `A / I` is quasi-excellent, so its regular locus is open. -/
theorem isConstructible_image_regularLocus_of_isQuasiExcellent (hA : IsQuasiExcellent A)
    (I : Ideal A) :
    IsConstructible (comap (Ideal.Quotient.mk I) '' Algebra.regularLocus (A ⧸ I)) := by
  have hNA := hA.isNoetherianRing
  have hQ := hA.quotient I
  have hN := hQ.isNoetherianRing
  have hemb := isClosedEmbedding_comap_of_surjective _ _ (Ideal.Quotient.mk_surjective (I := I))
  exact ((NoetherianSpace.isCompact _).isConstructible hQ.isJ1).image_of_isClosedEmbedding hemb
    ((NoetherianSpace.isCompact _).isRetrocompact hemb.isClosed_range.isOpen_compl)

/-- For a quasi-excellent ring `A`, an ideal `I` and `f ∈ A`, the primes `𝔭 ⊇ I` of `A` with
`f ∉ 𝔭` and `(A / I)_𝔭` regular form a constructible set. -/
theorem isConstructible_image_regularLocus_inter_basicOpen_of_isQuasiExcellent
    (hA : IsQuasiExcellent A) (I : Ideal A) (f : A) :
    IsConstructible
      (comap (Ideal.Quotient.mk I) '' Algebra.regularLocus (A ⧸ I) ∩ basicOpen f) := by
  have hNA := hA.isNoetherianRing
  exact (isConstructible_image_regularLocus_of_isQuasiExcellent hA I).inter
    ((NoetherianSpace.isCompact _).isConstructible (basicOpen f).isOpen)

variable [IsNoetherianRing A] [IsDomain A]

/-- For primes `𝔮 ⊆ 𝔭` of a catenary Noetherian domain, `ht 𝔭 - ht (𝔭 / 𝔮)` is `ht 𝔮`, which
does not depend on `𝔭`. -/
private lemma height_eq_iff_of_isCatenary (hc : IsCatenary A) (q P : Ideal A) [q.IsPrime]
    [P.IsPrime] (h : q ≤ P) (r : ℕ) :
    (P.height = (P.map (Ideal.Quotient.mk q)).height + r ↔ q.height = r) ∧
      ((P.map (Ideal.Quotient.mk q)).height + r ≤ P.height ↔ (r : ℕ∞) ≤ q.height) := by
  have hP : (P.map (Ideal.Quotient.mk q)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  rw [height_eq_height_add_height_map_of_isCatenary hc h]
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I := q))
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp
    (Ideal.height_ne_top_of_isPrime (I := P.map (Ideal.Quotient.mk q)))
  rw [← ha, ← hb]
  norm_cast
  constructor <;> constructor <;> intro <;> omega

/-- For a catenary Noetherian domain `A`, an ideal `I` and `r ∈ ℕ`, the primes `𝔭 ⊇ I` with
`ht 𝔭 = ht (𝔭 / I) + r` form a constructible set. Since `ht 𝔭 - ht (𝔭 / 𝔮) = ht 𝔮` for each
minimal prime `𝔮 ⊆ 𝔭` of `I`, and `ht (𝔭 / I)` is the largest `ht (𝔭 / 𝔮)`, the condition is that
the least height of a minimal prime of `I` inside `𝔭` is `r`. So the set is a Boolean combination
of the finitely many closed sets `V(𝔮)`. -/
theorem isConstructible_setOf_height_eq_height_map_add_of_isCatenary (hc : IsCatenary A)
    (I : Ideal A) (r : ℕ) :
    IsConstructible {𝔭 : PrimeSpectrum A | I ≤ 𝔭.asIdeal ∧
      𝔭.asIdeal.height = (𝔭.asIdeal.map (Ideal.Quotient.mk I)).height + r} := by
  have hM := I.finite_minimalPrimes_of_isNoetherianRing A
  have hV : ∀ q : Ideal A, IsConstructible (zeroLocus (q : Set A)) := fun q =>
    ((NoetherianSpace.isCompact _).isConstructible (isClosed_zeroLocus _).isOpen_compl).of_compl
  have heq : {𝔭 : PrimeSpectrum A | I ≤ 𝔭.asIdeal ∧
      𝔭.asIdeal.height = (𝔭.asIdeal.map (Ideal.Quotient.mk I)).height + r} =
      (⋃ q ∈ {q ∈ I.minimalPrimes | q.height = r}, zeroLocus (q : Set A)) ∩
        ⋂ q ∈ {q ∈ I.minimalPrimes | q.height < r}, (zeroLocus (q : Set A))ᶜ := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter,
      Set.mem_compl_iff, mem_zeroLocus, SetLike.coe_subset_coe, exists_prop]
    constructor
    · rintro ⟨hIP, hht⟩
      obtain ⟨q₀, hq₀, hq₀P, hq₀h⟩ := exists_mem_minimalPrimes_height_map_mk_eq hIP
      have := hq₀.1.1
      refine ⟨⟨q₀, ⟨hq₀, (height_eq_iff_of_isCatenary hc q₀ P.asIdeal hq₀P r).1.1
        (hq₀h ▸ hht)⟩, hq₀P⟩, ?_⟩
      rintro q ⟨hq, hlt⟩ hqP
      have := hq.1.1
      refine not_le_of_gt hlt ((height_eq_iff_of_isCatenary hc q P.asIdeal hqP r).2.1 ?_)
      rw [hht]
      exact add_le_add_left (height_map_mk_le_of_le hq.1.2 hqP) _
    · rintro ⟨⟨q₁, ⟨hq₁, hht₁⟩, hq₁P⟩, hM₂⟩
      have hIP : I ≤ P.asIdeal := hq₁.1.2.trans hq₁P
      obtain ⟨q₀, hq₀, hq₀P, hq₀h⟩ := exists_mem_minimalPrimes_height_map_mk_eq hIP
      have := hq₀.1.1
      have := hq₁.1.1
      have h₀ : (r : ℕ∞) ≤ q₀.height := not_lt.1 fun h => hM₂ q₀ ⟨hq₀, h⟩ hq₀P
      refine ⟨hIP, le_antisymm ?_ ?_⟩
      · rw [(height_eq_iff_of_isCatenary hc q₁ P.asIdeal hq₁P r).1.2 hht₁]
        exact add_le_add_left (height_map_mk_le_of_le hq₁.1.2 hq₁P) _
      · rw [hq₀h]
        exact (height_eq_iff_of_isCatenary hc q₀ P.asIdeal hq₀P r).2.2 h₀
  rw [heq]
  exact (IsConstructible.biUnion (hM.subset fun q hq => hq.1) fun q _ => hV q).inter
    (IsConstructible.biInter (hM.subset fun q hq => hq.1) fun q _ => (hV q).compl)

end Constructible

/-! ### The good set -/

namespace Face

variable {r : ℕ} {A : Type u} [CommRing A] [IsDomain A] {Q : AddSubmonoid (Fin r → ℤ)}
  {e : Q → A} (h0 : e 0 = 1) (hadd : ∀ a b, e (a + b) = e a * e b)
include h0 hadd

/-- **The good set is constructible** for a quasi-excellent catenary domain `A`: the regular sets
are constructible since the quotients of `A` are J-1, and the height sets since heights are
additive in `A`. -/
theorem isConstructible_goodSet_of_isQuasiExcellent (hA : IsQuasiExcellent A) (hc : IsCatenary A)
    (hQ : Q.FG) : IsConstructible (goodSet e) :=
  have := hA.isNoetherianRing
  isConstructible_goodSet_of_isConstructible h0 hadd hQ
    (isConstructible_image_regularLocus_inter_basicOpen_of_isQuasiExcellent hA)
    (isConstructible_setOf_height_eq_height_map_add_of_isCatenary hc)

/-- **The good set is a neighbourhood** of every prime all of whose generizations are good, for an
excellent domain. -/
theorem goodSet_mem_nhds_of_isExcellent (hA : IsExcellent A) (hQ : Q.FG) (x : PrimeSpectrum A)
    (hx : ∀ y : PrimeSpectrum A, y.asIdeal ≤ x.asIdeal → y ∈ goodSet e) : goodSet e ∈ 𝓝 x :=
  mem_nhds_of_isConstructible_of_forall_specializes
    (isConstructible_goodSet_of_isQuasiExcellent h0 hadd hA.isQuasiExcellent
      hA.isUniversallyCatenary.isCatenary hQ) x
    fun y hy => hx y ((le_iff_specializes y x).2 hy)

end Face

end Singularity
