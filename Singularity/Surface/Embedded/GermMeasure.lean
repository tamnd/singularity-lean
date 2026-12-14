/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Embedded.StalkSNC
import Singularity.Surface.Embedded.BranchDeltaChart
import Singularity.Surface.Embedded.CurveOnSurface
import Singularity.Algebra.HilbertSamuelDegree

/-!
# The invariant `μ` of a curve germ on a regular surface

Handbook: Volume 4, Theorem 3.1.8, Steps 3 and 4, used in Volume 10, Appendix A.7.2(a).

Let `R` be a regular local ring of dimension `2` and `J` the ideal of a reduced curve germ. A germ of `J` is a `SurfaceGerm` `G` with a ring isomorphism `e` from its local ring to `R` such that `J` is the radical of the ideal of the total transform `e(∏ aᵢ^eᵢ)`. The invariant `μ(R, J)` is the least `μ(G)` over the germs of `J`, and `∞` if `J` has no germ (`germMeasure`). It depends on `R` and `J` up to isomorphism only.

Let `B = R[𝔪/g]` be a chart of the blowup of `R` at `𝔪`, let `Q` be a prime of `B` over `𝔪` and let `S` be the local ring of `B` at `Q`, of dimension `2`. The total transform of `J` at `S` is the radical of `JS`.

* If `J` has a germ, then `μ(S, √(JS)) ≤ μ(R, J)`, strictly when `J` is not snc. Indeed `g ∉ 𝔪²`, since otherwise `1/g ∈ B` and `g` would be a unit of `B` in `Q`, so `𝔪 = (g, h)`. Since `dim S = 2`, `Q` is maximal. Then `S` is the local ring of the blowup germ of a germ `G` of `J` at `Q` (`Singularity.Algebra.SurfaceGerm.blowup`), and `μ` goes down (`Singularity.Algebra.SurfaceGerm.measure_blowup_lt`).
* If `J = 𝔪`, an isolated point of the curve, then `J` has no germ, by the principal ideal theorem, and `√(JS) = √(gS)` has a germ, the exceptional curve.

A curve germ whose branches are regular has a germ: each branch is `(f)` with `f ∈ 𝔪 \ 𝔪²`, and the germ has these components with multiplicity `1`. Two distinct branches have finite contact, since `R` is factorial.

## Main results

* `Singularity.Algebra.contactLength_map`, `Singularity.Algebra.SurfaceGerm.map`: the transport of a germ along a ring isomorphism.
* `Singularity.Algebra.SurfaceGerm.isSncAt_radical_total`: the reduced curve of a germ with simple normal crossings is snc.
* `Singularity.Algebra.germMeasure`: the invariant `μ(R, J)`, and `Singularity.Algebra.germMeasure_map` for its invariance.
* `Singularity.Algebra.germMeasure_ne_top`: a curve germ whose branches are regular has a germ.
* `Singularity.Algebra.germMeasure_lt`: `μ` goes down at each point of the exceptional curve where the local ring has dimension `2`.

## References

* [CJS20] V. Cossart, U. Jannsen, S. Saito, *Desingularization: invariants and strategy*, Lecture Notes in Mathematics 2270, Springer, 2020, Theorem 0.3.
* [Kol07] J. Kollár, *Lectures on Resolution of Singularities*, Annals of Mathematics Studies 166, Princeton University Press, 2007, Chapter 1.
-/

universe u

open IsLocalRing Ideal

namespace Singularity.Algebra

/-! ### Transport along a ring isomorphism -/

section Transport

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The length of `A/I` does not grow under a ring isomorphism. -/
theorem length_quotient_map_le (e : A ≃+* B) (I : Ideal A) :
    Module.length B (B ⧸ I.map e) ≤ Module.length A (A ⧸ I) := by
  let q : A ⧸ I →+* B ⧸ I.map e := Ideal.quotientMap (I.map e) (e : A →+* B) le_comap_map
  let π : A ⧸ I →ₛₗ[(e : A →+* B)] B ⧸ I.map e :=
    { toFun := q
      map_add' := map_add q
      map_smul' := fun r m => by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        rfl }
  refine length_le_length_of_forall_isUnit_smul π fun m => ⟨1, isUnit_one, ?_⟩
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective m
  refine ⟨Ideal.Quotient.mk I (e.symm b), ?_⟩
  rw [one_smul]
  exact congrArg (Ideal.Quotient.mk _) (e.apply_symm_apply b)

/-- The length of `A/I` is invariant under a ring isomorphism. -/
theorem length_quotient_map_ringEquiv (e : A ≃+* B) (I : Ideal A) :
    Module.length B (B ⧸ I.map e) = Module.length A (A ⧸ I) := by
  refine le_antisymm (length_quotient_map_le e I) ?_
  have h := length_quotient_map_le e.symm (I.map e)
  rwa [Ideal.map_symm, Ideal.comap_map_of_bijective _ e.bijective] at h

/-- The contact of two elements is invariant under a ring isomorphism. -/
theorem contactLength_map (e : A ≃+* B) (a b : A) :
    contactLength (e a) (e b) = contactLength a b := by
  unfold contactLength
  have h : (span {e a} ⊔ span {e b} : Ideal B) = (span {a} ⊔ span {b}).map e := by
    rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton]
  rw [h, length_quotient_map_ringEquiv]

theorem mem_map_ringEquiv_iff (e : A ≃+* B) {I : Ideal A} {a : A} : e a ∈ I.map e ↔ a ∈ I :=
  apply_mem_of_equiv_iff

theorem map_symm_map_ringEquiv (e : A ≃+* B) (I : Ideal A) : (I.map e).map e.symm = I := by
  ext x
  rw [map_symm, mem_comap, apply_mem_of_equiv_iff]

theorem map_radical_ringEquiv (e : A ≃+* B) (I : Ideal A) : I.radical.map e = (I.map e).radical := by
  rw [← comap_symm, ← comap_symm, comap_radical]

theorem map_span_singleton_ringEquiv (e : A ≃+* B) (a : A) : (span {a}).map e = span {e a} := by
  rw [map_span, Set.image_singleton]

theorem map_maximalIdeal_ringEquiv [IsLocalRing A] [IsLocalRing B] (e : A ≃+* B) :
    (maximalIdeal A).map e = maximalIdeal B := by
  ext b
  rw [← comap_symm, mem_comap, mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff,
    mem_nonunits_iff, isUnit_map_iff]

theorem mem_maximalIdeal_map_iff [IsLocalRing A] [IsLocalRing B] (e : A ≃+* B) {a : A} :
    e a ∈ maximalIdeal B ↔ a ∈ maximalIdeal A := by
  rw [← map_maximalIdeal_ringEquiv e, mem_map_ringEquiv_iff]

theorem mem_maximalIdeal_sq_map_iff [IsLocalRing A] [IsLocalRing B] (e : A ≃+* B) {a : A} :
    e a ∈ maximalIdeal B ^ 2 ↔ a ∈ maximalIdeal A ^ 2 := by
  rw [← map_maximalIdeal_ringEquiv e, ← Ideal.map_pow, mem_map_ringEquiv_iff]

/-- The map on lists of components given by a ring isomorphism. -/
def compsMap (e : A ≃+* B) (l : List (A × ℕ)) : List (B × ℕ) :=
  l.map fun p => (e p.1, p.2)

theorem compsMap_symm (e : A ≃+* B) (l : List (A × ℕ)) : compsMap e.symm (compsMap e l) = l := by
  simp only [compsMap, List.map_map, Function.comp_def, RingEquiv.symm_apply_apply, List.map_id']

theorem compsProd_compsMap (e : A ≃+* B) (l : List (A × ℕ)) :
    compsProd (compsMap e l) = e (compsProd l) := by
  simp only [compsProd, compsMap, List.map_map, Function.comp_def, map_list_prod, map_pow]

theorem contactExcess_compsMap (e : A ≃+* B) (l : List (A × ℕ)) :
    contactExcess (compsMap e l) = contactExcess l := by
  unfold contactExcess compsMap
  rw [pairSum_map]
  congr 1
  funext p q
  unfold contactWeight
  rw [contactLength_map]

theorem isSNCList_compsMap [IsLocalRing A] [IsLocalRing B] (e : A ≃+* B) {l : List (A × ℕ)}
    (h : IsSNCList l) : IsSNCList (compsMap e l) := by
  rcases h with h | ⟨p, q, rfl, hm⟩
  · left
    rwa [compsMap, List.length_map]
  · right
    refine ⟨(e p.1, p.2), (e q.1, q.2), rfl, ?_⟩
    rw [← map_maximalIdeal_ringEquiv e, hm, Ideal.map_span, Set.image_pair]

theorem isSNCList_compsMap_iff [IsLocalRing A] [IsLocalRing B] (e : A ≃+* B)
    {l : List (A × ℕ)} : IsSNCList (compsMap e l) ↔ IsSNCList l := by
  refine ⟨fun h => ?_, isSNCList_compsMap e⟩
  have h' := isSNCList_compsMap e.symm h
  rwa [compsMap_symm] at h'

end Transport

namespace SurfaceGerm

variable (G : SurfaceGerm.{u})

/-- The germ `G` transported along a ring isomorphism `e` from its local ring to `R`. -/
noncomputable def map {R : Type u} [CommRing R] [IsRegularLocalRing R] (e : G.carrier ≃+* R) :
    SurfaceGerm.{u} where
  carrier := R
  ringKrullDim_eq := (ringKrullDim_eq_of_ringEquiv e.symm).trans G.ringKrullDim_eq
  comps := compsMap e G.comps
  mem_maximalIdeal := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (mem_maximalIdeal_map_iff e).mpr (G.mem_maximalIdeal q hq)
  notMem_maximalIdeal_sq := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact fun h => G.notMem_maximalIdeal_sq q hq ((mem_maximalIdeal_sq_map_iff e).mp h)
  pairwise_ne_top := by
    unfold compsMap
    rw [List.pairwise_map]
    refine G.pairwise_ne_top.imp fun {p q} h => ?_
    rwa [contactLength_map]

variable {R : Type u} [CommRing R] [IsRegularLocalRing R] (e : G.carrier ≃+* R)

theorem map_total : (G.map e).total = e G.total :=
  compsProd_compsMap e G.comps

theorem isSNC_map_iff : (G.map e).IsSNC ↔ G.IsSNC :=
  isSNCList_compsMap_iff e

theorem measure_map : (G.map e).measure = G.measure := by
  by_cases h : G.IsSNC
  · rw [measure_of_isSNC h, measure_of_isSNC ((G.isSNC_map_iff e).mpr h)]
  · rw [measure_of_not_isSNC h, measure_of_not_isSNC (mt (G.isSNC_map_iff e).mp h)]
    exact congrArg (· + 1) (contactExcess_compsMap e G.comps)

end SurfaceGerm

/-! ### The reduced curve of a germ with simple normal crossings -/

section SNC

variable {R : Type*} [CommRing R] [IsRegularLocalRing R]

omit [IsRegularLocalRing R] in
theorem radical_span_singleton_pow [IsLocalRing R] {a : R} (ha : (span {a}).IsPrime) (e : ℕ) :
    (span {a ^ e}).radical = if e = 0 then ⊤ else span {a} := by
  split_ifs with he
  · rw [he, pow_zero, span_singleton_one, radical_top]
  · rw [← Ideal.span_singleton_pow, Ideal.radical_pow _ he, ha.radical]

theorem isPrime_span_of_notMem_sq {a : R} (ha : a ∈ maximalIdeal R)
    (ha2 : a ∉ maximalIdeal R ^ 2) : (span {a}).IsPrime := by
  have := (quotient_span_singleton ha ha2).1
  have := isDomain_of_isRegularLocalRing (R ⧸ span {a})
  exact (Ideal.Quotient.isDomain_iff_prime _).mp this

/-- In a regular local ring of dimension `2` with `𝔪 = (a, b)`, the element `b` is not a multiple of `a`. -/
theorem notMem_span_of_span_pair (hd : ringKrullDim R = 2) {a b : R}
    (hm : maximalIdeal R = span {a, b}) : b ∉ span {a} := by
  intro hb
  have hle : maximalIdeal R ≤ span {a} := by
    rw [hm, span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨mem_span_singleton_self a, hb⟩
  have heq : maximalIdeal R = span {a} :=
    le_antisymm hle ((span_singleton_le_iff_mem _).mpr (mem_maximalIdeal_of_span_pair_left hm))
  have h1 : (maximalIdeal R).spanFinrank ≤ 1 := by
    rw [heq]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton a)).trans_eq
      (Set.ncard_singleton a)
  have h2 : (maximalIdeal R).spanFinrank = 2 := by
    have := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
    rw [hd] at this
    exact_mod_cast this
  omega

/-- In a regular local ring of dimension `2` with `𝔪 = (a, b)`, the radical of `(a^e b^f)` is snc. -/
theorem isSncAt_radical_span_pow_mul_pow (hd : ringKrullDim R = 2) {a b : R}
    (hm : maximalIdeal R = span {a, b}) (e f : ℕ) : IsSncAt (span {a ^ e * b ^ f}).radical := by
  classical
  have hm' : maximalIdeal R = span {b, a} := by rw [hm, Set.pair_comm]
  have ha := isPrime_span_of_notMem_sq (mem_maximalIdeal_of_span_pair_left hm)
    (notMem_maximalIdeal_sq_of_span_pair_left hd hm)
  have hb := isPrime_span_of_notMem_sq (mem_maximalIdeal_of_span_pair_left hm')
    (notMem_maximalIdeal_sq_of_span_pair_left hd hm')
  have hba := notMem_span_of_span_pair hd hm
  have hab := notMem_span_of_span_pair hd hm'
  have hne : a ≠ b := fun h => hba (h ▸ mem_span_singleton_self a)
  have hs : IsRegularSystemOfParameters ({a, b} : Finset R) := by
    refine ⟨by rw [Finset.coe_pair, hm], ?_⟩
    rw [Finset.card_pair hne, hd]
    rfl
  have hinf : span {a} ⊓ span {b} = span {a * b} := by
    refine le_antisymm (fun x hx => ?_) (le_inf ?_ ?_)
    · obtain ⟨c, rfl⟩ := mem_span_singleton'.mp hx.1
      have hc : c ∈ span {b} := (hb.mem_or_mem hx.2).resolve_right hab
      obtain ⟨d, rfl⟩ := mem_span_singleton'.mp hc
      exact mem_span_singleton'.mpr ⟨d, by ring⟩
    · exact (span_singleton_le_iff_mem _).mpr (mem_span_singleton'.mpr ⟨b, mul_comm b a⟩)
    · exact (span_singleton_le_iff_mem _).mpr (mem_span_singleton'.mpr ⟨a, rfl⟩)
  rw [← Ideal.span_singleton_mul_span_singleton, Ideal.radical_mul, radical_span_singleton_pow ha,
    radical_span_singleton_pow hb]
  split_ifs with he hf hf
  · rw [inf_top_eq]
    exact isSncAt_top
  · exact ⟨{a, b}, hs, {b}, by simp, by rw [top_inf_eq, Finset.prod_singleton]⟩
  · exact ⟨{a, b}, hs, {a}, by simp, by rw [inf_top_eq, Finset.prod_singleton]⟩
  · exact ⟨{a, b}, hs, {a, b}, subset_rfl, by rw [Finset.prod_pair hne, hinf]⟩

/-- In a regular local ring of dimension `2`, an element of `𝔪 \ 𝔪²` is part of a regular system of parameters `𝔪 = (a, b)`. -/
theorem exists_span_pair_of_notMem_sq (hd : ringKrullDim R = 2) {a : R}
    (ha : a ∈ maximalIdeal R) (ha2 : a ∉ maximalIdeal R ^ 2) :
    ∃ b : R, maximalIdeal R = span {a, b} := by
  obtain ⟨d, y, hdy, hg⟩ := exists_fin_cons_span_eq_maximalIdeal ha ha2
  have hd1 : d = 1 := by
    rw [hd] at hdy
    have : ((d + 1 : ℕ) : WithBot ℕ∞) = ((1 + 1 : ℕ) : WithBot ℕ∞) := by rw [← hdy]; rfl
    have := Nat.cast_injective this
    omega
  subst hd1
  refine ⟨y 0, ?_⟩
  rw [hg, ← span_range_fin_cons_eq_pair]
  congr 3
  funext i
  exact (Fin.fin_one_eq_zero i) ▸ rfl

end SNC

namespace SurfaceGerm

variable (G : SurfaceGerm.{u})

/-- **The reduced curve of a germ with simple normal crossings is snc.** If `G` has simple normal crossings, then the radical of the ideal of its total transform is snc. -/
theorem isSncAt_radical_total (h : G.IsSNC) : IsSncAt (span {G.total}).radical := by
  rcases G.total_eq_of_isSNC h with h1 | ⟨a, e, ha, ha2, he⟩ | ⟨a, b, e, f, hm, he⟩
  · obtain ⟨a, b, hm⟩ := exists_span_pair_eq_maximalIdeal G.ringKrullDim_eq
    have := isSncAt_radical_span_pow_mul_pow G.ringKrullDim_eq hm 0 0
    rwa [pow_zero, pow_zero, mul_one, ← h1] at this
  · obtain ⟨b, hm⟩ := exists_span_pair_of_notMem_sq G.ringKrullDim_eq ha ha2
    have := isSncAt_radical_span_pow_mul_pow G.ringKrullDim_eq hm e 0
    rwa [pow_zero, mul_one, ← he] at this
  · have := isSncAt_radical_span_pow_mul_pow G.ringKrullDim_eq hm e f
    rwa [← he] at this

/-- `G` is a germ of the curve `J` on `R`: there is a ring isomorphism `e` from the local ring of `G` to `R` such that `J` is the radical of the ideal of the total transform `e(∏ aᵢ^eᵢ)`. -/
def IsGermOf (R : Type u) [CommRing R] (J : Ideal R) : Prop :=
  ∃ e : G.carrier ≃+* R, J = (span {e G.total}).radical

theorem not_isSNC_of_isGermOf {R : Type u} [CommRing R] [IsLocalRing R] {J : Ideal R}
    (hG : G.IsGermOf R J) (hJ : ¬IsSncAt J) : ¬G.IsSNC := by
  intro h
  obtain ⟨e, rfl⟩ := hG
  apply hJ
  have h' := (G.isSncAt_radical_total h).map_ringEquiv e
  rwa [map_radical_ringEquiv, map_span_singleton_ringEquiv] at h'

theorem isGermOf_map_iff {R T : Type u} [CommRing R] [CommRing T] (e : R ≃+* T) {J : Ideal R} :
    G.IsGermOf T (J.map e) ↔ G.IsGermOf R J := by
  constructor
  · rintro ⟨e', he'⟩
    refine ⟨e'.trans e.symm, ?_⟩
    have h : (J.map e).map e.symm = (span {e' G.total}).radical.map e.symm := by rw [he']
    rwa [map_symm_map_ringEquiv, map_radical_ringEquiv, map_span_singleton_ringEquiv] at h
  · rintro ⟨e', rfl⟩
    refine ⟨e'.trans e, ?_⟩
    rw [map_radical_ringEquiv, map_span_singleton_ringEquiv]
    rfl

end SurfaceGerm

/-! ### The invariant `μ` -/

/-- **The invariant `μ` of a curve germ** (Volume 4, Theorem 3.1.8, Steps 3 and 4 of the proof, in the handbook). The least `μ(G)` over the germs `G` of `J` on `R`, and `∞` if `J` has no germ. -/
noncomputable def germMeasure (R : Type u) [CommRing R] (J : Ideal R) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ G : SurfaceGerm.{u}, G.IsGermOf R J ∧ (G.measure : ℕ∞) = n}

section Measure

variable {R : Type u} [CommRing R]

theorem germMeasure_le {G : SurfaceGerm.{u}} {J : Ideal R} (hG : G.IsGermOf R J) :
    germMeasure R J ≤ G.measure :=
  sInf_le ⟨G, hG, rfl⟩

theorem exists_isGermOf_of_germMeasure_ne_top {J : Ideal R} (h : germMeasure R J ≠ ⊤) :
    ∃ G : SurfaceGerm.{u}, G.IsGermOf R J ∧ (G.measure : ℕ∞) = germMeasure R J := by
  have hne : {n : ℕ∞ | ∃ G : SurfaceGerm.{u}, G.IsGermOf R J ∧ (G.measure : ℕ∞) = n}.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    exact h (by rw [germMeasure, hne, sInf_empty])
  exact csInf_mem hne

/-- The invariant `μ` depends on `R` and `J` up to isomorphism only. -/
theorem germMeasure_map {T : Type u} [CommRing T] (e : R ≃+* T) (J : Ideal R) :
    germMeasure T (J.map e) = germMeasure R J := by
  unfold germMeasure
  congr 1
  ext n
  exact exists_congr fun G => and_congr_left' (G.isGermOf_map_iff e)

end Measure

/-! ### Curve germs with regular branches -/

section Branches

variable {R : Type u} [CommRing R] [IsRegularLocalRing R]

/-- Two elements whose ideal has radical `𝔪` have finite contact. -/
theorem contactLength_ne_top_of_le_radical {a b : R}
    (h : maximalIdeal R ≤ (span {a, b}).radical) : contactLength a b ≠ ⊤ := by
  obtain ⟨k, hk⟩ := exists_pow_le_of_le_radical_of_fg_radical h
    (IsNoetherian.noetherian (span {a, b}).radical)
  have hab : (span {a} ⊔ span {b} : Ideal R) = span {a, b} := by
    rw [Set.insert_eq, Ideal.span_union]
  unfold contactLength
  rw [hab, ← sup_eq_left.mpr hk]
  exact length_quotient_sup_pow_ne_top (maximalIdeal R) (span {a, b}) k

/-- **A curve germ with regular branches has a germ.** Let `R` be a regular local ring of dimension `2` and `J` a radical ideal each of whose minimal primes is `(f)` with `f ∈ 𝔪 \ 𝔪²`. Then `J` has a germ: the components `f` of the minimal primes, with multiplicity `1`. -/
theorem germMeasure_ne_top (hd : ringKrullDim R = 2) {J : Ideal R} (hJ : J.IsRadical)
    (hP : ∀ P ∈ J.minimalPrimes,
      ∃ f ∈ maximalIdeal R, f ∉ maximalIdeal R ^ 2 ∧ P = span {f}) :
    germMeasure R J ≠ ⊤ := by
  classical
  have := isDomain_of_isRegularLocalRing R
  have := uniqueFactorizationMonoid_of_ringKrullDim_eq_two (S := R) hd
  choose! f hfm hf2 hfP using hP
  set T := (Ideal.finite_minimalPrimes_of_isNoetherianRing R J).toFinset with hT
  have hTm : ∀ {P}, P ∈ T ↔ P ∈ J.minimalPrimes := by
    intro P
    rw [hT, Set.Finite.mem_toFinset]
  have hprime : ∀ P ∈ T, Prime (f P) := by
    intro P hP
    have h0 : f P ≠ 0 := by
      intro h
      apply hf2 P (hTm.mp hP)
      rw [h]
      exact zero_mem _
    have hPp : P.IsPrime := (hTm.mp hP).1.1
    rw [hfP P (hTm.mp hP)] at hPp
    exact (Ideal.span_singleton_prime h0).mp hPp
  have hrel : ∀ P ∈ T, ∀ P' ∈ T, P ≠ P' → IsRelPrime (f P) (f P') := by
    intro P hP P' hP' hne
    refine (hprime P hP).irreducible.isRelPrime_iff_not_dvd.mpr fun hdvd => hne ?_
    have hle : P' ≤ P := by
      rw [hfP P (hTm.mp hP), hfP P' (hTm.mp hP')]
      exact (span_singleton_le_span_singleton).mpr hdvd
    exact ((hTm.mp hP).2 ⟨(hTm.mp hP').1.1, (hTm.mp hP').1.2⟩ hle).antisymm hle
  let G : SurfaceGerm.{u} :=
    { carrier := R
      ringKrullDim_eq := hd
      comps := T.toList.map fun P => (f P, 1)
      mem_maximalIdeal := by
        intro p hp
        obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hp
        exact hfm P (hTm.mp (Finset.mem_toList.mp hP))
      notMem_maximalIdeal_sq := by
        intro p hp
        obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hp
        exact hf2 P (hTm.mp (Finset.mem_toList.mp hP))
      pairwise_ne_top := by
        rw [List.pairwise_map]
        refine (Finset.nodup_toList T).imp_of_mem fun {P P'} hP hP' hne => ?_
        have hP := Finset.mem_toList.mp hP
        have hP' := Finset.mem_toList.mp hP'
        refine contactLength_ne_top_of_le_radical (maximalIdeal_le_radical_span_pair hd
          (hrel P hP P' hP' hne) (hprime P' hP').ne_zero) }
  have htotal : G.total = ∏ P ∈ T, f P := by
    change compsProd (T.toList.map fun P => (f P, 1)) = _
    simp only [compsProd, List.map_map, Function.comp_def, pow_one, Finset.prod_map_toList]
  refine ne_top_of_le_ne_top (ENat.natCast_ne_top G.measure) (germMeasure_le ⟨RingEquiv.refl R, ?_⟩)
  change J = (span {G.total}).radical
  rw [htotal]
  refine le_antisymm ?_ ?_
  · intro x hx
    refine le_radical (mem_span_singleton.mpr (Finset.prod_dvd_of_isRelPrime ?_ ?_))
    · intro P hP P' hP' hne
      exact hrel P hP P' hP' hne
    · intro P hP
      have hx : x ∈ span {f P} := hfP P (hTm.mp hP) ▸ (hTm.mp hP).1.2 hx
      exact mem_span_singleton.mp hx
  · have hJ' : sInf J.minimalPrimes = J := by rw [Ideal.sInf_minimalPrimes, hJ.radical]
    refine le_trans (le_sInf fun P hP => ?_) hJ'.le
    refine (hP.1.1.radical_le_iff).mpr ((span_singleton_le_iff_mem _).mpr ?_)
    have hPT : P ∈ T := hTm.mpr hP
    rw [hfP P hP]
    exact mem_span_singleton.mpr (Finset.dvd_prod_of_mem f hPT)

/-- A branch with delta invariant `0` of a curve on a regular local ring of dimension `2` is `(f)` with `f ∈ 𝔪 \ 𝔪²`. -/
theorem exists_eq_span_of_branchDelta_eq_zero (hd : ringKrullDim R = 2) {P : Ideal R} [P.IsPrime]
    (hPm : P ≠ maximalIdeal R) (hP0 : P ≠ ⊥)
    (h : branchDelta (R ⧸ P) (FractionRing (R ⧸ P)) = 0) :
    ∃ f ∈ maximalIdeal R, f ∉ maximalIdeal R ^ 2 ∧ P = span {f} := by
  have := isDomain_of_isRegularLocalRing R
  have := krullDimLE_one_quotient hd hP0
  have := isLocalRing_quotient_of_le_maximalIdeal (le_maximalIdeal (IsPrime.ne_top ‹_›))
  have hF : ¬IsField (R ⧸ P) := by
    rw [← Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    exact fun hmax => hPm (eq_maximalIdeal hmax)
  have hdvr := (branchDelta_eq_zero_iff_isDiscreteValuationRing (R ⧸ P) _ hF).mp h
  have h1 : ringKrullDim (R ⧸ P) = 1 := IsDiscreteValuationRing.ringKrullDim_eq_one _
  have := (isRegularLocalRing_iff_isDiscreteValuationRing h1).mpr hdvr
  exact exists_eq_span_singleton_of_ringKrullDim_eq_two hd P h1

end Branches

/-! ### The invariant goes down -/

section Chart

variable {R : Type u} [CommRing R] [IsRegularLocalRing R] {g : R}
  (Q : Ideal (blowupChart R g)) [Q.IsPrime]

include Q in
/-- If a prime `Q` of the chart `R[𝔪/g]` lies over `𝔪`, then `g ∉ 𝔪²`. Otherwise `1/g` is in the chart, and `g` is a unit of the chart in `Q`. -/
theorem notMem_maximalIdeal_sq_of_comap
    (hQ : Q.comap (algebraMap R (blowupChart R g)) = maximalIdeal R) :
    g ∉ maximalIdeal R ^ 2 := by
  intro hg
  have hgQ : algebraMap R (blowupChart R g) g ∈ Q := by
    rw [← mem_comap, hQ]
    exact pow_le_self two_ne_zero hg
  let c : blowupChart R g := ⟨_, div_pow_mem_blowupChart 2 hg⟩
  have h1 : algebraMap R (blowupChart R g) g * c = 1 := by
    apply Subtype.ext
    change algebraMap R (Localization.Away g) g *
      (algebraMap R (Localization.Away g) g * IsLocalization.Away.invSelf g ^ 2) = 1
    rw [← mul_assoc, ← pow_two, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow]
  exact IsPrime.ne_top ‹_› ((eq_top_iff_one Q).mpr (h1 ▸ Q.mul_mem_right c hgQ))

variable {y : R} (hd : ringKrullDim R = 2) (hm : maximalIdeal R = span {g, y})
  {S : Type u} [CommRing S] [Algebra (blowupChart R g) S] [IsLocalization.AtPrime S Q]

include hd hm in
/-- A prime `Q` of the chart over `𝔪` whose local ring has dimension `2` is maximal. -/
theorem isMaximal_of_ringKrullDim_eq_two
    (hQ : Q.comap (algebraMap R (blowupChart R g)) = maximalIdeal R) (hS : ringKrullDim S = 2) :
    Q.IsMaximal := by
  obtain ⟨M, hM, hQM⟩ := Ideal.exists_le_maximal Q (IsPrime.ne_top ‹_›)
  by_contra hQmax
  have hlt : Q < M := lt_of_le_of_ne hQM fun h => hQmax (h ▸ hM)
  have hgM : algebraMap R (blowupChart R g) g ∈ M := by
    apply hQM
    rw [← mem_comap, hQ]
    exact mem_maximalIdeal_of_span_pair_left hm
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  have hQh : (Q.height : WithBot ℕ∞) = 2 := by
    rw [← IsLocalization.AtPrime.ringKrullDim_eq_height Q S, hS]
  have hMh : (M.height : WithBot ℕ∞) = 2 := by
    rw [← IsLocalization.AtPrime.ringKrullDim_eq_height M (Localization.AtPrime M)]
    exact ringKrullDim_atPrime_blowupChart hd hm M hgM
  have hQh' : Q.height = 2 := by simpa using hQh
  have hMh' : M.height = 2 := by simpa using hMh
  rw [hQh', hMh'] at h1
  exact absurd h1 (by decide)

end Chart

namespace SurfaceGerm

/-- The germ of a single component `a ∈ 𝔪 \ 𝔪²` with multiplicity `1`. -/
noncomputable def single {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (hd : ringKrullDim R = 2) {a : R} (ha : a ∈ maximalIdeal R) (ha2 : a ∉ maximalIdeal R ^ 2) :
    SurfaceGerm.{u} where
  carrier := R
  ringKrullDim_eq := hd
  comps := [(a, 1)]
  mem_maximalIdeal := fun p hp => by
    rw [List.mem_singleton] at hp
    exact hp ▸ ha
  notMem_maximalIdeal_sq := fun p hp => by
    rw [List.mem_singleton] at hp
    exact hp ▸ ha2
  pairwise_ne_top := List.pairwise_singleton _ _

theorem total_single {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (hd : ringKrullDim R = 2) {a : R} (ha : a ∈ maximalIdeal R) (ha2 : a ∉ maximalIdeal R ^ 2) :
    (single hd ha ha2).total = a := by
  change compsProd [(a, 1)] = a
  simp [compsProd]

variable (G : SurfaceGerm.{u}) {g : G.carrier} (Q : Ideal (blowupChart G.carrier g)) [Q.IsPrime]
  {S : Type u} [CommRing S] [Algebra (blowupChart G.carrier g) S] [IsLocalization.AtPrime S Q]

/-- **The blowup germ at a point of the exceptional curve.** Let `Q` be a prime of the chart `R[𝔪/g]` over `𝔪`, with `g ∈ 𝔪`, whose local ring `S` has dimension `2`. Then the radical of the ideal of the total transform of `G` in `S` has a germ, of smaller `μ` when `G` does not have simple normal crossings. -/
theorem exists_isGermOf_blowup (hg : g ∈ maximalIdeal G.carrier)
    (hQ : Q.comap (algebraMap G.carrier (blowupChart G.carrier g)) = maximalIdeal G.carrier)
    (hS : ringKrullDim S = 2) :
    ∃ G' : SurfaceGerm.{u}, G'.IsGermOf S (span {((algebraMap (blowupChart G.carrier g) S)
        (algebraMap G.carrier (blowupChart G.carrier g) G.total))}).radical ∧
      (¬G.IsSNC → G'.measure < G.measure) := by
  have hg2 := notMem_maximalIdeal_sq_of_comap Q hQ
  obtain ⟨y, hm⟩ := exists_span_pair_of_notMem_sq G.ringKrullDim_eq hg hg2
  have := isMaximal_of_ringKrullDim_eq_two Q G.ringKrullDim_eq hm hQ hS
  have hgQ : algebraMap G.carrier (blowupChart G.carrier g) g ∈ Q := by
    rw [← mem_comap, hQ]
    exact hg
  let e : Localization.AtPrime Q ≃ₐ[blowupChart G.carrier g] S :=
    IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q) S
  refine ⟨G.blowup g y hm Q hgQ, ⟨e.toRingEquiv, ?_⟩, fun h => G.measure_blowup_lt h g y hm Q hgQ⟩
  obtain ⟨u, hu, hut⟩ := exists_isUnit_algebraMap_compsProd_eq Q G.comps G.mem_maximalIdeal
  have h1 : (algebraMap (blowupChart G.carrier g) S)
      (algebraMap G.carrier (blowupChart G.carrier g) G.total) =
      e u * e.toRingEquiv (G.blowup g y hm Q hgQ).total := by
    rw [← e.commutes, ← IsScalarTower.algebraMap_apply, total, hut, map_mul]
    rfl
  rw [h1, span_singleton_mul_left_unit (hu.map e)]
  rfl

end SurfaceGerm

/-! ### The invariant goes down at a point of the exceptional curve -/

section Lt

variable {R : Type u} [CommRing R] [IsRegularLocalRing R] {g : R}
  (Q : Ideal (blowupChart R g)) [Q.IsPrime]
  {S : Type u} [CommRing S] [Algebra (blowupChart R g) S] [IsLocalization.AtPrime S Q]

omit [IsRegularLocalRing R] in
theorem radical_map_radical {T : Type*} [CommRing T] (φ : R →+* T) (I : Ideal R) :
    (I.radical.map φ).radical = (I.map φ).radical :=
  le_antisymm (radical_le_radical_iff.mpr (map_radical_le φ))
    (radical_mono (map_mono le_radical))

/-- **The invariant `μ` goes down** (Volume 4, Theorem 3.1.8, Steps 3 and 4 of the proof, in the handbook). Let `R` be a regular local ring of dimension `2`, `g ∈ 𝔪`, `Q` a prime of the chart `R[𝔪/g]` over `𝔪` and `S` the local ring at `Q`, of dimension `2`. Let `J` be the ideal of a curve germ that is not snc, and either `J = 𝔪` or `J` has a germ. Then `μ` of the total transform of `J` in `S` is less than `μ(R, J)`. -/
theorem germMeasure_lt (hd : ringKrullDim R = 2) (hg : g ∈ maximalIdeal R)
    (hQ : Q.comap (algebraMap R (blowupChart R g)) = maximalIdeal R) (hS : ringKrullDim S = 2)
    {J : Ideal R} (hJ : ¬IsSncAt J) (hJ' : J = maximalIdeal R ∨ germMeasure R J ≠ ⊤) :
    germMeasure S (J.map ((algebraMap (blowupChart R g) S).comp
      (algebraMap R (blowupChart R g)))).radical < germMeasure R J := by
  set φ := (algebraMap (blowupChart R g) S).comp (algebraMap R (blowupChart R g)) with hφ
  rcases hJ' with rfl | hJ'
  · have hg2 := notMem_maximalIdeal_sq_of_comap Q hQ
    have htop : germMeasure R (maximalIdeal R) = ⊤ := by
      by_contra h
      obtain ⟨G, ⟨e, he⟩, -⟩ := exists_isGermOf_of_germMeasure_ne_top h
      have hmem : e G.total ∈ maximalIdeal R := by
        have := le_radical (mem_span_singleton_self (e G.total))
        rwa [← he] at this
      exact not_maximalIdeal_le_radical_span_singleton hd hmem he.le
    have hmap : (maximalIdeal R).map φ = span {φ g} := by
      refine le_antisymm (map_le_iff_le_comap.mpr fun a ha => ?_)
        ((span_singleton_le_iff_mem _).mpr (mem_map_of_mem φ hg))
      rw [mem_comap, hφ, RingHom.comp_apply]
      obtain ⟨c, hc⟩ := mem_span_singleton'.mp (algebraMap_mem_span_of_mem (x := g) ha)
      exact mem_span_singleton'.mpr ⟨algebraMap _ S c, by rw [← map_mul, hc]; rfl⟩
    obtain ⟨G', hG', -⟩ := @SurfaceGerm.exists_isGermOf_blowup (SurfaceGerm.single hd hg hg2) g Q
      ‹_› S _ ‹_› ‹_› hg hQ hS
    rw [SurfaceGerm.total_single] at hG'
    rw [htop, lt_top_iff_ne_top, hmap]
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top G'.measure) (germMeasure_le hG')
  · obtain ⟨G, hG, hGm⟩ := exists_isGermOf_of_germMeasure_ne_top hJ'
    have hsnc := G.not_isSNC_of_isGermOf hG hJ
    obtain ⟨e, he⟩ := hG
    have hsnc' : ¬(G.map e).IsSNC := mt (G.isSNC_map_iff e).mp hsnc
    obtain ⟨G', hG', hlt⟩ := @SurfaceGerm.exists_isGermOf_blowup (G.map e) g Q ‹_› S _ ‹_› ‹_›
      hg hQ hS
    have hJ2 : (J.map φ).radical = (span {φ (G.map e).total}).radical := by
      rw [he, radical_map_radical, map_span, Set.image_singleton, SurfaceGerm.map_total]
    rw [hJ2, ← hGm]
    refine lt_of_le_of_lt (germMeasure_le hG') ?_
    rw [← G.measure_map e]
    exact_mod_cast hlt hsnc'

end Lt

end Singularity.Algebra
