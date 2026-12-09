/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.RegularLocus
import Singularity.Algebra.RegularParameter
import Singularity.Frames.RegularParameters

/-!
# Parts of a regular system of parameters near a prime

This file proves the algebra behind Lemma 8.1.2(1) of Volume 10. Let `A` be a Noetherian ring, `p` a prime of `A`, and `t` a finite subset of `A` whose images in `A_p` are distinct members of one regular system of parameters. Assume that the regular locus of `A / (S)` is open for each `S ⊆ t`, as it is when `A` is of finite type over a field. Then there is `f ∉ p` such that for every prime `q` with `f ∉ q`, the members of `t` that lie in `q` have distinct images in `A_q`, and these images are members of one regular system of parameters of `A_q`.

## The proof

The book counts dimensions. For `S ⊆ t`, the ring `A_p / (S)` is regular of dimension `dim A_p - |S|` (Lemma 1.1.11 of Volume 8, `isRegularLocalRing_quotient_of_span_union`), so it is a domain, and for `a ∈ t \ S` the image of `a` in it is not zero, since `A_p / (S, a)` has smaller dimension. Two things spread from `p` to a neighbourhood `D(f)`.

* The regularity of `A_q / (S)` for primes `q ⊇ (S)`, from the openness of the regular locus of `A / (S)` (`localizationQuotientEquiv`).
* The image of `a` is a nonzerodivisor of `A_q / (S)` (`exists_notMem_mem_nonZeroDivisors`).

Let `q` be a prime with `f ∉ q` and let `T` be the members of `t` in `q`. Adding the members of `T` one at a time, each is a nonzerodivisor in the maximal ideal of the quotient by the earlier ones, so the dimension drops by one at each step. Hence `A_q / (T)` is regular of dimension `dim A_q - |T|`, and the converse of Lemma 1.1.11 (`exists_span_union_of_isRegularLocalRing_quotient`) extends `T` to a regular system of parameters. The same nonzerodivisors show that the images of the members of `T` are distinct.

## Main results

* `Singularity.Algebra.exists_notMem_forall_mem_finset`: finitely many conditions that each hold on a neighbourhood of `p` hold together on one.
* `Singularity.Algebra.exists_notMem_map_eq`: two ideals that agree in `A_p` agree in `A_q` for `q` in a neighbourhood of `p`.
* `Singularity.Algebra.exists_notMem_forall_isRegularSystemOfParameters`: the members of `t` in `q` stay part of a regular system of parameters of `A_q` for `q` in a neighbourhood of `p`.
-/

open IsLocalRing Ideal

universe u v w

namespace Singularity.Algebra

variable {A : Type u} [CommRing A]

/-- Finitely many conditions on primes, each of which holds on a set `D(g)` with `g ∉ p`, hold together on one such set. -/
theorem exists_notMem_forall_mem_finset {ι : Type*} (p : Ideal A) [p.IsPrime] (s : Finset ι)
    (P : ι → Ideal A → Prop)
    (h : ∀ i ∈ s, ∃ g ∉ p, ∀ q : Ideal A, q.IsPrime → g ∉ q → P i q) :
    ∃ f ∉ p, ∀ q : Ideal A, q.IsPrime → f ∉ q → ∀ i ∈ s, P i q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, fun h1 => (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one p).mpr h1),
      fun _ _ _ i hi => absurd hi (Finset.notMem_empty i)⟩
  | @insert a s _ ih =>
    obtain ⟨f, hf, hfq⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨g, hg, hgq⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨f * g, fun hm => (Ideal.IsPrime.mem_or_mem ‹_› hm).elim hf hg,
      fun q hq hfg i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hgq q hq fun h' => hfg (q.mul_mem_left f h')
    · exact hfq q hq (fun h' => hfg (q.mul_mem_right g h')) i hi

/-- Let `p` be a prime of a Noetherian ring `A`, and let `I` and `J` be ideals with `I A_p = J A_p`. Then there is `g ∉ p` such that `I A_q = J A_q` for every prime `q` with `g ∉ q`. -/
theorem exists_notMem_map_eq [IsNoetherianRing A] (p : Ideal A) [p.IsPrime] (Ap : Type v)
    [CommRing Ap] [Algebra A Ap] [IsLocalization.AtPrime Ap p] {I J : Ideal A}
    (h : I.map (algebraMap A Ap) = J.map (algebraMap A Ap)) :
    ∃ g ∉ p, ∀ (q : Ideal A) [q.IsPrime] (Aq : Type w) [CommRing Aq] [Algebra A Aq]
      [IsLocalization.AtPrime Aq q], g ∉ q → I.map (algebraMap A Aq) = J.map (algebraMap A Aq) := by
  have key : ∀ {I J : Ideal A}, I.map (algebraMap A Ap) ≤ J.map (algebraMap A Ap) →
      ∃ g ∉ p, ∀ (q : Ideal A) [q.IsPrime] (Aq : Type w) [CommRing Aq] [Algebra A Aq]
        [IsLocalization.AtPrime Aq q], g ∉ q → I.map (algebraMap A Aq) ≤ J.map (algebraMap A Aq) := by
    intro I J hle
    obtain ⟨g, hg, hgI⟩ := exists_notMem_forall_mul_mem p J I fun y hy => by
      obtain ⟨s, hs, hsy⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl Ap J
        y).mp (hle (Ideal.mem_map_of_mem _ hy))
      exact ⟨s, hs, hsy⟩
    exact ⟨g, hg, fun q _ Aq _ _ _ hgq => Ideal.map_le_iff_le_comap.mpr fun y hy =>
      algebraMap_mem_map_of_mul_mem q J hgq (hgI y hy)⟩
  obtain ⟨g₁, hg₁, h₁⟩ := key h.le
  obtain ⟨g₂, hg₂, h₂⟩ := key h.ge
  refine ⟨g₁ * g₂, fun hm => (Ideal.IsPrime.mem_or_mem ‹_› hm).elim hg₁ hg₂,
    fun q _ Aq _ _ _ hq => le_antisymm (h₁ q Aq fun h' => hq (q.mul_mem_right g₂ h'))
      (h₂ q Aq fun h' => hq (q.mul_mem_left g₁ h'))⟩

open scoped Classical in
/-- The members of `t` have distinct images in `S`, and the images are members of one regular system of parameters of `S`. This moves along isomorphisms of `A`-algebras. -/
theorem injOn_and_exists_isRegularSystemOfParameters_of_algEquiv {S S' : Type*} [CommRing S]
    [CommRing S'] [Algebra A S] [Algebra A S'] [IsLocalRing S] [IsLocalRing S'] (e : S ≃ₐ[A] S')
    (t : Finset A) (h : Set.InjOn (algebraMap A S) t ∧
      ∃ s : Finset S, IsRegularSystemOfParameters s ∧ t.image (algebraMap A S) ⊆ s) :
    Set.InjOn (algebraMap A S') t ∧
      ∃ s : Finset S', IsRegularSystemOfParameters s ∧ t.image (algebraMap A S') ⊆ s := by
  obtain ⟨hinj, s, hs, hts⟩ := h
  have hcomp : (e : S → S') ∘ algebraMap A S = algebraMap A S' := funext e.commutes
  refine ⟨fun x hx y hy hxy => hinj hx hy (e.injective ?_), s.image e.toRingEquiv,
    hs.map_ringEquiv e.toRingEquiv, ?_⟩
  · rw [e.commutes, e.commutes]
    exact hxy
  · rw [← hcomp, ← Finset.image_image]
    exact Finset.image_subset_image hts

open scoped Classical in
/-- Let `p` be a prime of a Noetherian ring `A` and let `S` be a finite set whose images in `A_p` are distinct members of a regular system of parameters `s`. Then `A_p / (S)` is a regular local ring of dimension `|s| - |S|`. -/
theorem isRegularLocalRing_quotient_span_of_subset (p : Ideal A) [p.IsPrime]
    (Ap : Type*) [CommRing Ap] [Algebra A Ap] [IsLocalization.AtPrime Ap p]
    [IsRegularLocalRing Ap] {s : Finset Ap} (hs : IsRegularSystemOfParameters s) (S : Finset A)
    (hinj : Set.InjOn (algebraMap A Ap) S) (hS : S.image (algebraMap A Ap) ⊆ s) :
    IsRegularLocalRing (Ap ⧸ (span (S : Set A)).map (algebraMap A Ap)) ∧
      ringKrullDim (Ap ⧸ (span (S : Set A)).map (algebraMap A Ap)) = (s.card - S.card : ℕ) := by
  have hcard : (S.image (algebraMap A Ap)).card = S.card := Finset.card_image_of_injOn hinj
  have h := isRegularLocalRing_quotient_of_span_union hs.2.symm (S.image (algebraMap A Ap))
    (s \ S.image (algebraMap A Ap)) (by rw [add_comm, Finset.card_sdiff_add_card_eq_card hS])
    (by rw [← Finset.coe_union, Finset.union_sdiff_of_subset hS, hs.1])
  rw [Ideal.map_span, ← Finset.coe_image, ← hcard]
  exact h

open scoped Classical in
/-- **Parts of a regular system of parameters spread from a prime to a neighbourhood** (the algebra of Lemma 8.1.2(1) of Volume 10). Let `A` be a Noetherian ring, `p` a prime, and `t` a finite subset of `A` whose images in `A_p` are distinct members of a regular system of parameters. Assume that the regular locus of `A / (S)` is open for each `S ⊆ t`. Then there is `f ∉ p` such that for each prime `q` with `f ∉ q`, the members of `t` in `q` have distinct images in `A_q`, and these images are members of a regular system of parameters of `A_q`. -/
theorem exists_notMem_forall_isRegularSystemOfParameters [IsNoetherianRing A] (p : Ideal A)
    [p.IsPrime] (t : Finset A) (hopen : ∀ S ⊆ t, IsOpen (regularLocus (A ⧸ span (S : Set A))))
    (Ap : Type*) [CommRing Ap] [Algebra A Ap] [IsLocalization.AtPrime Ap p] [IsLocalRing Ap]
    (h : Set.InjOn (algebraMap A Ap) t ∧
      ∃ s : Finset Ap, IsRegularSystemOfParameters s ∧ t.image (algebraMap A Ap) ⊆ s) :
    ∃ f ∉ p, ∀ (q : Ideal A) [q.IsPrime] (Aq : Type*) [CommRing Aq] [Algebra A Aq]
      [IsLocalization.AtPrime Aq q] [IsLocalRing Aq], f ∉ q →
        Set.InjOn (algebraMap A Aq) (t.filter (· ∈ q)) ∧ ∃ s : Finset Aq,
          IsRegularSystemOfParameters s ∧ (t.filter (· ∈ q)).image (algebraMap A Aq) ⊆ s := by
  -- work in `Localization.AtPrime p`
  obtain ⟨hinj, s, hs, hts⟩ := injOn_and_exists_isRegularSystemOfParameters_of_algEquiv
    (IsLocalization.algEquiv p.primeCompl Ap (Localization.AtPrime p)) t h
  set φ := algebraMap A (Localization.AtPrime p)
  have : IsRegularLocalRing (Localization.AtPrime p) :=
    isRegularLocalRing_of_isRegularSystemOfParameters hs
  have htp : ∀ a ∈ t, a ∈ p := fun a ha =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime p) p a).mp
      (hs.mem_maximalIdeal (hts (Finset.mem_image_of_mem _ ha)))
  have hquot : ∀ S ⊆ t, IsRegularLocalRing (Localization.AtPrime p ⧸ (span (S : Set A)).map φ) ∧
      ringKrullDim (Localization.AtPrime p ⧸ (span (S : Set A)).map φ) = (s.card - S.card : ℕ) :=
    fun S hS => isRegularLocalRing_quotient_span_of_subset p _ hs S
      (hinj.mono (by exact_mod_cast hS)) ((Finset.image_subset_image hS).trans hts)
  -- the image of `a ∈ t \ S` is not in `(S) A_p`
  have hnot : ∀ S ⊆ t, ∀ a ∈ t, a ∉ S → φ a ∉ (span (S : Set A)).map φ := by
    intro S hS a ha haS hmem
    have hins : insert a S ⊆ t := Finset.insert_subset ha hS
    have heq : (span ((insert a S : Finset A) : Set A)).map φ = (span (S : Set A)).map φ := by
      rw [Finset.coe_insert, Ideal.span_insert, Ideal.map_sup, Ideal.map_span, Set.image_singleton,
        sup_eq_right, Ideal.span_singleton_le_iff_mem]
      exact hmem
    have h1 := (hquot _ hins).2
    rw [heq, (hquot S hS).2, Finset.card_insert_of_notMem haS] at h1
    have hle : (insert a S).card ≤ s.card := by
      rw [← Finset.card_image_of_injOn (hinj.mono (by exact_mod_cast hins))]
      exact Finset.card_le_card ((Finset.image_subset_image hins).trans hts)
    rw [Finset.card_insert_of_notMem haS] at hle
    have h2 : s.card - S.card = s.card - (S.card + 1) := by exact_mod_cast h1
    omega
  -- regularity of `A_q / (S)` spreads
  have hreg : ∀ S ∈ t.powerset, ∃ g ∉ p, ∀ q : Ideal A, q.IsPrime → g ∉ q → ∀ [q.IsPrime],
      (span (S : Set A) ≤ q → IsRegularLocalRing (Localization.AtPrime q ⧸
        (span (S : Set A)).map (algebraMap A (Localization.AtPrime q)))) := by
    intro S hS
    rw [Finset.mem_powerset] at hS
    have hSp : span (S : Set A) ≤ p := span_le.mpr fun a ha => htp a (hS ha)
    have hP := isPrime_map_quotient (span (S : Set A)) p hSp
    have hmem : (⟨p.map (Ideal.Quotient.mk (span (S : Set A))), hP⟩ :
        PrimeSpectrum (A ⧸ span (S : Set A))) ∈ regularLocus (A ⧸ span (S : Set A)) := by
      have := (hquot S hS).1
      exact IsRegularLocalRing.of_ringEquiv
        (localizationQuotientEquiv (span (S : Set A)) p hSp).symm
    obtain ⟨_, ⟨g, rfl⟩, hgP, hgU⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hmem (hopen S hS)
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective g
    refine ⟨g, fun hg => (PrimeSpectrum.mem_basicOpen _ _).mp hgP
      ((Ideal.mem_quotient_iff_mem hSp).mpr hg), fun q _ hgq _ hSq => ?_⟩
    have hQ := isPrime_map_quotient (span (S : Set A)) q hSq
    have hQU : (⟨q.map (Ideal.Quotient.mk (span (S : Set A))), hQ⟩ :
        PrimeSpectrum (A ⧸ span (S : Set A))) ∈ regularLocus (A ⧸ span (S : Set A)) :=
      hgU ((PrimeSpectrum.mem_basicOpen _ _).mpr fun h' =>
        hgq ((Ideal.mem_quotient_iff_mem hSq).mp h'))
    have : IsRegularLocalRing (Localization.AtPrime
        (q.map (Ideal.Quotient.mk (span (S : Set A))))) := hQU
    exact IsRegularLocalRing.of_ringEquiv (localizationQuotientEquiv (span (S : Set A)) q hSq)
  -- the members of `t \ S` stay nonzerodivisors modulo `S`
  have hnzd : ∀ x ∈ t.powerset ×ˢ t, ∃ g ∉ p, ∀ q : Ideal A, q.IsPrime → g ∉ q → ∀ [q.IsPrime],
      (x.2 ∉ x.1 → Ideal.Quotient.mk ((span (x.1 : Set A)).map (algebraMap A
          (Localization.AtPrime q))) (algebraMap A (Localization.AtPrime q) x.2) ∈
        nonZeroDivisors (Localization.AtPrime q ⧸
          (span (x.1 : Set A)).map (algebraMap A (Localization.AtPrime q)))) := by
    rintro ⟨S, a⟩ hx
    obtain ⟨hS, ha⟩ := Finset.mem_product.mp hx
    rw [Finset.mem_powerset] at hS
    by_cases haS : a ∈ S
    · exact ⟨1, fun h1 => (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one p).mpr h1),
        fun _ _ _ _ h' => absurd haS h'⟩
    have : IsDomain (Localization.AtPrime p ⧸ (span (S : Set A)).map φ) :=
      have := (hquot S hS).1
      isDomain_of_isRegularLocalRing _
    have hx0 : Ideal.Quotient.mk ((span (S : Set A)).map φ) (φ a) ≠ 0 := fun h0 =>
      hnot S hS a ha haS (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    obtain ⟨g, hg, hgq⟩ := exists_notMem_mem_nonZeroDivisors p (span (S : Set A)) a
      fun y hya => by
        have h1 : Ideal.Quotient.mk ((span (S : Set A)).map φ) (φ y) *
            Ideal.Quotient.mk ((span (S : Set A)).map φ) (φ a) = 0 := by
          rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mem_map_of_mem _ hya
        exact Ideal.Quotient.eq_zero_iff_mem.mp ((mul_eq_zero.mp h1).resolve_right hx0)
    exact ⟨g, hg, fun q _ hgq' _ _ => hgq q hgq'⟩
  obtain ⟨f₁, hf₁, hf₁q⟩ := exists_notMem_forall_mem_finset p _ _ hreg
  obtain ⟨f₂, hf₂, hf₂q⟩ := exists_notMem_forall_mem_finset p _ _ hnzd
  refine ⟨f₁ * f₂, fun hm => (Ideal.IsPrime.mem_or_mem ‹_› hm).elim hf₁ hf₂,
    fun q hq Aq _ _ _ _ hfq => ?_⟩
  have hf₁q' := hf₁q q hq fun h' => hfq (q.mul_mem_right f₂ h')
  have hf₂q' := hf₂q q hq fun h' => hfq (q.mul_mem_left f₁ h')
  set T := t.filter (· ∈ q) with hT
  set ψ := algebraMap A (Localization.AtPrime q)
  have hTt : T ⊆ t := Finset.filter_subset _ _
  have hTq : ∀ a ∈ T, a ∈ q := fun a ha => (Finset.mem_filter.mp ha).2
  obtain ⟨d, hd⟩ := exists_ringKrullDim_eq_natCast (Localization.AtPrime q)
  -- adding the members of `T` one at a time
  have hcount : ∀ S ⊆ T, S.card ≤ d ∧
      ringKrullDim (Localization.AtPrime q ⧸ (span (S : Set A)).map ψ) = (d - S.card : ℕ) ∧
        Set.InjOn ψ S := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨Nat.zero_le _, ?_, by simp⟩
      rw [Finset.coe_empty, Ideal.span_empty, Ideal.map_bot,
        ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _), hd, Finset.card_empty,
        Nat.sub_zero]
    | @insert a S haS ih =>
      intro hST
      have haT := hST (Finset.mem_insert_self a S)
      obtain ⟨hle, hdim, hinjS⟩ := ih ((Finset.subset_insert a S).trans hST)
      have hSq : span (S : Set A) ≤ q := span_le.mpr fun b hb =>
        hTq b (hST (Finset.mem_insert_of_mem hb))
      have := isLocalRing_localization_quotient q hSq
      set C := Localization.AtPrime q ⧸ (span (S : Set A)).map ψ
      have hx : Ideal.Quotient.mk ((span (S : Set A)).map ψ) (ψ a) ∈ maximalIdeal C := by
        rw [maximalIdeal_quotient_eq_map]
        exact Ideal.mem_map_of_mem _
          ((IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q a).mpr
            (hTq a haT))
      have hx' := hf₂q' (S, a) (Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr
        (((Finset.subset_insert a S).trans hST).trans hTt), hTt haT⟩) haS
      have hsucc :=
        ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors hx' hx
      have e := quotQuotSpanEquiv ψ (span (S : Set A)) a
      have hspan : span ((insert a S : Finset A) : Set A) = span (S : Set A) ⊔ span {a} := by
        rw [Finset.coe_insert, Ideal.span_insert, sup_comm]
      rw [ringKrullDim_eq_of_ringEquiv e, hdim, ← hspan] at hsucc
      have hSq' : span ((insert a S : Finset A) : Set A) ≤ q := span_le.mpr fun b hb =>
        hTq b (hST (Finset.mem_coe.mp hb))
      have := isLocalRing_localization_quotient q hSq'
      obtain ⟨m, hm⟩ := exists_ringKrullDim_eq_natCast
        (Localization.AtPrime q ⧸ (span ((insert a S : Finset A) : Set A)).map ψ)
      rw [hm] at hsucc
      have h1 : m + 1 = d - S.card := by exact_mod_cast hsucc
      rw [Finset.card_insert_of_notMem haS]
      refine ⟨by omega, by rw [hm]; congr 1; omega, ?_⟩
      rw [Finset.coe_insert, Set.injOn_insert (by exact_mod_cast haS)]
      refine ⟨hinjS, ?_⟩
      rintro ⟨b, hb, hba⟩
      have h0 : Ideal.Quotient.mk ((span (S : Set A)).map ψ) (ψ a) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem, ← hba]
        exact Ideal.mem_map_of_mem _ (subset_span hb)
      exact nonZeroDivisors.ne_zero hx' h0
  obtain ⟨hle, hdim, hinjT⟩ := hcount T subset_rfl
  have hTq' : span (T : Set A) ≤ q := span_le.mpr hTq
  have hregT := hf₁q' T (Finset.mem_powerset.mpr hTt) hTq'
  have hcardT : (T.image ψ).card = T.card := Finset.card_image_of_injOn hinjT
  have hspanT : (span (T : Set A)).map ψ = span ((T.image ψ : Finset _) : Set _) := by
    rw [Ideal.map_span, Finset.coe_image]
  rw [hspanT] at hregT hdim
  rw [← hcardT] at hle hdim
  obtain ⟨s', hcard', hspan'⟩ := exists_span_union_of_isRegularLocalRing_quotient (T.image ψ)
    (fun x hx => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_coe.mp hx |> Finset.mem_image.mp
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q a).mpr
        (hTq a ha)) hle hregT hdim
  have hrsop : IsRegularSystemOfParameters (T.image ψ ∪ s') := by
    refine IsRegularSystemOfParameters.of_span_eq (by rw [Finset.coe_union]; exact hspan') ?_
    rw [hd]
    exact_mod_cast (Finset.card_union_le _ _).trans hcard'.le
  exact injOn_and_exists_isRegularSystemOfParameters_of_algEquiv
    (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) Aq) T
    ⟨hinjT, _, hrsop, Finset.subset_union_left⟩

end Singularity.Algebra
