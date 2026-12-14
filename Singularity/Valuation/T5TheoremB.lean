/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5CPTwoPrime
import Singularity.Valuation.T5OneStep
import Singularity.Valuation.T1HenselizationDense
import Singularity.Valuation.T1HenselInvariance
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# Theorem B and Fact B of Section 9.100, for Target T5

This file is a step to Target T5 (milestone S13, issue #678). It proves Theorem B (Theorem 9.100.12 of the handbook, Volume 9) on each field of the data of Target T5, with the closure `L` of `U` given by `Singularity.valuationClosure`. It proves the named statements `T5CPTwoPrime.FactBKrasnerStep` and `T5CPTwoPrime.TowerOfApproximable` of `T5CPTwoPrime`, and it reduces the inputs of Corollary 9.100.17 to a state of `F`, the isolation criterion (Theorem 9.87.5) and `T5CPTwoPrime.LemmaQFChoices`.

The value group is archimedean in the form `harch`: for `w(e) < 1` and `y ≠ 0` there is `n` with `w(e) ^ n < w(y)`. This holds in rank one (`Singularity.exists_valuation_pow_lt_of_comap_eq`). Then the closure `L` of `U` is henselian (`Singularity.henselianLocalRing_valuationClosure`), and `U` is dense in `L`.

The proof of Theorem 9.100.12 does not need the invariance of the valuation under all automorphisms over `L`, which is false for transcendental elements. It uses the invariance on the elements that are integral over `L` (`valuation_apply_eq`).

## Main results

* `exists_algEquiv_apply_eq`: each conjugate `y` of an integral element `x` is `σ x` for an automorphism `σ` of the algebraically closed field `Ω`.
* `valuation_apply_eq`: over a henselian field `L`, each automorphism of `Ω` over `L` keeps the valuation of each element that is integral over `L`.
* `exists_isRoot_lt`, `exists_monic_aeval_lt`: **Fact B** of Section 9.16 (continuity of roots), with a monic polynomial over the dense field `U`.
* `exists_krasner_root`: **Krasner's lemma** (Theorem 4.2.9) in the step of the proof of Theorem 9.100.12: `L(b) = L(s)` and `g` is the minimal polynomial of `b` over `L`.
* `exists_krasner_step`: the step of the proof of Theorem 9.100.12, with `b ∈ F^h` by Krasner's lemma over `F^h`.
* `factBKrasnerStep_of_henselian`: the named statement `T5CPTwoPrime.FactBKrasnerStep` for the closure `L` of `U`.
* `exists_isKrasnerTower_of_henselian`: **Theorem 9.100.12 (Theorem B)**: a Krasner approximable `t` in a henselian field `H ⊇ U` has a Krasner tower over `U` with values in `H`.
* `towerOfApproximable_of_arch`: the named statement `T5CPTwoPrime.TowerOfApproximable`.
* `towerChoices_of_lemmaQFChoices`: `T5CPTwoPrime.TowerChoices` from `T5CPTwoPrime.LemmaQFChoices`.
* `corollaryInputs_of_qf`: the inputs of Corollary 9.100.17 from the smaller named statement `CorollaryInputsQF`.

## What is open

The statements `T5CPTwoPrime.LemmaQFChoices` (Lemma 9.100.5, Steps 1 to 6) and `T5RationalKrasnerTower.IsolationCriterion` (Theorem 9.87.5) are not proved in Lean. `CorollaryInputsQF` asks for them and for a state of `F`. `T5IsolationCriterion.isolationCriterion_of_completionFlatness` proves `IsolationCriterion` from the smaller named statement `T5IsolationCriterion.CompletionFlatness`, the completion step of the proof of Theorem 9.87.5.

## References

* The handbook, Volume 9, Section 9.100: Theorem 9.100.12 and Corollary 9.100.17; Section 9.16, Fact B; Theorem 4.2.9 (Krasner's lemma).
-/

open IntermediateField Polynomial

namespace Singularity

namespace T5TheoremB

open T5FrobeniusLadder

section Extension

/-- **Conjugates come from automorphisms.** Let `Ω` be algebraically closed and let `x ∈ Ω` be integral over `K`. Each conjugate `y` of `x` over `K` is `σ x` for an automorphism `σ` of `Ω` over `K`. The isomorphism `K(x) ≅ K(y)` extends over a transcendence basis and then to the algebraic closure `Ω`. -/
theorem exists_algEquiv_apply_eq {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    {x y : Ω} (hx : IsIntegral K x) (h : IsConjRoot K x y) : ∃ σ : Ω ≃ₐ[K] Ω, σ x = y := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K Ω
  have hy : IsIntegral K y := h.isIntegral hx
  have : FiniteDimensional K K⟮x⟯ := adjoin.finiteDimensional hx
  have : FiniteDimensional K K⟮y⟯ := adjoin.finiteDimensional hy
  have hsE : IsTranscendenceBasis K⟮x⟯ ((↑) : s → Ω) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff K K⟮x⟯).mp hs
  have hsE' : IsTranscendenceBasis K⟮y⟯ ((↑) : s → Ω) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff K K⟮y⟯).mp hs
  let φ : K⟮x⟯ ≃ₐ[K] K⟮y⟯ := minpoly.algEquiv hx.isAlgebraic h
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hsE
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hsE'
  let e : Algebra.adjoin K⟮x⟯ (Set.range ((↑) : s → Ω)) ≃+*
      Algebra.adjoin K⟮y⟯ (Set.range ((↑) : s → Ω)) :=
    hsE.1.aevalEquiv.symm.toRingEquiv.trans
      ((MvPolynomial.mapEquiv s φ.toRingEquiv).trans hsE'.1.aevalEquiv.toRingEquiv)
  let τ := IsAlgClosure.equivOfEquiv Ω Ω e
  have key : ∀ c : K⟮x⟯, τ (c : Ω) = (φ c : Ω) := by
    intro c
    have h1 : (c : Ω) = algebraMap (Algebra.adjoin K⟮x⟯ (Set.range ((↑) : s → Ω))) Ω
        (algebraMap K⟮x⟯ _ c) := rfl
    have h2 : e (algebraMap K⟮x⟯ _ c) = algebraMap K⟮y⟯ _ (φ c) := by
      simp only [e, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv,
        AlgEquiv.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.mapEquiv_apply,
        MvPolynomial.map_C]
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
      rfl
    rw [h1, IsAlgClosure.equivOfEquiv_algebraMap, h2]
    rfl
  refine ⟨{ τ with commutes' := fun c => ?_ }, ?_⟩
  · have := key (algebraMap K K⟮x⟯ c)
    simpa using this
  · have := key (AdjoinSimple.gen K x)
    simp only [AdjoinSimple.coe_gen] at this
    change τ x = y
    rw [this, show φ (AdjoinSimple.gen K x) = AdjoinSimple.gen K y from
      minpoly.algEquiv_apply hx.isAlgebraic h, AdjoinSimple.coe_gen]

/-- If `x` is integral over `K`, then each element of `K(x)` is `p(x)` for a polynomial `p` over `K`. -/
theorem exists_aeval_eq_of_mem {K E : Type*} [Field K] [Field E] [Algebra K E] {x y : E}
    (hx : IsIntegral K x) (hy : y ∈ K⟮x⟯) : ∃ p : K[X], aeval x p = y := by
  have h : y ∈ (K⟮x⟯).toSubalgebra := hy
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic hx.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at h
  obtain ⟨p, hp⟩ := h
  exact ⟨p, hp⟩

end Extension

section Invariance

variable {L Ω : Type*} [Field L] [Field Ω] [Algebra L Ω] [IsAlgClosed Ω]

/-- Over a henselian field `L`, each automorphism of `Ω` over `L` keeps the valuation of each element that is separable over `L`. -/
theorem valuation_apply_eq_of_isSeparable (W : ValuationSubring Ω)
    (hL : HenselianLocalRing (W.comap (algebraMap L Ω))) (σ : Ω ≃ₐ[L] Ω) {x : Ω}
    (hx : IsSeparable L x) : W.valuation (σ x) = W.valuation x := by
  have : HenselianLocalRing (W.valuation.valuationSubring.comap (algebraMap L Ω)) := by
    rw [ValuationSubring.valuationSubring_valuation]
    exact hL
  simpa using valuation_aeval_eq_of_isConjRoot W.valuation hx (IsAlgClosed.splits _)
    (isConjRoot_of_algEquiv x σ) X

/-- **The valuation is invariant on integral elements over a henselian field.** Let `Ω` be algebraically closed and let `W ∩ L` be henselian. Each automorphism of `Ω` over `L` keeps the valuation of each element `x` that is integral over `L`. A power `x ^ (q ^ n)` with `q` the exponential characteristic is separable over `L`. -/
theorem valuation_apply_eq (W : ValuationSubring Ω)
    (hL : HenselianLocalRing (W.comap (algebraMap L Ω))) (σ : Ω ≃ₐ[L] Ω) {x : Ω}
    (hx : IsIntegral L x) : W.valuation (σ x) = W.valuation x := by
  obtain ⟨g, hg, n, hn⟩ := (minpoly.irreducible hx).hasSeparableContraction (ringExpChar L)
  have hy : IsSeparable L (x ^ ringExpChar L ^ n) := by
    refine hg.of_dvd (minpoly.dvd L _ ?_)
    have h := congrArg (aeval x) hn
    rwa [expand_aeval, minpoly.aeval] at h
  have hpow := valuation_apply_eq_of_isSeparable W hL σ hy
  rw [map_pow, map_pow, map_pow] at hpow
  have hm : ringExpChar L ^ n ≠ 0 := pow_ne_zero _ (expChar_pos L (ringExpChar L)).ne'
  rcases lt_trichotomy (W.valuation (σ x)) (W.valuation x) with h | h | h
  · exact absurd hpow (pow_lt_pow_left₀ h zero_le hm).ne
  · exact h
  · exact absurd hpow (pow_lt_pow_left₀ h zero_le hm).ne'

end Invariance

section FactB

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω]

/-- **Fact B, the root.** Let `q` be a monic polynomial over the algebraically closed field `Ω`. If `w(q(s)) < c ^ deg q`, then `q` has a root `b` with `w(s - b) < c`. -/
theorem exists_isRoot_lt {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation Ω Γ₀)
    {q : Polynomial Ω} (hq : q.Monic) (s : Ω) {c : Γ₀} (h : w (q.eval s) < c ^ q.natDegree) :
    ∃ b, q.IsRoot b ∧ w (s - b) < c := by
  classical
  by_contra hne
  push Not at hne
  have hroots : ∀ a ∈ q.roots.map (fun b => w (s - b)), c ≤ a := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
    exact hne b (isRoot_of_mem_roots hb)
  have h2 := Multiset.pow_card_le_prod hroots
  rw [Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree] at h2
  rw [(IsAlgClosed.splits q).eval_eq_prod_roots_of_monic hq, map_multiset_prod,
    Multiset.map_map] at h
  exact absurd h (not_lt.2 (h2.trans_eq (by simp only [Function.comp_def])))

omit [IsAlgClosed Ω] in
/-- **Fact B, the polynomial.** Let `U` be dense in `L` (each element of `L` is a limit of elements of `U`), and let `s` be integral over `L` with minimal polynomial `P` of degree `d`. For each `δ ≠ 0` there is a monic polynomial `g` over `U` of degree `d` with `w(g(s)) < w(δ) ^ d`. The coefficients of `g` approximate the coefficients of `P`. -/
theorem exists_monic_aeval_lt (W : ValuationSubring Ω) {U : Type*} [Field U] [Algebra U Ω]
    {L : IntermediateField U Ω} (hdense : ∀ z ∈ L, IsValuationLimit U W z) {s δ : Ω}
    (hs : IsIntegral L s) (hδ : δ ≠ 0) :
    ∃ g : U[X], g.Monic ∧ g.natDegree = (minpoly L s).natDegree ∧
      W.valuation (aeval s g) < W.valuation δ ^ (minpoly L s).natDegree := by
  classical
  set P := minpoly L s with hPdef
  set d := P.natDegree with hd
  set m : Ω := if 1 ≤ W.valuation s then s else 1 with hmdef
  have hm1 : 1 ≤ W.valuation m := by
    rw [hmdef]; split_ifs with h
    · exact h
    · rw [map_one]
  have hsm : W.valuation s ≤ W.valuation m := by
    rw [hmdef]; split_ifs with h
    · exact le_rfl
    · rw [map_one]; exact (not_le.1 h).le
  have hm0 : W.valuation m ≠ 0 := (lt_of_lt_of_le zero_lt_one hm1).ne'
  set y : Ω := δ ^ d / m ^ d with hydef
  have hy : y ≠ 0 :=
    div_ne_zero (pow_ne_zero _ hδ) (pow_ne_zero _ ((W.valuation.ne_zero_iff).1 hm0))
  have hc : ∀ j : ℕ, ∃ c : U, W.valuation ((P.coeff j : Ω) - algebraMap U Ω c) < W.valuation y :=
    fun j => hdense _ (P.coeff j).2 y hy
  choose c hc using hc
  set g : U[X] := X ^ d + ∑ j : Fin d, C (c j) * X ^ (j : ℕ) with hgdef
  have hdeg : (∑ j : Fin d, C (c j) * X ^ (j : ℕ)).degree < (d : WithBot ℕ) := degree_sum_fin_lt _
  have hgm : g.Monic := monic_X_pow_add hdeg
  have hgd : g.natDegree = d := by
    rw [hgdef, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  refine ⟨g, hgm, hgd, ?_⟩
  have hPs : aeval s P = 0 := minpoly.aeval L s
  have hP : P = X ^ d + ∑ j ∈ Finset.range d, C (P.coeff j) * X ^ j := (minpoly.monic hs).as_sum
  have e1 : aeval s g = s ^ d + ∑ j ∈ Finset.range d, algebraMap U Ω (c j) * s ^ j := by
    rw [hgdef, map_add, map_pow, aeval_X, map_sum,
      ← Fin.sum_univ_eq_sum_range (fun j => algebraMap U Ω (c j) * s ^ j)]
    simp only [map_mul, aeval_C, map_pow, aeval_X]
  have e2 : aeval s P = s ^ d + ∑ j ∈ Finset.range d, (P.coeff j : Ω) * s ^ j := by
    conv_lhs => rw [hP]
    simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C]
    rfl
  have hsum : aeval s g =
      ∑ j ∈ Finset.range d, (algebraMap U Ω (c j) - (P.coeff j : Ω)) * s ^ j := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
    linear_combination e1 - e2 + hPs
  rw [hsum]
  have hlt : W.valuation y * W.valuation m ^ d = W.valuation δ ^ d := by
    rw [hydef, map_div₀, map_pow, map_pow, div_mul_cancel₀ _ (pow_ne_zero _ hm0)]
  refine Valuation.map_sum_lt _ (pow_ne_zero _ ((W.valuation.ne_zero_iff).2 hδ)) fun j hjd => ?_
  rw [map_mul, map_pow, ← hlt]
  have hj : W.valuation s ^ j ≤ W.valuation m ^ d := by
    exact (pow_le_pow_left₀ zero_le hsm j).trans
      (pow_le_pow_right₀ hm1 (Finset.mem_range.1 hjd).le)
  have hcj : W.valuation (algebraMap U Ω (c j) - (P.coeff j : Ω)) < W.valuation y := by
    rw [Valuation.map_sub_swap]; exact hc j
  calc W.valuation (algebraMap U Ω (c j) - (P.coeff j : Ω)) * W.valuation s ^ j
      ≤ W.valuation (algebraMap U Ω (c j) - (P.coeff j : Ω)) * W.valuation m ^ d :=
        by gcongr
    _ < W.valuation y * W.valuation m ^ d :=
        mul_lt_mul_of_pos_right hcj (zero_lt_iff.2 (pow_ne_zero _ hm0))

end FactB

section Krasner

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (W : ValuationSubring Ω)

/-- **Fact B and Krasner's lemma in the proof of Theorem 9.100.12** (Volume 9 of the handbook). Let `L` be henselian with `U` dense in `L`, let `s` be separable over `L`, and let `w(δ) ≤ w(s' - s)` for each other conjugate `s'` of `s` over `L`. Then there is a root `b` of a monic polynomial `g` over `U` with `w(s - b) < w(δ)`, such that `g` is the minimal polynomial of `b` over `L`, `b` is separable over `L`, and `b ∈ L(s)`. Krasner's lemma gives `s ∈ L(b)`, and the degrees give `L(b) = L(s)`. -/
theorem exists_krasner_root {U : Type*} [Field U] [Algebra U Ω] {L : IntermediateField U Ω}
    (hdense : ∀ z ∈ L, IsValuationLimit U W z)
    (hL : HenselianLocalRing (W.comap (algebraMap L Ω))) {s δ : Ω} (hs : IsSeparable L s)
    (hδ : δ ≠ 0)
    (hδs : ∀ s', IsConjRoot L s s' → s' ≠ s → W.valuation δ ≤ W.valuation (s' - s)) :
    ∃ (b : Ω) (g : U[X]), aeval b g = 0 ∧ g.map (algebraMap U L) = minpoly L b ∧
      IsSeparable L b ∧ W.valuation (s - b) < W.valuation δ ∧ b ∈ L⟮s⟯ := by
  obtain ⟨g, hgm, hgd, hglt⟩ := exists_monic_aeval_lt W hdense hs.isIntegral hδ
  set d := (minpoly L s).natDegree with hd
  have hq : (g.map (algebraMap U Ω)).Monic := hgm.map _
  have hqd : (g.map (algebraMap U Ω)).natDegree = d := by rw [natDegree_map, hgd]
  obtain ⟨b, hb, hsb⟩ := exists_isRoot_lt W.valuation hq s (c := W.valuation δ)
    (by rwa [eval_map_algebraMap, hqd])
  have hbg : aeval b g = 0 := by rwa [IsRoot, eval_map_algebraMap] at hb
  have hgL0 : aeval b (g.map (algebraMap U L)) = 0 := by rw [aeval_map_algebraMap, hbg]
  have hbint : IsIntegral L b := ⟨_, hgm.map (algebraMap U L), by rwa [← aeval_def]⟩
  have hsLb : s ∈ L⟮b⟯ := by
    by_contra hns
    have hsep' : IsSeparable L⟮b⟯ s := hs.tower_top L⟮b⟯
    have hbot : s ∉ (⊥ : Subalgebra L⟮b⟯ Ω) := by
      intro hmem
      obtain ⟨e, rfl⟩ := Algebra.mem_bot.1 hmem
      exact hns e.2
    obtain ⟨s'', hne, hconj⟩ :=
      (notMem_iff_exists_ne_and_isConjRoot hsep' (IsAlgClosed.splits _)).1 hbot
    obtain ⟨σ, hσ⟩ := exists_algEquiv_apply_eq hsep'.isIntegral hconj
    have hv := valuation_apply_eq W hL (σ.restrictScalars L) (hs.isIntegral.sub hbint)
    have hσb : σ b = b := σ.commutes (AdjoinSimple.gen L b)
    rw [AlgEquiv.restrictScalars_apply, map_sub, hσ, hσb] at hv
    have h1 := hδs s'' (hconj.of_isScalarTower hs.isIntegral) (Ne.symm hne)
    have h2 : W.valuation (s'' - s) ≤ W.valuation (s - b) := by
      calc W.valuation (s'' - s) = W.valuation ((s'' - b) - (s - b)) := by ring_nf
        _ ≤ max (W.valuation (s'' - b)) (W.valuation (s - b)) := W.valuation.map_sub _ _
        _ = W.valuation (s - b) := by rw [hv, max_self]
    exact lt_irrefl _ ((h1.trans h2).trans_lt hsb)
  have hsfin : Module.finrank L L⟮s⟯ = d := adjoin.finrank hs.isIntegral
  have hbfin : Module.finrank L L⟮b⟯ = (minpoly L b).natDegree := adjoin.finrank hbint
  have hmle : (minpoly L b).natDegree ≤ d := by
    have h0 : g.map (algebraMap U L) ≠ 0 := (hgm.map _).ne_zero
    have h := minpoly.degree_le_of_ne_zero L b h0 hgL0
    rw [← hgd, ← natDegree_map (algebraMap U L)]
    exact natDegree_le_natDegree h
  have : FiniteDimensional L L⟮b⟯ := adjoin.finiteDimensional hbint
  have heq : L⟮s⟯ = L⟮b⟯ := IntermediateField.eq_of_le_of_finrank_le
    (adjoin_simple_le_iff.2 hsLb) (by rw [hsfin, hbfin]; exact hmle)
  have hbLs : b ∈ L⟮s⟯ := heq ▸ mem_adjoin_simple_self L b
  have hbsep : IsSeparable L b := mem_separableClosure_iff.1
    (adjoin_simple_le_iff.2 (mem_separableClosure_iff.2 hs) hbLs)
  have hmin : g.map (algebraMap U L) = minpoly L b := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hbint) (hgm.map _)
      (minpoly.dvd L b hgL0) ?_
    rw [natDegree_map, hgd, ← hsfin, heq, hbfin]
  exact ⟨b, g, hbg, hmin, hbsep, hsb, hbLs⟩

/-- **The step of the proof of Theorem 9.100.12** (Volume 9 of the handbook). Let `U ⊆ H` with `H` henselian and `t ∈ H`, and let `L ⊇ U` be henselian with `U` dense in `L`. For each separable Krasner approximant `s` of `t` over `L` and each `y ≠ 0` there is `b ∈ H` with the properties of `T5CPTwoPrime.FactBKrasnerStep`, and `b` is a Krasner approximant of `t` over `U`. The `U`-conjugates of `b` are `L`-conjugates, so (R2) holds, and Krasner's lemma over `H` gives `b ∈ H`. -/
theorem exists_krasner_step {k : Type*} [Field k] [Algebra k Ω] {U H : IntermediateField k Ω}
    (hUH : U ≤ H) (hH : HenselianLocalRing (W.comap (algebraMap H Ω)))
    {L : IntermediateField U Ω} (hdense : ∀ z ∈ L, IsValuationLimit U W z)
    (hL : HenselianLocalRing (W.comap (algebraMap L Ω))) {t s : Ω} (ht : t ∈ H)
    (hs : IsSeparable L s) (hst : IsKrasnerApproximant W.valuation L t s) {y : Ω} (hy : y ≠ 0) :
    ∃ b ∈ H, IsSeparable U b ∧
      (∀ σ : Ω ≃ₐ[U] Ω, ∀ x ∈ adjoin U {b}, W.valuation (σ x) = W.valuation x) ∧
      W.valuation (s - b) < W.valuation y ∧
      (∀ σ : Ω ≃ₐ[L] Ω, σ s ≠ s → W.valuation (s - b) < W.valuation (σ s - s)) ∧
      (∀ σ : Ω ≃ₐ[L] Ω, σ b ≠ b → σ s ≠ s) ∧ (∀ σ : Ω ≃ₐ[U] Ω, ∃ τ : Ω ≃ₐ[L] Ω, τ b = σ b) ∧
      IsKrasnerApproximant W.valuation U t b := by
  classical
  set S : Finset Ω := insert (s - y) (((minpoly L s).aroots Ω).toFinset.erase s) with hS
  have hsS : s ∉ S := by
    rw [hS, Finset.mem_insert, not_or]
    refine ⟨fun h => hy ?_, Finset.notMem_erase s _⟩
    linear_combination h
  obtain ⟨δ, hδ, hδS⟩ := exists_ne_zero_valuation_le W.valuation s S hsS
  have hδy : W.valuation δ ≤ W.valuation y := by
    have h := hδS (s - y) (Finset.mem_insert_self _ _)
    rwa [sub_sub_cancel] at h
  have hδs : ∀ s', IsConjRoot L s s' → s' ≠ s → W.valuation δ ≤ W.valuation (s' - s) := by
    intro s' hc hne
    rw [Valuation.map_sub_swap]
    refine hδS s' (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hne, ?_⟩))
    rw [Multiset.mem_toFinset, mem_aroots']
    exact ⟨Polynomial.map_ne_zero (minpoly.ne_zero hs.isIntegral), hc.aeval_eq_zero⟩
  obtain ⟨b, g, hbg, hmin, hbsep, hsb, hbLs⟩ := exists_krasner_root W hdense hL hs hδ hδs
  obtain ⟨f, hf⟩ := exists_aeval_eq_of_mem hs.isIntegral hbLs
  have hclose : ∀ σ : Ω ≃ₐ[L] Ω, σ s ≠ s → W.valuation (s - b) < W.valuation (σ s - s) :=
    fun σ hσ => hsb.trans_le (hδs _ (isConjRoot_of_algEquiv s σ) hσ)
  have hmove : ∀ σ : Ω ≃ₐ[L] Ω, σ b ≠ b → σ s ≠ s := by
    intro σ hσ hσs
    apply hσ
    rw [← hf, ← aeval_algHom_apply, hσs]
  have hroot : ∀ η, aeval η g = 0 → IsConjRoot L b η := fun η hη =>
    isConjRoot_of_aeval_eq_zero hbsep.isIntegral (by rw [← hmin, aeval_map_algebraMap, hη])
  have hrootσ : ∀ σ : Ω ≃ₐ[U] Ω, IsConjRoot L b (σ b) := fun σ =>
    hroot _ (by rw [aeval_algHom_apply, hbg, map_zero])
  have KR : ∀ η, IsConjRoot L b η → η ≠ b → W.valuation (t - b) < W.valuation (η - b) := by
    intro η hc hne
    obtain ⟨τ, rfl⟩ := exists_algEquiv_apply_eq hbsep.isIntegral hc
    have hτs := hmove τ hne
    have hinv := valuation_apply_eq W hL τ (hbsep.isIntegral.sub hs.isIntegral)
    have heq : W.valuation (τ b - b) = W.valuation (τ s - s) := by
      refine Valuation.map_eq_of_sub_lt _ ?_
      have e : τ b - b - (τ s - s) = τ (b - s) + (s - b) := by rw [map_sub]; ring
      rw [e]
      refine Valuation.map_add_lt _ ?_ (hclose τ hτs)
      rw [hinv, Valuation.map_sub_swap]
      exact hclose τ hτs
    rw [heq, show t - b = (t - s) + (s - b) by ring]
    exact Valuation.map_add_lt _ (hst τ hτs) (hclose τ hτs)
  have hgsep : g.Separable := by
    have h : (minpoly L b).Separable := hbsep
    rw [← hmin] at h
    exact (separable_map _).1 h
  have hbU : IsSeparable U b := hgsep.of_dvd (minpoly.dvd U b hbg)
  have hH' : IsHenselianIn W.valuation H := by
    change HenselianLocalRing (W.valuation.valuationSubring.comap (algebraMap H Ω))
    rw [ValuationSubring.valuationSubring_valuation]
    exact hH
  have hL' : HenselianLocalRing (W.valuation.valuationSubring.comap (algebraMap L Ω)) := by
    rw [ValuationSubring.valuationSubring_valuation]
    exact hL
  have hbH : b ∈ H := T5OneStep.mem_of_krasner_of_isHenselianIn W.valuation hH' hUH hgsep hbg ht
    fun η hη hne => KR η (hroot η hη) hne
  refine ⟨b, hbH, hbU, fun σ x hx => ?_, hsb.trans_le hδy, hclose, hmove,
    fun σ => exists_algEquiv_apply_eq hbsep.isIntegral (hrootσ σ), fun σ hσ => KR _ (hrootσ σ) hσ⟩
  obtain ⟨p, rfl⟩ := exists_aeval_eq_of_mem hbU.isIntegral hx
  rw [← aeval_algHom_apply, ← aeval_map_algebraMap L (σ b) p, ← aeval_map_algebraMap L b p]
  exact valuation_aeval_eq_of_isConjRoot W.valuation hbsep (IsAlgClosed.splits _) (hrootσ σ) _

omit [IsAlgClosed Ω] in
/-- In an archimedean value group there is a sequence of nonzero elements whose values are cofinal towards `0`. -/
theorem exists_cofinal_seq
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y) :
    ∃ g : ℕ → Ω, (∀ n, g n ≠ 0) ∧ ∀ y : Ω, y ≠ 0 → ∃ n, W.valuation (g n) ≤ W.valuation y := by
  by_cases he : ∃ e : Ω, e ≠ 0 ∧ W.valuation e < 1
  · obtain ⟨e, he0, he1⟩ := he
    refine ⟨fun n => e ^ n, fun n => pow_ne_zero _ he0, fun y hy => ?_⟩
    obtain ⟨n, hn⟩ := harch e y he1 hy
    exact ⟨n, by rw [map_pow]; exact hn.le⟩
  · push Not at he
    refine ⟨fun _ => 1, fun _ => one_ne_zero, fun y hy => ⟨0, ?_⟩⟩
    rw [map_one]
    exact he y hy

/-- **Theorem 9.100.12 (Theorem B)** (Volume 9 of the handbook). Let the value group be archimedean, let `U ⊆ H` with `H` henselian, and let `t ∈ H` be Krasner approximable over `U`. Then `t` has a Krasner tower over `U` with values in `H`. The closure `L` of `U` is henselian, and `t` is Krasner approximable over `L`. -/
theorem exists_isKrasnerTower_of_henselian
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    {k : Type*} [Field k] [Algebra k Ω] {U H : IntermediateField k Ω} (hUH : U ≤ H)
    (hH : HenselianLocalRing (W.comap (algebraMap H Ω))) {t : Ω} (ht : t ∈ H)
    (happ : IsKrasnerApproximable W.valuation U t) :
    ∃ b, T5CPTwoPrime.IsKrasnerTower W.valuation U (H : Set Ω) t b := by
  obtain ⟨g, hg0, hg⟩ := exists_cofinal_seq W harch
  have hL := henselianLocalRing_valuationClosure (F := U) W harch
  have key : ∀ n, ∃ b, b ∈ H ∧ IsSeparable U b ∧
      (∀ σ : Ω ≃ₐ[U] Ω, ∀ x ∈ adjoin U {b}, W.valuation (σ x) = W.valuation x) ∧
      IsKrasnerApproximant W.valuation U t b ∧ W.valuation (t - b) < W.valuation (g n) := by
    intro n
    obtain ⟨a, hasep, hta, hak⟩ := happ _ ((W.valuation.ne_zero_iff).2 (hg0 n))
    obtain ⟨b, hbH, hbU, hR2, hsb, -, -, -, hR3⟩ :=
      exists_krasner_step W hUH hH (L := valuationClosure U W) (fun z hz => hz) hL ht
        (hasep.tower_top _) (fun σ hσ => hak (σ.restrictScalars U) hσ) (hg0 n)
    refine ⟨b, hbH, hbU, hR2, hR3, ?_⟩
    rw [show t - b = (t - a) + (a - b) by ring]
    exact Valuation.map_add_lt _ hta hsb
  choose b hbH hbsep hR2 hR3 hlt using key
  refine ⟨b, hbH, hbsep, hR2, hR3, fun γ hγ => ?_⟩
  obtain ⟨y, rfl⟩ := ValuationSubring.valuation_surjective W γ
  obtain ⟨n, hn⟩ := hg y ((W.valuation.ne_zero_iff).1 hγ)
  exact ⟨n, (hlt n).trans_le hn⟩

/-- **The named statement `T5CPTwoPrime.FactBKrasnerStep`** for the closure `L` of `U` (Volume 9, proof of Theorem 9.100.12, of the handbook), when the value group is archimedean, `U ⊆ H`, `H` is henselian and `t ∈ H`. -/
theorem factBKrasnerStep_of_henselian
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    {k : Type*} [Field k] [Algebra k Ω] {U H : IntermediateField k Ω} (hUH : U ≤ H)
    (hH : HenselianLocalRing (W.comap (algebraMap H Ω))) {t : Ω} (ht : t ∈ H) :
    T5CPTwoPrime.FactBKrasnerStep W.valuation U (valuationClosure U W) (H : Set Ω) t := by
  intro s hs hst γ hγ
  obtain ⟨y, rfl⟩ := ValuationSubring.valuation_surjective W γ
  obtain ⟨b, hbH, hbU, hR2, hsb, hclose, hmove, hconj, -⟩ :=
    exists_krasner_step W hUH hH (fun z hz => hz) (henselianLocalRing_valuationClosure W harch)
      ht hs hst ((W.valuation.ne_zero_iff).1 hγ)
  exact ⟨b, hbH, hbU, hR2, hsb, hclose, hmove, hconj⟩

end Krasner

section Corollary

open T5DescentStates T5RationalKrasnerTower T5KrasnerChartParts T5LemmaQF T5CPTwoPrime

universe u

variable {k F Ω : Type u} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω] [Algebra F Ω]
  [IsScalarTower k F Ω] [IsAlgClosed Ω]

/-- **The named statement `T5CPTwoPrime.TowerOfApproximable`** (Volume 9, Theorem 9.100.12, of the handbook) when the value group is archimedean. The field `H` is the henselization `F^h`, which contains `U = k(x, t₂)` and `t₁`. -/
theorem towerOfApproximable_of_arch (W : ValuationSubring Ω)
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    {m : ℕ} (x : Fin m → F) (t₁ t₂ : F) : TowerOfApproximable k W x t₁ t₂ := by
  set H := (henselizationOver (F := F) W).restrictScalars k
  have hH : HenselianLocalRing (W.comap (algebraMap H Ω)) :=
    henselianLocalRing_henselizationOver W
  have hmem : ∀ c : F, algebraMap F Ω c ∈ H := fun c =>
    (henselizationOver (F := F) W).algebraMap_mem c
  have hle : ∀ u : F, adjoin k (algebraMap F Ω '' insert u (Set.range x)) ≤ H := fun u => by
    rw [adjoin_le_iff]
    rintro _ ⟨c, -, rfl⟩
    exact hmem c
  exact ⟨fun h => exists_isKrasnerTower_of_henselian W harch (hle t₂) hH (hmem t₁) h,
    fun h => exists_isKrasnerTower_of_henselian W harch (hle t₁) hH (hmem t₂) h⟩

omit [IsAlgClosed Ω] in
/-- The named statement `T5CPTwoPrime.TowerChoices` follows from `T5CPTwoPrime.LemmaQFChoices`. -/
theorem towerChoices_of_lemmaQFChoices {W : ValuationSubring Ω} (h : LemmaQFChoices k F W)
    (U : Type*) [Field U] [Algebra U Ω] (H : Set Ω) (t : Ω) : TowerChoices k F W U H t :=
  fun _ _ => h

end Corollary

section Inputs

open T5DescentStates T5RationalKrasnerTower T5KrasnerChartParts T5LemmaQF T5CPTwoPrime

universe u

/-- **The smaller inputs of Corollary 9.100.17** (Volume 9 of the handbook). On each field of the data of T5-R in the class `T5CPTwoPrime.krasnerClassGeTwo`, `F` has a state, the isolation criterion (Theorem 9.87.5) holds, and the choices of Lemma QF (`T5CPTwoPrime.LemmaQFChoices`) hold. This is a named statement, not an axiom. -/
def CorollaryInputsQF (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        krasnerClassGeTwo k F Ω V W m x t₁ t₂ →
          (∃ (A : Subalgebra k F) (D : Finset A), IsState (W.comap (algebraMap F Ω)) A D) ∧
            IsolationCriterion k F W ∧ LemmaQFChoices k F W

/-- **The inputs of Corollary 9.100.17 from the smaller inputs** (Volume 9 of the handbook). Theorem B (`towerOfApproximable_of_arch`) holds in rank one, so `CorollaryInputsQF` gives `T5CPTwoPrime.CorollaryInputs`. -/
theorem corollaryInputs_of_qf {p : ℕ} (h : CorollaryInputsQF.{u} p) : CorollaryInputs.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd hK
  obtain ⟨hst, hiso, hqf⟩ := h hp k F Ω V W hW hk hV m x t₁ t₂ hd hK
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 →
      ∃ n : ℕ, W.valuation e ^ n < W.valuation y :=
    fun e y he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy
  exact ⟨hst, hiso, towerOfApproximable_of_arch W harch x t₁ t₂, fun _ _ => hqf, fun _ _ => hqf⟩

end Inputs

end T5TheoremB

end Singularity
