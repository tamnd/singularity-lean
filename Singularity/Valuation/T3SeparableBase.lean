/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3SeparableTower
import Mathlib.RingTheory.Unramified.Field

/-!
# A separable link after a purely inseparable base change

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B8 of the proof tree. It proves the first claim of Corollary 7.4.20 (Corollary 6.9.10) of Volume 9 of the handbook in the form on the fields `E_r`.

Let `k` be a perfect field of characteristic `p`, and let `F` be a finitely generated field over `k` with `trdeg_k F = m + 1`. Let `x ∈ F ^ m` be algebraically independent over `k`. In the handbook `F` is a field of the Setting, and the values of `x` are linearly independent over `ℚ`. Put `E_r = F^{p^r}(x)`. The first claim of Corollary 7.4.20 is that `F_r | K_r` is separable for some `r ≥ 0`, where `K_r = k(x^{1/p^r})` and `F_r = F(x^{1/p^r})`. The Frobenius map `φ_r` maps `F_r` onto `E_r` and `K_r` onto `K = k(x)` (Lemma 7.4.12, part 1, `Singularity.T3FrobeniusLink.map_closure_eq_towerField`). So the claim is that `E_r | K` is separable for some `r`. The handbook proof makes this step in its second paragraph. Here the claim is proved in this form, inside `F`.

## Main results

* `Singularity.T3SeparableBase.isSeparable_of_forall_kaehlerD_eq_zero`: a finite extension with no Kähler differentials is separable.
* `Singularity.T3SeparableBase.isSeparable_of_le_closure`: let `E ⊆ L ⊆ F`, let `F` be finite over `E`, and let `L = L^p(E)`. Then each element of `L` is separable over `E`.
* `Singularity.T3SeparableBase.relfinrank_closure_insert_eq`: if `s ∉ A` and `s ^ p ∈ A`, then `[A(s) : A] = p`.
* `Singularity.T3SeparableBase.relfinrank_towerField_top_le`: if `(x, t₀)` is algebraically independent, then `0 < [F : E_n] ≤ c p ^ n`, where `c = [F : k(x, t₀)]`.
* `Singularity.T3SeparableBase.exists_isSeparable_towerField`: Corollary 7.4.20, the first claim, in the form on `E_r`. There are `r ≥ 0` and `t ∈ E_r` such that `(x, t)` is algebraically independent over `k` and each element of `E_r` is separable over `k(x, t)`. So `E_r | K` is separable with `t`.

## The proof

The handbook takes the perfect field `P = ⋃ K_r`, a primitive element of `F.P` over `P(t)`, and its minimal polynomial. The proof here counts degrees. It does not need the field `P`.

Fix `t₀ ∈ F` such that `(x, t₀)` is algebraically independent. It exists because `trdeg_k F = m + 1`. Then `F` is finite over `M = k(x, t₀)`, of degree `c`. The field `E_n` contains `k`, `x` and `t₀ ^ p ^ n`, so `[E_n(t₀) : E_n] ≤ p ^ n` and `[F : E_n(t₀)] ≤ [F : M] = c`. Thus `[F : E_n] ≤ c p ^ n`.

Call `n` good if there is `t ∈ E_n`, transcendental over `k(x)`, with `E_n = E_{n+1}(t)`. Let `n` be bad. Put `w = t₀ ^ p ^ (n + 1) ∈ E_{n+1}`. If `E_n = E_{n+1}`, then `t = w` shows that `n` is good. So there is `a ∈ E_n` with `a ∉ E_{n+1}`. One of `a` and `a + w` is transcendental over `k(x)`. Call it `t`. Then `t ∉ E_{n+1}` and `t ^ p ∈ E_n^p ⊆ E_{n+1}`, so `[E_{n+1}(t) : E_{n+1}] = p`. Since `n` is bad, `E_{n+1}(t) ≠ E_n`. So `[E_n : E_{n+1}] ≥ 2p`. If the indices `0, ..., r - 1` are all bad, then `[F : E_r] ≥ (2p) ^ r`. With `r = c` this contradicts `[F : E_r] ≤ c p ^ r`, because `2 ^ c > c`.

So some `n` is good, with `t`. Then `E_n = E_{n+1}(t) = E_n^p(x, t)`, because `E_{n+1} = E_n^p(x)` (Lemma 7.4.21, part 1). The family `(x, t)` is algebraically independent and has `m + 1` elements, so it is a transcendence basis of `F`, and `F` is finite over `k(x, t)`. Each derivation of `E_n` over `k(x, t)` is zero on `E_n^p` and on `x, t`, so it is zero. A finite extension with no differentials is separable. So `E_n` is separable over `k(x, t)`.

## The scope

* The handbook states the claim for the fields `F_r` and `K_r`, which lie in the field `Ω`. Here it is stated for `E_r = φ_r(F_r)` and `K = φ_r(K_r)`, inside `F`. The second paragraph of the handbook proof uses it in this form.
* The values of `x` do not enter. The proof only needs that `x` is algebraically independent and that `trdeg_k F = m + 1`.
* The second claim of Corollary 7.4.20 needs Theorem 7.4.19. It is not proved here.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.4: Corollary 7.4.20 (Corollary 6.9.10), the first claim, Lemma 7.4.12, part 1 (Lemma 6.9.1, part 1), and Lemma 7.4.21, part 1 (Lemma 6.9.11).
* The handbook, Volume 9, Section 6.9: Corollary 6.9.10, Lemma 6.9.1 and Lemma 6.9.11.
* The handbook, Volume 9, Lemma 3.55.5 (a `p`-basis gives a separating transcendence basis).
-/

open Module IntermediateField Polynomial

namespace Singularity

namespace T3SeparableBase

open T3CompletionDegree T3InseparableBase T3SeparableTower

section Separable

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- **No derivations gives separability.** Let `L` be finite over a field `E`, and let each value of the universal derivation `d : L → Ω[L/E]` be zero. Then `L` is separable over `E`, since `L` is formally unramified over `E`. -/
theorem isSeparable_of_forall_kaehlerD_eq_zero (E L : Type*) [Field E] [Field L] [Algebra E L]
    [FiniteDimensional E L] (hD : ∀ g : L, KaehlerDifferential.D E L g = 0) :
    Algebra.IsSeparable E L := by
  have : Subsingleton (Ω[L⁄E]) := by
    refine ⟨fun ω ω' => ?_⟩
    have hω : ∀ ω : Ω[L⁄E], ω = 0 := by
      intro ω
      have hmem : ω ∈ Submodule.span L (Set.range (KaehlerDifferential.D E L)) := by
        rw [KaehlerDifferential.span_range_derivation]
        trivial
      induction hmem using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨g, rfl⟩ := hx
        exact hD g
      | zero => rfl
      | add x y _ _ hx hy => rw [hx, hy, add_zero]
      | smul c x _ hx => rw [hx, smul_zero]
    rw [hω ω, hω ω']
  have : Algebra.FormallyUnramified E L := ⟨inferInstance⟩
  exact Algebra.FormallyUnramified.isSeparable E L

/-- **Separability from `p`-th powers.** Volume 9, Lemma 3.55.5, part 2, of the handbook, in a relative form. Let `E ⊆ L ⊆ K`, let `K` be finite over `E`, and let `L` lie in the field that `L^p` and `E` generate. Then each element of `L` is separable over `E`. Each derivation of `L` over `E` is zero on `L^p` and on `E`, so it is zero, and a finite extension with no differentials is separable. -/
theorem isSeparable_of_le_closure (E : IntermediateField k K) [FiniteDimensional E K]
    {L : Subfield K} (hEL : ∀ e ∈ E, e ∈ L)
    (hL : L ≤ Subfield.closure ((L.map (frobenius K p) : Set K) ∪ (E : Set K))) :
    ∀ a ∈ L, IsSeparable E a := by
  obtain ⟨L', hL'⟩ : ∃ L' : IntermediateField E K, ∀ x, x ∈ L' ↔ x ∈ L :=
    ⟨L.toIntermediateField fun e => hEL _ e.2, fun _ => Iff.rfl⟩
  have hp0 : (p : L') = 0 := by
    apply (algebraMap L' K).injective
    rw [map_natCast, map_zero, CharP.cast_eq_zero]
  have hcl : Subfield.closure ((L.map (frobenius K p) : Set K) ∪ (E : Set K)) ≤ L := by
    refine Subfield.closure_le.2 (Set.union_subset ?_ fun e he => hEL e he)
    rintro _ ⟨b, hb, rfl⟩
    rw [frobenius_def]
    exact pow_mem hb p
  have mem : ∀ {a : K}, a ∈ L → a ∈ L' := fun h => (hL' _).2 h
  have hD : ∀ (a : K), a ∈ Subfield.closure ((L.map (frobenius K p) : Set K) ∪ (E : Set K)) →
      ∀ h : a ∈ L', KaehlerDifferential.D E L' ⟨a, h⟩ = 0 := by
    intro a ha
    induction ha using Subfield.closure_induction with
    | mem x hx =>
      intro h
      rcases hx with ⟨b, hb, rfl⟩ | he
      · have e1 : (⟨frobenius K p b, h⟩ : L') = (⟨b, mem hb⟩ : L') ^ p :=
          Subtype.ext (frobenius_def _ _)
        rw [e1, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul L', hp0, zero_smul]
      · have e1 : (⟨x, h⟩ : L') = algebraMap E L' ⟨x, he⟩ := Subtype.ext rfl
        rw [e1, Derivation.map_algebraMap]
    | one =>
      intro h
      exact (KaehlerDifferential.D E L').map_one_eq_zero
    | add x y hx hy ihx ihy =>
      intro h
      have e1 : (⟨x + y, h⟩ : L') = ⟨x, mem (hcl hx)⟩ + ⟨y, mem (hcl hy)⟩ := Subtype.ext rfl
      rw [e1, map_add, ihx, ihy, add_zero]
    | neg x hx ih =>
      intro h
      have e1 : (⟨-x, h⟩ : L') = -⟨x, mem (hcl hx)⟩ := Subtype.ext rfl
      rw [e1, map_neg, ih, neg_zero]
    | inv x hx ih =>
      intro h
      have e1 : (⟨x⁻¹, h⟩ : L') = (⟨x, mem (hcl hx)⟩ : L')⁻¹ := Subtype.ext rfl
      rw [e1, Derivation.leibniz_inv, ih, smul_zero]
    | mul x y hx hy ihx ihy =>
      intro h
      have e1 : (⟨x * y, h⟩ : L') = ⟨x, mem (hcl hx)⟩ * ⟨y, mem (hcl hy)⟩ := Subtype.ext rfl
      rw [e1, Derivation.leibniz, ihx, ihy, smul_zero, smul_zero, add_zero]
  have hD' : ∀ g : L', KaehlerDifferential.D E L' g = 0 :=
    fun g => hD g.1 (hL ((hL' _).1 g.2)) g.2
  have : Algebra.IsSeparable E L' := isSeparable_of_forall_kaehlerD_eq_zero E L' hD'
  intro a ha
  have h1 : IsSeparable E (⟨a, mem ha⟩ : L') := Algebra.IsSeparable.isSeparable E _
  have h2 := h1.map L'.val Subtype.val_injective
  simpa using h2

/-- **A `p`-th root has the degree `p`.** Let `A` be a subfield of `K`, and let `s ∉ A` with `s ^ p ∈ A`. Then `[A(s) : A] = p`. The polynomial `X ^ p - s ^ p` is irreducible over `A`, because `s ^ p` is not a `p`-th power in `A`. -/
theorem relfinrank_closure_insert_eq {A : Subfield K} {s : K} (hs : s ^ p ∈ A) (hsA : s ∉ A) :
    A.relfinrank (Subfield.closure (insert s (A : Set K))) = p := by
  have hle : A ≤ Subfield.closure (insert s (A : Set K)) :=
    fun a ha => Subfield.subset_closure (Set.mem_insert_of_mem _ ha)
  rw [Subfield.relfinrank_eq_finrank_of_le hle]
  have hr : Set.range (algebraMap A K) = (A : Set K) := by
    ext a
    exact ⟨fun ⟨b, hb⟩ => hb ▸ b.2, fun ha => ⟨⟨a, ha⟩, rfl⟩⟩
  have heq : Subfield.extendScalars hle = IntermediateField.adjoin A {s} := by
    apply IntermediateField.toSubfield_injective
    rw [Subfield.extendScalars_toSubfield, IntermediateField.adjoin_toSubfield, hr,
      Set.union_singleton]
  rw [heq]
  have hP : aeval s (X ^ p - C (⟨s ^ p, hs⟩ : A)) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_eq_zero.2 rfl
  have hmon : (X ^ p - C (⟨s ^ p, hs⟩ : A)).Monic := monic_X_pow_sub_C _ hp.out.ne_zero
  have hirr : Irreducible (X ^ p - C (⟨s ^ p, hs⟩ : A)) := by
    refine X_pow_sub_C_irreducible_of_prime hp.out fun b hb => hsA ?_
    have hbs : (b : K) ^ p = s ^ p := by
      have := congrArg (fun c : A => (c : K)) hb
      simpa using this
    have : (b : K) = s := frobenius_inj K p (by rw [frobenius_def, frobenius_def]; exact hbs)
    exact this ▸ b.2
  have hint : IsIntegral A s := ⟨_, hmon, by rw [← aeval_def]; exact hP⟩
  rw [IntermediateField.adjoin.finrank hint, ← minpoly.eq_of_irreducible_of_monic hirr hP hmon,
    natDegree_X_pow_sub_C]

/-- **A root of an element has a positive degree.** Let `A` be a subfield of `K`, let `q > 0`, and let `s ^ q ∈ A`. Then `[A(s) : A]` is finite and positive. -/
theorem relfinrank_closure_insert_pos {A : Subfield K} {s : K} {q : ℕ} (hq : 0 < q)
    (hs : s ^ q ∈ A) : 0 < A.relfinrank (Subfield.closure (insert s (A : Set K))) := by
  have hle : A ≤ Subfield.closure (insert s (A : Set K)) :=
    fun a ha => Subfield.subset_closure (Set.mem_insert_of_mem _ ha)
  rw [Subfield.relfinrank_eq_finrank_of_le hle]
  have hr : Set.range (algebraMap A K) = (A : Set K) := by
    ext a
    exact ⟨fun ⟨b, hb⟩ => hb ▸ b.2, fun ha => ⟨⟨a, ha⟩, rfl⟩⟩
  have heq : Subfield.extendScalars hle = IntermediateField.adjoin A {s} := by
    apply IntermediateField.toSubfield_injective
    rw [Subfield.extendScalars_toSubfield, IntermediateField.adjoin_toSubfield, hr,
      Set.union_singleton]
  rw [heq]
  have hP : aeval s (X ^ q - C (⟨s ^ q, hs⟩ : A)) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_eq_zero.2 rfl
  have hint : IsIntegral A s := ⟨_, monic_X_pow_sub_C _ hq.ne', by rw [← aeval_def]; exact hP⟩
  rw [IntermediateField.adjoin.finrank hint]
  exact minpoly.natDegree_pos hint

end Separable

section Tower

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
  [CharP k p] [PerfectRing k p] {m : ℕ} {x : Fin m → K}

/-- **`E_n` contains `k`.** Since `k` is perfect, each `c ∈ k` is a `p ^ n`-th power in `k`, so `c ∈ K^{p^n} ⊆ E_n`. -/
theorem algebraMap_mem_towerField (n : ℕ) (c : k) : algebraMap k K c ∈ towerField p x n := by
  have hc : (iterateFrobeniusEquiv k p n).symm c ^ p ^ n = c := by
    conv_rhs => rw [← (iterateFrobeniusEquiv k p n).apply_symm_apply c]
    rw [coe_iterateFrobeniusEquiv, iterateFrobenius_def]
  rw [← hc, map_pow]
  exact powField_le_towerField n (pow_mem_powField n _)

/-- **`k(S) ⊆ E_n`** for each set `S ⊆ E_n`. -/
theorem adjoin_le_towerField {n : ℕ} {S : Set K} (hS : S ⊆ towerField p x n) {a : K}
    (ha : a ∈ adjoin k S) : a ∈ towerField p x n := by
  have : (adjoin k S).toSubfield ≤ towerField p x n := by
    rw [adjoin_toSubfield]
    refine Subfield.closure_le.2 (Set.union_subset ?_ hS)
    rintro _ ⟨c, rfl⟩
    exact algebraMap_mem_towerField n c
  exact this ha

omit [Fact p.Prime] [CharP K p] [CharP k p] [PerfectRing k p] in
/-- **A transcendental element over `k(x)`.** If `trdeg_k K = m + 1` and `x ∈ K ^ m` is algebraically independent over `k`, then there is `t₀ ∈ K` such that `(x, t₀)` is algebraically independent over `k`. -/
theorem exists_algebraicIndependent_pairFamily (htr : Algebra.trdeg k K = m + 1)
    (hx : AlgebraicIndependent k x) : ∃ t : K, AlgebraicIndependent k (pairFamily x t) := by
  by_contra h
  push Not at h
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) K := ⟨fun a => by
    by_contra ha
    exact h a ((hx.option_iff_transcendental a).2 ha)⟩
  have hb := hx.isTranscendenceBasis_iff_isAlgebraic.2 halg
  have := hb.lift_cardinalMk_eq_trdeg
  rw [htr] at this
  have h' : ((m : ℕ) : Cardinal) = ((m + 1 : ℕ) : Cardinal) := by
    rw [Nat.cast_succ]
    simpa using this
  have h'' : m = m + 1 := by exact_mod_cast h'
  omega

omit [Fact p.Prime] [CharP K p] [CharP k p] [PerfectRing k p] in
/-- **`K` is finite over `k(x, t)`.** Let `K` be finitely generated over `k` with `trdeg_k K = m + 1`, and let `(x, t)` be algebraically independent over `k`. Then `(x, t)` is a transcendence basis, and `K` is finite over `k(x, t)`. -/
theorem finiteDimensional_adjoin_pairFamily [Algebra.EssFiniteType k K]
    (htr : Algebra.trdeg k K = m + 1) {t : K} (h : AlgebraicIndependent k (pairFamily x t)) :
    FiniteDimensional (adjoin k (Set.range (pairFamily x t))) K := by
  have hb : IsTranscendenceBasis k (pairFamily x t) :=
    h.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by rw [htr]; simp)
  have := hb.isAlgebraic_field
  have : Algebra.EssFiniteType (adjoin k (Set.range (pairFamily x t))) K :=
    Algebra.EssFiniteType.of_comp k _ K
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

/-- **A bound for `[K : E_n]`.** Let `K` be finitely generated over `k` with `trdeg_k K = m + 1`, let `(x, t₀)` be algebraically independent over `k`, and put `c = [K : k(x, t₀)]`. Then `0 < [K : E_n] ≤ c p ^ n`. -/
theorem relfinrank_towerField_top_le [Algebra.EssFiniteType k K]
    (htr : Algebra.trdeg k K = m + 1) {t₀ : K} (h₀ : AlgebraicIndependent k (pairFamily x t₀))
    (n : ℕ) :
    0 < (towerField p x n).relfinrank ⊤ ∧
      (towerField p x n).relfinrank ⊤ ≤
        finrank (adjoin k (Set.range (pairFamily x t₀))) K * p ^ n := by
  set M := adjoin k (Set.range (pairFamily x t₀))
  have := finiteDimensional_adjoin_pairFamily htr h₀
  set E := towerField p x n
  set E' := Subfield.closure (insert t₀ (E : Set K))
  have hEE' : E ≤ E' := fun a ha => Subfield.subset_closure (Set.mem_insert_of_mem _ ha)
  have ht₀ : t₀ ^ p ^ n ∈ E := powField_le_towerField n (pow_mem_powField n t₀)
  have hpn : 0 < p ^ n := pow_pos hp.out.pos n
  have h1 := relfinrank_closure_insert_le hpn ht₀
  have h1' := relfinrank_closure_insert_pos hpn ht₀
  have hME' : M.toSubfield ≤ E' := by
    rw [adjoin_toSubfield]
    refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
    · rintro _ ⟨c, rfl⟩
      exact hEE' (algebraMap_mem_towerField n c)
    · rw [range_pairFamily]
      rintro _ (rfl | ⟨i, rfl⟩)
      · exact Subfield.subset_closure (Set.mem_insert _ _)
      · exact hEE' (mem_towerField n i)
  have hc : M.toSubfield.relfinrank ⊤ = finrank M K := by
    rw [← IntermediateField.relfinrank_top_right, IntermediateField.relfinrank,
      IntermediateField.top_toSubfield]
  have hcpos : 0 < finrank M K := finrank_pos
  have h2 : E'.relfinrank ⊤ ∣ finrank M K := by
    rw [← hc]
    exact Subfield.relfinrank_dvd_of_le_left (C := ⊤) hME'
  have h2' : 0 < E'.relfinrank ⊤ := Nat.pos_of_dvd_of_pos h2 hcpos
  have h2'' : E'.relfinrank ⊤ ≤ finrank M K := Nat.le_of_dvd hcpos h2
  rw [← Subfield.relfinrank_mul_relfinrank hEE' le_top]
  refine ⟨Nat.mul_pos h1' h2', ?_⟩
  rw [mul_comm]
  exact Nat.mul_le_mul h2'' h1

omit [CharP k p] [PerfectRing k p] in
/-- **A bad index gives a large link.** Let `(x, t₀)` be algebraically independent over `k`, and assume that `[K : E_{n+1}]` is finite. Assume that `E_{n+1}(t) ≠ E_n` for each `t ∈ E_n` such that `(x, t)` is algebraically independent. Then `[E_n : E_{n+1}] ≥ 2p`. -/
theorem two_mul_le_relfinrank_of_forall_ne {t₀ : K}
    (h₀ : AlgebraicIndependent k (pairFamily x t₀)) (n : ℕ)
    (hpos : 0 < (towerField p x (n + 1)).relfinrank ⊤)
    (hbad : ∀ t ∈ towerField p x n, AlgebraicIndependent k (pairFamily x t) →
      Subfield.closure (insert t (towerField p x (n + 1) : Set K)) ≠ towerField p x n) :
    2 * p ≤ (towerField p x (n + 1)).relfinrank (towerField p x n) := by
  set E0 := towerField p x n
  set E1 := towerField p x (n + 1)
  have hE10 : E1 ≤ E0 := towerField_succ_le n
  have hx : AlgebraicIndependent k x := (AlgebraicIndependent.option_iff.1 h₀).1
  have ht₀ : Transcendental (Algebra.adjoin k (Set.range x)) t₀ :=
    (AlgebraicIndependent.option_iff.1 h₀).2
  set w := t₀ ^ p ^ (n + 1)
  have hw1 : w ∈ E1 := powField_le_towerField _ (pow_mem_powField _ t₀)
  have hw : Transcendental (Algebra.adjoin k (Set.range x)) w :=
    ht₀.pow (pow_pos hp.out.pos _)
  -- There is an element of `E_n` outside `E_{n+1}`.
  obtain ⟨a, ha0, ha1⟩ : ∃ a ∈ E0, a ∉ E1 := by
    by_contra hcon
    push Not at hcon
    refine hbad w (hE10 hw1) (AlgebraicIndependent.option_iff.2 ⟨hx, hw⟩) ?_
    rw [Set.insert_eq_of_mem (SetLike.mem_coe.2 hw1), Subfield.closure_eq]
    exact le_antisymm hE10 hcon
  -- An element of `E_n` outside `E_{n+1}` that is transcendental over `k(x)`.
  obtain ⟨t, ht0, ht1, htr⟩ : ∃ t ∈ E0, t ∉ E1 ∧ Transcendental (Algebra.adjoin k (Set.range x)) t := by
    by_cases ha : Transcendental (Algebra.adjoin k (Set.range x)) a
    · exact ⟨a, ha0, ha1, ha⟩
    · refine ⟨a + w, E0.add_mem ha0 (hE10 hw1), fun h => ha1 ?_, fun hsum => hw ?_⟩
      · have := E1.sub_mem h hw1
        rwa [add_sub_cancel_right] at this
      · have h1 := isAlgebraic_adjoin_iff.2 (not_not.1 ha)
        have h2 := isAlgebraic_adjoin_iff.2 hsum
        have h3 := (h2.isIntegral.sub h1.isIntegral).isAlgebraic
        rw [add_sub_cancel_left] at h3
        exact isAlgebraic_adjoin_iff.1 h3
  have htp : t ^ p ∈ E1 := by
    show t ^ p ∈ towerField p x (n + 1)
    rw [← closure_map_frobenius_union_eq (x := x) n]
    exact Subfield.subset_closure (Or.inl ⟨t, ht0, frobenius_def _ _⟩)
  set E' := Subfield.closure (insert t (E1 : Set K))
  have hE1E' : E1 ≤ E' := fun a ha => Subfield.subset_closure (Set.mem_insert_of_mem _ ha)
  have hE'E0 : E' ≤ E0 := Subfield.closure_le.2 (Set.insert_subset ht0 hE10)
  have hne : E' ≠ E0 := hbad t ht0 (AlgebraicIndependent.option_iff.2 ⟨hx, htr⟩)
  have hdeg : E1.relfinrank E' = p := relfinrank_closure_insert_eq htp ht1
  have hmul := Subfield.relfinrank_mul_relfinrank hE1E' hE'E0
  rw [hdeg] at hmul
  have hpos' : 0 < E1.relfinrank E0 := by
    have := Subfield.relfinrank_mul_relfinrank hE10 (le_top : E0 ≤ ⊤)
    rw [← this] at hpos
    exact Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have hne1 : E'.relfinrank E0 ≠ 1 := by
    rw [Ne, Subfield.relfinrank_eq_one_iff]
    exact fun h => hne (le_antisymm hE'E0 h)
  have hne0 : E'.relfinrank E0 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    omega
  have h2 : 2 ≤ E'.relfinrank E0 := by omega
  rw [← hmul, mul_comm 2 p]
  exact Nat.mul_le_mul_left p h2

/-- **A separable link after a purely inseparable base change.** Volume 9, Corollary 7.4.20 (Corollary 6.9.10), the first claim, of the handbook, in the form on the fields `E_r = φ_r(F_r)`. Let `k` be perfect, let `K` be finitely generated over `k` with `trdeg_k K = m + 1`, and let `x ∈ K ^ m` be algebraically independent over `k`. Then there are `r ≥ 0` and `t ∈ E_r = K^{p^r}(x)` such that `(x, t)` is algebraically independent over `k` and each element of `E_r` is separable over `k(x, t)`. So `E_r | k(x)` is separable with `t`. -/
theorem exists_isSeparable_towerField [Algebra.EssFiniteType k K]
    (htr : Algebra.trdeg k K = m + 1) (hx : AlgebraicIndependent k x) :
    ∃ (r : ℕ) (t : K), t ∈ towerField p x r ∧ AlgebraicIndependent k (pairFamily x t) ∧
      ∀ a ∈ towerField p x r, IsSeparable (adjoin k (Set.range (pairFamily x t))) a := by
  obtain ⟨t₀, h₀⟩ := exists_algebraicIndependent_pairFamily htr hx
  set c := finrank (adjoin k (Set.range (pairFamily x t₀))) K
  have key : ∃ n, ∃ t ∈ towerField p x n, AlgebraicIndependent k (pairFamily x t) ∧
      Subfield.closure (insert t (towerField p x (n + 1) : Set K)) = towerField p x n := by
    by_contra hcon
    push Not at hcon
    have hge : ∀ r, (2 * p) ^ r ≤ (towerField p x r).relfinrank ⊤ := by
      intro r
      induction r with
      | zero => rw [towerField_zero, Subfield.relfinrank_self, pow_zero]
      | succ r ih =>
        rw [← Subfield.relfinrank_mul_relfinrank (towerField_succ_le r) le_top, pow_succ']
        exact Nat.mul_le_mul
          (two_mul_le_relfinrank_of_forall_ne h₀ r
            (relfinrank_towerField_top_le htr h₀ (r + 1)).1 (hcon r)) ih
    have h1 := (hge c).trans (relfinrank_towerField_top_le htr h₀ c).2
    rw [mul_pow] at h1
    have h2 : 2 ^ c ≤ c := Nat.le_of_mul_le_mul_right h1 (pow_pos hp.out.pos c)
    exact absurd h2 (not_le.2 c.lt_two_pow_self)
  obtain ⟨n, t, ht, hind, hcl⟩ := key
  refine ⟨n, t, ht, hind, ?_⟩
  set E := adjoin k (Set.range (pairFamily x t))
  have := finiteDimensional_adjoin_pairFamily htr hind
  have hS : Set.range (pairFamily x t) ⊆ towerField p x n := by
    rw [range_pairFamily]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact ht
    · exact mem_towerField n i
  have hE1 : towerField p x (n + 1) ≤
      Subfield.closure (((towerField p x n).map (frobenius K p) : Set K) ∪ (E : Set K)) := by
    rw [← closure_map_frobenius_union_eq (x := x) n]
    refine Subfield.closure_mono (Set.union_subset_union_right _ ?_)
    rintro _ ⟨i, rfl⟩
    exact subset_adjoin k _ ⟨some i, rfl⟩
  refine isSeparable_of_le_closure E (fun e he => adjoin_le_towerField hS he) ?_
  conv_lhs => rw [← hcl]
  exact Subfield.closure_le.2 (Set.insert_subset
    (Subfield.subset_closure (Or.inr (subset_adjoin k _ ⟨none, rfl⟩))) hE1)

end Tower

end T3SeparableBase

end Singularity
