/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1AlgebraicMaximal
import Singularity.Valuation.T1ResidueField
import Singularity.Valuation.HenselianUnitRoots
import Singularity.Valuation.InertiaField
import Singularity.Valuation.T1TieObstruction
import Mathlib.FieldTheory.Relrank
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Tame extensions of the base field of Target T1

This file is part of the Lean proof of Target T1 (milestone S10). It treats the two hypotheses of `Singularity.isAlgebraicallyMaximalIn_t1Base` for the base field `K = B^h` = `Singularity.t1Base k ε`, where `k` is algebraically closed of characteristic `p`. Here `Ω` is the algebraic closure of the field of locally finite Hahn series, and `W` is its valuation ring.

## Main definitions

* `Singularity.KummerFamily W K p n Y`: a family `Y h` (`h ∈ ℤ^m`) of elements of `Ω` with `Y (h + h') = Y h * Y h'`, such that `Y (n • h)` is in `K`, the values of `K` are the values `v(Y (n • g))`, the map `h ↦ v(Y h)` is injective, the residue field of `Ω` comes from `n`-th powers of `K`, and `K` contains a primitive `n`-th root of unity. For `K = B^h` and `y_i ^ n = x_i` the family is `Y h = y ^ h` (`Singularity.kummerFamily_t1Base`).
* `Singularity.T1KummerArtinSchreierClosed k ε p`: for each `n` prime to `p` and each family `y` with `y_i ^ n = x_i`, the field `K(y)` has no immediate Artin-Schreier extension inside `Ω`.

## Main results

* `Singularity.KummerFamily.le_adjoin`: **a tame extension is spanned by monomials.** Let `F` be a finite extension of `K` inside `Ω` with `[F : K]` dividing `n`. Then `F` is generated over `K` by the monomials `Y h` that lie in `F`.
* `Singularity.tameCompositumImmediate_t1Base`: the hypothesis `Singularity.TameCompositumImmediate` holds for `K = B^h`.
* `Singularity.tameArtinSchreierClosed_t1Base`: the hypothesis `Singularity.TameArtinSchreierClosed` holds for `K = B^h` if `Singularity.T1KummerArtinSchreierClosed` holds.
* `Singularity.isAlgebraicallyMaximalIn_t1Base_of_kummer`: **`K` is algebraically maximal in `Ω`** if `Singularity.T1KummerArtinSchreierClosed` holds.
* `Singularity.isAlgebraicallyMaximalIn_of_isAlgebraicallyMaximalWithin`: the form `Singularity.IsAlgebraicallyMaximalWithin W F` of this file gives the form `Singularity.IsAlgebraicallyMaximalIn F W.valuation` of `Singularity.Valuation.KaplanskyAlgebraic`.
* `Singularity.t1AlgebraicallyMaximal_of_kummer`: `Singularity.T1AlgebraicallyMaximal k ε` holds if `Singularity.T1KummerArtinSchreierClosed` holds.
* `Singularity.isTranscendentalApproximationType_t1Base_of_kummer`: **H2 for `K = B^h`** if `Singularity.T1KummerArtinSchreierClosed` holds. This is the chain from the hypothesis to algebraic maximality, then to best approximations by the theorem of Kaplansky, then to H2.

## The proof

Let `F` be a finite extension of `K` inside `Ω` of degree `n` prime to `p`. Choose `y_i ∈ Ω` with `y_i ^ n = x_i` and put `Y h = y ^ h`.

Step 1 (values). Let `z ∈ F` be nonzero, of degree `d` over `K`. All conjugates of `z` have the value `v(z)`, because `K` is henselian. So `v(z) ^ d = v(N(z))` for the norm `N(z) ∈ K`, and `v(N(z)) = v(x ^ g) = v(Y (n • g))`. Since `d` divides `n`, `v(z) = v(Y h)` with `h = (n / d) • g` (`Singularity.KummerFamily.exists_valuation_eq`).

Step 2 (Kummer and Hensel). Let `z ∈ F` be nonzero with `v(Y h) = v(z)`. Then `u = z ^ n / x ^ h` has value `1`. Its residue is the residue of `c ^ n` for some `c ∈ K`, because the residue field is `k` and `k` is algebraically closed. Hensel's lemma in `F` gives `b ∈ F` with `b ^ n = u / c ^ n`, because `p` does not divide `n`. Then `(Y h) b c / z` is an `n`-th root of unity, so it is in `K`, and `Y h ∈ F` (`Singularity.KummerFamily.mem_of_valuation_eq`).

Step 3 (monomials). Let `F₀` be the field generated over `K` by the monomials `Y h ∈ F`. Steps 1 and 2 and the residue field show that `F` is immediate over `F₀`. The degree of each `β ∈ F` over `F₀` divides `n`, so it is prime to `p`. The trace lemma gives `β ∈ F₀`. So `F = F₀` (`Singularity.KummerFamily.le_adjoin`).

Step 4 (leading terms). A sum `∑ c_i Y (j_i)` with coefficients in a field `E` can be written so that no quotient `Y (j_i - j_i')` is in `E` (`Singularity.exists_sum_eq_of_distinct`). Suppose that the values of `E` are values `v(Y h)` with `Y h ∈ E`. Then the nonzero terms of such a sum have distinct values, and the term of largest value is a leading term (`Singularity.KummerFamily.exists_lead`).

Step 5 (`TameCompositumImmediate`). Let `E` be immediate over `K`. Each `z ∈ FE` is a sum `∑ e_i Y (j_i)` with `e_i ∈ E` and `Y (j_i) ∈ F`, by Step 3. Take the leading term `e Y j` and `a ∈ K` with `v(e - a) < v(e)`. Then `v(z - a Y j) < v(z)` and `a Y j ∈ F`.

Step 6 (`TameArtinSchreierClosed`). Let `θ ^ p - θ ∈ F` with `F(θ)` immediate over `F`. Let `K_n = K(y)`. Then `F ⊆ K_n` by Step 3, and the leading term argument with coefficients in `F(θ)` shows that `K_n(θ)` is immediate over `K_n`. The hypothesis `Singularity.T1KummerArtinSchreierClosed` gives `θ ∈ K_n`. Write `θ = ∑ c_i Y (j_i)` with `c_i ∈ K` as in Step 4. The leading term of each element of `F(θ)` has a monomial in `F`, because `F(θ)` is immediate over `F`. Remove the leading terms one by one: all monomials of `θ` are in `F`, so `θ ∈ F`.

## What is not proved

* The hypothesis `Singularity.T1KummerArtinSchreierClosed` is not proved here. It is Theorem A (`Singularity.artinSchreier_mem_t1Base`) for the field `K(x ^ (1 / n))`. The case `n = 1` is Theorem A for `K`.
* Target T1 is not proved here. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 5, Theorem 4.5.24, Step 3.
* The audit of H2 for `K = k(x)^h`, Section 5 (part (c)).
-/

open IntermediateField Module Polynomial

namespace Singularity

section Kummer

variable {Ω : Type*} [Field Ω] {σ : Type*}

/-- **Distinct values from distinct classes.** Let `E` be a subfield of `Ω` whose nonzero values are values `v(Y h)` with `Y h ∈ E`. If `c, c' ∈ E` are nonzero and `v(c Y j) = v(c' Y j')`, then `Y (j - j') ∈ E`. -/
theorem addChar_sub_mem_of_valuation_eq (W : ValuationSubring Ω) (E : Subfield Ω)
    (Y : AddChar (σ → ℤ) Ω) (hinj : ∀ h h', W.valuation (Y h) = W.valuation (Y h') → h = h')
    (hE : ∀ e ∈ E, e ≠ 0 → ∃ h, Y h ∈ E ∧ W.valuation e = W.valuation (Y h))
    {c c' : Ω} (hc : c ∈ E) (hc' : c' ∈ E) (hc0 : c ≠ 0) (hc0' : c' ≠ 0) {j j' : σ → ℤ}
    (hv : W.valuation (c * Y j) = W.valuation (c' * Y j')) : Y (j - j') ∈ E := by
  obtain ⟨h, hhE, hh⟩ := hE (c' / c) (div_mem hc' hc) (div_ne_zero hc0' hc0)
  have h1 : W.valuation c ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
  have h2 : W.valuation (Y j') ≠ 0 := (Valuation.ne_zero_iff _).2 (addChar_ne_zero Y j')
  have hYj : W.valuation (Y (j - j')) = W.valuation (Y h) := by
    rw [← hh, AddChar.map_sub_eq_div, map_div₀, map_div₀, div_eq_div_iff h2 h1, mul_comm,
      ← map_mul, ← map_mul, hv]
  rw [hinj _ _ hYj]
  exact hhE

/-- **The leading term of a sum.** Let the nonzero terms `f i` of a finite sum have distinct values, and let one term be nonzero. Then there is a nonzero term `f i` with `v(∑ f) = v(f i)` and `v(∑ f - f i) < v(f i)`. -/
theorem exists_lead (W : ValuationSubring Ω) {ι : Type*} (s : Finset ι) (f : ι → Ω)
    (hf : ∀ i ∈ s, ∀ i' ∈ s, f i ≠ 0 → W.valuation (f i) = W.valuation (f i') → i = i')
    (hne : ∃ i ∈ s, f i ≠ 0) :
    ∃ i ∈ s, f i ≠ 0 ∧ W.valuation (∑ i ∈ s, f i) = W.valuation (f i) ∧
      W.valuation (∑ i ∈ s, f i - f i) < W.valuation (f i) := by
  classical
  set v := W.valuation
  obtain ⟨i1, hi1, hf1⟩ := hne
  obtain ⟨i0, hi0, hmax⟩ := s.exists_max_image (fun i => v (f i)) ⟨i1, hi1⟩
  have h0 : f i0 ≠ 0 := by
    intro h
    have h' : v (f i1) ≤ 0 := by simpa [h] using hmax i1 hi1
    exact hf1 ((Valuation.zero_iff _).1 (le_antisymm h' zero_le))
  have hpos : v (f i0) ≠ 0 := (Valuation.ne_zero_iff _).2 h0
  have hlt : ∀ i ∈ s.erase i0, v (f i) < v (f i0) := by
    intro i hi
    obtain ⟨hne, his⟩ := Finset.mem_erase.1 hi
    refine lt_of_le_of_ne (hmax i his) fun heq => hne ?_
    by_cases hfi : f i = 0
    · rw [hfi, map_zero] at heq
      exact absurd heq.symm hpos
    · exact hf i his i0 hi0 hfi heq
  have hrest := v.map_sum_lt hpos hlt
  have hsum : ∑ i ∈ s, f i = f i0 + ∑ i ∈ s.erase i0, f i := (Finset.add_sum_erase s f hi0).symm
  refine ⟨i0, hi0, h0, ?_, ?_⟩
  · rw [hsum]
    exact v.map_add_eq_of_lt_left hrest
  · rw [hsum, add_sub_cancel_left]
    exact hrest

/-- **Merging the terms of a sum.** Let `E` be a subfield of `Ω`. Each sum `∑ c_i Y (j_i)` with `c_i ∈ E` is a sum `∑ c'_i Y (j_i)` over a smaller index set, with `c'_i ∈ E`, such that no quotient `Y (j_i - j_i')` of two distinct indices is in `E`. The terms with `Y (j_i - j_i') ∈ E` are merged into one term. -/
theorem exists_sum_eq_of_distinct (E : Subfield Ω) (Y : AddChar (σ → ℤ) Ω) {ι : Type*}
    (s : Finset ι) (c : ι → Ω) (j : ι → σ → ℤ) (hc : ∀ i ∈ s, c i ∈ E) :
    ∃ (s' : Finset ι) (c' : ι → Ω), s' ⊆ s ∧ (∀ i ∈ s', c' i ∈ E) ∧
      (∀ i ∈ s', ∀ i' ∈ s', Y (j i - j i') ∈ E → i = i') ∧
      ∑ i ∈ s, c i * Y (j i) = ∑ i ∈ s', c' i * Y (j i) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, -⟩
  · exact ⟨∅, c, subset_rfl, by simp, by simp, rfl⟩
  have : Nonempty ι := ⟨i₀⟩
  let L : AddSubgroup (σ → ℤ) :=
    { carrier := {h | Y h ∈ E}
      add_mem' := fun {a b} ha hb => by
        show Y (a + b) ∈ E
        rw [AddChar.map_add_eq_mul]
        exact mul_mem ha hb
      zero_mem' := by
        show Y 0 ∈ E
        rw [AddChar.map_zero_eq_one]
        exact one_mem E
      neg_mem' := fun {a} ha => by
        show Y (-a) ∈ E
        rw [AddChar.map_neg_eq_inv]
        exact inv_mem ha }
  have hL : ∀ a b : σ → ℤ, (a : (σ → ℤ) ⧸ L) = b ↔ Y (a - b) ∈ E := by
    intro a b
    rw [QuotientAddGroup.eq]
    show Y (-a + b) ∈ E ↔ Y (a - b) ∈ E
    rw [show -a + b = -(a - b) by abel, AddChar.map_neg_eq_inv, inv_mem_iff]
  let g : ι → (σ → ℤ) ⧸ L := fun i => (j i : (σ → ℤ) ⧸ L)
  let ρ : (σ → ℤ) ⧸ L → ι := Function.invFunOn g s
  have hρs : ∀ q ∈ s.image g, ρ q ∈ s := fun q hq => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hq
    exact Function.invFunOn_mem ⟨i, hi, rfl⟩
  have hρg : ∀ q ∈ s.image g, g (ρ q) = q := fun q hq => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hq
    exact Function.invFunOn_eq ⟨i, hi, rfl⟩
  let c' : ι → Ω := fun i => ∑ i' ∈ s with g i' = g i, c i' * Y (j i' - j i)
  refine ⟨(s.image g).image ρ, c', ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hi
    exact hρs q hq
  · intro i _
    refine sum_mem fun i' hi' => ?_
    obtain ⟨hi's, hg⟩ := Finset.mem_filter.1 hi'
    exact mul_mem (hc i' hi's) ((hL _ _).1 hg)
  · intro i hi i' hi' h
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hi'
    have h' : g (ρ q) = g (ρ q') := (hL _ _).2 h
    rw [hρg q hq, hρg q' hq'] at h'
    rw [h']
  · have hinj : Set.InjOn ρ (s.image g : Set ((σ → ℤ) ⧸ L)) := by
      intro q hq q' hq' h
      rw [← hρg q hq, ← hρg q' hq', h]
    rw [Finset.sum_image hinj,
      ← Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem g hi)
        (fun i => c i * Y (j i))]
    refine Finset.sum_congr rfl fun q hq => ?_
    show _ = (∑ i' ∈ s with g i' = g (ρ q), c i' * Y (j i' - j (ρ q))) * Y (j (ρ q))
    rw [Finset.sum_mul, hρg q hq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ← AddChar.map_add_eq_mul, sub_add_cancel]

/-- **Sums of monomials.** Let `E` and `F` be intermediate fields of `Ω / K`, and let `Y (n • j) ∈ E` for each `j`. Each element of the field generated over `E` by the monomials `Y j ∈ F` is a finite sum `∑ c_i Y (j_i)` with `c_i ∈ E` and `Y (j_i) ∈ F`. -/
theorem exists_sum_of_mem_adjoin {K : Type*} [Field K] [Algebra K Ω] (Y : AddChar (σ → ℤ) Ω)
    (E F : IntermediateField K Ω) {n : ℕ} (hn : n ≠ 0) (hY : ∀ j, Y (n • j) ∈ E) {z : Ω}
    (hz : z ∈ adjoin E {x | x ∈ F ∧ ∃ j, Y j = x}) :
    ∃ (N : ℕ) (c : Fin N → Ω) (j : Fin N → σ → ℤ), (∀ i, c i ∈ E) ∧ (∀ i, Y (j i) ∈ F) ∧
      z = ∑ i, c i * Y (j i) := by
  set T : Set Ω := {x | x ∈ F ∧ ∃ j, Y j = x}
  have halg : ∀ x ∈ T, IsAlgebraic E x := by
    rintro x ⟨-, j, rfl⟩
    have h1 : IsIntegral E (Y j ^ n) := by
      rw [← AddChar.map_nsmul_eq_pow]
      exact (isIntegral_algebraMap : IsIntegral E (algebraMap E Ω ⟨_, hY j⟩))
    exact (IsIntegral.of_pow (Nat.pos_of_ne_zero hn) h1).isAlgebraic
  let M : Submonoid Ω :=
    { carrier := T
      mul_mem' := by
        rintro _ _ ⟨ha, j, rfl⟩ ⟨hb, j', rfl⟩
        exact ⟨mul_mem ha hb, j + j', AddChar.map_add_eq_mul Y j j'⟩
      one_mem' := ⟨one_mem F, 0, AddChar.map_zero_eq_one Y⟩ }
  have hz' : z ∈ Algebra.adjoin E T := by
    rw [← adjoin_toSubalgebra_of_isAlgebraic halg]
    exact hz
  have hz'' : z ∈ Subalgebra.toSubmodule (Algebra.adjoin E T) := hz'
  rw [Algebra.adjoin_eq_span] at hz''
  obtain ⟨N, f, g, hfg⟩ := Submodule.mem_span_set'.1 hz''
  have hgT : ∀ i, ((g i : Submonoid.closure T) : Ω) ∈ F ∧ ∃ j, Y j = (g i : Ω) := fun i =>
    (Submonoid.closure_le (S := M)).2 subset_rfl (g i).2
  choose hF j hj using hgT
  refine ⟨N, fun i => (f i : Ω), j, fun i => (f i).2, fun i => by rw [hj i]; exact hF i, ?_⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, hj i]
  rfl

/-- **An `n`-th root by Hensel's lemma.** Let `N` be a field with a valuation `w` whose valuation ring is henselian, and let `w(n) = 1`. Each `a ∈ N` with `w(a - 1) < 1` is an `n`-th power in `N`. -/
theorem exists_pow_eq_of_valuation_sub_one_lt_one {N Γ₀ : Type*} [Field N]
    [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation N Γ₀)
    [HenselianLocalRing w.valuationSubring] {n : ℕ} (hn : w (n : N) = 1) {a : N}
    (ha : w (a - 1) < 1) : ∃ b : N, b ^ n = a := by
  set A := w.valuationSubring
  have hEq := Valuation.isEquiv_valuation_valuationSubring w
  have hlt : A.valuation (a - 1) < 1 := by
    have h := (hEq 1 (a - 1)).not
    rw [map_one, map_one, not_le, not_le] at h
    exact h.1 ha
  have hle : w a ≤ 1 := by
    have h : a = (a - 1) + 1 := by ring
    rw [h]
    exact (w.map_add _ _).trans (max_le ha.le (map_one w).le)
  have hmem : a ∈ A := (Valuation.mem_valuationSubring_iff w a).2 hle
  have hmax : (⟨a, hmem⟩ : A) - 1 ∈ IsLocalRing.maximalIdeal A :=
    (ValuationSubring.valuation_lt_one_iff A _).2 hlt
  have hunit : IsUnit (n : A) := by
    rw [ValuationSubring.valuation_eq_one_iff]
    have h1 := (hEq (n : N) 1).1 (le_of_eq (by rw [hn, map_one]))
    have h2 := (hEq 1 (n : N)).1 (le_of_eq (by rw [hn, map_one]))
    rw [map_one] at h1 h2
    simpa using le_antisymm h1 h2
  obtain ⟨b, hb, -⟩ := exists_pow_eq_of_sub_one_mem hunit hmax
  refine ⟨b, ?_⟩
  have h := congrArg (fun x : A => (x : N)) hb
  simpa using h

variable [IsAlgClosed Ω]

/-- **The value of the norm.** Let `K` be a henselian subfield of the algebraically closed field `Ω`, and let `z` be integral over `K` of degree `d`. All conjugates of `z` have the value `v(z)`, so `v(z) ^ d` is the value of the constant coefficient of the minimal polynomial. -/
theorem valuation_pow_natDegree_minpoly (W : ValuationSubring Ω) {K : Type*} [Field K]
    [Algebra K Ω] [HenselianLocalRing (W.comap (algebraMap K Ω))] {z : Ω} (hz : IsIntegral K z) :
    W.valuation z ^ (minpoly K z).natDegree =
      W.valuation (algebraMap K Ω ((minpoly K z).coeff 0)) := by
  set f := minpoly K z
  have hmon : (f.map (algebraMap K Ω)).Monic := (minpoly.monic hz).map _
  have hsp : (f.map (algebraMap K Ω)).Splits := IsAlgClosed.splits _
  have hcard : (f.map (algebraMap K Ω)).roots.card = f.natDegree := by
    rw [← hsp.natDegree_eq_card_roots, natDegree_map]
  have hroots : ∀ r ∈ (f.map (algebraMap K Ω)).roots, W.valuation r = W.valuation z := by
    intro r hr
    have hr' : aeval r f = 0 := by
      rw [mem_roots hmon.ne_zero, IsRoot, eval_map_algebraMap] at hr
      exact hr
    exact valuation_eq_of_isConjRoot_of_henselian W hz (isConjRoot_of_aeval_eq_zero hz hr')
  rw [← coeff_map, hsp.coeff_zero_eq_prod_roots_of_monic hmon, map_mul, Valuation.map_pow,
    Valuation.map_neg, Valuation.map_one, one_pow, one_mul, map_multiset_prod,
    Multiset.map_congr rfl hroots, Multiset.map_const', Multiset.prod_replicate, hcard]

omit [IsAlgClosed Ω] in
/-- An irreducible polynomial of degree prime to `p` over a field of characteristic `p` is separable. -/
theorem isSeparable_of_natDegree_coprime {L : Type*} [Field L] [Algebra L Ω] {p : ℕ}
    [hp : Fact p.Prime] [CharP L p] {β : Ω} (hint : IsIntegral L β)
    (hn : (minpoly L β).natDegree.Coprime p) : IsSeparable L β := by
  obtain ⟨m, g, hgs, hge⟩ :=
    exists_separable_of_irreducible p (minpoly.irreducible hint) hp.out.ne_zero
  rcases m with _ | m
  · rw [pow_zero, expand_one] at hge
    rw [IsSeparable, ← hge]
    exact hgs
  · exfalso
    have hdeg := congrArg natDegree hge
    rw [natDegree_expand] at hdeg
    have hdvd : p ∣ (minpoly L β).natDegree := by
      rw [← hdeg]
      exact dvd_mul_of_dvd_right (dvd_pow_self p (Nat.succ_ne_zero m)) _
    exact (Nat.Prime.coprime_iff_not_dvd hp.out).1 hn.symm hdvd

/-- **The trace lemma for an intermediate field.** This is `Singularity.mem_of_isImmediateIn_of_coprime` for an intermediate field `L` of `Ω / K` in place of a subfield. -/
theorem mem_of_isImmediateIn_of_coprime_of_le {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]
    (W : ValuationSubring Ω) {K : Subfield Ω} (L : IntermediateField K Ω)
    [HenselianLocalRing (W.valuation.valuationSubring.comap (algebraMap L Ω))] {β : Ω}
    (hsep : IsSeparable L β) (hn : (minpoly L β).natDegree.Coprime p)
    (hβ : IsImmediateWithin W L (adjoin L {β} : Set Ω)) : β ∈ L := by
  have hint : IsIntegral L β := hsep.isIntegral
  have hsp : ((minpoly L β).map (algebraMap L Ω)).Splits := IsAlgClosed.splits _
  set f := minpoly L β with hf
  set n := f.natDegree with hndef
  have : CharP L p := (algebraMap L Ω).charP (algebraMap L Ω).injective p
  have hmon : f.Monic := minpoly.monic hint
  have hcard : (f.map (algebraMap L Ω)).roots.card = n := by
    rw [← hsp.natDegree_eq_card_roots, natDegree_map]
  have hsum : algebraMap L Ω f.nextCoeff = -(f.map (algebraMap L Ω)).roots.sum := by
    rw [← nextCoeff_map (algebraMap L Ω).injective]
    exact hsp.nextCoeff_eq_neg_sum_roots_of_monic (hmon.map _)
  have hnL : (n : L) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff L p]
    exact fun h => (Nat.Prime.coprime_iff_not_dvd hp.out).1 hn.symm h
  set b : L := -f.nextCoeff / n with hb
  have hkey : (n : Ω) * (β - algebraMap L Ω b) =
      ((f.map (algebraMap L Ω)).roots.map fun r => β - r).sum := by
    have hnΩ : (n : Ω) ≠ 0 := by
      rw [← map_natCast (algebraMap L Ω)]
      exact (_root_.map_ne_zero _).2 hnL
    have hroots : (f.map (algebraMap L Ω)).roots.sum = -algebraMap L Ω f.nextCoeff := by
      rw [hsum, neg_neg]
    rw [Multiset.sum_map_sub, Multiset.map_const', Multiset.sum_replicate, hcard, nsmul_eq_mul,
      Multiset.map_id', hroots, hb, map_div₀, map_neg, map_natCast, mul_sub]
    congr 1
    field_simp
  have hconj : ∀ r ∈ (f.map (algebraMap L Ω)).roots, ∀ a : L,
      W.valuation (r - algebraMap L Ω a) = W.valuation (β - algebraMap L Ω a) := by
    intro r hr a
    have hr' : aeval r f = 0 := by
      rw [mem_roots (hmon.map _).ne_zero, IsRoot, eval_map_algebraMap] at hr
      exact hr
    have h := valuation_aeval_eq_of_isConjRoot W.valuation hsep hsp
      (isConjRoot_of_aeval_eq_zero hint hr') (X - C a)
    simpa using h
  have hle : ∀ a : L, W.valuation (β - algebraMap L Ω b) ≤ W.valuation (β - algebraMap L Ω a) := by
    intro a
    have h1 : W.valuation ((n : Ω) * (β - algebraMap L Ω b)) =
        W.valuation (β - algebraMap L Ω b) := by
      rw [map_mul, valuation_natCast_eq_one_of_coprime W.valuation hn, one_mul]
    rw [← h1, hkey]
    refine valuation_multiset_sum_le W.valuation fun x hx => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    have hsub : β - r = (β - algebraMap L Ω a) - (r - algebraMap L Ω a) := by ring
    rw [hsub]
    exact (Valuation.map_sub _ _ _).trans (by rw [hconj r hr a, max_self])
  by_contra hβL
  have hz0 : β - algebraMap L Ω b ≠ 0 := by
    intro h
    apply hβL
    rw [sub_eq_zero.1 h]
    exact b.2
  have hzmem : β - algebraMap L Ω b ∈ (adjoin L {β} : Set Ω) :=
    sub_mem (mem_adjoin_simple_self L β) (IntermediateField.algebraMap_mem _ b)
  obtain ⟨a, ha, hlt⟩ := hβ _ hzmem hz0
  have h2 := hle (b + ⟨a, ha⟩)
  rw [map_add] at h2
  have h3 : β - (algebraMap L Ω b + algebraMap L Ω ⟨a, ha⟩) = β - algebraMap L Ω b - a := by
    rw [sub_add_eq_sub_sub]
    rfl
  rw [h3] at h2
  exact not_lt_of_ge h2 hlt

omit [IsAlgClosed Ω] in
/-- An element of a finite intermediate field is integral. -/
theorem isIntegral_of_mem {K : Type*} [Field K] [Algebra K Ω] (F : IntermediateField K Ω)
    [FiniteDimensional K F] {x : Ω} (hx : x ∈ F) : IsIntegral K x :=
  (Algebra.IsIntegral.isIntegral (⟨x, hx⟩ : F)).map (IsScalarTower.toAlgHom K F Ω)

end Kummer

section Bridge

variable {Ω : Type*} [Field Ω]

/-- **The two forms of algebraic maximality.** Let `F` be a subfield of `Ω` with `Singularity.IsAlgebraicallyMaximalWithin W F`. Then `F` is algebraically maximal in `Ω` in the sense of `Singularity.IsAlgebraicallyMaximalIn` for the valuation of `W`. Let `E` be an algebraic intermediate field that is immediate in this sense, and let `α ∈ E`. Each nonzero `z ∈ F(α)` has the value of some `c ∈ F`, and `z / c` has value `1`. So there is `d ∈ F` with `v(z / c - d) < 1`, and then `v(z - c d) < v(z)`. Thus `F(α)` is immediate over `F` in the sense of `Singularity.IsImmediateWithin`, and `α ∈ F`. -/
theorem isAlgebraicallyMaximalIn_of_isAlgebraicallyMaximalWithin (W : ValuationSubring Ω)
    (F : Subfield Ω) (h : IsAlgebraicallyMaximalWithin W F) :
    IsAlgebraicallyMaximalIn F W.valuation := by
  intro E hEalg hEimm
  rw [eq_bot_iff]
  intro α hα
  have hαF : α ∈ F := by
    refine h α (IntermediateField.isAlgebraic_iff.1
      (Algebra.IsAlgebraic.isAlgebraic (⟨α, hα⟩ : E))) ?_
    intro z hz hz0
    have hzE : z ∈ E := adjoin_simple_le_iff.2 hα hz
    obtain ⟨c, hc⟩ := hEimm.1 z hzE hz0
    have hc0 : (c : Ω) ≠ 0 := by
      intro h0
      have h1 : W.valuation z = 0 := by
        rw [hc]
        exact (Valuation.zero_iff _).2 h0
      exact hz0 ((Valuation.zero_iff _).1 h1)
    have hcv : W.valuation (c : Ω) ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
    have hyE : z / c ∈ E := div_mem hzE (E.algebraMap_mem c)
    have hy1 : W.valuation (z / c) = 1 := by
      rw [map_div₀, hc]
      exact div_self hcv
    obtain ⟨d, hd⟩ := hEimm.2 (z / c) hyE hy1
    refine ⟨((c * d : F) : Ω), (c * d).2, ?_⟩
    have heq : z - ((c * d : F) : Ω) = (c : Ω) * (z / c - algebraMap F Ω d) := by
      rw [Subfield.coe_mul, mul_sub, mul_div_cancel₀ _ hc0]
      rfl
    rw [heq, map_mul, hc]
    calc W.valuation (c : Ω) * W.valuation (z / c - algebraMap F Ω d)
        < W.valuation (c : Ω) * 1 := mul_lt_mul_of_pos_left hd (zero_lt_iff.2 hcv)
      _ = W.valuation (algebraMap F Ω c) := mul_one _
  exact ⟨⟨α, hαF⟩, rfl⟩

end Bridge

section Family

variable {Ω : Type*} [Field Ω] {σ : Type*}

/-- **A Kummer family over `K`.** The family `Y h` (`h ∈ ℤ^σ`) of elements of `Ω` has `Y (h + h') = Y h * Y h'`. It is a Kummer family of exponent `n` over the subfield `K` for the valuation ring `W` if the following holds. The exponent `n` is prime to `p`. Each `Y (n • j)` is in `K`. The values of `K` are the values `v(Y (n • g))`. The map `h ↦ v(Y h)` is injective. Each element of `Ω` of value `1` has the residue of `c ^ n` for some `c ∈ K`. The field `K` contains a primitive `n`-th root of unity. For `K = B^h` the family `Y h = y ^ h` with `y_i ^ n = x_i` is a Kummer family (`Singularity.kummerFamily_t1Base`). -/
structure KummerFamily (W : ValuationSubring Ω) (K : Subfield Ω) (p n : ℕ)
    (Y : AddChar (σ → ℤ) Ω) : Prop where
  /-- The exponent is prime to `p`. -/
  coprime : n.Coprime p
  /-- The `n`-th powers of the monomials are in `K`. -/
  pow_mem : ∀ j, Y (n • j) ∈ K
  /-- The values of `K` are the values of the `n`-th powers of the monomials. -/
  valuation_eq : ∀ c ∈ K, c ≠ 0 → ∃ g, W.valuation c = W.valuation (Y (n • g))
  /-- Distinct monomials have distinct values. -/
  injective : ∀ h h', W.valuation (Y h) = W.valuation (Y h') → h = h'
  /-- The residues of the elements of value `1` are residues of `n`-th powers of `K`. -/
  residue : ∀ y : Ω, W.valuation y = 1 → ∃ c ∈ K, W.valuation (y - c ^ n) < 1
  /-- The field `K` contains a primitive `n`-th root of unity. -/
  root : ∃ ζ ∈ K, IsPrimitiveRoot ζ n

namespace KummerFamily

variable {W : ValuationSubring Ω} {K : Subfield Ω} {p n : ℕ} {Y : AddChar (σ → ℤ) Ω}

/-- The exponent is not zero. -/
theorem ne_zero [hp : Fact p.Prime] (hY : KummerFamily W K p n Y) : n ≠ 0 := by
  rintro rfl
  have h := hY.coprime
  rw [Nat.coprime_zero_left] at h
  exact hp.out.one_lt.ne' h

/-- The values of `K` are values of monomials in `K`. -/
theorem exists_valuation_eq_of_mem (hY : KummerFamily W K p n Y) {c : Ω} (hc : c ∈ K)
    (hc0 : c ≠ 0) : ∃ h, Y h ∈ K ∧ W.valuation c = W.valuation (Y h) :=
  let ⟨g, hg⟩ := hY.valuation_eq c hc hc0
  ⟨n • g, hY.pow_mem g, hg⟩

/-- **The leading term of a sum with distinct classes.** Let `E` be a subfield whose nonzero values are values `v(Y h)` with `Y h ∈ E`. Let `∑ c_i Y (j_i)` have coefficients in `E` and no quotient `Y (j_i - j_i')` in `E`. If some `c_i` is nonzero, then there is a leading term. -/
theorem exists_lead (hY : KummerFamily W K p n Y) (E : Subfield Ω)
    (hE : ∀ e ∈ E, e ≠ 0 → ∃ h, Y h ∈ E ∧ W.valuation e = W.valuation (Y h)) {ι : Type*}
    (s : Finset ι) (c : ι → Ω) (j : ι → σ → ℤ) (hc : ∀ i ∈ s, c i ∈ E)
    (hd : ∀ i ∈ s, ∀ i' ∈ s, Y (j i - j i') ∈ E → i = i') (hne : ∃ i ∈ s, c i ≠ 0) :
    ∃ i ∈ s, c i ≠ 0 ∧
      W.valuation (∑ i ∈ s, c i * Y (j i)) = W.valuation (c i * Y (j i)) ∧
      W.valuation (∑ i ∈ s, c i * Y (j i) - c i * Y (j i)) < W.valuation (c i * Y (j i)) := by
  have hf : ∀ i ∈ s, ∀ i' ∈ s, c i * Y (j i) ≠ 0 →
      W.valuation (c i * Y (j i)) = W.valuation (c i' * Y (j i')) → i = i' := by
    intro i hi i' hi' h0 hv
    have hci : c i ≠ 0 := left_ne_zero_of_mul h0
    have hci' : c i' ≠ 0 := by
      intro h
      rw [h, zero_mul, map_zero, Valuation.zero_iff] at hv
      exact h0 hv
    exact hd i hi i' hi'
      (addChar_sub_mem_of_valuation_eq W E Y hY.injective hE (hc i hi) (hc i' hi') hci hci' hv)
  obtain ⟨i1, hi1, hc1⟩ := hne
  obtain ⟨i, hi, h0, hv, hlt⟩ := Singularity.exists_lead W s (fun i => c i * Y (j i)) hf
    ⟨i1, hi1, mul_ne_zero hc1 (addChar_ne_zero Y _)⟩
  exact ⟨i, hi, left_ne_zero_of_mul h0, hv, hlt⟩

/-- **The induction on leading terms** (Step 6). Let `G` be a subfield of `Ω` that contains `K` and a set `S`. Suppose that for each nonzero `w ∈ G` and each nonzero term `c Y j` with `c ∈ K` and `v(w) = v(c Y j)`, the monomial `Y j` is in `S`. Let `∑ c_i Y (j_i) ∈ G` with `c_i ∈ K` and no quotient `Y (j_i - j_i')` in `K`. Then `Y (j_i) ∈ S` for each `i` with `c_i ≠ 0`. -/
theorem mem_of_sum_mem (hY : KummerFamily W K p n Y) (G : Subfield Ω) (S : Set Ω)
    (hKG : ∀ c ∈ K, c ∈ G) (hSG : ∀ x ∈ S, x ∈ G)
    (hG : ∀ w ∈ G, w ≠ 0 → ∀ c ∈ K, c ≠ 0 → ∀ j, W.valuation w = W.valuation (c * Y j) → Y j ∈ S)
    {ι : Type*} (s : Finset ι) (c : ι → Ω) (j : ι → σ → ℤ) (hc : ∀ i ∈ s, c i ∈ K)
    (hd : ∀ i ∈ s, ∀ i' ∈ s, Y (j i - j i') ∈ K → i = i') (hs : ∑ i ∈ s, c i * Y (j i) ∈ G) :
    ∀ i ∈ s, c i ≠ 0 → Y (j i) ∈ S := by
  classical
  revert hc hd hs
  induction s using Finset.strongInduction with
  | H s ih =>
  intro hc hd hs i hi hci
  obtain ⟨i0, hi0, hc0, hv, hlt⟩ := hY.exists_lead K (fun e he he0 => hY.exists_valuation_eq_of_mem he he0)
    s c j hc hd ⟨i, hi, hci⟩
  have hsum0 : ∑ i ∈ s, c i * Y (j i) ≠ 0 := by
    intro h0
    rw [h0, map_zero, eq_comm, Valuation.zero_iff] at hv
    exact mul_ne_zero hc0 (addChar_ne_zero Y _) hv
  have hYi0 : Y (j i0) ∈ S := hG _ hs hsum0 (c i0) (hc i0 hi0) hc0 (j i0) hv
  by_cases hii : i = i0
  · rw [hii]
    exact hYi0
  refine ih (s.erase i0) (Finset.erase_ssubset hi0)
    (fun i hi => hc i (Finset.mem_of_mem_erase hi))
    (fun i hi i' hi' => hd i (Finset.mem_of_mem_erase hi) i' (Finset.mem_of_mem_erase hi')) ?_ i
    (Finset.mem_erase.2 ⟨hii, hi⟩) hci
  rw [Finset.sum_erase_eq_sub hi0]
  exact sub_mem hs (mul_mem (hKG _ (hc i0 hi0)) (hSG _ hYi0))

variable [hp : Fact p.Prime] [CharP Ω p]

/-- **Kummer and Hensel** (Step 2). Let `F` be a henselian intermediate field of `Ω / K`. If `z ∈ F` is nonzero and `v(Y h) = v(z)`, then `Y h ∈ F`. -/
theorem mem_of_valuation_eq (hY : KummerFamily W K p n Y) (F : IntermediateField K Ω)
    [HenselianLocalRing (W.comap (algebraMap F Ω))] {z : Ω} (hz : z ∈ F) (hz0 : z ≠ 0)
    {h : σ → ℤ} (hv : W.valuation (Y h) = W.valuation z) : Y h ∈ F := by
  set v := W.valuation
  have hn0 : n ≠ 0 := hY.ne_zero
  have hKF : ∀ c ∈ K, c ∈ F := fun c hc => F.algebraMap_mem (⟨c, hc⟩ : K)
  have hvz : v z ≠ 0 := (Valuation.ne_zero_iff _).2 hz0
  have hYn0 : Y (n • h) ≠ 0 := addChar_ne_zero Y _
  set u := z ^ n / Y (n • h) with hu
  have huF : u ∈ F := div_mem (_root_.pow_mem hz n) (hKF _ (hY.pow_mem h))
  have hvu : v u = 1 := by
    rw [hu, map_div₀, map_pow, AddChar.map_nsmul_eq_pow, map_pow, hv, div_self (pow_ne_zero _ hvz)]
  obtain ⟨c, hcK, hc⟩ := hY.residue u hvu
  have hvc : v (c ^ n) = 1 := by
    rw [← hvu]
    refine Valuation.map_eq_of_sub_lt _ ?_
    rwa [Valuation.map_sub_swap, hvu]
  have hc0 : c ^ n ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hvc
    exact zero_ne_one hvc
  have hc0' : c ≠ 0 := fun h0 => hc0 (by rw [h0, zero_pow hn0])
  set a := u / c ^ n with ha
  have haF : a ∈ F := div_mem huF (hKF _ (_root_.pow_mem hcK n))
  have ha1 : v (a - 1) < 1 := by
    have h1 : a - 1 = (u - c ^ n) / c ^ n := by rw [ha, sub_div, div_self hc0]
    rw [h1, map_div₀, hvc, div_one]
    exact hc
  have : HenselianLocalRing (W.valuation.comap (algebraMap F Ω)).valuationSubring := by
    rw [valuationSubring_comap_valuation]
    infer_instance
  have hnF : (W.valuation.comap (algebraMap F Ω)) (n : F) = 1 := by
    rw [Valuation.comap_apply, map_natCast]
    exact valuation_natCast_eq_one_of_coprime v hY.coprime
  obtain ⟨b, hb⟩ := exists_pow_eq_of_valuation_sub_one_lt_one
    (W.valuation.comap (algebraMap F Ω)) hnF (a := ⟨a, haF⟩) (by
      rw [Valuation.comap_apply, map_sub, map_one]
      exact ha1)
  have hb' : (b : Ω) ^ n = a := congrArg Subtype.val hb
  have hb0 : (b : Ω) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hn0] at hb'
    exact div_ne_zero (div_ne_zero (pow_ne_zero _ hz0) hYn0) hc0 hb'.symm
  set q := Y h * ((b : Ω) * c) / z with hq
  have hqn : q ^ n = 1 := by
    rw [hq, div_pow, mul_pow, mul_pow, hb', ← AddChar.map_nsmul_eq_pow, ha, hu]
    field_simp
  obtain ⟨ζ, hζK, hζ⟩ := hY.root
  have : NeZero n := ⟨hn0⟩
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hqn
  have hqF : q ∈ F := hi ▸ hKF _ (_root_.pow_mem hζK i)
  have hYh : Y h = q * z / ((b : Ω) * c) := by
    rw [hq]
    field_simp
  rw [hYh]
  exact div_mem (mul_mem hqF hz) (mul_mem b.2 (hKF c hcK))

variable [IsAlgClosed Ω] [HenselianLocalRing (W.comap (algebraMap K Ω))]

/-- **The values of a tame extension** (Step 1). Let `F` be a finite extension of `K` inside `Ω` with `[F : K]` dividing `n`. Each nonzero `z ∈ F` has the value of a monomial `Y h ∈ F`. -/
theorem exists_valuation_eq (hY : KummerFamily W K p n Y) (F : IntermediateField K Ω)
    [FiniteDimensional K F] (hdeg : finrank K F ∣ n) {z : Ω} (hz : z ∈ F) (hz0 : z ≠ 0) :
    ∃ h, Y h ∈ F ∧ W.valuation z = W.valuation (Y h) := by
  have : Algebra.IsAlgebraic K F := Algebra.IsAlgebraic.of_finite K F
  have : HenselianLocalRing (W.comap (algebraMap F Ω)) :=
    henselianLocalRing_of_isAlgebraic (E := K) (F := F) W
  let z' : F := ⟨z, hz⟩
  have hint' : IsIntegral K z' := Algebra.IsIntegral.isIntegral z'
  have hint : IsIntegral K z := isIntegral_of_mem F hz
  have hmin : minpoly K z = minpoly K z' := minpoly.algebraMap_eq (algebraMap F Ω).injective z'
  obtain ⟨m, hm⟩ := (hmin ▸ minpoly.degree_dvd hint' : (minpoly K z).natDegree ∣ finrank K F).trans
    hdeg
  have hd0 : (minpoly K z).natDegree ≠ 0 := (minpoly.natDegree_pos hint).ne'
  have hc0 : (minpoly K z).coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint hz0
  obtain ⟨g, hg⟩ := hY.valuation_eq _ ((minpoly K z).coeff 0).2
    ((_root_.map_ne_zero (algebraMap K Ω)).2 hc0)
  have hpow : Y (n • g) = Y (m • g) ^ (minpoly K z).natDegree := by
    rw [← AddChar.map_nsmul_eq_pow, smul_smul, hm]
  have hvz : W.valuation z = W.valuation (Y (m • g)) := by
    have h := valuation_pow_natDegree_minpoly W hint
    rw [show algebraMap K Ω ((minpoly K z).coeff 0) = ((minpoly K z).coeff 0 : Ω) from rfl, hg,
      hpow, map_pow] at h
    exact (pow_left_inj₀ zero_le zero_le hd0).1 h
  exact ⟨m • g, hY.mem_of_valuation_eq F hz hz0 hvz.symm, hvz⟩

/-- **A tame extension is spanned by monomials** (Step 3). Let `F` be a finite extension of `K` inside `Ω` with `[F : K]` dividing `n`. Then `F` is generated over `K` by the monomials `Y h` that lie in `F`. -/
theorem le_adjoin (hY : KummerFamily W K p n Y) (F : IntermediateField K Ω)
    [FiniteDimensional K F] (hdeg : finrank K F ∣ n) :
    F ≤ adjoin K {x | x ∈ F ∧ ∃ j, Y j = x} := by
  set T : Set Ω := {x | x ∈ F ∧ ∃ j, Y j = x}
  set F0 := adjoin K T with hF0
  have hF0F : F0 ≤ F := adjoin_le_iff.2 fun x hx => hx.1
  have : Algebra.IsAlgebraic K F0 :=
    ⟨fun x => (isIntegral_algebraMap_iff.1
      (isIntegral_of_mem F (hF0F x.2))).isAlgebraic⟩
  have : HenselianLocalRing (W.comap (algebraMap F0 Ω)) :=
    henselianLocalRing_of_isAlgebraic (E := K) (F := F0) W
  have : HenselianLocalRing (W.valuation.valuationSubring.comap (algebraMap F0 Ω)) := by
    rw [ValuationSubring.valuationSubring_valuation]
    infer_instance
  have : CharP F0 p := (algebraMap F0 Ω).charP (algebraMap F0 Ω).injective p
  have hcop : (finrank K F).Coprime p := Nat.Coprime.coprime_dvd_left hdeg hY.coprime
  have himm : IsImmediateWithin W F0 F := by
    intro z hz hz0
    obtain ⟨h, hhF, hvh⟩ := hY.exists_valuation_eq F hdeg hz hz0
    have hvY : W.valuation (Y h) ≠ 0 := (Valuation.ne_zero_iff _).2 (addChar_ne_zero Y h)
    obtain ⟨c, hcK, hc⟩ := hY.residue (z / Y h) (by rw [map_div₀, hvh, div_self hvY])
    refine ⟨c ^ n * Y h, mul_mem (F0.algebraMap_mem (⟨c ^ n, _root_.pow_mem hcK n⟩ : K))
      (subset_adjoin K T ⟨hhF, h, rfl⟩), ?_⟩
    have h1 : z - c ^ n * Y h = (z / Y h - c ^ n) * Y h := by
      field_simp [addChar_ne_zero Y h]
    rw [h1, map_mul, hvh]
    exact mul_lt_of_lt_one_left (zero_lt_iff.2 hvY) hc
  intro β hβ
  have hβint : IsIntegral F0 β := (isIntegral_of_mem F hβ).tower_top
  have hF0L : F0 ≤ (adjoin F0 {β}).restrictScalars K := fun x hx =>
    (adjoin F0 {β}).algebraMap_mem (⟨x, hx⟩ : F0)
  have hLF : (adjoin F0 {β}).restrictScalars K ≤ F := by
    rw [restrictScalars_adjoin]
    exact adjoin_le_iff.2 (Set.union_subset hF0F (Set.singleton_subset_iff.2 hβ))
  have hext : extendScalars hF0L = adjoin F0 {β} := IntermediateField.ext fun _ => Iff.rfl
  have hdegL : (minpoly F0 β).natDegree ∣ finrank K F := by
    rw [← IntermediateField.adjoin.finrank hβint, ← hext, ← relfinrank_eq_finrank_of_le hF0L]
    exact dvd_trans (relfinrank_dvd_finrank_bot _ _) (finrank_dvd_of_le_right hLF)
  have hn' : (minpoly F0 β).natDegree.Coprime p := Nat.Coprime.coprime_dvd_left hdegL hcop
  exact mem_of_isImmediateIn_of_coprime_of_le W F0 (isSeparable_of_natDegree_coprime hβint hn') hn'
    (himm.mono subset_rfl fun x hx => hLF hx)

/-- **The compositum with a tame extension is immediate** (Step 5). Let `F` be a finite extension of `K` inside `Ω` with `[F : K]` dividing `n`, and let `E` be immediate over `K`. Then `FE` is immediate over `F`. -/
theorem isImmediateIn_sup (hY : KummerFamily W K p n Y) (F E : IntermediateField K Ω)
    [FiniteDimensional K F] (hdeg : finrank K F ∣ n) (hE : IsImmediateWithin W K E) :
    IsImmediateWithin W F (F ⊔ E : IntermediateField K Ω) := by
  classical
  set T : Set Ω := {x | x ∈ F ∧ ∃ j, Y j = x}
  have hKE : ∀ c ∈ K, c ∈ E := fun c hc => E.algebraMap_mem (⟨c, hc⟩ : K)
  have hsup : F ⊔ E ≤ (adjoin E T).restrictScalars K := by
    refine sup_le ((hY.le_adjoin F hdeg).trans (adjoin_le_iff.2 fun x hx => subset_adjoin E T hx))
      fun x hx => (adjoin E T).algebraMap_mem (⟨x, hx⟩ : E)
  have hvalE : ∀ e ∈ E.toSubfield, e ≠ 0 → ∃ h, Y h ∈ E.toSubfield ∧
      W.valuation e = W.valuation (Y h) := by
    intro e he he0
    obtain ⟨a, haK, ha⟩ := hE e he he0
    have hva : W.valuation a = W.valuation e := by
      refine Valuation.map_eq_of_sub_lt _ ?_
      rwa [Valuation.map_sub_swap]
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, map_zero, eq_comm, Valuation.zero_iff] at hva
      exact he0 hva
    obtain ⟨h, hhK, hh⟩ := hY.exists_valuation_eq_of_mem haK ha0
    exact ⟨h, hKE _ hhK, hva.symm.trans hh⟩
  intro z hz hz0
  obtain ⟨N, c, j, hcE, hjF, rfl⟩ :=
    exists_sum_of_mem_adjoin Y E F hY.ne_zero (fun j => hKE _ (hY.pow_mem j)) (hsup hz)
  obtain ⟨s', c', -, hc'E, hd, hsum⟩ :=
    exists_sum_eq_of_distinct E.toSubfield Y Finset.univ c j (fun i _ => hcE i)
  have hne : ∃ i ∈ s', c' i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hz0
    rw [hsum]
    exact Finset.sum_eq_zero fun i hi => by rw [hall i hi, zero_mul]
  obtain ⟨i0, hi0, hc0, hv, hlt⟩ := hY.exists_lead E.toSubfield hvalE s' c' j hc'E hd hne
  obtain ⟨a, haK, ha⟩ := hE (c' i0) (hc'E i0 hi0) hc0
  refine ⟨a * Y (j i0), mul_mem (F.algebraMap_mem (⟨a, haK⟩ : K)) (hjF i0), ?_⟩
  rw [hsum, hv]
  have h1 : ∑ i ∈ s', c' i * Y (j i) - a * Y (j i0) =
      (∑ i ∈ s', c' i * Y (j i) - c' i0 * Y (j i0)) + (c' i0 - a) * Y (j i0) := by ring
  rw [h1]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hlt ?_)
  rw [map_mul, map_mul]
  exact mul_lt_mul_of_pos_right ha (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (addChar_ne_zero Y _)))

/-- **No immediate Artin-Schreier extension of a tame extension** (Step 6). Let `F` be a finite extension of `K` inside `Ω` with `[F : K]` dividing `n`. Suppose that the field `K_n` generated over `K` by all monomials has no immediate Artin-Schreier extension inside `Ω`. Let `θ ^ p - θ ∈ F` with `F(θ)` immediate over `F`. Then `θ ∈ F`. -/
theorem mem_of_isImmediateIn_sup (hY : KummerFamily W K p n Y)
    (hA : ∀ θ : Ω, θ ^ p - θ ∈ adjoin K (Set.range Y) →
      IsImmediateWithin W (adjoin K (Set.range Y))
        (adjoin K (Set.range Y) ⊔ K⟮θ⟯ : IntermediateField K Ω) → θ ∈ adjoin K (Set.range Y))
    (F : IntermediateField K Ω) [FiniteDimensional K F] (hdeg : finrank K F ∣ n) {θ : Ω}
    (hθ : θ ^ p - θ ∈ F) (himm : IsImmediateWithin W F (F ⊔ K⟮θ⟯ : IntermediateField K Ω)) :
    θ ∈ F := by
  classical
  set Kn := adjoin K (Set.range Y)
  set E := F ⊔ K⟮θ⟯ with hEdef
  set T : Set Ω := {x | x ∈ (⊤ : IntermediateField K Ω) ∧ ∃ j, Y j = x}
  have hKF : ∀ c ∈ K, c ∈ F := fun c hc => F.algebraMap_mem (⟨c, hc⟩ : K)
  have hFE : ∀ x ∈ F, x ∈ E := fun x hx => (le_sup_left : F ≤ E) hx
  have hKE : ∀ c ∈ K, c ∈ E := fun c hc => hFE c (hKF c hc)
  have hFKn : F ≤ Kn := (hY.le_adjoin F hdeg).trans (adjoin_le_iff.2 fun x hx =>
    subset_adjoin K _ (Set.mem_range.2 hx.2))
  have hYKn : ∀ j, Y j ∈ Kn := fun j => subset_adjoin K _ ⟨j, rfl⟩
  have hTY : Set.range Y ⊆ T := fun x hx => ⟨trivial, hx⟩
  -- the values of `E` are values of monomials in `F`
  have hvalE : ∀ e ∈ E, e ≠ 0 → ∃ f ∈ F, f ≠ 0 ∧ W.valuation e = W.valuation f ∧
      W.valuation (e - f) < W.valuation e := by
    intro e he he0
    obtain ⟨f, hfF, hf⟩ := himm e he he0
    have hvf : W.valuation f = W.valuation e := by
      refine Valuation.map_eq_of_sub_lt _ ?_
      rwa [Valuation.map_sub_swap]
    have hf0 : f ≠ 0 := by
      intro h0
      rw [h0, map_zero, eq_comm, Valuation.zero_iff] at hvf
      exact he0 hvf
    exact ⟨f, hfF, hf0, hvf.symm, hf⟩
  have hvalE' : ∀ e ∈ E.toSubfield, e ≠ 0 → ∃ h, Y h ∈ E.toSubfield ∧
      W.valuation e = W.valuation (Y h) := by
    intro e he he0
    obtain ⟨f, hfF, hf0, hvf, -⟩ := hvalE e he he0
    obtain ⟨h, hhF, hh⟩ := hY.exists_valuation_eq F hdeg hfF hf0
    exact ⟨h, hFE _ hhF, hvf.trans hh⟩
  -- `K_n(θ)` is immediate over `K_n`
  have hKnimm : IsImmediateWithin W Kn (Kn ⊔ K⟮θ⟯ : IntermediateField K Ω) := by
    have hsup : Kn ⊔ K⟮θ⟯ ≤ (adjoin E T).restrictScalars K := by
      refine sup_le (adjoin_le_iff.2 fun x hx => subset_adjoin E T (hTY hx)) ?_
      refine adjoin_simple_le_iff.2 ?_
      exact (adjoin E T).algebraMap_mem (⟨θ, (le_sup_right : K⟮θ⟯ ≤ E)
        (mem_adjoin_simple_self K θ)⟩ : E)
    intro z hz hz0
    obtain ⟨N, c, j, hcE, -, rfl⟩ :=
      exists_sum_of_mem_adjoin Y E ⊤ hY.ne_zero (fun j => hKE _ (hY.pow_mem j)) (hsup hz)
    obtain ⟨s', c', -, hc'E, hd, hsum⟩ :=
      exists_sum_eq_of_distinct E.toSubfield Y Finset.univ c j (fun i _ => hcE i)
    have hne : ∃ i ∈ s', c' i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hz0
      rw [hsum]
      exact Finset.sum_eq_zero fun i hi => by rw [hall i hi, zero_mul]
    obtain ⟨i0, hi0, hc0, hv, hlt⟩ := hY.exists_lead E.toSubfield hvalE' s' c' j hc'E hd hne
    obtain ⟨f, hfF, -, -, hf⟩ := hvalE (c' i0) (hc'E i0 hi0) hc0
    refine ⟨f * Y (j i0), mul_mem (hFKn hfF) (hYKn _), ?_⟩
    rw [hsum, hv]
    have h1 : ∑ i ∈ s', c' i * Y (j i) - f * Y (j i0) =
        (∑ i ∈ s', c' i * Y (j i) - c' i0 * Y (j i0)) + (c' i0 - f) * Y (j i0) := by ring
    rw [h1]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hlt ?_)
    rw [map_mul, map_mul]
    exact mul_lt_mul_of_pos_right hf
      (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (addChar_ne_zero Y _)))
  have hθKn : θ ∈ Kn := hA θ (hFKn hθ) hKnimm
  -- write `θ` with distinct classes over `K`
  have hKn : Kn ≤ (adjoin (⊥ : IntermediateField K Ω) T).restrictScalars K :=
    adjoin_le_iff.2 fun x hx => subset_adjoin _ T (hTY hx)
  obtain ⟨N, c, j, hcK, -, hθsum⟩ :=
    exists_sum_of_mem_adjoin Y ⊥ ⊤ hY.ne_zero (fun j => (⊥ : IntermediateField K Ω).algebraMap_mem
      (⟨_, hY.pow_mem j⟩ : K)) (hKn hθKn)
  have hcK' : ∀ i ∈ (Finset.univ : Finset (Fin N)), c i ∈ K := by
    intro i _
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 (hcK i)
    rw [← ha]
    exact a.2
  obtain ⟨s', c', -, hc'K, hd, hsum⟩ := exists_sum_eq_of_distinct K Y Finset.univ c j hcK'
  -- each monomial of `θ` is in `F`
  have hG : ∀ w ∈ E.toSubfield, w ≠ 0 → ∀ c ∈ K, c ≠ 0 → ∀ j,
      W.valuation w = W.valuation (c * Y j) → Y j ∈ (F : Set Ω) := by
    intro w hw hw0 c hc hc0 j hv
    obtain ⟨f, hfF, hf0, hvf, -⟩ := hvalE w hw hw0
    obtain ⟨h, hhF, hh⟩ := hY.exists_valuation_eq F hdeg hfF hf0
    have h1 : W.valuation (c * Y j) = W.valuation (1 * Y h) := by
      rw [← hv, hvf, hh, one_mul]
    have h2 := addChar_sub_mem_of_valuation_eq W K Y hY.injective
      (fun e he he0 => hY.exists_valuation_eq_of_mem he he0) hc (one_mem K) hc0 one_ne_zero h1
    have h3 : Y j = Y (j - h) * Y h := by rw [← AddChar.map_add_eq_mul, sub_add_cancel]
    rw [h3]
    exact mul_mem (hKF _ h2) hhF
  have hθE : θ ∈ E.toSubfield := (le_sup_right : K⟮θ⟯ ≤ E) (mem_adjoin_simple_self K θ)
  have hmem := hY.mem_of_sum_mem E.toSubfield (F : Set Ω) hKE hFE hG s' c' j hc'K hd
    (by rw [← hsum, ← hθsum]; exact hθE)
  rw [hθsum, hsum]
  refine sum_mem fun i hi => ?_
  by_cases hci : c' i = 0
  · rw [hci, zero_mul]
    exact zero_mem F
  · exact mul_mem (hKF _ (hc'K i hi)) (hmem i hi hci)

end KummerFamily

end Family

section Char

variable {Ω : Type*} [Field Ω] {σ : Type*} [Fintype σ]

/-- **The monomials `y ^ h`.** For nonzero `y_i ∈ Ω`, the map `h ↦ ∏ y_i ^ h_i` from `ℤ^σ` to `Ω`. -/
noncomputable def kummerChar (y : σ → Ω) (hy : ∀ i, y i ≠ 0) : AddChar (σ → ℤ) Ω where
  toFun h := ∏ i, y i ^ h i
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    simp only [Pi.add_apply]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => zpow_add₀ (hy i) _ _

/-- The value of `Singularity.kummerChar` at `h` is `∏ y_i ^ h_i`. -/
theorem kummerChar_apply (y : σ → Ω) (hy : ∀ i, y i ≠ 0) (h : σ → ℤ) :
    kummerChar y hy h = ∏ i, y i ^ h i :=
  rfl

/-- The monomial `y ^ (n • g)` is `x ^ g` for `y_i ^ n = x_i`. -/
theorem kummerChar_nsmul (y : σ → Ω) (hy : ∀ i, y i ≠ 0) {n : ℕ} {x : σ → Ω}
    (hyx : ∀ i, y i ^ n = x i) (g : σ → ℤ) : kummerChar y hy (n • g) = ∏ i, x i ^ g i := by
  rw [kummerChar_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, nsmul_eq_mul, zpow_mul, zpow_natCast, hyx]

/-- The monomial `y ^ e_i` is `y_i`. -/
theorem kummerChar_single [DecidableEq σ] (y : σ → Ω) (hy : ∀ i, y i ≠ 0) (i : σ) :
    kummerChar y hy (Pi.single i 1) = y i := by
  rw [kummerChar_apply, Finset.prod_eq_single i]
  · rw [Pi.single_eq_same, zpow_one]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, zpow_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The field generated by the `y_i` is the field generated by the monomials `y ^ h`. -/
theorem adjoin_range_kummerChar [DecidableEq σ] {K : Type*} [Field K] [Algebra K Ω] (y : σ → Ω)
    (hy : ∀ i, y i ≠ 0) : adjoin K (Set.range (kummerChar y hy)) = adjoin K (Set.range y) := by
  refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin_le_iff.2 ?_)
  · rintro _ ⟨h, rfl⟩
    rw [kummerChar_apply]
    exact prod_mem fun i _ => zpow_mem (subset_adjoin K (Set.range y) ⟨i, rfl⟩) _
  · rintro _ ⟨i, rfl⟩
    exact subset_adjoin K _ ⟨Pi.single i 1, kummerChar_single y hy i⟩

end Char

section T1

variable {σ k Γ' : Type*} [Field k] [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ']
  [Archimedean Γ'] [Fintype σ] [DecidableEq σ]

/-- The variable `x_i` is the monomial `x ^ e_i`. -/
theorem t1Var_eq_t1Monomial (ε : (σ → ℤ) ≃+ Γ') (i : σ) :
    t1Var k ε i = t1Monomial k ε (Pi.single i 1) := by
  rw [t1Monomial_eq_prod, Finset.prod_eq_single i]
  · rw [Pi.single_eq_same, zpow_one]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, zpow_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The variable `x_i` is not zero. -/
theorem t1Var_ne_zero (ε : (σ → ℤ) ≃+ Γ') (i : σ) : (t1Var k ε i : HahnClosure Γ' k) ≠ 0 := by
  rw [t1Var_eq_t1Monomial, Ne, ZeroMemClass.coe_eq_zero]
  exact (AddChar.val_isUnit _ _).ne_zero

/-- The monomial `x ^ g` in `Ω` is the product `∏ x_i ^ g_i`. -/
theorem coe_t1Monomial_eq_prod (ε : (σ → ℤ) ≃+ Γ') (g : σ → ℤ) :
    (t1Monomial k ε g : HahnClosure Γ' k) = ∏ i, (t1Var k ε i : HahnClosure Γ' k) ^ g i := by
  rw [t1Monomial_eq_prod]
  have h := map_prod (t1Base k ε).subtype (fun i => t1Var k ε i ^ g i) Finset.univ
  simp only [map_zpow₀] at h
  exact h

/-- **The Kummer family of `K = B^h`.** Let `k` be algebraically closed of characteristic `p`, let `n` be prime to `p`, and let `y_i ^ n = x_i`. Then the monomials `y ^ h` are a Kummer family of exponent `n` over `K` for the valuation ring `W` of `Ω`. -/
theorem kummerFamily_t1Base (ε : (σ → ℤ) ≃+ Γ') {p n : ℕ} [hp : Fact p.Prime] [CharP k p]
    [IsAlgClosed k] (hn : n.Coprime p) (y : σ → HahnClosure Γ' k)
    (hy : ∀ i, y i ^ n = (t1Var k ε i : HahnClosure Γ' k)) (hy0 : ∀ i, y i ≠ 0) :
    KummerFamily (hahnClosureValuationSubring Γ' k) (t1Base k ε) p n (kummerChar y hy0) := by
  set W := hahnClosureValuationSubring Γ' k
  have hYn : ∀ g, kummerChar y hy0 (n • g) = (t1Monomial k ε g : HahnClosure Γ' k) := fun g => by
    rw [kummerChar_nsmul y hy0 hy, coe_t1Monomial_eq_prod]
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Nat.coprime_zero_left] at hn
    exact hp.out.one_lt.ne' hn
  have hnk : (n : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p]
    exact fun h => (Nat.Prime.coprime_iff_not_dvd hp.out).1 hn.symm h
  refine ⟨hn, fun j => ?_, fun c hc hc0 => ?_, fun h h' hv => ?_, fun z hz => ?_, ?_⟩
  · rw [hYn]
    exact (t1Monomial k ε j).2
  · have hc0' : (⟨c, hc⟩ : t1Base k ε) ≠ 0 := fun h => hc0 (congrArg Subtype.val h)
    obtain ⟨γ, hγ⟩ := exists_t1Valuation_eq ε (t1Char k ε) (le_iff_t1Char ε) hc0'
    rw [t1Valuation_t1Char, t1Valuation_t1Char] at hγ
    exact ⟨γ, by rw [hYn]; exact hγ⟩
  · have h1 : W.valuation (kummerChar y hy0 (n • h)) = W.valuation (kummerChar y hy0 (n • h')) := by
      rw [AddChar.map_nsmul_eq_pow, AddChar.map_nsmul_eq_pow, map_pow, map_pow, hv]
    rw [hYn, hYn, ← t1Valuation_t1Char, ← t1Valuation_t1Char] at h1
    exact t1Valuation_t1Monomial_injective ε _ _ h1
  · obtain ⟨e, he⟩ := residueSurjective_hahnClosure (Γ' := Γ') (k := k) z hz.le
    obtain ⟨e', he'⟩ := IsAlgClosed.exists_pow_nat_eq e (Nat.pos_of_ne_zero hn0)
    refine ⟨(t1Coeff k ε e' : HahnClosure Γ' k), (t1Coeff k ε e').2, ?_⟩
    rw [← SubmonoidClass.coe_pow, ← map_pow, he', coe_t1Coeff]
    exact he
  · have : NeZero (n : k) := ⟨hnk⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k n
    refine ⟨((t1Base k ε).subtype.comp (t1Coeff k ε)) ζ, (t1Coeff k ε ζ).2, ?_⟩
    exact hζ.map_of_injective (RingHom.injective _)

variable (k) in
/-- **No immediate Artin-Schreier extension of `K(x ^ (1 / n))`.** For each `n` prime to `p` and each family `y` with `y_i ^ n = x_i`, let `K_n = K(y)`. If `θ ^ p - θ ∈ K_n` and `K_n(θ)` is immediate over `K_n` inside `Ω`, then `θ ∈ K_n`. For `n = 1` this is Theorem A (`Singularity.artinSchreier_mem_t1Base`). -/
def T1KummerArtinSchreierClosed (ε : (σ → ℤ) ≃+ Γ') (p : ℕ) : Prop :=
  ∀ n : ℕ, n.Coprime p → ∀ y : σ → HahnClosure Γ' k,
    (∀ i, y i ^ n = (t1Var k ε i : HahnClosure Γ' k)) → ∀ θ : HahnClosure Γ' k,
    θ ^ p - θ ∈ adjoin (t1Base k ε) (Set.range y) →
    IsImmediateWithin (hahnClosureValuationSubring Γ' k) (adjoin (t1Base k ε) (Set.range y))
      (adjoin (t1Base k ε) (Set.range y) ⊔ (t1Base k ε)⟮θ⟯ :
        IntermediateField (t1Base k ε) (HahnClosure Γ' k)) →
    θ ∈ adjoin (t1Base k ε) (Set.range y)

/-- An `n`-th root of `x_i` for each `i`. -/
theorem exists_pow_eq_t1Var (ε : (σ → ℤ) ≃+ Γ') {n : ℕ} (hn : 0 < n) :
    ∃ y : σ → HahnClosure Γ' k, (∀ i, y i ^ n = (t1Var k ε i : HahnClosure Γ' k)) ∧
      ∀ i, y i ≠ 0 := by
  choose y hy using fun i => IsAlgClosed.exists_pow_nat_eq (t1Var k ε i : HahnClosure Γ' k) hn
  refine ⟨y, hy, fun i h => t1Var_ne_zero (k := k) ε i ?_⟩
  rw [← hy i, h, zero_pow hn.ne']

/-- **The compositum with a tame extension of `K = B^h` is immediate.** Let `k` be algebraically closed of characteristic `p`. Then `Singularity.TameCompositumImmediate` holds for `K = B^h` in `Ω`. -/
theorem tameCompositumImmediate_t1Base (ε : (σ → ℤ) ≃+ Γ') {p : ℕ} [Fact p.Prime] [CharP k p]
    [IsAlgClosed k] :
    TameCompositumImmediate (hahnClosureValuationSubring Γ' k) (t1Base k ε) p := by
  intro F E _ hcop _ hE
  have := charP_hahnClosure (k := k) ε p
  have := henselianLocalRing_t1Base (k := k) ε
  rw [ValuationSubring.valuationSubring_valuation] at this
  obtain ⟨y, hy, hy0⟩ := exists_pow_eq_t1Var (k := k) ε (n := finrank (t1Base k ε) F) finrank_pos
  exact (kummerFamily_t1Base ε hcop y hy hy0).isImmediateIn_sup F E dvd_rfl hE

/-- **No immediate Artin-Schreier extension of a tame extension of `K = B^h`.** Let `k` be algebraically closed of characteristic `p`, and suppose `Singularity.T1KummerArtinSchreierClosed k ε p`. Then `Singularity.TameArtinSchreierClosed` holds for `K = B^h` in `Ω`. -/
theorem tameArtinSchreierClosed_t1Base (ε : (σ → ℤ) ≃+ Γ') {p : ℕ} [Fact p.Prime] [CharP k p]
    [IsAlgClosed k] (hA : T1KummerArtinSchreierClosed k ε p) :
    TameArtinSchreierClosed (hahnClosureValuationSubring Γ' k) (t1Base k ε) p := by
  intro F _ hcop θ hθ himm
  have := charP_hahnClosure (k := k) ε p
  have := henselianLocalRing_t1Base (k := k) ε
  rw [ValuationSubring.valuationSubring_valuation] at this
  obtain ⟨y, hy, hy0⟩ := exists_pow_eq_t1Var (k := k) ε (n := finrank (t1Base k ε) F) finrank_pos
  have hY := kummerFamily_t1Base ε hcop y hy hy0
  refine hY.mem_of_isImmediateIn_sup ?_ F dvd_rfl hθ himm
  rw [adjoin_range_kummerChar]
  exact hA _ hcop y hy

/-- **Algebraic maximality of `K = B^h` in `Ω` from the Kummer step.** Let `k` be algebraically closed of characteristic `p`, and suppose `Singularity.T1KummerArtinSchreierClosed k ε p`. Then `K = B^h` has no proper immediate algebraic extension inside `Ω`. -/
theorem isAlgebraicallyMaximalIn_t1Base_of_kummer (ε : (σ → ℤ) ≃+ Γ') {p : ℕ} [Fact p.Prime]
    [CharP k p] [IsAlgClosed k] (hA : T1KummerArtinSchreierClosed k ε p) :
    IsAlgebraicallyMaximalWithin (hahnClosureValuationSubring Γ' k) (t1Base k ε) :=
  isAlgebraicallyMaximalIn_t1Base ε (tameCompositumImmediate_t1Base ε)
    (tameArtinSchreierClosed_t1Base ε hA)

/-- **The algebraic maximality of `K = B^h` in the form of `Singularity.T1AlgebraicallyMaximal`.** Let `k` be algebraically closed of characteristic `p`, and suppose `Singularity.T1KummerArtinSchreierClosed k ε p`. Then `Singularity.T1AlgebraicallyMaximal k ε` holds. -/
theorem t1AlgebraicallyMaximal_of_kummer (ε : (σ → ℤ) ≃+ Γ') {p : ℕ} [Fact p.Prime] [CharP k p]
    [IsAlgClosed k] (hA : T1KummerArtinSchreierClosed k ε p) : T1AlgebraicallyMaximal k ε :=
  isAlgebraicallyMaximalIn_of_isAlgebraicallyMaximalWithin _ _
    (isAlgebraicallyMaximalIn_t1Base_of_kummer ε hA)

/-- **H2 for `K = B^h` from the Kummer step.** Let `k` be algebraically closed of characteristic `p`, and suppose `Singularity.T1KummerArtinSchreierClosed k ε p`. Let `(L, w)` be an immediate extension of `K = t1Base k ε` and let `θ ∈ L` be outside `K`. Then `θ` has a transcendental approximation type over `K` (hypothesis H2 of Level 4).

The chain is: `Singularity.isAlgebraicallyMaximalIn_t1Base_of_kummer` gives the algebraic maximality of `K` in `Ω`, `Singularity.t1AlgebraicallyMaximal_of_kummer` gives it in the form `Singularity.T1AlgebraicallyMaximal k ε`, the theorem of Kaplansky gives the best approximations `Singularity.T1AlgebraicBestApproximation k ε`, and `Singularity.isTranscendentalApproximationType_t1Base` gives H2. -/
theorem isTranscendentalApproximationType_t1Base_of_kummer {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (ε : (σ → ℤ) ≃+ Γ') (χ : AddChar Γ' Γ₀)
    (hχ : ∀ g g' : Γ', g ≤ g' ↔ χ g' ≤ χ g) {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed k]
    (hA : T1KummerArtinSchreierClosed k ε p) {L : Type*} [Field L] [Algebra (t1Base k ε) L]
    {w : Valuation L Γ₀} (hL : ImmediateOver (t1Valuation k ε χ hχ) w) {θ : L}
    (hθ : ∀ a : t1Base k ε, θ ≠ algebraMap (t1Base k ε) L a) :
    IsTranscendentalApproximationType (t1Valuation k ε χ hχ) w θ :=
  isTranscendentalApproximationType_t1Base_of_algebraicallyMaximal ε χ hχ
    (t1AlgebraicallyMaximal_of_kummer ε hA) hL hθ

end T1

end Singularity
