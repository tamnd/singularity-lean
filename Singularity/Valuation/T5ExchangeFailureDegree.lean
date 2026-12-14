/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5ExchangeFailureTower
import Singularity.Valuation.Extension.HenselizationImmediate
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Minpoly.IsConjRoot

/-!
# The degrees of the tower of `F_ex`, for Target T5

This file is part of the Lean work on Target T5 (milestone S13, issue #678). It proves the named statement `TowerDegree` of `Singularity.Valuation.T5ExchangeFailureTower` (Theorem 9.71.8, part 1, of Volume 9 of the handbook) from one smaller named statement, `FirstLevelAlgebraicDistance`: each element `β` of `𝕄` that is algebraic over `K₀ = k(x)` has `ν(t₁ - β) < 1`.

## Main results

* `FexSetting.orderTop_s_sub_lt`: if `ν(t₁ - β) < 1` for each `β` algebraic over `K₀`, then `ν(sₙ - β) < 1/Qₙ` for each `n` and each `β` algebraic over `K₀`. The step is the identity `sₙ - β' = d^q - zd` with `d = sₙ₊₁ - β` and `β' = β^q - zβ + cₙ₊₁`.
* `FexSetting.lt_orderTop_of_Bop_eq_zero`: the other roots `sₙ + w` of the tower polynomial `Tₙ(X) - t₁` have `ν(w) > 1/Qₙ`.
* `FexSetting.orderTop_eval_add`: **the valued conjugation over `K₀(t₁)`.** Let `sₙ + w` be a root of `Tₙ(X) - t₁`. Then `ν(P(sₙ + w)) = ν(P(sₙ))` for each polynomial `P` with coefficients in `K₀(t₁)`. The elements `sₙ` and `sₙ + w` are transcendental over `K₀`, and the `K₀`-isomorphism `K₀(sₙ) → K₀(sₙ + w)` preserves the values (Kaplansky's lemma: the roots `γ` of a polynomial over `K₀` have `ν(sₙ - γ) < 1/Qₙ < ν(w)`). It fixes `t₁ = Tₙ(sₙ) = Tₙ(sₙ + w)`.
* `eval_eq_zero_of_conj_of_valued`: **the uniqueness of the extension to the henselization.** Let `s` be separable over `B`, let `s'` be a conjugate of `s` over `B`, and let the `B`-isomorphism `B(s) → B(s')` preserve the valuation ring `W`. Then each polynomial over `h(B)` with the root `s` has the root `s'`.
* `natDegree_minpoly_eq_of_roots`: a counting lemma. If each root of a separable polynomial `G` is a root of the minimal polynomial of `x`, then the two degrees are equal.
* `finrank_henselization_adjoin_eq`: **the degree over the henselization.** Let `G` be a monic separable polynomial over `E` with the root `s`, and assume that each root `r` of `G` has `g(r) ∈ W ↔ g(s) ∈ W` and `g(r) = 0 ↔ g(s) = 0` for each `g ∈ E[X]`. Then `[h(E)(s) : h(E)] = deg G`.
* `FexSetting.GE`, `FexSetting.monic_GE`, `FexSetting.separable_GE` and `FexSetting.coe_aeval_GE`: the tower polynomial `Tₙ(X) - t₁` over `E`. It is monic and separable, of degree `Qₙ`, and its value at `r ∈ Ω` is `Bₙ,ₙ(r - sₙ)`.
* `FexSetting.finrank_eq_Qn` and `towerDegree_of_firstLevelAlgebraicDistance`: **Theorem 9.71.8, part 1.** `[h(E)(sₙ) : h(E)] = Qₙ`. The polynomial `Tₙ(X) - t₁` over `E` has degree `Qₙ`, it is separable, and each of its roots is a conjugate of `sₙ` over `h(E)`.
* `exchangeFailureFieldExists_of_firstLevelAlgebraicDistance`: `ExchangeFailureFieldExists` from `HahnAlgClosed`, `FirstLevelAlgebraicDistance`, `SecondLevelImmediate` and `ClosureFormFails`. The named statement `TowerDegree` is no longer a hypothesis.

## The named statement

* `FirstLevelAlgebraicDistance p`: for each setting, each `β ∈ 𝕄` algebraic over `K₀ = k(x)` has `ν(t₁ - β) < 1`. In the handbook this is Lemma 9.5.47, part 2 (the approximation type of `t₁ = ∑ⱼ t^{εⱼ}` over `K₀` is transcendental, with the distance `dist(t₁, K₀) = lim εⱼ = 1` of part 1), together with Lemma 9.6.1, part 1 (an element of transcendental approximation type with the distance `λ` has `ν(t₁ - β) < λ` for each `β` algebraic over `K₀`; this is Kaplansky's lemma [Kap42]). It is a definition of a proposition, not an axiom. It is not one of the refuted statements `SecondLevelExchange`, `AlgebraicTypeTermination` or `AlgebraicTypeTerminationCellFour`.

## What is not proved

* `FirstLevelAlgebraicDistance` itself is not proved in this file. `Singularity.T5ExchangeFailureHahn.firstLevelAlgebraicDistance_holds` in `Singularity.Valuation.T5FirstLevelDistance` proves it.
* `SecondLevelImmediate` (Theorem 9.71.8, part 4) and `ClosureFormFails` (Theorem 9.71.9, part 4). `HahnAlgClosed` ([Kap42]) stays a hypothesis of the final theorem. It is proved in `Singularity.T5HahnAlgClosed.hahnAlgClosed`.

## References

* The handbook, Volume 9, Section 9.71 (Theorem 9.71.8, part 1), Lemmas 9.5.44, 9.5.45 and 9.5.47 and Lemma 9.6.1.
-/

open IntermediateField Polynomial HahnSeries

namespace Singularity

namespace T5ExchangeFailureHahn

open T5Assembly T5Exchange T5ExchangeFailure

universe u

/-! ### The tower polynomials -/

section TowerPolynomial

variable {R : Type*} [CommRing R]

/-- The tower polynomials `T_{n,j}` over a ring `R`, for exponents `q`, a coefficient `z` and constants `c`: `T_{n,0} = X` and `T_{n,j+1} = T_{n,j}^{q(n-j)} - z T_{n,j} + c(n-j)`. -/
noncomputable def TP (q : ℕ → ℕ) (z : R) (c : ℕ → R) (n : ℕ) : ℕ → R[X]
  | 0 => X
  | j + 1 => TP q z c n j ^ q (n - j) - Polynomial.C z * TP q z c n j + Polynomial.C (c (n - j))

theorem map_TP {R' : Type*} [CommRing R'] (f : R →+* R') (q : ℕ → ℕ) (z : R) (c : ℕ → R)
    (n j : ℕ) : (TP q z c n j).map f = TP q (f z) (fun i => f (c i)) n j := by
  induction j with
  | zero => simp [TP]
  | succ j ih =>
    simp only [TP, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, ih]

/-- In characteristic `p`, with each `q i` a multiple of `p`, the derivative of `T_{n,j}` is the constant `(-z)^j`. -/
theorem derivative_TP (q : ℕ → ℕ) (z : R) (c : ℕ → R) (n : ℕ) (hq : ∀ i, (q i : R) = 0)
    (j : ℕ) : derivative (TP q z c n j) = Polynomial.C ((-z) ^ j) := by
  induction j with
  | zero => simp [TP]
  | succ j ih =>
    rw [TP, derivative_add, derivative_sub, derivative_pow, derivative_mul, derivative_C,
      derivative_C, hq, ih]
    simp only [map_zero, zero_mul, zero_add, add_zero, zero_sub, pow_succ, map_mul, map_neg]
    ring

/-- Over a domain, with each `q i ≥ 2`, the polynomial `T_{n,j}` is monic of degree `∏_{i < j} q(n - i)`. -/
theorem monic_TP [IsDomain R] (q : ℕ → ℕ) (z : R) (c : ℕ → R) (n : ℕ) (hq : ∀ i, 2 ≤ q i)
    (j : ℕ) : (TP q z c n j).Monic ∧
      (TP q z c n j).natDegree = ∏ i ∈ Finset.range j, q (n - i) := by
  induction j with
  | zero => simp [TP, monic_X]
  | succ j ih =>
    obtain ⟨hm, hd⟩ := ih
    have hpos : 0 < ∏ i ∈ Finset.range j, q (n - i) :=
      Finset.prod_pos fun i _ => by have := hq (n - i); omega
    have hq2 := hq (n - j)
    have hpow : (TP q z c n j ^ q (n - j)).natDegree = q (n - j) * ∏ i ∈ Finset.range j, q (n - i) := by
      rw [hm.natDegree_pow, hd]
    have hlt : (Polynomial.C z * TP q z c n j).natDegree < (TP q z c n j ^ q (n - j)).natDegree := by
      rw [hpow]
      refine lt_of_le_of_lt (natDegree_C_mul_le _ _) ?_
      rw [hd]
      nlinarith
    have hm1 : (TP q z c n j ^ q (n - j) - Polynomial.C z * TP q z c n j).Monic :=
      (hm.pow _).sub_of_left (degree_lt_degree hlt)
    have hd1 : (TP q z c n j ^ q (n - j) - Polynomial.C z * TP q z c n j).natDegree =
        q (n - j) * ∏ i ∈ Finset.range j, q (n - i) := by
      rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hpow]
    have hdpos : 0 < (TP q z c n j ^ q (n - j) - Polynomial.C z * TP q z c n j).natDegree := by
      rw [hd1]
      positivity
    refine ⟨?_, ?_⟩
    · rw [TP]
      exact hm1.add_of_left (lt_of_le_of_lt degree_C_le (natDegree_pos_iff_degree_pos.1 hdpos))
    · rw [TP, natDegree_add_C, hd1, Finset.prod_range_succ, mul_comm]

end TowerPolynomial

/-! ### Kaplansky's lemma for a valuation on an algebraically closed field -/

/-- **The value of a polynomial at a near point.** Let `v` be a valuation on an algebraically closed field `L`, and let `G` be a polynomial over `L`. If `v (y - z) < v (y - γ)` for each root `γ` of `G`, then `v (G (z)) = v (G (y))`. -/
theorem valuation_eval_eq_of_lt_roots {L Γ₀ : Type*} [Field L] [IsAlgClosed L]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀) (G : L[X]) {y z : L}
    (h : ∀ γ ∈ G.roots, v (y - z) < v (y - γ)) : v (G.eval z) = v (G.eval y) := by
  have hs := IsAlgClosed.splits G
  rw [hs.eval_eq_prod_roots, hs.eval_eq_prod_roots, map_mul, map_mul, map_multiset_prod,
    map_multiset_prod, Multiset.map_map, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun γ hγ => ?_
  have h1 : z - γ = (y - γ) - (y - z) := by ring
  simp only [Function.comp_apply]
  rw [h1, Valuation.map_sub_eq_of_lt_left _ (h γ hγ)]

/-! ### The uniqueness of the extension to the henselization -/

/-- **A valued conjugate is a root over the henselization** (the uniqueness of the extension of a valued embedding to the henselization, as in the proof of Lemma 9.5.45 of the handbook). Let `L` be algebraically closed, with a valuation ring `W`. Let `s ∈ L` be separable over `B`, and let `s'` be a root of the minimal polynomial of `s` over `B`. Assume that `g(s') ∈ W ↔ g(s) ∈ W` for each `g ∈ B[X]`, that is, the `B`-isomorphism `B(s) → B(s')` preserves `W`. Then each polynomial `f` with coefficients in the henselization `h(B)` of `B` in `L` and with `f(s) = 0` has `f(s') = 0`.

The proof: some `τ₀` in `Gal(B^sep/B)` maps `s` to `s'`. The valuation rings `W ∩ B^sep` and `τ₀⁻¹(W ∩ B^sep)` agree on `B(s)`, so some `ρ ∈ Gal(B^sep/B(s))` maps the first to the second. Then `σ = τ₀ ρ` is in the decomposition group, it fixes the coefficients of `f`, and `σ s = s'`. -/
theorem eval_eq_zero_of_conj_of_valued {B L : Type*} [Field B] [Field L] [Algebra B L]
    [IsAlgClosed L] (W : ValuationSubring L) {s s' : L} (hs : IsSeparable B s)
    (hroot : aeval s' (minpoly B s) = 0) (hval : ∀ g : B[X], aeval s' g ∈ W ↔ aeval s g ∈ W)
    {f : L[X]} (hf : ∀ i, f.coeff i ∈ henselizationOver (F := B) W) (hfs : f.eval s = 0) :
    f.eval s' = 0 := by
  classical
  set Sep := separableClosure B L with hSep
  have hs' : IsSeparable B s' := Polynomial.Separable.of_dvd hs (minpoly.dvd B s' hroot)
  let sS : Sep := ⟨s, mem_separableClosure_iff.2 hs⟩
  let sS' : Sep := ⟨s', mem_separableClosure_iff.2 hs'⟩
  have hcoeS : ∀ (a : Sep) (g : B[X]), algebraMap Sep L (aeval a g) = aeval (a : L) g :=
    fun a g => (aeval_algebraMap_apply L a g).symm
  have hmin : minpoly B sS = minpoly B s :=
    (minpoly.algebraMap_eq (algebraMap Sep L).injective sS).symm
  have hint : IsIntegral B sS := by
    refine IsSeparable.isIntegral ?_
    change (minpoly B sS).Separable
    rw [hmin]
    exact hs
  have hconj : IsConjRoot B sS' sS := by
    refine (isConjRoot_of_aeval_eq_zero hint ?_).symm
    refine (algebraMap Sep L).injective ?_
    rw [hcoeS, hmin, map_zero]
    exact hroot
  obtain ⟨τ₀, hτ₀⟩ := hconj.exists_algEquiv
  set M := IntermediateField.adjoin B {sS} with hM
  have : IsGalois M Sep := IsGalois.tower_top_of_isGalois B M Sep
  set V := W.comap (algebraMap Sep L) with hV
  set V₁ := V.comap (τ₀ : Sep →+* Sep) with hV₁
  have hcomap : V.comap (algebraMap M Sep) = V₁.comap (algebraMap M Sep) := by
    ext m
    simp only [ValuationSubring.mem_comap, hV₁, hV]
    obtain ⟨g, hg⟩ := (adjoin.powerBasis hint).exists_eq_aeval' m
    have hm : algebraMap M Sep m = aeval sS g := by
      rw [hg, adjoin.powerBasis_gen, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
    have hτ : (τ₀ : Sep →+* Sep) (aeval sS g) = aeval sS' g := by
      change τ₀ (aeval sS g) = aeval sS' g
      rw [← hτ₀]
      exact (Polynomial.aeval_algHom_apply (τ₀ : Sep →ₐ[B] Sep) sS g).symm
    rw [hm, hτ, hcoeS, hcoeS]
    exact (hval g).symm
  obtain ⟨ρ, hρ⟩ := exists_algEquiv_apply_mem_iff_of_comap_eq hcomap
  let σ : Sep ≃ₐ[B] Sep := (ρ.restrictScalars B).trans τ₀
  have hσ : σ ∈ sepDecompositionSubgroup (F := B) W := by
    rw [sepDecompositionSubgroup, mem_decompositionSubgroup_iff]
    intro y
    exact hρ y
  have hσs : σ sS = sS' := by
    have h1 : ρ sS = sS := ρ.commutes ⟨sS, mem_adjoin_simple_self B sS⟩
    change τ₀ (ρ sS) = sS'
    rw [h1, hτ₀]
  have hlift : f ∈ lifts (algebraMap Sep L) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    obtain ⟨a, -, ha⟩ := (mem_map _).1 (hf i)
    exact ⟨a, ha⟩
  obtain ⟨fS, hfS⟩ := (mem_lifts f).1 hlift
  have hfix : fS.map (σ : Sep →+* Sep) = fS := by
    refine Polynomial.ext fun i => ?_
    rw [coeff_map]
    obtain ⟨a, ha, hai⟩ := (mem_map _).1 (hf i)
    have hcoe : fS.coeff i = a := (algebraMap Sep L).injective (by
      rw [← coeff_map, hfS, ← hai]
      rfl)
    rw [hcoe]
    exact (mem_fixedField_iff _ _).1 ha σ hσ
  have h0 : fS.eval sS = 0 := by
    refine (algebraMap Sep L).injective ?_
    have h := eval₂_at_apply (p := fS) (algebraMap Sep L) sS
    rw [← eval_map, hfS] at h
    rw [← h, map_zero]
    exact hfs
  have h1 : fS.eval sS' = 0 := by
    have h := eval₂_at_apply (p := fS) (σ : Sep →+* Sep) sS
    rw [h0, map_zero, ← eval_map, hfix] at h
    rw [← hσs]
    exact h
  have h := eval₂_at_apply (p := fS) (algebraMap Sep L) sS'
  rw [← eval_map, hfS, h1, map_zero] at h
  exact h

/-! ### A counting lemma for the degree of a minimal polynomial -/

/-- **The degree from the roots.** Let `L` be algebraically closed, and let `G` be a monic polynomial over `K` that is separable over `L`, with the root `x`. If each root of `G` in `L` is a root of the minimal polynomial of `x`, then the minimal polynomial of `x` has the degree of `G`. -/
theorem natDegree_minpoly_eq_of_roots {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsAlgClosed L] {x : L} {G : K[X]} (hG : G.Monic) (hsep : (G.map (algebraMap K L)).Separable)
    (hx : aeval x G = 0) (hr : ∀ r : L, aeval r G = 0 → aeval r (minpoly K x) = 0) :
    (minpoly K x).natDegree = G.natDegree := by
  classical
  have hint : IsIntegral K x := ⟨G, hG, by rwa [← aeval_def]⟩
  refine le_antisymm (natDegree_le_of_dvd (minpoly.dvd K x hx) hG.ne_zero) ?_
  have hG0 : G ≠ 0 := hG.ne_zero
  have hm0 : minpoly K x ≠ 0 := minpoly.ne_zero hint
  have h1 : G.natDegree = Multiset.card (G.map (algebraMap K L)).roots := by
    rw [← natDegree_map (algebraMap K L)]
    exact (IsAlgClosed.splits _).natDegree_eq_card_roots
  have h2 : (G.map (algebraMap K L)).roots ≤ ((minpoly K x).map (algebraMap K L)).roots := by
    rw [Multiset.le_iff_subset (nodup_roots hsep)]
    intro r hr'
    rw [mem_roots_map hG0] at hr'
    rw [mem_roots_map hm0, ← aeval_def]
    exact hr r (by rwa [aeval_def])
  calc G.natDegree = Multiset.card (G.map (algebraMap K L)).roots := h1
    _ ≤ Multiset.card ((minpoly K x).map (algebraMap K L)).roots := Multiset.card_le_card h2
    _ ≤ ((minpoly K x).map (algebraMap K L)).natDegree := card_roots' _
    _ = (minpoly K x).natDegree := natDegree_map _

/-! ### The degree over the henselization -/

/-- **The degree over the henselization.** Let `L` be algebraically closed, with a valuation ring `W`, and let `E` be a field in `L`. Let `G` be a monic separable polynomial over `E` with the root `s`. Assume that each root `r` of `G` has the same position as `s` for `W` and for `0`: `g(r) ∈ W ↔ g(s) ∈ W` and `g(r) = 0 ↔ g(s) = 0` for each `g ∈ E[X]`. Then `[h(E)(s) : h(E)] = deg G`. -/
theorem finrank_henselization_adjoin_eq {k L : Type*} [Field k] [Field L] [Algebra k L]
    [IsAlgClosed L] (W : ValuationSubring L) (E : IntermediateField k L) {s : L} {G : E[X]}
    (hG : G.Monic) (hsep : G.Separable) (hs : aeval s G = 0)
    (hval : ∀ r : L, aeval r G = 0 → ∀ g : E[X],
      (aeval r g ∈ W ↔ aeval s g ∈ W) ∧ (aeval r g = 0 ↔ aeval s g = 0)) :
    Module.finrank (henselization W.valuation E) (adjoin (henselization W.valuation E) {s}) =
      G.natDegree := by
  classical
  have hEH : E ≤ henselization W.valuation E := (isHenselizationIn_henselization _ _).le
  obtain ⟨GH, hGH⟩ : ∃ GH : (henselization W.valuation E)[X],
      GH = G.map (inclusion hEH).toRingHom := ⟨_, rfl⟩
  have hGHL : GH.map (algebraMap (henselization W.valuation E) L) = G.map (algebraMap E L) := by
    rw [hGH, Polynomial.map_map]
    exact congrArg (fun f : E →+* L => G.map f) (RingHom.ext fun _ => rfl)
  have hGHa : ∀ r : L, aeval r GH = aeval r G := fun r => by
    rw [aeval_def, aeval_def, ← eval_map, ← eval_map, hGHL]
  have hsE : IsSeparable E s := Polynomial.Separable.of_dvd hsep (minpoly.dvd E s hs)
  have hint : IsIntegral (henselization W.valuation E) s :=
    (T1Perturbation.isAlgebraic_of_le hEH ⟨G, hG.ne_zero, hs⟩).isIntegral
  have hconj : ∀ r : L, aeval r GH = 0 →
      aeval r (minpoly (henselization W.valuation E) s) = 0 := by
    intro r hr
    rw [hGHa] at hr
    have hrE : aeval r (minpoly E s) = 0 := (hval r hr (minpoly E s)).2.2 (minpoly.aeval E s)
    have hvalW : ∀ g : E[X], aeval r g ∈ W.valuation.valuationSubring ↔
        aeval s g ∈ W.valuation.valuationSubring := by
      intro g
      rw [ValuationSubring.valuationSubring_valuation]
      exact (hval r hr g).1
    have hf : ∀ i, ((minpoly (henselization W.valuation E) s).map
        (algebraMap (henselization W.valuation E) L)).coeff i ∈
          henselizationOver (F := E) W.valuation.valuationSubring := by
      intro i
      rw [coeff_map]
      exact ((minpoly (henselization W.valuation E) s).coeff i).2
    have hfs : ((minpoly (henselization W.valuation E) s).map
        (algebraMap (henselization W.valuation E) L)).eval s = 0 := by
      rw [eval_map, ← aeval_def]
      exact minpoly.aeval _ s
    have h := eval_eq_zero_of_conj_of_valued _ hsE hrE hvalW hf hfs
    rwa [eval_map, ← aeval_def] at h
  rw [adjoin.finrank hint]
  have hGHsep : (GH.map (algebraMap (henselization W.valuation E) L)).Separable := by
    rw [hGHL]
    exact hsep.map
  have h := natDegree_minpoly_eq_of_roots (hGH ▸ hG.map _) hGHsep (by rw [hGHa]; exact hs) hconj
  rw [h, hGH, natDegree_map]

/-! ### The setting -/

/-- The field `K₀ = k(x)` in `𝕄`. -/
noncomputable abbrev kx (k : Type*) [Field k] : IntermediateField k (HahnSeries ℝ k) :=
  adjoin k (Set.range (xM k))

theorem xM_mem_kx {k : Type*} [Field k] (i : Fin 2) : xM k i ∈ kx k :=
  subset_adjoin k _ ⟨i, rfl⟩

namespace FexSetting

variable {p : ℕ} {k : Type u} [Field k] (S : FexSetting p k)

theorem cn_mem_kx (i : ℕ) : cn k S.q₁ S.ε i ∈ kx k :=
  single_mem_of_mem_gam _ (xM_mem_kx 0) (xM_mem_kx 1) (S.ε_div_mem _)

/-- **The first level is far from the algebraic elements**: each `β ∈ 𝕄` algebraic over `K₀ = k(x)` has `ν(t₁ - β) < 1`. Here `1 = lim εⱼ` is the distance of `t₁` from `K₀` (Lemma 9.5.47, part 1, of the handbook). -/
def IsFar : Prop :=
  ∀ β : HahnSeries ℝ k, IsAlgebraic (kx k) β → (S.t₁ - β).orderTop < ((1 : ℝ) : WithTop ℝ)

theorem s_zero_eq : S.s 0 = S.t₁ := S.s_zero

/-- The tower polynomial `Tₙ = T_{n,n}` over `𝕄`, with `Tₙ(sₙ) = t₁`. -/
noncomputable abbrev TPM (n j : ℕ) : (HahnSeries ℝ k)[X] :=
  TP (qn S.q₁) (xM k 0) (cn k S.q₁ S.ε) n j

/-! ### The tower polynomial over `E` -/

theorem exists_cn_baseIn (i : ℕ) :
    ∃ a ∈ baseIn k S.Om S.x S.u₁, S.ψ a = cn k S.q₁ S.ε i :=
  (mem_map _).1 (single_mem_of_mem_gam _ (S.xM_mem_map 0) (S.xM_mem_map 1) (S.ε_div_mem _))

/-- The element `z = x₁` of `E = k(x, t₁)`. -/
noncomputable def zE : baseIn k S.Om S.x S.u₁ :=
  ⟨algebraMap S.F S.Om (S.x 0),
    S.mem_baseIn S.u₁ (subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨0, rfl⟩))⟩

/-- The element `t₁` of `E = k(x, t₁)`. -/
noncomputable def tE : baseIn k S.Om S.x S.u₁ :=
  ⟨algebraMap S.F S.Om S.u₁, S.mem_baseIn S.u₁ (subset_adjoin k _ (Set.mem_insert _ _))⟩

/-- The element `cᵢ` of `E = k(x, t₁)`. -/
noncomputable def cE (i : ℕ) : baseIn k S.Om S.x S.u₁ :=
  ⟨(S.exists_cn_baseIn i).choose, (S.exists_cn_baseIn i).choose_spec.1⟩

/-- The tower polynomial `Tₙ(X) - t₁` over `E = k(x, t₁)`. -/
noncomputable def GE (n : ℕ) : (baseIn k S.Om S.x S.u₁)[X] :=
  TP (qn S.q₁) S.zE S.cE n n - Polynomial.C S.tE

/-- The embedding of `E` in `𝕄`. -/
noncomputable abbrev fE : baseIn k S.Om S.x S.u₁ →+* HahnSeries ℝ k :=
  (algebraMap S.Om (HahnSeries ℝ k)).comp (algebraMap (baseIn k S.Om S.x S.u₁) S.Om)

theorem fE_zE : S.fE S.zE = xM k 0 := rfl

theorem fE_tE : S.fE S.tE = S.t₁ := rfl

theorem fE_cE (i : ℕ) : S.fE (S.cE i) = cn k S.q₁ S.ε i :=
  (S.exists_cn_baseIn i).choose_spec.2

theorem map_GE (n : ℕ) : (S.GE n).map S.fE = S.TPM n n - Polynomial.C S.t₁ := by
  have hfc : (fun i => S.fE (S.cE i)) = cn k S.q₁ S.ε := funext S.fE_cE
  rw [GE, Polynomial.map_sub, map_TP, Polynomial.map_C, fE_zE, fE_tE, hfc]

theorem monic_GE (n : ℕ) : (S.GE n).Monic ∧ (S.GE n).natDegree = Qn S.q₁ n := by
  obtain ⟨hmon, hdeg⟩ := monic_TP (qn S.q₁) S.zE S.cE n S.two_le_qn n
  have hprod : ∏ i ∈ Finset.range n, qn S.q₁ (n - i) = Qn S.q₁ n := by
    rw [Qn, ← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    congr 1
    omega
  have hQpos : 0 < Qn S.q₁ n := Qn_pos (le_trans (by norm_num) S.le_q₁) n
  refine ⟨?_, ?_⟩
  · rw [GE]
    refine hmon.sub_of_left (lt_of_le_of_lt degree_C_le ?_)
    rw [← natDegree_pos_iff_degree_pos, hdeg, hprod]
    exact hQpos
  · rw [GE, natDegree_sub_C, hdeg, hprod]

/-! ### The distances to the algebraic elements -/

variable [CharP k p]

/-- **The distances of the tower to the algebraic elements.** If `ν(t₁ - β) < 1` for each `β` algebraic over `K₀`, then `ν(sₙ - β) < 1/Qₙ` for each `n` and each `β` algebraic over `K₀`. -/
theorem orderTop_s_sub_lt (hfar : S.IsFar) (n : ℕ) :
    ∀ β : HahnSeries ℝ k, IsAlgebraic (kx k) β →
      (S.s n - β).orderTop < ((1 / (Qn S.q₁ n : ℝ) : ℝ) : WithTop ℝ) := by
  induction n with
  | zero =>
    intro β hβ
    rw [S.s_zero_eq, show (Qn S.q₁ 0 : ℝ) = 1 by simp [Qn], div_one]
    exact hfar β hβ
  | succ n ih =>
    intro β hβ
    by_contra hle
    rw [not_lt] at hle
    set q := qn S.q₁ (n + 1) with hqdef
    have hq1 : 1 ≤ q := le_trans (by norm_num) (S.le_q₁.trans (le_qn _ _))
    let K := algebraicClosure (kx k) (HahnSeries ℝ k)
    have hβK : β ∈ K := mem_algebraicClosure_iff.2 hβ
    have hzK : xM k 0 ∈ K :=
      mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨_, xM_mem_kx 0⟩ : kx k))
    have hcK : cn k S.q₁ S.ε (n + 1) ∈ K :=
      mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨_, S.cn_mem_kx (n + 1)⟩ : kx k))
    have hβ' : IsAlgebraic (kx k) (β ^ q - xM k 0 * β + cn k S.q₁ S.ε (n + 1)) :=
      mem_algebraicClosure_iff.1 (add_mem (sub_mem (pow_mem hβK _) (mul_mem hzK hβK)) hcK)
    have h := ih _ hβ'
    obtain ⟨d, hd⟩ : ∃ d, d = S.s (n + 1) - β := ⟨_, rfl⟩
    have hs1 : S.s (n + 1) = β + d := by rw [hd]; ring
    have hr := S.s_root (n + 1) (by omega)
    rw [Nat.add_sub_cancel, hs1] at hr
    have hf := S.frob_add (n + 1) β d
    have hid : S.s n - (β ^ q - xM k 0 * β + cn k S.q₁ S.ε (n + 1)) = d ^ q - xM k 0 * d := by
      linear_combination -hr + hf
    rw [hid] at h
    rw [← hd] at hle
    have hQ := S.Qn_succ_eq n
    have hQp := S.Qpos n
    have hQ1 := S.one_le_Qn n
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
    have heq : (q : ℝ) * (1 / (Qn S.q₁ (n + 1) : ℝ)) = 1 / (Qn S.q₁ n : ℝ) := by
      rw [hQ, ← hqdef]
      have hq0 : (q : ℝ) ≠ 0 := hqpos.ne'
      field_simp
    have h1 : ((1 / (Qn S.q₁ n : ℝ) : ℝ) : WithTop ℝ) ≤ (d ^ q).orderTop := by
      have := le_orderTop_pow hle hq1
      rwa [heq] at this
    have h2 : ((1 / (Qn S.q₁ n : ℝ) : ℝ) : WithTop ℝ) ≤ (xM k 0 * d).orderTop := by
      rw [orderTop_mul, FexData.orderTop_xM_zero]
      cases hdo : d.orderTop with
      | top => rw [WithTop.add_top]; exact le_top
      | coe a =>
        rw [hdo, WithTop.coe_le_coe] at hle
        rw [← WithTop.coe_add, WithTop.coe_le_coe]
        have : 0 < 1 / (Qn S.q₁ (n + 1) : ℝ) := by
          have := S.Qpos (n + 1)
          positivity
        have : 1 / (Qn S.q₁ n : ℝ) ≤ 1 := by
          rw [div_le_one hQp]
          exact hQ1
        linarith
    exact (not_le.2 h) ((le_min h1 h2).trans (min_orderTop_le_orderTop_sub))

omit [CharP k p] in
/-- **The root step.** Let `q = qᵢ₊₁`. If `ν(u^q - zu) > 1/Qᵢ`, then `ν(u) > 1/Qᵢ₊₁`. -/
theorem lt_orderTop_of_Aop (i : ℕ) {u : HahnSeries ℝ k}
    (h : ((1 / (Qn S.q₁ i : ℝ) : ℝ) : WithTop ℝ) <
      (u ^ qn S.q₁ (i + 1) - xM k 0 * u).orderTop) :
    ((1 / (Qn S.q₁ (i + 1) : ℝ) : ℝ) : WithTop ℝ) < u.orderTop := by
  by_contra hle
  rw [not_lt] at hle
  have hu : u ≠ 0 := by
    rintro rfl
    rw [orderTop_zero] at hle
    exact WithTop.coe_lt_top _ |>.not_ge hle
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 (orderTop_ne_top.2 hu)
  rw [← ha, WithTop.coe_le_coe] at hle
  set q := qn S.q₁ (i + 1) with hqdef
  have hq2 : 2 ≤ q := S.two_le_qn _
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hQ := S.Qn_succ_eq i
  have hQp := S.Qpos i
  have hQ1 := S.one_le_Qn i
  have heq : (q : ℝ) * (1 / (Qn S.q₁ (i + 1) : ℝ)) = 1 / (Qn S.q₁ i : ℝ) := by
    rw [hQ, ← hqdef]
    have hq0 : (q : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < q).ne'
    field_simp
  have hqa : (q : ℝ) * a ≤ 1 / (Qn S.q₁ i : ℝ) := by
    rw [← heq]
    exact mul_le_mul_of_nonneg_left hle (by linarith)
  have hle1 : 1 / (Qn S.q₁ i : ℝ) ≤ 1 := by
    rw [div_le_one hQp]
    exact hQ1
  have hlt : (q : ℝ) * a < 1 + a := by
    rcases le_or_gt a 0 with ha0 | ha0
    · nlinarith
    · linarith
  have hpow := orderTop_pow_of_eq ha.symm q
  have hzu : (xM k 0 * u).orderTop = ((1 + a : ℝ) : WithTop ℝ) := by
    rw [orderTop_mul, FexData.orderTop_xM_zero, ← ha, ← WithTop.coe_add]
  have hsub : (u ^ q - xM k 0 * u).orderTop = ((q * a : ℝ) : WithTop ℝ) := by
    rw [orderTop_sub (by rw [hpow, hzu, WithTop.coe_lt_coe]; exact hlt), hpow]
  rw [hsub, WithTop.coe_lt_coe] at h
  linarith

/-- **The other roots of the tower polynomial are near `0`.** If `Bₙ,ₙ(w) = 0`, then `ν(w) > 1/Qₙ`. -/
theorem lt_orderTop_of_Bop_eq_zero {n : ℕ} {w : HahnSeries ℝ k} (hw : S.Bop n n w = 0) :
    ((1 / (Qn S.q₁ n : ℝ) : ℝ) : WithTop ℝ) < w.orderTop := by
  have key : ∀ m j, j + m = n →
      ((1 / (Qn S.q₁ m : ℝ) : ℝ) : WithTop ℝ) < (S.Bop n j w).orderTop := by
    intro m
    induction m with
    | zero =>
      intro j hj
      rw [add_zero] at hj
      rw [hj, hw, orderTop_zero]
      exact WithTop.coe_lt_top _
    | succ m ih =>
      intro j hj
      have h := ih (j + 1) (by omega)
      rw [FexData.Bop_succ, FexData.Aop_apply, show n - j = m + 1 by omega] at h
      exact S.lt_orderTop_of_Aop m h
  simpa [FexData.Bop_zero] using key n 0 (by omega)

theorem eval_TPM_add (n j : ℕ) (y w : HahnSeries ℝ k) :
    (S.TPM n j).eval (y + w) = (S.TPM n j).eval y + S.Bop n j w := by
  induction j with
  | zero => simp [TPM, TP, FexData.Bop_zero]
  | succ j ih =>
    simp only [TPM, TP, eval_add, eval_sub, eval_mul, eval_pow, eval_C] at ih ⊢
    rw [ih, FexData.Bop_succ, FexData.Aop_apply, S.frob_add]
    ring

omit [CharP k p] in
theorem eval_TPM_s (n j : ℕ) (hj : j ≤ n) : (S.TPM n j).eval (S.s n) = S.s (n - j) := by
  induction j with
  | zero => simp [TPM, TP]
  | succ j ih =>
    have hr := S.s_root (n - j) (by omega)
    simp only [TPM, TP, eval_add, eval_sub, eval_mul, eval_pow, eval_C] at ih ⊢
    rw [ih (by omega), hr, show n - j - 1 = n - (j + 1) by omega, sub_add_cancel]

/-! ### The valued conjugation over `K₀(t₁)` -/

theorem coe_aeval_mem {K L : Type*} [Field K] [Field L] [Algebra K L] (N : IntermediateField K L)
    (b : N) (g : K[X]) : ((aeval b g : N) : L) = aeval (b : L) g :=
  (aeval_algebraMap_apply L b g).symm

theorem eval_map_mem {K L : Type*} [Field K] [Field L] [Algebra K L] (N : IntermediateField K L)
    (b : N) (Q : N[X]) : (Q.map (algebraMap N L)).eval (b : L) = ((Q.eval b : N) : L) := by
  rw [eval_map]
  exact eval₂_at_apply (algebraMap N L) b

/-- **The valued conjugation over `K₀(t₁)`.** Assume `FirstLevelAlgebraicDistance` for the setting. Let `sₙ + w` be another root of `Tₙ(X) - t₁`, that is, `Bₙ,ₙ(w) = 0`. Then `ν(P(sₙ + w)) = ν(P(sₙ))` for each polynomial `P` with coefficients in `K₀(t₁)`. -/
theorem orderTop_eval_add [IsAlgClosed (HahnSeries ℝ k)] (hfar : S.IsFar) {n : ℕ}
    {w : HahnSeries ℝ k} (hw : S.Bop n n w = 0) (P : (HahnSeries ℝ k)[X])
    (hP : ∀ i, P.coeff i ∈ (kx k)⟮S.t₁⟯) :
    (P.eval (S.s n + w)).orderTop = (P.eval (S.s n)).orderTop := by
  set K := kx k with hK
  set y := S.s n with hy
  set y' := S.s n + w with hy'
  have hwpos := S.lt_orderTop_of_Bop_eq_zero hw
  have hty : Transcendental K y := fun h => by
    have := S.orderTop_s_sub_lt hfar n y h
    rw [sub_self, orderTop_zero] at this
    exact (WithTop.coe_lt_top _).not_ge this.le
  have hty' : Transcendental K y' := fun h => by
    have := S.orderTop_s_sub_lt hfar n y' h
    rw [show S.s n - y' = -w by rw [hy']; ring, orderTop_neg] at this
    exact lt_asymm this hwpos
  let φ : K⟮y⟯ ≃ₐ[K] K⟮y'⟯ := (RatFunc.algEquivOfTranscendental y hty).symm.trans
    (RatFunc.algEquivOfTranscendental y' hty')
  have hφ : ∀ g : K[X], φ (aeval (AdjoinSimple.gen K y) g) = aeval (AdjoinSimple.gen K y') g := by
    intro g
    simp [φ]
  have hφgen : φ (AdjoinSimple.gen K y) = AdjoinSimple.gen K y' := by
    simpa using hφ X
  -- The valuation of `𝕄`.
  let v := (vsAlong k (RingHom.id (HahnSeries ℝ k))).valuation
  have hv : ∀ a b : HahnSeries ℝ k, v a = v b ↔ a.orderTop = b.orderTop := by
    intro a b
    rw [le_antisymm_iff, le_antisymm_iff, vsAlong_le_iff, vsAlong_le_iff]
    simp only [RingHom.id_apply]
    exact and_comm
  -- Kaplansky's lemma for the polynomials over `K₀`.
  have hkap : ∀ g : K[X], v (aeval y' g) = v (aeval y g) := by
    intro g
    rw [aeval_def, aeval_def, ← eval_map, ← eval_map]
    refine valuation_eval_eq_of_lt_roots v _ fun γ hγ => ?_
    rw [vsAlong_lt_iff]
    simp only [RingHom.id_apply]
    have hg0 : g.map (algebraMap K (HahnSeries ℝ k)) ≠ 0 := ne_zero_of_mem_roots hγ
    have hγalg : IsAlgebraic K γ := by
      refine ⟨g, fun h => hg0 (by rw [h, Polynomial.map_zero]), ?_⟩
      rw [aeval_def, ← eval_map]
      exact (mem_roots hg0).1 hγ
    have h1 := S.orderTop_s_sub_lt hfar n γ hγalg
    rw [show y - y' = -w by rw [hy, hy']; ring, orderTop_neg]
    exact h1.trans hwpos
  -- The isomorphism preserves the values.
  have hvalφ : ∀ a : K⟮y⟯, v (φ a : HahnSeries ℝ k) = v (a : HahnSeries ℝ k) := by
    intro a
    obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff K _).1 a.2
    have ha : a = aeval (AdjoinSimple.gen K y) r / aeval (AdjoinSimple.gen K y) s := by
      apply Subtype.ext
      rw [hrs, IntermediateField.coe_div, AdjoinSimple.coe_aeval_gen_apply,
        AdjoinSimple.coe_aeval_gen_apply]
    rw [ha, map_div₀, hφ, hφ, IntermediateField.coe_div, IntermediateField.coe_div,
      AdjoinSimple.coe_aeval_gen_apply, AdjoinSimple.coe_aeval_gen_apply,
      AdjoinSimple.coe_aeval_gen_apply, AdjoinSimple.coe_aeval_gen_apply, map_div₀, map_div₀,
      hkap, hkap]
  -- `t₁ = Tₙ(sₙ) = Tₙ(sₙ + w)`.
  have hz : xM k 0 ∈ K := xM_mem_kx 0
  have hc : ∀ i, cn k S.q₁ S.ε i ∈ K := S.cn_mem_kx
  set T := S.SP K hz hc n n with hT
  have hTy : aeval y T = S.t₁ := by
    rw [hy, hT, FexData.aeval_SP_s _ _ _ _ _ _ le_rfl, Nat.sub_self, S.s_zero_eq]
  have hTy' : aeval y' T = S.t₁ := by
    rw [hy', hT, FexData.aeval_SP_add, FexData.aeval_SP_s _ _ _ _ _ _ le_rfl, Nat.sub_self,
      S.s_zero_eq, hw, add_zero]
  obtain ⟨tY, htY⟩ : ∃ t, t = aeval (AdjoinSimple.gen K y) T := ⟨_, rfl⟩
  have htYc : (tY : HahnSeries ℝ k) = S.t₁ := by
    rw [htY, AdjoinSimple.coe_aeval_gen_apply, hTy]
  have hφt : (φ tY : HahnSeries ℝ k) = S.t₁ := by
    rw [htY, hφ, AdjoinSimple.coe_aeval_gen_apply, hTy']
  have ht : S.t₁ ∈ K⟮y⟯ := htYc ▸ tY.2
  -- The isomorphism fixes `K₀(t₁)`.
  have hfix : ∀ a : K⟮y⟯, (a : HahnSeries ℝ k) ∈ K⟮S.t₁⟯ → (φ a : HahnSeries ℝ k) = a := by
    intro a ha
    obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff K _).1 ha
    have ha' : a = aeval tY r / aeval tY s := by
      apply Subtype.ext
      rw [hrs, IntermediateField.coe_div, coe_aeval_mem, coe_aeval_mem, htYc]
    have hφa : ∀ g : K[X], φ (aeval tY g) = aeval (φ tY) g := fun g =>
      (aeval_algHom_apply (φ : K⟮y⟯ →ₐ[K] K⟮y'⟯) tY g).symm
    rw [ha', map_div₀, hφa, hφa]
    simp only [IntermediateField.coe_div, coe_aeval_mem, hφt, htYc]
  -- The lift of `P` to `K₀(sₙ)`.
  have hle : K⟮S.t₁⟯ ≤ K⟮y⟯ := adjoin_simple_le_iff.2 ht
  have hlift : P ∈ lifts (algebraMap K⟮y⟯ (HahnSeries ℝ k)) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    exact ⟨⟨P.coeff i, hle (hP i)⟩, rfl⟩
  obtain ⟨P₁, hP₁⟩ := (mem_lifts P).1 hlift
  have hP₂ : (P₁.map (φ : K⟮y⟯ →+* K⟮y'⟯)).map (algebraMap K⟮y'⟯ (HahnSeries ℝ k)) = P := by
    refine Polynomial.ext fun i => ?_
    rw [coeff_map, coeff_map, ← hP₁, coeff_map]
    change ((φ (P₁.coeff i) : K⟮y'⟯) : HahnSeries ℝ k) = (P₁.coeff i : HahnSeries ℝ k)
    refine hfix _ ?_
    have : (P₁.coeff i : HahnSeries ℝ k) = P.coeff i := by
      rw [← hP₁, coeff_map]
      rfl
    rw [this]
    exact hP i
  have he : P.eval y = ((P₁.eval (AdjoinSimple.gen K y) : K⟮y⟯) : HahnSeries ℝ k) := by
    rw [← hP₁, ← eval_map_mem, AdjoinSimple.coe_gen]
  have he' : P.eval y' = ((φ (P₁.eval (AdjoinSimple.gen K y)) : K⟮y'⟯) : HahnSeries ℝ k) := by
    have h1 := eval_map_mem K⟮y'⟯ (AdjoinSimple.gen K y') (P₁.map (φ : K⟮y⟯ →+* K⟮y'⟯))
    rw [AdjoinSimple.coe_gen, hP₂, ← hφgen] at h1
    rw [h1]
    congr 1
    rw [eval_map]
    exact eval₂_at_apply (φ : K⟮y⟯ →+* K⟮y'⟯) _
  rw [← hv, he, he', hvalφ]

/-! ### The tower over `h(E)` -/

omit [CharP k p] in
theorem coe_mem_of_mem_baseIn {a : S.Om} (ha : a ∈ baseIn k S.Om S.x S.u₁) :
    (a : HahnSeries ℝ k) ∈ (kx k)⟮S.t₁⟯ := by
  obtain ⟨c, hc, rfl⟩ := (mem_map _).1 ha
  set L : IntermediateField k (HahnSeries ℝ k) := ((kx k)⟮S.t₁⟯).restrictScalars k with hL
  have hle : (adjoin k (insert S.u₁ (Set.range S.x))).map S.F.val ≤ L := by
    rw [adjoin_map, adjoin_le_iff]
    rintro _ ⟨y, hy, rfl⟩
    rcases hy with rfl | ⟨i, rfl⟩
    · have h : S.F.val S.u₁ = S.t₁ := rfl
      rw [h, SetLike.mem_coe, hL, mem_restrictScalars]
      exact mem_adjoin_simple_self (kx k) S.t₁
    · have h : S.F.val (S.x i) = xM k i := rfl
      rw [h, SetLike.mem_coe, hL, mem_restrictScalars]
      exact ((kx k)⟮S.t₁⟯).algebraMap_mem (⟨xM k i, xM_mem_kx i⟩ : kx k)
  have h : S.F.val c ∈ L := hle ((mem_map _).2 ⟨c, hc, rfl⟩)
  rw [hL, mem_restrictScalars] at h
  exact h

omit [CharP k p] in
/-- The value of a polynomial over `E` at an element of `Ω`, in `𝕄`. -/
theorem coe_aeval_baseIn (g : (baseIn k S.Om S.x S.u₁)[X]) (a : S.Om) :
    ((aeval a g : S.Om) : HahnSeries ℝ k) =
      (g.map ((algebraMap S.Om (HahnSeries ℝ k)).comp
        (algebraMap (baseIn k S.Om S.x S.u₁) S.Om))).eval (a : HahnSeries ℝ k) := by
  rw [eval_map, aeval_def]
  exact hom_eval₂ g _ (algebraMap S.Om (HahnSeries ℝ k)) a

theorem orderTop_aeval_baseIn [IsAlgClosed (HahnSeries ℝ k)] (hfar : S.IsFar) {n : ℕ} {r : S.Om}
    (hr : S.Bop n n ((r : HahnSeries ℝ k) - S.s n) = 0) (g : (baseIn k S.Om S.x S.u₁)[X]) :
    ((aeval r g : S.Om) : HahnSeries ℝ k).orderTop =
      ((aeval (S.sO n) g : S.Om) : HahnSeries ℝ k).orderTop := by
  rw [coe_aeval_baseIn, coe_aeval_baseIn]
  have h := S.orderTop_eval_add hfar hr (g.map ((algebraMap S.Om (HahnSeries ℝ k)).comp
    (algebraMap (baseIn k S.Om S.x S.u₁) S.Om))) (fun i => by
      rw [coeff_map]
      exact S.coe_mem_of_mem_baseIn (g.coeff i).2)
  rw [add_sub_cancel] at h
  exact h

/-- The value of `Tₙ(r) - t₁` in `𝕄`, for `r ∈ Ω`: it is `Bₙ,ₙ(r - sₙ)`. -/
theorem coe_aeval_GE (n : ℕ) (r : S.Om) :
    ((aeval r (S.GE n) : S.Om) : HahnSeries ℝ k) = S.Bop n n ((r : HahnSeries ℝ k) - S.s n) := by
  rw [coe_aeval_baseIn]
  change ((S.GE n).map S.fE).eval (r : HahnSeries ℝ k) = _
  rw [S.map_GE, eval_sub, eval_C, show (r : HahnSeries ℝ k) = S.s n + ((r : HahnSeries ℝ k) - S.s n)
    by ring, S.eval_TPM_add, S.eval_TPM_s n n le_rfl, Nat.sub_self, S.s_zero_eq,
    add_sub_cancel_left, add_sub_cancel_left]

theorem aeval_sO_GE (n : ℕ) : aeval (S.sO n) (S.GE n) = 0 := by
  refine Subtype.ext ?_
  rw [coe_aeval_GE]
  change S.Bop n n (S.s n - S.s n) = 0
  rw [sub_self, map_zero]

theorem Bop_of_aeval_GE {n : ℕ} {r : S.Om} (hr : aeval r (S.GE n) = 0) :
    S.Bop n n ((r : HahnSeries ℝ k) - S.s n) = 0 := by
  rw [← coe_aeval_GE, hr]
  rfl

/-- `Tₙ(X) - t₁` is separable over `E`: its derivative is the constant `(-z)ⁿ ≠ 0`. -/
theorem separable_GE (n : ℕ) : (S.GE n).Separable := by
  have : CharP (baseIn k S.Om S.x S.u₁) p :=
    charP_of_injective_algebraMap (algebraMap k (baseIn k S.Om S.x S.u₁)).injective p
  have hr0 : S.r ≠ 0 := by
    intro h
    have h16 := S.le_q₁
    rw [S.q₁_eq, h, pow_zero] at h16
    omega
  have hq0 : ∀ i, ((qn S.q₁ i : ℕ) : baseIn k S.Om S.x S.u₁) = 0 := by
    intro i
    rw [S.qn_eq_pow i]
    exact (CharP.cast_eq_zero_iff _ p _).2 (dvd_pow_self p (by positivity))
  have hz0 : S.zE ≠ 0 := by
    intro h
    have h' : S.fE S.zE = 0 := by rw [h, map_zero]
    rw [fE_zE] at h'
    exact single_ne_zero one_ne_zero h'
  have hder : derivative (S.GE n) = Polynomial.C ((-S.zE) ^ n) := by
    rw [GE, derivative_sub, derivative_C, sub_zero]
    exact derivative_TP _ _ _ _ hq0 n
  rw [separable_def, hder]
  exact isCoprime_one_right.of_isCoprime_of_dvd_right
    (Polynomial.isUnit_C.2 (Ne.isUnit (pow_ne_zero _ (neg_ne_zero.2 hz0)))).dvd

/-- **Theorem 9.71.8, part 1, the degrees of the tower**, from `FirstLevelAlgebraicDistance` for the setting. `[h(E)(sₙ) : h(E)] = Qₙ`, with `E = k(x, t₁)`. -/
theorem finrank_eq_Qn [IsAlgClosed (HahnSeries ℝ k)] (hfar : S.IsFar) (n : ℕ) :
    Module.finrank (henselization S.W.valuation (baseIn k S.Om S.x S.u₁))
      (adjoin (henselization S.W.valuation (baseIn k S.Om S.x S.u₁)) {S.sO n}) = Qn S.q₁ n := by
  have : IsAlgClosed S.Om := IsAlgClosure.isAlgClosed S.F
  rw [← (S.monic_GE n).2]
  refine finrank_henselization_adjoin_eq S.W _ (S.monic_GE n).1 (S.separable_GE n)
    (S.aeval_sO_GE n) fun r hr g => ?_
  have h := S.orderTop_aeval_baseIn hfar (S.Bop_of_aeval_GE hr) g
  have hz : ∀ a : S.Om, a = 0 ↔ (a : HahnSeries ℝ k).orderTop = ⊤ := fun a => by
    rw [orderTop_eq_top]
    exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩
  refine ⟨?_, by rw [hz, hz, h]⟩
  change aeval r g ∈ vsAlong k (algebraMap S.Om (HahnSeries ℝ k)) ↔
    aeval (S.sO n) g ∈ vsAlong k (algebraMap S.Om (HahnSeries ℝ k))
  rw [mem_vsAlong, mem_vsAlong]
  change 0 ≤ ((aeval r g : S.Om) : HahnSeries ℝ k).orderTop ↔
    0 ≤ ((aeval (S.sO n) g : S.Om) : HahnSeries ℝ k).orderTop
  rw [h]

end FexSetting

/-! ### The named statement and the reduction -/

/-- **The first level is far from the algebraic elements** (Lemma 9.5.47, part 2, and Lemma 9.6.1, part 1, of the handbook). For each setting, each `β ∈ 𝕄` algebraic over `K₀ = k(x)` has `ν(t₁ - β) < 1`. Lemma 9.5.47 shows that `t₁ = ∑ⱼ t^{εⱼ}` has the distance `dist(t₁, K₀) = lim εⱼ = 1` and a transcendental approximation type over `K₀`. Lemma 9.6.1, part 1 (Kaplansky's lemma, [Kap42]), then gives `ν(t₁ - β) < 1` for each `β` algebraic over `K₀`. This is a definition of a proposition, not an axiom. -/
def FirstLevelAlgebraicDistance (p : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] [IsAlgClosed (HahnSeries ℝ k)]
    (S : FexSetting p k), S.IsFar

/-- **Theorem 9.71.8, part 1, the degrees of the tower**, from `FirstLevelAlgebraicDistance`. This discharges the named statement `TowerDegree`. -/
theorem towerDegree_of_firstLevelAlgebraicDistance {p : ℕ}
    (hD : FirstLevelAlgebraicDistance.{u} p) : TowerDegree.{u} p := by
  intro k _ _ _ _ S n
  exact S.finrank_eq_Qn (hD k S) n

/-- **The field `F_ex` exists**, from `HahnAlgClosed` ([Kap42]) and three named statements: `FirstLevelAlgebraicDistance` (Lemmas 9.5.47, part 2, and 9.6.1, part 1), `SecondLevelImmediate` (Theorem 9.71.8, part 4) and `ClosureFormFails` (Theorem 9.71.9, part 4). The named statement `TowerDegree` is not a hypothesis. -/
theorem exchangeFailureFieldExists_of_firstLevelAlgebraicDistance {p : ℕ} (hp : p.Prime)
    (hH : T5CoefficientCriterion.HahnAlgClosed.{u}) (hD : FirstLevelAlgebraicDistance.{u} p)
    (h4 : SecondLevelImmediate.{u} p) (hC : ClosureFormFails.{u} p) :
    ExchangeFailureFieldExists.{u} p :=
  exchangeFailureFieldExists_of_towerDegree hp hH (towerDegree_of_firstLevelAlgebraicDistance hD)
    h4 hC

end T5ExchangeFailureHahn

end Singularity
