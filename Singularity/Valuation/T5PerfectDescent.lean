/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5CompletionCoordinate
import Singularity.Valuation.T5FarFirstCoordinate
import Singularity.Valuation.T5SepOpen
import Singularity.Valuation.T1CompleteCase
import Singularity.Valuation.T1HenselExtension

/-!
# Perfect descent and (SEP-NG) at `τ = 1`, for Target T5

This file is a step to Target T5 of the milestone S13 (issue #678). It formalizes Section 9.112 of the handbook (Volume 9), "Perfect density and (SEP-NG) at `τ = 1`". It proves the named statement `Singularity.T5SepNG.SeparableNoGoodPairTauOne` of `Singularity.Valuation.T5SepNG` from two smaller named statements: `PerfectDensityOfClosure` (Proposition 9.112.7 after its first sentence) and `Singularity.T5FarFirstCoordinate.FirstLevelOfFiniteExtension` (Proposition 9.24.26, part 2). Target T5 is open, and this file does not prove it.

## The setting

Let `k` be an algebraically closed field of characteristic `p > 0`, let `(x, t₁, t₂)` be the data of T5-R for a valuation `V` of `F = k(x, t₁, t₂)` of rank one, and let `Ω` be an algebraically closed field, algebraic over `F`, with a valuation ring `W` such that `W ∩ F = V`. Let `ι : F → Ω` be the embedding, let `N' = h(F)` be the henselization of `F` in `Ω`, and let `L` be a finite separable immediate extension of `N'` in `Ω`. The values are in multiplicative notation. There is no completion: a limit is a limit inside `Ω`.

## Main results

* `exists_adjoin_eq_of_perfectDensity` (Lemma 9.112.3, perfect descent). Let `N` be henselian, let `A ⊆ N`, and let `A` be perfectly dense in `N`: for each `z ∈ N` and each `y ≠ 0` there are `b ∈ Ω` and `e` with `b ^ (p ^ e) ∈ A` and `v(z - b) < v(y)`. Let `α` be separable over `N`. Then there is `β`, integral over `A`, with `N(α) = N(β)`.
* `exists_eq_sup_adjoin_of_perfectDensity`: the same statement for a finite separable extension `L` of `N`, with `L = N(β)`.
* `isRationalSecondLevel_swap_of_isNGBase` and `isNGBase_swap` (the first paragraph of the proof of Theorem 9.112.9). The swapped data `(x, t₂, t₁)` of an NG base are data of T5-R and an NG base.
* `exists_isHenselizationIn_of_isAlgebraic` (Theorem 9.112.6 with `i = 2`, in the form that the proof of Theorem 9.112.9 uses). Let `L = N'(β)` be immediate over `N'`, with `β` algebraic over `k(x, t₂)`. Then `L = h(k(x, y, t₁))` for some `y ∈ L`.
* `separableNoGoodPairTauOne_of_perfectDensity` (Theorem 9.112.9): `PerfectDensityOfClosure` and `FirstLevelOfFiniteExtension` give `SeparableNoGoodPairTauOne`.
* `targetT5HR_of_sep_of_perfectDensity`, `targetT5_of_sep_of_perfectDensity`, `targetT5HR_of_sep_of_completion_of_perfectDensity` and `targetT5_of_sep_of_completion_of_perfectDensity`: the top theorems of `Singularity.Valuation.T5CompletionCoordinate` and `Singularity.Valuation.T5ClosureCoordinate` with `SeparableNoGoodPairTauOne` replaced by the two named statements.

## The proofs

1. **Perfect descent** (Lemma 9.112.3). Let `f` be the minimal polynomial of `α` over `N`, of degree `d`. Approximate its coefficients by elements `b_i` with `b_i ^ (p ^ e_i) ∈ A`, and take `n = max e_i`. Lemma 3.55.1 (`Singularity.T1CompleteCase.exists_root_valuation_sub_lt`) gives a root `β'` of `g = X ^ d + Σ b_i X ^ i` near `α`. The field `N_b = N(b_0, ..., b_{d-1})` is algebraic over `N`, so it is henselian, and Krasner's lemma over `N_b` gives `α ∈ N_b(β')`. Put `β = β' ^ (p ^ n)`. The Frobenius map `z ↦ z ^ (p ^ n)` sends `N_b(β')` into `N(β)`, because `b_i ^ (p ^ n) ∈ A ⊆ N`. So `α ^ (p ^ n) ∈ N(β)`, and `N(α) = N(α ^ (p ^ n)) ⊆ N(β)`, since `α` is separable over `N`. The element `β` is a root of `X ^ d + Σ b_i ^ (p ^ n) X ^ i`, a monic polynomial over `A` of degree `d`. So `[N(β) : N] ≤ d = [N(α) : N]`, and `N(α) = N(β)`.
2. **The swap.** The immediate extensions restrict and compose, and `t₁` is transcendental over `k(x, t₂)` (`Singularity.T5Bridge.transcendental_swap`). If the distance of `t₁` from `k(x, t₂)` were infinite, then `(t₂, t₁)` would be a good pair that generates `F`, and `N'` would have a henselian good pair (Lemma 9.99.2). The NG base has none. So the swapped data are data of T5-R. The other two conditions of an NG base do not depend on the order.
3. **The generator.** Let `L = N'(β)` with `β` algebraic over `k(x, t₂)`. Put `E = h(k(x, t₂))` and `L' = E(β)`. The field `L'` is finite over `E`, and it is immediate over `E`, since `L` is immediate over `k(x)`. Proposition 9.24.26, part 2 (`FirstLevelOfFiniteExtension`), for the swapped data gives `y ∈ L'` with `L' = h(k(x, y))`. A henselian field `H` that contains `x`, `y` and `t₁` contains `L'`, so it contains `t₂` and `β`. So it contains `F`, `N'` and `L = N'(β)`. So `L = h(k(x, y, t₁))`.
4. **Theorem 9.112.9.** In the Lean statement, `τ = 1` is already in the form of Theorem 9.12.2, part 3: `F ⊆ cl(t₁)` or `F ⊆ cl(t₂)` (`Singularity.T5ClassO.HasTauOne`). Let `F ⊆ cl(t₂)`. The named statement `PerfectDensityOfClosure` makes `A = A_{N'}(t₂) = {a ∈ N' : a algebraic over k(x, t₂)}` perfectly dense in `N'`. Step 1 gives `L = N'(β)` with `β` integral over `A`, so `β` is algebraic over `k(x, t₂)`. The distance of `t₂` from `k(x)` is finite (Lemma 9.99.3, part 1, for the swapped NG base). Step 3 gives `L = h(k(x, y, t₁))`. If `F ⊆ cl(t₁)`, the same argument for the swapped data gives `L = h(k(x, y, t₂))`.

## The choices

* The handbook works in the completion `𝕄` of `Ω` and states perfect density as `N' ⊆ P(Â)`, with the closed perfect hull `P`. Without a completion, this is the statement that each `z ∈ N'` is a limit of elements `b ∈ Ω` with `b ^ (p ^ e) ∈ A` for some `e`. The proof of Lemma 9.112.3 above uses only this form, and it needs neither the separability of `g♯` nor Fact A.
* The handbook proves Proposition 9.112.7 from Theorem 9.12.2, part 3, Lemma 9.102.20 and Theorem 9.103.4. The first input is already in the hypothesis `HasTauOne`. The other two are statements on the completion `𝕄`, so `PerfectDensityOfClosure` states their joint output in `Ω`.

## What is not proved

* `PerfectDensityOfClosure` (Proposition 9.112.7, through Lemma 9.102.20 and Theorem 9.103.4) is not proved in this file. `Singularity.Valuation.T5PerfectDensity` proves it.
* `Singularity.T5FarFirstCoordinate.FirstLevelOfFiniteExtension` (Proposition 9.24.26, part 2, relative to Theorem 4.1.2 and [Kuh10]) is not proved in this file. `Singularity.Valuation.T5FirstLevelExtension` proves it.
* The other named statements of the top theorems are not proved here. Target T5 is not proved here.

## References

* The handbook, Volume 9, Section 9.112: Lemma 9.112.3, Theorem 9.112.6, Proposition 9.112.7 and Theorem 9.112.9.
* The handbook, Volume 9, Lemma 3.55.1, Lemmas 9.99.2 and 9.99.3, Proposition 9.24.26 and Theorem 9.12.2.
-/

open IntermediateField Polynomial

namespace Singularity

namespace T5PerfectDescent

universe u

open T5Assembly T5ClassO T5SepNG T5Termination T1CompleteCase

/-! ### Perfect descent -/

section PerfectDescent

variable {K Ω : Type*} [Field K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] {W : ValuationSubring Ω}
  {p : ℕ}

omit [IsAlgClosed Ω] [Algebra K Ω] in
/-- **The Frobenius of a monic polynomial** (fact (Frob) of Section 9.112 of the handbook). In characteristic `p`, `(β ^ d + Σ b_i β ^ i) ^ q = (β ^ q) ^ d + Σ b_i ^ q (β ^ q) ^ i` for `q = p ^ n`. -/
theorem frobenius_monic [ExpChar Ω p] {d : ℕ} (b : Fin d → Ω) (β : Ω) (n : ℕ) :
    (β ^ d + ∑ i : Fin d, b i * β ^ (i : ℕ)) ^ p ^ n =
      (β ^ p ^ n) ^ d + ∑ i : Fin d, b i ^ p ^ n * (β ^ p ^ n) ^ (i : ℕ) := by
  rw [add_pow_expChar_pow, sum_pow_char_pow, ← pow_mul, ← pow_mul, mul_comm d]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (i : ℕ)]

/-- **Perfect descent** (Volume 9, Lemma 9.112.3 of the handbook, inside `Ω`). Let `N` be henselian, let `A ≤ N`, and let `A` be perfectly dense in `N`: for each `z ∈ N` and each `y ≠ 0` there are `b ∈ Ω` and `e` with `b ^ (p ^ e) ∈ A` and `v(z - b) < v(y)`. Let `α` be separable over `N`. Then there is `β`, integral over `A`, with `N(α) = N(β)`.

The proof approximates the minimal polynomial `f` of `α` by `g = X ^ d + Σ b_i X ^ i` with `b_i ^ (p ^ n) ∈ A`, takes a root `β'` of `g` near `α`, and applies Krasner's lemma over the henselian field `N(b_0, ..., b_{d-1})`. The Frobenius map gives `α ^ (p ^ n) ∈ N(β)` for `β = β' ^ (p ^ n)`, and the degrees give `N(α) = N(β)`. -/
theorem exists_adjoin_eq_of_perfectDensity (hp : p.Prime) [CharP Ω p] {N A : IntermediateField K Ω}
    (hN : IsHenselianIn W.valuation N) (hAN : A ≤ N)
    (hPD : ∀ z ∈ N, ∀ y : Ω, y ≠ 0 →
      ∃ b : Ω, ∃ e : ℕ, b ^ p ^ e ∈ A ∧ W.valuation (z - b) < W.valuation y)
    {α : Ω} (hα : IsSeparable N α) : ∃ β : Ω, N⟮α⟯ = N⟮β⟯ ∧ IsIntegral A β := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : ExpChar Ω p := ExpChar.prime hp
  have : HenselianLocalRing (W.valuation.valuationSubring.comap (algebraMap N Ω)) := hN
  have hint : IsIntegral N α := hα.isIntegral
  set f := minpoly N α with hf
  set d := f.natDegree with hd
  -- A bound for the distances to the other conjugates.
  obtain ⟨y₀, hy₀, hconjle⟩ := exists_ne_zero_valuation_le W.valuation α
    ((f.aroots Ω).toFinset.erase α) (Finset.notMem_erase α _)
  obtain ⟨m, hm0, hm1, hmα⟩ : ∃ m : Ω, m ≠ 0 ∧ 1 ≤ W.valuation m ∧
      W.valuation α ≤ W.valuation m := by
    by_cases h : 1 ≤ W.valuation α
    · refine ⟨α, fun h0 => ?_, h, le_rfl⟩
      rw [h0, map_zero] at h
      exact absurd h (not_le.2 zero_lt_one)
    · exact ⟨1, one_ne_zero, by rw [map_one], by rw [map_one]; exact (not_le.1 h).le⟩
  set s : Ω := y₀ ^ d / m ^ d with hs
  have hs0 : s ≠ 0 := div_ne_zero (pow_ne_zero _ hy₀) (pow_ne_zero _ hm0)
  -- The approximations `b_i` of the coefficients of `f`, with `b_i ^ (p ^ e_i) ∈ A`.
  have happ : ∀ i : Fin d, ∃ b : Ω, ∃ e : ℕ, b ^ p ^ e ∈ A ∧
      W.valuation (algebraMap N Ω (f.coeff i) - b) < W.valuation s :=
    fun i => hPD _ (f.coeff i).2 s hs0
  choose b e hbA hb using happ
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = Finset.univ.sup e := ⟨_, rfl⟩
  have hbn : ∀ i, b i ^ p ^ n ∈ A := fun i => by
    have hle : e i ≤ n := hn ▸ Finset.le_sup (Finset.mem_univ i)
    have hpow : p ^ n = p ^ e i * p ^ (n - e i) := by rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [hpow, pow_mul]
    exact pow_mem (hbA i) _
  -- The field `N_b = N(b_0, ..., b_{d-1})` is algebraic over `N`, so it is henselian.
  obtain ⟨Nb, hNb⟩ : ∃ Nb : IntermediateField N Ω, Nb = IntermediateField.adjoin N (Set.range b) :=
    ⟨_, rfl⟩
  have hbNb : ∀ i, b i ∈ Nb := fun i => by
    rw [hNb]
    exact subset_adjoin N _ ⟨i, rfl⟩
  have hbint : ∀ i, IsIntegral N (b i) := fun i => by
    refine IsIntegral.of_pow (pow_pos hp.pos n) ?_
    exact isIntegral_algebraMap (x := (⟨b i ^ p ^ n, hAN (hbn i)⟩ : N))
  have : Algebra.IsAlgebraic N Nb := by
    rw [hNb]
    exact IntermediateField.isAlgebraic_adjoin (by rintro _ ⟨i, rfl⟩; exact hbint i)
  have : HenselianLocalRing (W.valuation.valuationSubring.comap (algebraMap Nb Ω)) :=
    henselianLocalRing_of_isAlgebraic (E := N) (F := Nb) W.valuation.valuationSubring
  -- The root `β'` of `g` near `α`.
  have hfm : (f.map (algebraMap N Ω)).Monic := (minpoly.monic hint).map _
  obtain ⟨β', hβ'0, hβ'α⟩ := exists_root_valuation_sub_lt W.valuation hfm (natDegree_map _)
    (by rw [eval_map, ← aeval_def, minpoly.aeval]) ((Valuation.ne_zero_iff _).2 hy₀) b
    (fun i => by
      rw [coeff_map, map_mul, Valuation.map_sub_swap]
      calc W.valuation (algebraMap N Ω (f.coeff i) - b i) * W.valuation (α ^ (i : ℕ))
          ≤ W.valuation (algebraMap N Ω (f.coeff i) - b i) * W.valuation (m ^ d) := by
            gcongr
            rw [map_pow, map_pow]
            exact (pow_le_pow_left' hmα _).trans (pow_le_pow_right' hm1 i.2.le)
        _ < W.valuation s * W.valuation (m ^ d) := by
            have : 0 < W.valuation (m ^ d) :=
              zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (pow_ne_zero _ hm0))
            gcongr
            exact hb i
        _ = W.valuation y₀ ^ d := by
            rw [← map_mul, hs, div_mul_cancel₀ _ (pow_ne_zero _ hm0), map_pow])
  have h1 : β' ^ d + ∑ i : Fin d, b i * β' ^ (i : ℕ) = 0 := by
    simpa [eval_finsetSum] using hβ'0
  -- The element `β'` is integral over `N_b`.
  let bNb : Fin d → Nb := fun i => ⟨b i, hbNb i⟩
  let gNb : Nb[X] := X ^ d + ∑ i : Fin d, C (bNb i) * X ^ (i : ℕ)
  have hgNb : aeval β' gNb = 0 := by
    simp only [gNb, map_add, map_sum, map_mul, aeval_X_pow, aeval_C]
    exact h1
  have hβ'Nb : IsIntegral Nb β' :=
    ⟨gNb, monic_X_pow_add (degree_sum_fin_lt _), by rw [← aeval_def]; exact hgNb⟩
  -- Krasner's lemma over `N_b`: `α ∈ N_b(β')`.
  have hαβ' : α ∈ Nb⟮β'⟯ := by
    refine mem_adjoin_of_valuation_sub_lt W.valuation (IsSeparable.tower_top (L := Nb) hα)
      hβ'Nb.isAlgebraic fun α' h1 h2 => ?_
    have h1' : IsConjRoot N α α' := IsConjRoot.of_isScalarTower hint h1
    have hmem : α' ∈ (f.aroots Ω).toFinset.erase α :=
      Finset.mem_erase.2 ⟨Ne.symm h2, Multiset.mem_toFinset.2
        ((isConjRoot_iff_mem_minpoly_aroots hint).1 h1')⟩
    exact hβ'α.trans_le (hconjle α' hmem)
  -- The Frobenius map sends `N_b(β')` into `N(β)`, with `β = β' ^ (p ^ n)`.
  let T : Subfield Ω := (N⟮β' ^ p ^ n⟯).toSubfield.comap (iterateFrobenius Ω p n)
  have hT : ∀ z : Ω, z ∈ T ↔ z ^ p ^ n ∈ N⟮β' ^ p ^ n⟯ := fun z => Iff.rfl
  have hNT : ∀ c : N, algebraMap N Ω c ∈ T := fun c =>
    (hT _).2 (by rw [← map_pow]; exact (N⟮β' ^ p ^ n⟯).algebraMap_mem _)
  have hNbT : ∀ c : Nb, algebraMap Nb Ω c ∈ T := by
    have hle : Nb ≤ T.toIntermediateField hNT := by
      rw [hNb, adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact (hT _).2 ((N⟮β' ^ p ^ n⟯).algebraMap_mem (⟨b i ^ p ^ n, hAN (hbn i)⟩ : N))
    exact fun c => hle c.2
  have hle2 : Nb⟮β'⟯ ≤ T.toIntermediateField hNbT :=
    adjoin_simple_le_iff.2 ((hT _).2 (mem_adjoin_simple_self N _))
  have hαT : α ^ p ^ n ∈ N⟮β' ^ p ^ n⟯ := (hT α).1 (hle2 hαβ')
  -- The element `β` is a root of `g♯ = X ^ d + Σ b_i ^ (p ^ n) X ^ i ∈ A[X]`.
  let bA : Fin d → A := fun i => ⟨b i ^ p ^ n, hbn i⟩
  let gA : A[X] := X ^ d + ∑ i : Fin d, C (bA i) * X ^ (i : ℕ)
  have hgAm : gA.Monic := monic_X_pow_add (degree_sum_fin_lt _)
  have hgAd : gA.natDegree = d := by
    rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt _),
      natDegree_X_pow]
  have hβA : aeval (β' ^ p ^ n) gA = 0 := by
    have h2 := frobenius_monic (p := p) b β' n
    rw [h1, zero_pow (pow_ne_zero _ hp.ne_zero)] at h2
    simp only [gA, map_add, map_sum, map_mul, aeval_X_pow, aeval_C]
    exact h2.symm
  -- The degrees: `N(α) = N(β)`.
  obtain ⟨hβN, hβNd⟩ := isIntegral_of_le hAN hgAm hβA
  obtain ⟨hβAi, -⟩ := isIntegral_of_le le_rfl hgAm hβA
  have : FiniteDimensional N N⟮β' ^ p ^ n⟯ := adjoin.finiteDimensional hβN
  have hle : N⟮α⟯ ≤ N⟮β' ^ p ^ n⟯ := by
    rw [adjoin_simple_eq_adjoin_pow_expChar_pow_of_isSeparable (F := N) (E := Ω) hα p n]
    exact adjoin_simple_le_iff.2 hαT
  refine ⟨β' ^ p ^ n, IntermediateField.eq_of_le_of_finrank_le hle ?_, hβAi⟩
  rw [adjoin.finrank hβN, adjoin.finrank hint]
  exact hβNd.trans hgAd.le

/-- **Perfect descent for a finite separable extension** (Volume 9, Lemma 9.112.3 of the handbook). Let `N` be henselian, let `A ≤ N` be perfectly dense in `N`, and let `L` be a finite separable extension of `N`. Then `L = N(β)` for some `β` integral over `A`. A primitive element `α` of `L/N` gives `L = N(α)`, and `exists_adjoin_eq_of_perfectDensity` gives `N(α) = N(β)`. -/
theorem exists_eq_sup_adjoin_of_perfectDensity (hp : p.Prime) [CharP Ω p]
    {N A L : IntermediateField K Ω} (hN : IsHenselianIn W.valuation N) (hAN : A ≤ N)
    (hPD : ∀ z ∈ N, ∀ y : Ω, y ≠ 0 →
      ∃ b : Ω, ∃ e : ℕ, b ^ p ^ e ∈ A ∧ W.valuation (z - b) < W.valuation y)
    (hle : N ≤ L) [FiniteDimensional N (extendScalars hle)]
    [Algebra.IsSeparable N (extendScalars hle)] :
    ∃ β : Ω, L = N ⊔ adjoin K {β} ∧ IsIntegral A β := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element N (extendScalars hle)
  have hαsep : IsSeparable N (α : Ω) := by
    have h := Algebra.IsSeparable.isSeparable N α
    rw [IsSeparable, ← minpoly.algebraMap_eq (algebraMap (extendScalars hle) Ω).injective α] at h
    exact h
  obtain ⟨β, hβ, hβA⟩ := exists_adjoin_eq_of_perfectDensity (W := W) hp hN hAN hPD hαsep
  refine ⟨β, ?_, hβA⟩
  have h1 : N⟮(α : Ω)⟯ = extendScalars hle := by
    rw [← lift_adjoin_simple, hα, lift_top]
  rw [← restrictScalars_adjoin_eq_sup, ← hβ, h1, extendScalars_restrictScalars]

end PerfectDescent

/-! ### The swap of an NG base -/

section Swap

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {V : ValuationSubring F} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- **The swap of the data of T5-R** (Volume 9, the first paragraph of the proof of Theorem 9.102.17 of the handbook). Let `(x, t₁, t₂)` be data of T5-R, and let the distance of `t₁` from `k(x, t₂)` be finite. Then `(x, t₂, t₁)` are data of T5-R. -/
theorem isRationalSecondLevel_swap (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hd : IsRationalSecondLevel k V x t₁ t₂)
    (h₁ : HasFiniteDistance V (adjoin k (insert t₂ (Set.range x))) t₁) :
    IsRationalSecondLevel k V x t₂ t₁ := by
  obtain ⟨hv, hI₁, -, hI₂, htr₂, -, htop⟩ := id hd
  have hI : IsImmediateOver V (adjoin k (Set.range x)) ⊤ :=
    T5ExchangeBase.isImmediateOver_trans hI₁ hI₂
  have hK : adjoin k (Set.range x) ≤ adjoin k (insert t₂ (Set.range x)) :=
    adjoin.mono _ _ _ (Set.subset_insert _ _)
  refine ⟨hv, T5FirstLevel.isImmediateOver_of_le hI le_top, fun h => htr₂ ?_,
    T5FarFirstCoordinate.isImmediateOver_of_le_of_le hI hK, T5Bridge.transcendental_swap hk hd,
    h₁, ?_⟩
  · exact T5FarFirstCoordinate.isAlgebraic_mono (adjoin.mono _ _ _ (Set.subset_insert _ _)) h
  · rw [Set.insert_comm]
    exact htop

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] [Algebra F Ω] [IsScalarTower k F Ω]
  [Algebra.IsAlgebraic F Ω] {W : ValuationSubring Ω}

/-- **The swapped data of an NG base are data of T5-R** (Volume 9, the proof of Theorem 9.112.9 of the handbook). If the distance of `t₁` from `k(x, t₂)` were infinite, then `(t₂, t₁)` would be a good pair that generates `F` (Lemma 9.99.2, cell 1), and `N₂` would have a henselian good pair. -/
theorem isRationalSecondLevel_swap_of_isNGBase (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hB : IsNGBase k V W x t₁ t₂) : IsRationalSecondLevel k V x t₂ t₁ := by
  refine isRationalSecondLevel_swap hk hB.1 (not_not.1 fun h => ?_)
  refine (T5SepOpen.isCellFour_of_isNGBase hW hk hV hB).2.2 t₂ t₁
    ⟨T5Bridge.transcendental_swap hk hB.1, Or.inl h, ?_⟩
  rw [Set.insert_comm]
  exact hB.1.2.2.2.2.2.2

/-- **The swap of an NG base** (Volume 9, the proof of Theorem 9.112.9 of the handbook). The swapped data `(x, t₂, t₁)` of an NG base are an NG base. Condition (C) and the henselian good pairs do not depend on the order. -/
theorem isNGBase_swap (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hB : IsNGBase k V W x t₁ t₂) : IsNGBase k V W x t₂ t₁ :=
  ⟨isRationalSecondLevel_swap_of_isNGBase hW hk hV hB, hB.2.1, hB.2.2⟩

end Swap

/-! ### The named statement -/

section Statement

/-- **Perfect density from the closure** (Volume 9, Proposition 9.112.7 of the handbook, after its first sentence, inside `Ω`). Let `(x, t₁, t₂)` be data of T5-R with `F ⊆ cl(t₂)`, that is, `F ⊆ cl(k(x, t₂))`. Then `A = A_{N'}(t₂)`, the set of the elements of `N' = h(F)` that are algebraic over `k(x, t₂)`, is perfectly dense in `N'`: for each `z ∈ N'` and each `y ≠ 0` there are `b ∈ Ω` and `e` with `b ^ (p ^ e) ∈ A` and `v(z - b) < v(y)`. In the handbook this is `N' ⊆ P(Â)`. The handbook proves it with Lemma 9.102.20 and Theorem 9.103.4 in the completion `𝕄`. This is a definition of a proposition, not an axiom. `Singularity.T5PerfectDensity.perfectDensityOfClosure_holds` proves it. -/
def PerfectDensityOfClosure (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        IsInClosure k F W (baseIn k Ω x t₂) →
        ∀ z ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
          ∀ y : Ω, y ≠ 0 → ∃ b : Ω, ∃ e : ℕ,
            b ^ p ^ e ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ∧
            IsAlgebraic (baseIn k Ω x t₂) (b ^ p ^ e) ∧ W.valuation (z - b) < W.valuation y

end Statement

/-! ### (SEP-NG) at `τ = 1` -/

section SepNG

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ} {x : Fin m → F}

/-- **The generator** (Volume 9, Theorem 9.112.6 with `i = 2`, in the form of the proof of Theorem 9.112.9 of the handbook). Let `(x, b, a)` be data of T5-R with `dist(b, k(x)) < ∞`, and assume Proposition 9.24.26, part 2. Let `β` be algebraic over `k(x, b)`, and let `N'(β)` be immediate over `N' = h(F)`. Then `N'(β) = h(k(x, y, a))` for some `y ∈ N'(β)`.

Put `E = h(k(x, b))` and `L' = E(β)`. Proposition 9.24.26, part 2, gives `y ∈ L'` with `L' = h(k(x, y))`. A henselian field that contains `x`, `y` and `a` contains `L'`, so it contains `b` and `β`, so it contains `F`, `N'` and `N'(β)`. -/
theorem exists_isHenselizationIn_of_isAlgebraic (hFL : T5FarFirstCoordinate.FirstLevelOfFiniteExtension.{u} p)
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) {a b : F} (hd : IsRationalSecondLevel k V x b a)
    (hfd : HasFiniteDistance V (adjoin k (Set.range x)) b) {β : Ω}
    (hβ : IsAlgebraic (baseIn k Ω x b) β)
    (hI : IsImmediateOver W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
      (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ⊔ adjoin k {β})) :
    ∃ y ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ⊔ adjoin k {β},
      IsHenselizationIn W.valuation
        (adjoin k (insert (algebraMap F Ω a) (insert y (Set.range (algebraMap F Ω ∘ x)))))
        (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ⊔ adjoin k {β}) := by
  set N := henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange with hN
  have hBF : adjoin k (insert (algebraMap F Ω b) (Set.range (algebraMap F Ω ∘ x))) ≤
      (IsScalarTower.toAlgHom k F Ω).fieldRange := by
    rw [adjoin_le_iff]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact AlgHom.mem_fieldRange.2 ⟨b, rfl⟩
    · exact AlgHom.mem_fieldRange.2 ⟨x i, rfl⟩
  set E := T5FirstLevel.firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω b) with hE
  have hBE : adjoin k (insert (algebraMap F Ω b) (Set.range (algebraMap F Ω ∘ x))) ≤ E :=
    T5SettingS.le_henselization W _
  have hEN : E ≤ N := T5Termination.henselization_mono hBF
  have hβE : IsAlgebraic E β := by
    rw [T5SettingS.baseIn_eq] at hβ
    exact T5FarFirstCoordinate.isAlgebraic_mono hBE hβ
  have hβN : IsAlgebraic N β := T5FarFirstCoordinate.isAlgebraic_mono hEN hβE
  -- The field `L' = E(β)`, finite and immediate over `E`.
  set L' := E ⊔ adjoin k {β} with hL'
  have hEL' : E ≤ L' := le_sup_left
  have hL'L : L' ≤ N ⊔ adjoin k {β} := sup_le_sup_right hEN _
  have hfin : FiniteDimensional E (extendScalars hEL') := by
    have : FiniteDimensional E E⟮β⟯ := adjoin.finiteDimensional hβE.isIntegral
    have hle : extendScalars hEL' ≤ E⟮β⟯ := fun z hz =>
      (sup_le (fun w hw => (E⟮β⟯).algebraMap_mem ⟨w, hw⟩)
        (adjoin_simple_le_iff.2 (mem_adjoin_simple_self E β)) :
        L' ≤ (E⟮β⟯).restrictScalars k) hz
    exact FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
      (IntermediateField.inclusion_injective hle)
  have hK : IsImmediateOver W (adjoin k (Set.range (algebraMap F Ω ∘ x))) N :=
    T5FarFirstCoordinate.isImmediateOver_N₂ hW hV hd
  have hK₀E : adjoin k (Set.range (algebraMap F Ω ∘ x)) ≤ E :=
    (T5ExchangeTauOne.adjoin_le_adjoin_insert _ _).trans hBE
  have hI' : IsImmediateOver W E L' :=
    T5FarFirstCoordinate.isImmediateOver_of_le_of_le
      (T5FirstLevel.isImmediateOver_of_le (T5ExchangeBase.isImmediateOver_trans hK hI) hL'L) hK₀E
  -- Proposition 9.24.26, part 2: `L' = h(k(x, y))`.
  obtain ⟨y, hyL', -, hyH⟩ := hFL hp k F Ω V W hW hk hV m x b a hd hfd L' hEL' hfin hI'
  have hyN : y ∈ N ⊔ adjoin k {β} := hL'L hyL'
  have hFN : ∀ c : F, algebraMap F Ω c ∈ N := fun c =>
    T5SettingS.le_henselization W _ (AlgHom.mem_fieldRange.2 ⟨c, rfl⟩)
  refine ⟨y, hyN, ⟨?_, isHenselianIn_sup_adjoin W.valuation
    (isHenselizationIn_henselization W.valuation _).isHenselianIn hβN, fun H hH hAH => ?_⟩⟩
  · rw [adjoin_le_iff]
    rintro _ (rfl | rfl | ⟨i, rfl⟩)
    · exact (le_sup_left : N ≤ N ⊔ adjoin k {β}) (hFN a)
    · exact hyN
    · exact (le_sup_left : N ≤ N ⊔ adjoin k {β}) (hFN (x i))
  · -- A henselian field `H ⊇ k(x, y, a)` contains `L'`, `F`, `N'` and `β`.
    have hL'H : L' ≤ H := hyH.le_of_isHenselianIn H hH
      ((T5ExchangeTauOne.adjoin_le_adjoin_insert _ _).trans hAH)
    have hbH : algebraMap F Ω b ∈ H :=
      hL'H (hEL' (hBE (subset_adjoin k _ (Set.mem_insert _ _))))
    have haH : algebraMap F Ω a ∈ H := hAH (subset_adjoin k _ (Set.mem_insert _ _))
    have hxH : ∀ i, algebraMap F Ω (x i) ∈ H := fun i =>
      hAH (subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))
    have hNH : N ≤ H := (isHenselizationIn_henselization W.valuation _).le_of_isHenselianIn H hH
      (T5FarFirstCoordinate.fieldRange_le hd hbH haH hxH)
    exact sup_le hNH (adjoin_simple_le_iff.2 (hL'H (T5FirstLevel.mem_sup_adjoin_self E β)))

/-- **(SEP-NG) at `τ = 1` for one order** (Volume 9, Theorem 9.112.9 of the handbook, the case `F ⊆ cl(b)`). Let `(x, a, b)` and `(x, b, a)` be data of T5-R with `dist(b, k(x)) < ∞` and `F ⊆ cl(k(x, b))`. Assume `PerfectDensityOfClosure` and Proposition 9.24.26, part 2. Then each finite separable immediate extension `L` of `N' = h(F)` is `h(k(x, y, a))` for some `y ∈ L`. -/
theorem exists_isHenselizationIn_of_isInClosure (hPD : PerfectDensityOfClosure.{u} p)
    (hFL : T5FarFirstCoordinate.FirstLevelOfFiniteExtension.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) {a b : F} (hab : IsRationalSecondLevel k V x a b)
    (hba : IsRationalSecondLevel k V x b a)
    (hfd : HasFiniteDistance V (adjoin k (Set.range x)) b)
    (hcl : IsInClosure k F W (baseIn k Ω x b)) {L : IntermediateField k Ω}
    (hle : henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ L)
    (hfin : FiniteDimensional ↥(henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
      ↥(extendScalars hle))
    (hsep : Algebra.IsSeparable ↥(henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
      ↥(extendScalars hle))
    (hI : IsImmediateOver W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
      L) :
    ∃ t₁' ∈ L, ∃ t₂' ∈ L, IsHenselizationIn W.valuation
      (adjoin k (insert t₂' (insert t₁' (Set.range (algebraMap F Ω ∘ x))))) L := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  set N := henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange with hN
  -- The field `A = A_{N'}(b)` of the elements of `N'` algebraic over `k(x, b)`.
  set A : IntermediateField k Ω :=
    N ⊓ (_root_.algebraicClosure (baseIn k Ω x b) Ω).restrictScalars k with hA
  have hAN : A ≤ N := inf_le_left
  have hPD' : ∀ z ∈ N, ∀ y : Ω, y ≠ 0 →
      ∃ c : Ω, ∃ e : ℕ, c ^ p ^ e ∈ A ∧ W.valuation (z - c) < W.valuation y := by
    intro z hz y hy
    obtain ⟨c, e, hcN, hcE, hlt⟩ := hPD hp k F Ω V W hW hk hV m x a b hab hcl z hz y hy
    exact ⟨c, e, IntermediateField.mem_inf.2 ⟨hcN, mem_algebraicClosure_iff.2 hcE⟩, hlt⟩
  -- Perfect descent: `L = N'(β)` with `β` integral over `A`.
  obtain ⟨β, hLβ, hβA⟩ := exists_eq_sup_adjoin_of_perfectDensity (W := W) hp
    (isHenselizationIn_henselization W.valuation _).isHenselianIn hAN hPD' hle
  have hβ : IsAlgebraic (baseIn k Ω x b) β :=
    T5FarFirstCoordinate.isAlgebraic_trans (fun z hz => mem_algebraicClosure_iff.1
      (show z ∈ _root_.algebraicClosure (baseIn k Ω x b) Ω from (IntermediateField.mem_inf.1 hz).2))
      hβA.isAlgebraic
  rw [hLβ] at hI ⊢
  obtain ⟨y, hy, hH⟩ := exists_isHenselizationIn_of_isAlgebraic hFL hp hW hk hV hba hfd hβ hI
  exact ⟨y, hy, algebraMap F Ω a, (le_sup_left : N ≤ N ⊔ adjoin k {β})
    (T5SettingS.le_henselization W _ (AlgHom.mem_fieldRange.2 ⟨a, rfl⟩)), hH⟩

/-- **(SEP-NG) at `τ = 1`** (Volume 9, Theorem 9.112.9 of the handbook). The named statements `PerfectDensityOfClosure` (Proposition 9.112.7) and `FirstLevelOfFiniteExtension` (Proposition 9.24.26, part 2) give `SeparableNoGoodPairTauOne`. Let `F ⊆ cl(t₂)`. The swapped data `(x, t₂, t₁)` are an NG base, so `dist(t₂, k(x)) < ∞` (Lemma 9.99.3, part 1), and `exists_isHenselizationIn_of_isInClosure` gives `L = h(k(x, y, t₁))`. If `F ⊆ cl(t₁)`, the same holds with `t₁` and `t₂` exchanged. -/
theorem separableNoGoodPairTauOne_of_perfectDensity (hPD : PerfectDensityOfClosure.{u} p)
    (hFL : T5FarFirstCoordinate.FirstLevelOfFiniteExtension.{u} p) :
    SeparableNoGoodPairTauOne.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hB hτ L hle hfin hsep hI
  have hB' : IsNGBase k V W x t₂ t₁ := isNGBase_swap hW hk hV hB
  rcases hτ with h₁ | h₂
  · exact exists_isHenselizationIn_of_isInClosure hPD hFL hp hW hk hV hB'.1 hB.1
      (T5SepOpen.isCellFour_of_isNGBase hW hk hV hB).1 h₁ hle hfin hsep hI
  · exact exists_isHenselizationIn_of_isInClosure hPD hFL hp hW hk hV hB.1 hB'.1
      (T5SepOpen.isCellFour_of_isNGBase hW hk hV hB').1 h₂ hle hfin hsep hI

end SepNG

/-! ### The top theorems -/

section Top

/-- **T5-HR from (SEP), (SEP-NG) at `τ = 2`, `CoordinateStepIn` and the named statements of Section 9.112.** This is `Singularity.T5CompletionCoordinate.targetT5HR_of_sep_of_step` with `SeparableNoGoodPairTauOne` replaced by `PerfectDensityOfClosure` and `FirstLevelOfFiniteExtension`. -/
theorem targetT5HR_of_sep_of_perfectDensity {p : ℕ}
    (hCS : T5CompletionCoordinate.CoordinateStepIn.{u} p)
    (hS : T5TermSepHR.SeparableCellTwo.{u} p) (h₂ : SeparableNoGoodPairTauTwo.{u} p)
    (hPD : PerfectDensityOfClosure.{u} p)
    (hFL : T5FarFirstCoordinate.FirstLevelOfFiniteExtension.{u} p) :
    HenselianRationalTargetT5.{u} p :=
  T5CompletionCoordinate.targetT5HR_of_sep_of_step hCS hS h₂
    (separableNoGoodPairTauOne_of_perfectDensity hPD hFL)

/-- **Target T5 from (SEP), (SEP-NG) at `τ = 2`, `CoordinateStepIn`, the open statements of T5-R and the named statements of Section 9.112.** This is `Singularity.T5CompletionCoordinate.targetT5_of_sep_of_step` with `SeparableNoGoodPairTauOne` replaced by `PerfectDensityOfClosure` and `FirstLevelOfFiniteExtension`. -/
theorem targetT5_of_sep_of_perfectDensity {p : ℕ} (hO2 : T5ClassO.ClassOTwoEmpty.{u} p)
    (hN1 : T5TauAlgebraic.ClassONOneCl.{u} p) (hN2 : T5HenselDescent.ClassONTwoDisc.{u} p)
    (hCS : T5CompletionCoordinate.CoordinateStepIn.{u} p)
    (hS : T5TermSepHR.SeparableCellTwo.{u} p) (h₂ : SeparableNoGoodPairTauTwo.{u} p)
    (hPD : PerfectDensityOfClosure.{u} p)
    (hFL : T5FarFirstCoordinate.FirstLevelOfFiniteExtension.{u} p) :
    PropertyMSecondLevel.{u} p ∧ HenselianRationalTargetT5.{u} p :=
  T5CompletionCoordinate.targetT5_of_sep_of_step hO2 hN1 hN2 hCS hS h₂
    (separableNoGoodPairTauOne_of_perfectDensity hPD hFL)

/-- **T5-HR from (SEP), (SEP-NG) at `τ = 2`, `CompletionCoordinateIn` and the named statements of Section 9.112.** This is `Singularity.T5ClosureCoordinate.targetT5HR_of_sep_of_completion` with `SeparableNoGoodPairTauOne` replaced by `PerfectDensityOfClosure` and `FirstLevelOfFiniteExtension`. -/
theorem targetT5HR_of_sep_of_completion_of_perfectDensity {p : ℕ}
    (hCC : T5ClosureCoordinate.CompletionCoordinateIn.{u} p)
    (hS : T5TermSepHR.SeparableCellTwo.{u} p) (h₂ : SeparableNoGoodPairTauTwo.{u} p)
    (hPD : PerfectDensityOfClosure.{u} p)
    (hFL : T5FarFirstCoordinate.FirstLevelOfFiniteExtension.{u} p) :
    HenselianRationalTargetT5.{u} p :=
  T5ClosureCoordinate.targetT5HR_of_sep_of_completion hCC hS h₂
    (separableNoGoodPairTauOne_of_perfectDensity hPD hFL)

/-- **Target T5 from (SEP), (SEP-NG) at `τ = 2`, `CompletionCoordinateIn`, the open statements of T5-R and the named statements of Section 9.112.** This is `Singularity.T5ClosureCoordinate.targetT5_of_sep_of_completion` with `SeparableNoGoodPairTauOne` replaced by `PerfectDensityOfClosure` and `FirstLevelOfFiniteExtension`. -/
theorem targetT5_of_sep_of_completion_of_perfectDensity {p : ℕ}
    (hO2 : T5ClassO.ClassOTwoEmpty.{u} p) (hN1 : T5TauAlgebraic.ClassONOneCl.{u} p)
    (hN2 : T5HenselDescent.ClassONTwoDisc.{u} p)
    (hCC : T5ClosureCoordinate.CompletionCoordinateIn.{u} p)
    (hS : T5TermSepHR.SeparableCellTwo.{u} p) (h₂ : SeparableNoGoodPairTauTwo.{u} p)
    (hPD : PerfectDensityOfClosure.{u} p)
    (hFL : T5FarFirstCoordinate.FirstLevelOfFiniteExtension.{u} p) :
    PropertyMSecondLevel.{u} p ∧ HenselianRationalTargetT5.{u} p :=
  T5ClosureCoordinate.targetT5_of_sep_of_completion hO2 hN1 hN2 hCC hS h₂
    (separableNoGoodPairTauOne_of_perfectDensity hPD hFL)

end Top

end T5PerfectDescent

end Singularity
