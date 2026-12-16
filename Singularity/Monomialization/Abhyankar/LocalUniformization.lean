/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.MainTheorem.LocalUniformization
import Singularity.Monomialization.Abhyankar.RankReduction
import Singularity.Monomialization.Main.LocalUniformization

/-!
# Local uniformization in every rank

Theorem 13.5.2(b), Corollary 13.5.3 and Corollary 17.5.2(b) of Volume 10 of the handbook. A valuation ring `V` of a function field `K/k` has local uniformization with monomial data if for every affine model `A ⊆ V` and every finite set `Ψ ⊆ A ∖ {0}` there are an affine model `B ⊇ A` in `V` and a regular system of parameters of the local ring `R_B` of `B` at the center of `V` in which every `ψ ∈ Ψ` is a unit times a monomial with exponents `≥ 0`. The reduction to rank one of Novacoski and Spivakovsky [NS14, Theorem 1.2] (Theorem 13.5.2(b), Appendix A.4.18) says that if this holds for the valuation rings of rank one over `k` of the function fields over `k` of transcendence degree at most `n`, then it holds for all valuation rings over `k` of these fields. The book cites it, and so does this file, as the named input `ReductionToRankOne`. Its proof in [NS14, Section 3.2] has a gap, and the main line does not use it.

Corollary 13.5.3 follows the book with part (a) of Theorem 13.5.2 in place of part (b). For a valuation ring of rank one, Theorem 13.1.11 through an isometric embedding into `Ω` (`rankOneMonomializationOver_of_lmInDim`) gives the monomials with exponents in `ℤ`, and they have exponents `≥ 0` because `ψ` lies in `R_B` (`exists_eq_unit_mul_prod_pow_of_eq_mul_prod_zpow`, Lemma 13.1.8(e) for a regular local ring). In particular these valuation rings have local uniformization, and Theorem 13.5.2(a), proved in `Abhyankar/RankReduction.lean` (`Singularity.Monomialization.hasLocalUniformization_of_rankOne`), gives local uniformization of every valuation ring over `k`.

## Main definitions

* `Singularity.HasMonomialLocalUniformization`: local uniformization with monomial data.
* `Singularity.Monomialization.ReductionToRankOne`: Theorem 13.5.2(b), the named input, not used by the main line.

## Main results

* `Singularity.HasMonomialLocalUniformization.hasLocalUniformization`: local uniformization with monomial data gives local uniformization.
* `Singularity.Monomialization.hasMonomialLocalUniformization_of_lmInDim`: the hypothesis of Theorem 13.5.2 from LM in `Ω`, as in the proof of Corollary 13.5.3.
* `Singularity.Monomialization.localUniformization_of_lm`: Corollary 13.5.3.
* `Singularity.Monomialization.localUniformization_of_perfect_of_reductionToRankOne`: Corollary 17.5.2(b), local uniformization in every rank over a perfect field under the hypotheses of Theorem 17.5.1.

## Choices

A valuation ring of rank one is one with `Nonempty V.valuation.RankOne`, as in Statement M (`RankOneMonomializationOver`): its value group embeds into the positive reals and the valuation is not trivial. Function fields over `k` are taken in the universe of `k`, in the hypothesis and in the conclusion of Theorem 13.5.2(b).

The book concludes Corollary 13.5.3 with monomial data, through part (b). Here it concludes local uniformization, through part (a), so it rests on no cited reduction. The name `localUniformization_of_perfect_of_reductionToRankOne` of Corollary 17.5.2(b) is kept, although the corollary no longer takes `ReductionToRankOne`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity

/-- **Lemma 13.1.8(e)** for a regular local ring. Let `R` be a subring of a field `K` that is a regular local ring with a regular system of parameters `s`. If a nonzero `ψ ∈ R` is a unit of `R` times a Laurent monomial `∏ x ^ e(x)` in `s`, then it is a unit times a monomial with exponents `≥ 0`. Write `e = e⁺ - e⁻`; then `ψ x^{e⁻} = w x^{e⁺}` in `R`, so `ψ` divides a power of the product of `s` in the factorial ring `R`. -/
theorem exists_eq_unit_mul_prod_pow_of_eq_mul_prod_zpow {K : Type*} [Field K] {R : Subring K}
    [IsRegularLocalRing R] {s : Finset R} (hs : IsRegularSystemOfParameters s) {ψ : K}
    (hψR : ψ ∈ R) (hψ : ψ ≠ 0) {w : Rˣ} {e : R → ℤ}
    (h : ψ = ((w : R) : K) * ∏ x ∈ s, (x : K) ^ e x) :
    ∃ (v : Rˣ) (f : R → ℕ), ψ = ((v : R) : K) * ∏ x ∈ s, (x : K) ^ f x := by
  have hx0 : ∀ x ∈ s, (x : K) ≠ 0 := fun x hx h0 => (hs.prime hx).ne_zero (Subtype.ext h0)
  let p : R → ℕ := fun x => (e x).toNat
  let n : R → ℕ := fun x => (-e x).toNat
  have hkey : (⟨ψ, hψR⟩ : R) * ∏ x ∈ s, x ^ n x = w * ∏ x ∈ s, x ^ p x := by
    apply Subtype.ext
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
    rw [h, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hx0 x hx)]
    congr 1
    simp only [n, p]
    omega
  have hψ0 : (⟨ψ, hψR⟩ : R) ≠ 0 := fun h0 => hψ (congrArg Subtype.val h0)
  have hdvd : (⟨ψ, hψR⟩ : R) ∣ (∏ x ∈ s, x) ^ s.sup p := by
    refine ((w.isUnit.dvd_mul_left).1 (Dvd.intro _ hkey)).trans ?_
    rw [← Finset.prod_pow]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun x hx => pow_dvd_pow x (Finset.le_sup hx)
  obtain ⟨v, f, hf⟩ := hs.exists_eq_unit_mul_prod_pow subset_rfl hψ0 hdvd
  refine ⟨v, f, ?_⟩
  simpa using congrArg Subtype.val hf

section Model

variable (k : Type u) {K : Type u} [Field k] [Field K] [Algebra k K]

/-- **Local uniformization with monomial data** (Section 13.5 of Volume 10 of the handbook; weak embedded local uniformization in [NS14]). For every affine model `A` of `K/k` in `V` and every finite set `Ψ ⊆ A ∖ {0}`, there are an affine model `B ⊇ A` in `V`, the local ring `R` of `B` at the center of `V`, and a regular system of parameters `s` of `R`, such that every `ψ ∈ Ψ` is a unit of `R` times a product of powers of the members of `s` with exponents `≥ 0`. -/
def HasMonomialLocalUniformization (V : ValuationSubring K) : Prop :=
  ∀ A : Subalgebra k K, IsAffineModel A → (∀ a ∈ A, a ∈ V) →
    ∀ Ψ : Finset K, (∀ ψ ∈ Ψ, ψ ∈ A ∧ ψ ≠ 0) →
      ∃ (B : Subalgebra k K) (R : Subring K), A ≤ B ∧ IsAffineModel B ∧ (∀ b ∈ B, b ∈ V) ∧
        (R : Set K) = centerLocalRing V B ∧
        ∃ (_ : IsRegularLocalRing R) (s : Finset R), IsRegularSystemOfParameters s ∧
          ∀ ψ ∈ Ψ, ∃ (w : Rˣ) (e : R → ℕ), ψ = ((w : R) : K) * ∏ x ∈ s, (x : K) ^ e x

variable {k}

/-- Local uniformization with monomial data gives local uniformization: a finite subset `S ⊆ V` lies in an affine model `A ⊆ V` (`exists_isAffineModel_subset_of_mem`), and the data for `A` and `Ψ = ∅` give an affine model `B ⊇ A` in `V` whose local ring at the center is regular. -/
theorem HasMonomialLocalUniformization.hasLocalUniformization (hK : IsFunctionField k K)
    {V : ValuationSubring K} (hkV : ∀ c : k, algebraMap k K c ∈ V)
    (h : HasMonomialLocalUniformization k V) : HasLocalUniformization k V := by
  intro s hs
  obtain ⟨A, hA, hAV, hsA⟩ := exists_isAffineModel_subset_of_mem hK hkV s hs
  obtain ⟨B, R, hAB, hB, hBV, hR, hreg, -⟩ := h A hA hAV ∅ (by simp)
  have := hB.2
  exact ⟨B, fun b => hBV b b.2, hB, hsA.trans fun x hx => hAB hx,
    isRegularLocalRing_localization_of_coe_eq_centerLocalRing _ hR⟩

end Model

namespace Monomialization

variable (k : Type u) [Field k] in
/-- **Theorem 13.5.2(b)**, the reduction to rank one of Novacoski and Spivakovsky [NS14, Theorems 1.1 and 1.2], Appendix A.4.18 of Volume 10 of the handbook. Let `k` be a field and `n ≥ 0`. If every valuation ring of rank one over `k` of every function field over `k` of transcendence degree at most `n` has local uniformization with monomial data, then every valuation ring over `k` of every function field over `k` of transcendence degree at most `n` has local uniformization with monomial data.

The book cites it and does not prove it. This is a definition of a proposition. The proof in [NS14, Section 3.2] has a gap at the lifting step: the new generators of the centre can bring relation coefficients that are not monomial. So this statement stays a cited input whose proof is incomplete. The main line does not use it: Corollaries 13.5.3 and 17.5.2(b) use part (a), which is proved (`hasLocalUniformization_of_rankOne`). -/
def ReductionToRankOne (n : ℕ) : Prop :=
  (∀ (L : Type u) [Field L] [Algebra k L], IsFunctionField k L → Algebra.trdeg k L ≤ n →
    ∀ V : ValuationSubring L, Nonempty V.valuation.RankOne → (∀ c : k, algebraMap k L c ∈ V) →
      HasMonomialLocalUniformization k V) →
  ∀ (K : Type u) [Field K] [Algebra k K], IsFunctionField k K → Algebra.trdeg k K ≤ n →
    ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) → HasMonomialLocalUniformization k V

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ] {n : ℕ}

/-- **The hypothesis of Theorem 13.5.2 from LM**, as in the proof of Corollary 13.5.3. Assume Proposition 13.1.10(a) (the named input `hE`) and `LM_m(Ω)` for `1 ≤ m ≤ n`. Let `K/k` be a function field with `trdeg_k K ≤ n` and `V` a valuation ring of `K` of rank one that contains `k`. Then `V` has local uniformization with monomial data. Theorem 13.1.11 (`rankOneMonomializationOver_of_lmInDim`) makes every `ψ ∈ Ψ` a unit times a Laurent monomial in a regular system of parameters of `R_B`, and since `ψ ∈ A ⊆ R_B` the exponents are `≥ 0` (Lemma 13.1.8(e), `exists_eq_unit_mul_prod_pow_of_eq_mul_prod_zpow`). -/
theorem hasMonomialLocalUniformization_of_lmInDim (hE : HasIsometricEmbeddings k κ)
    (hLM : ∀ m, 1 ≤ m → m ≤ n → LMInDim k κ m) {K : Type u} [Field K] [Algebra k K]
    (hK : IsFunctionField k K) (hn : Algebra.trdeg k K ≤ n) (V : ValuationSubring K)
    (hV : Nonempty V.valuation.RankOne) (hkV : ∀ c : k, algebraMap k K c ∈ V) :
    HasMonomialLocalUniformization k V := by
  intro A hA hAV Ψ hΨ
  obtain ⟨B, R, hAB, hB, hBV, hR, hreg, s, hs, hΨs⟩ :=
    rankOneMonomializationOver_of_lmInDim hE hLM K hK hn V hV hkV A hA hAV Ψ
      fun ψ h => (hΨ ψ h).2
  refine ⟨B, R, hAB, hB, hBV, hR, hreg, s, hs, fun ψ h => ?_⟩
  obtain ⟨w, e, he⟩ := hΨs ψ h
  have hψR : ψ ∈ R := by
    rw [← SetLike.mem_coe, hR]
    exact ⟨ψ, hAB (hΨ ψ h).1, 1, one_mem B, one_ne_zero, by rw [inv_one]; exact V.one_mem,
      (div_one ψ).symm⟩
  exact exists_eq_unit_mul_prod_pow_of_eq_mul_prod_zpow hs hψR (hΨ ψ h).2 he

/-- **Corollary 13.5.3**, local uniformization in every rank. Assume Proposition 13.1.10(a) (the named input `hE`) and that every function field in `Ω` of transcendence degree at most `n` has LM. Let `K/k` be a function field with `trdeg_k K ≤ n` and `V` a valuation ring of `K` over `k`, of any rank. Then `V` has local uniformization.

The rank one valuation rings over `k` of function fields of transcendence degree at most `n` have local uniformization with monomial data (`hasMonomialLocalUniformization_of_lmInDim`), so they have local uniformization, and Theorem 13.5.2(a) (`hasLocalUniformization_of_rankOne`) gives it for `V`. -/
theorem localUniformization_of_lm (hE : HasIsometricEmbeddings k κ)
    (hLM : ∀ m, 1 ≤ m → m ≤ n → LMInDim k κ m) {K : Type u} [Field K] [Algebra k K]
    (hK : IsFunctionField k K) (hn : Algebra.trdeg k K ≤ n) (V : ValuationSubring K)
    (hkV : ∀ c : k, algebraMap k K c ∈ V) : HasLocalUniformization k V :=
  hasLocalUniformization_of_rankOne (fun _ _ _ hL hLn V' hV' hkV' =>
    (hasMonomialLocalUniformization_of_lmInDim hE hLM hL hLn V' hV' hkV').hasLocalUniformization
      hL hkV') hK hn V hkV

variable (k) in
/-- **Corollary 17.5.2(b)**, local uniformization in every rank, for one `n`. Let `k` be a perfect field of characteristic `p`, and assume Statement `T_n`. Statements O and X hold by Statements 16.5.6 and 16.6.4 (`statementO_of_perfect`, `statementX_of_perfect`). Let `K/k` be a function field with `trdeg_k K ≤ n` and `V` a valuation ring of `K` with `k ⊆ V`, of any rank. Then `V` has local uniformization. The reduction to rank one is Theorem 13.5.2(a), which is proved, so the corollary does not take the cited Theorem 13.5.2(b).

This is Corollary 13.5.3 (`localUniformization_of_lm`) in the big field of the proof of Theorem 17.5.1, where Corollary 17.4.2 gives `LM_m(Ω)` for `1 ≤ m ≤ n` (`exists_lmInDim_of_perfect`). -/
theorem localUniformization_of_perfect_of_reductionToRankOne (p : ℕ) [Fact p.Prime]
    [PerfectField k] [CharP k p]
    (hT : StatementT k n) {K : Type u} [Field K] [Algebra k K] (hK : IsFunctionField k K)
    (hn : Algebra.trdeg k K ≤ n) (V : ValuationSubring K) (hkV : ∀ c : k, algebraMap k K c ∈ V) :
    HasLocalUniformization k V := by
  obtain ⟨κ, _, _, hE, hLM⟩ := exists_lmInDim_of_perfect k
    (fun d _ _ => ⟨statementO_of_perfect k d, statementX_of_perfect k d⟩) hT
  exact localUniformization_of_lm hE hLM hK hn V hkV

end Monomialization

end Singularity
