/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3BaseChangeHR
import Singularity.Valuation.T3SplitDisc
import Singularity.Valuation.T3DenseGenerator
import Singularity.Valuation.T3PDegreeAtMostM
import Mathlib.FieldTheory.Galois.Infinite

/-!
# The split criterion of Temkin and the theorem of Ax and Sen

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box K3 of the proof tree, first module. It proves the field form of [Tem13, Section 3.1] that Part 2 of the route C report gives: the distance from an algebraic element to a perfect henselian field (Lemma 3.1.6 and Proposition 3.1.7 of [Tem13]), the Galois lemma, the split criterion [Tem13, Corollary 3.1.11], and the theorem of Ax and Sen in the dense form with Corollary 3.8 of the report. The handbook text for this module is not written yet, so the citations are to the route C report and to [Tem13].

The fields are subfields of one algebraically closed valued field `Ω` of characteristic `p` with values in `ℝ≥0`. The core lemmas are stated for a valuation `v` on an algebraically closed field `L`, an algebra over a perfect field `F`, such that conjugate elements over `F` have the same value. For a subfield of `Ω` this is `T3AxSenTate.IsHenselianIn`.

## Main results

* `Singularity.T3SplitCriterion.mem_of_isSplitOver`: a field `K` that is split over a closed field `k` (`T3QuotedInputs.IsSplitOver`) adds no elements that are algebraic over `k`.
* `Singularity.T3SplitCriterion.valuation_sub_le_of_isConjRoot`: Lemma 3.1 and fact (E1) of the report. A conjugate `α'` of `α` has `v (α' - α) ≤ v (α - c)` for each `c ∈ F`.
* `Singularity.T3SplitCriterion.exists_valuation_sub_le_mul`: the almost trace of Ax with a factor `l > 1` in place of the factor `2` of `T3AxSenTate.exists_valuation_sub_le_two_mul`.
* `Singularity.T3SplitCriterion.exists_valuation_sub_lt_of_forall_isConjRoot` and `exists_isConjRoot_dist_eq`: [Tem13, Proposition 3.1.7] (Proposition 3.4 of the report). The distance from `α` to `F` is the largest value `v (α' - α)` over the conjugates `α'` of `α`.
* `Singularity.T3SplitCriterion.dist_eq_of_isGalois_of_finrank_prime`: [Tem13, Lemma 3.1.6] in the exact characteristic `p` form (Lemma 3.3 of the report). If `F(α) | F` is Galois of prime degree, then each automorphism `σ ≠ 1` has `v (σ α - α) = dist(α, F)`.
* `Singularity.T3SplitCriterion.distSubgroup`, `fixedField_distSubgroup_le` and `exists_mem_fixedField_valuation_sub_lt`: the Galois lemma (Lemma 3.5 of the report). The automorphisms `σ` of `F^a` over `F` with `v (σ a - a) ≤ δ` form a group `H`, its fixed field `F'` lies in `F(a)`, and `dist(a, F') ≤ δ`.
* `Singularity.T3SplitCriterion.exists_mem_inf_valuation_sub_le`: the theorem of Ax and Sen at one point. For `u ∈ H` with `H` henselian, `K ≤ H` perfect and `α` algebraic over `K`, some `a ∈ K^a ∩ H` has `v (u - a) ≤ l v (u - α)`.
* `Singularity.T3SplitCriterion.isLimit_inf_of_isLimit` and `isLimit_inf_algClosure`: the theorem of Ax and Sen in the dense form (Theorem 3.7 of the report).
* `Singularity.T3SplitCriterion.isSplitOver_iff`: [Tem13, Corollary 3.1.11] (Corollary 3.6 of the report). For closed fields `k ≤ K` with `k` perfect and a valuation that is not trivial on `k`, the field `K` is split over `k` if and only if `k` is algebraically closed in `K`.
* `Singularity.T3SplitCriterion.mem_limitField_of_isAlgebraic`: Corollary 3.8 of the report. The closure of `k^a ∩ K` is algebraically closed in `K`.

## The proof

The report proves [Tem13, Proposition 3.1.7] with a Sylow argument: it goes up a chain of Galois steps of degree `p` over the fixed field of a Sylow `p`-subgroup, and it handles the part of degree prime to `p` with a trace estimate. This file uses one trace estimate for all degrees. Let `L = F(α)`. The field `L` is perfect, so for a large `n` the element `c = c₁ ^ (1 / p ^ n)`, with `c₁` of trace `1`, has `v c ≤ l` for a given `l > 1`, and the sum of the conjugates of `c` is `1`. Then `a = Tr (c α)` has `v (a - α) ≤ l max v (σ α - α)`. As `l` goes to `1`, this gives `dist(α, F) ≤ max v (σ α - α)`. Fact (E1) gives the other inequality. So the Sylow reduction is not necessary, and Proposition 3.1.7 holds in each degree.

For Lemma 3.1.6, the group of `F(α) | F` has the prime order `q`, so `σ` generates it, and each conjugate of `α` is `σ ^ j α`. The identity `σ ^ (j + 1) α - α = σ ^ j (σ α - α) + (σ ^ j α - α)` and the invariance of the values give `v (σ ^ j α - α) ≤ v (σ α - α)`, and Proposition 3.1.7 gives the distance.

For the Galois lemma, the group `H` contains the open group of the automorphisms that fix `a`, so `H` is open and closed. Infinite Galois theory in Mathlib (`InfiniteGalois.fixingSubgroup_fixedField`) gives that the group of `F^a` over `F'` is `H`. So the conjugates of `a` over `F'` are at the distance at most `δ` from `a`, and Proposition 3.1.7 over the perfect field `F'` gives `dist(a, F') ≤ δ`.

For the theorem of Ax and Sen, let `M = K^a ∩ H`. Conjugates of `α` over `M` are conjugates over `H` (`T3AxSenTate.isConjRoot_of_isConjRoot`), so they are at the distance at most `v (u - α)` from `α`. The almost trace over the perfect field `M` gives `a`. The split criterion and Corollary 3.8 follow: a closed henselian field `K` is henselian by fact (F2) (`T3ClosurePDegree.isHenselianIn_of_isClosed`), and the closure of `k^a` is algebraically closed (`T3SplitDisc.isLimit_of_isIntegral`).

## The scope

* The split predicate is `T3QuotedInputs.IsSplitOver` of box K1: each `T ∈ K` has the same distance to `k` as to the algebraic closure `k^a` of `k` in `Ω`. This file does not define a second form of it, so box K4 needs no bridge for this predicate.
* Part (i) of Lemma 3.5 of the report, that `F'` lies in `K` when `a` is in the closure of a field `K` with `F ≤ K`, is not proved here. The file proves the part `F' ≤ F(a)` and part (ii).
* The theorem of Ax and Sen is proved for perfect `k`. The steps of [Tem13, Section 3.2] are not in this file.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The route C report, Part 2: Sections 1 and 3, Lemmas 3.1 and 3.3, Proposition 3.4, Lemma 3.5, Corollary 3.6, Theorem 3.7 and Corollary 3.8.
* [Tem13] M. Temkin, Inseparable local uniformization, J. Algebra 373 (2013), arXiv:0804.1554, Section 3.1: Lemma 3.1.6, Proposition 3.1.7, Corollary 3.1.11 and Remark 3.1.12.
* The handbook, Volume 9, Section 7.2: Lemma 7.2.10 (Lemma 6.8.7), Proposition 7.2.11 (Proposition 6.8.8) and fact (F2).
* J. Ax, Zeros of polynomials over local fields: the Galois action, J. Algebra 15 (1970), 417-428.
-/

open scoped NNReal Polynomial

open Polynomial IntermediateField

namespace Singularity

namespace T3SplitCriterion

open T3QuotedInputs T3AxSenTate

/-! ### A split field adds no algebraic elements -/

section Split

variable {Ω : Type*} [Field Ω]

/-- **A split extension adds no algebraic elements** (route C report, Corollary 3.6, the easy direction, and [Tem13, Corollary 3.1.11]). Let `k` be closed for `W`, and let `K` be split over `k`. Then each element of `K` that is algebraic over `k` lies in `k`. An element `x ∉ k` has a positive distance to the closed field `k`, but its distance to `k^a` is `0`. -/
theorem mem_of_isSplitOver {W : ValuationSubring Ω} {k K : Subfield Ω} (hk : IsClosedField W k)
    (hs : IsSplitOver W k K) {x : Ω} (hx : x ∈ K) (halg : IsAlgebraic k x) : x ∈ k := by
  refine hk x fun z hz => ?_
  refine hs x hx x halg z ?_
  rw [sub_self, map_zero]
  exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hz)

end Split

/-! ### Conjugates and the distance to the base field -/

section Conj

variable {L : Type*} [Field L] (v : Valuation L ℝ≥0) {F : Type*} [Field F] [Algebra F L]

/-- **Conjugates are not farther than the base field** (route C report, Lemma 3.1 and fact (E1), the easy direction of [Tem13, Proposition 3.1.7]). Let conjugate elements over `F` have the same value. If `α'` is a conjugate of `α` over `F` and `c ∈ F`, then `v (α' - α) ≤ v (α - c)`. So the largest distance from `α` to a conjugate is at most the distance from `α` to `F`. -/
theorem valuation_sub_le_of_isConjRoot
    (hF : ∀ x y : L, IsIntegral F x → IsConjRoot F x y → v y = v x) {α α' : L}
    (hα : IsIntegral F α) (h : IsConjRoot F α α') (c : F) :
    v (α' - α) ≤ v (α - algebraMap F L c) := by
  have h1 : IsConjRoot F (α - algebraMap F L c) (α' - algebraMap F L c) := h.sub_algebraMap c
  have h2 : v (α' - algebraMap F L c) = v (α - algebraMap F L c) :=
    hF _ _ (hα.sub isIntegral_algebraMap) h1
  calc v (α' - α) = v ((α' - algebraMap F L c) + (algebraMap F L c - α)) := by
        rw [sub_add_sub_cancel]
    _ ≤ max (v (α' - algebraMap F L c)) (v (algebraMap F L c - α)) := Valuation.map_add _ _ _
    _ = v (α - algebraMap F L c) := by rw [h2, Valuation.map_sub_swap v _ α, max_self]

/-- **Conjugates over a larger field.** Let `F ⊆ F'` in a tower `F ⊆ F' ⊆ L`, and let `x` be integral over `F`. Then a conjugate of `x` over `F'` is a conjugate of `x` over `F`. -/
theorem isConjRoot_of_isScalarTower {F' : Type*} [Field F'] [Algebra F F'] [Algebra F' L]
    [IsScalarTower F F' L] {x y : L} (hx : IsIntegral F x) (h : IsConjRoot F' x y) :
    IsConjRoot F x y := by
  refine isConjRoot_of_aeval_eq_zero hx ?_
  obtain ⟨q, hq⟩ := minpoly.dvd_map_of_isScalarTower F F' x
  have : aeval y ((minpoly F x).map (algebraMap F F')) = 0 := by
    rw [hq, map_mul, h.aeval_eq_zero, zero_mul]
  rwa [aeval_map_algebraMap] at this

/-- **The almost trace with a factor close to `1`** (route C report, Proposition 3.4, and the trace argument of Ax; Volume 9, Lemma 7.2.10 of the handbook, which is Lemma 6.8.7, with the factor `2` replaced by any `l > 1`). Let `F` be a perfect field with `L` an algebra over `F`, and let `α ∈ L` be integral over `F`. Assume that each conjugate `β` of `α` over `F` has `v (β - α) ≤ δ`, and that conjugate elements of `F(α)` over `F` have the same value. Then for each `l > 1` some `a ∈ F` has `v (α - a) ≤ l δ`.

Let `c₁ ∈ F(α)` have the trace `1`, and put `c = c₁ ^ (1 / p ^ n)` for a large `n`, so that `v c ≤ l`. The sum of the conjugates `σ c` is `1`, so `a = Tr (c α)` has `a - α = Σ σ c (σ α - α)`. -/
theorem exists_valuation_sub_le_mul [IsAlgClosed L] (p : ℕ) [hp : Fact p.Prime] [CharP L p]
    [PerfectField F] {α : L} (hα : IsIntegral F α) {δ : ℝ≥0}
    (hconj : ∀ β : L, IsConjRoot F α β → v (β - α) ≤ δ)
    (hval : ∀ γ ∈ IntermediateField.adjoin F {α}, ∀ β : L, IsConjRoot F γ β → v β = v γ)
    {l : ℝ≥0} (hl : 1 < l) :
    ∃ a : F, v (α - algebraMap F L a) ≤ l * δ := by
  classical
  set E := IntermediateField.adjoin F {α} with hE
  have : FiniteDimensional F E := IntermediateField.adjoin.finiteDimensional hα
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
  have : PerfectField E := Algebra.IsAlgebraic.perfectField F
  have : CharP E p := (algebraMap E L).charP (algebraMap E L).injective p
  have : PerfectRing E p := PerfectField.toPerfectRing p
  obtain ⟨c₁, hc₁⟩ := Algebra.trace_surjective F E 1
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (v (c₁ : L)) hl
  set c : E := (iterateFrobeniusEquiv E p n).symm c₁ with hcdef
  have hcp : c ^ p ^ n = c₁ := (iterateFrobeniusEquiv_def E p n c).symm.trans
    ((iterateFrobeniusEquiv E p n).apply_symm_apply c₁)
  -- The value of `c` is at most `l`.
  have hcl : v (c : L) ≤ l := by
    have hpn : p ^ n ≠ 0 := pow_ne_zero _ hp.out.ne_zero
    refine le_of_pow_le_pow_left₀ hpn zero_le ?_
    rw [← map_pow, ← IntermediateField.coe_pow, hcp]
    refine hn.le.trans (pow_le_pow_right₀ hl.le ?_)
    exact (Nat.lt_pow_self hp.out.one_lt).le
  have hsum : ∑ σ : E →ₐ[F] L, σ c = 1 := sum_embeddings_eq_one (p := p) (hcp ▸ hc₁)
  set α' : E := IntermediateField.AdjoinSimple.gen F α with hα'
  -- The conjugates of the elements of `E`.
  have hroot : ∀ (σ : E →ₐ[F] L) (x : E), IsConjRoot F (x : L) (σ x) := by
    intro σ x
    rw [isConjRoot_def, minpoly.algHom_eq σ σ.toRingHom.injective,
      ← minpoly.algHom_eq E.val E.val.toRingHom.injective]
    rfl
  refine ⟨Algebra.trace F E (c * α'), ?_⟩
  have heq : algebraMap F L (Algebra.trace F E (c * α')) - α =
      ∑ σ : E →ₐ[F] L, σ c * (σ α' - α) := by
    rw [trace_eq_sum_embeddings (E := L)]
    simp_rw [mul_sub, Finset.sum_sub_distrib, map_mul, ← Finset.sum_mul, hsum, one_mul]
  rw [Valuation.map_sub_swap, heq]
  refine Valuation.map_sum_le _ fun σ _ => ?_
  have e1 : v (σ c) ≤ l := by
    rw [hval (c : L) c.2 (σ c) (hroot σ c)]
    exact hcl
  have e2 : v (σ α' - α) ≤ δ := hconj (σ α') (hroot σ α')
  rw [map_mul]
  gcongr

/-- **A factor `l > 1` that keeps `l δ` below `ε`.** If `δ < ε`, then there is `l > 1` with `l δ < ε`. -/
theorem exists_one_lt_mul_lt {δ ε : ℝ≥0} (h : δ < ε) : ∃ l : ℝ≥0, 1 < l ∧ l * δ < ε := by
  rcases eq_or_ne δ 0 with h0 | h0
  · exact ⟨2, one_lt_two, by simpa [h0] using h⟩
  · obtain ⟨m, hδm, hmε⟩ := exists_between h
    refine ⟨m / δ, (one_lt_div (pos_iff_ne_zero.2 h0)).2 hδm, ?_⟩
    rwa [div_mul_cancel₀ _ h0]

/-- **Near conjugates give a near element of the base field** (route C report, Proposition 3.4, and [Tem13, Proposition 3.1.7], the hard direction). Let `F` be perfect, let conjugate elements over `F` have the same value, and let `α` be integral over `F`. If each conjugate `β` of `α` over `F` has `v (β - α) ≤ δ`, then the distance from `α` to `F` is at most `δ`: for each `ε > δ` some `c ∈ F` has `v (α - c) < ε`. -/
theorem exists_valuation_sub_lt_of_forall_isConjRoot [IsAlgClosed L] (p : ℕ) [Fact p.Prime]
    [CharP L p] [PerfectField F]
    (hF : ∀ x y : L, IsIntegral F x → IsConjRoot F x y → v y = v x) {α : L}
    (hα : IsIntegral F α) {δ : ℝ≥0} (hconj : ∀ β : L, IsConjRoot F α β → v (β - α) ≤ δ)
    {ε : ℝ≥0} (hε : δ < ε) :
    ∃ c : F, v (α - algebraMap F L c) < ε := by
  obtain ⟨l, hl, hlε⟩ := exists_one_lt_mul_lt hε
  have hval : ∀ γ ∈ IntermediateField.adjoin F {α}, ∀ β : L, IsConjRoot F γ β → v β = v γ := by
    intro γ hγ β hβ
    have : FiniteDimensional F (IntermediateField.adjoin F {α}) :=
      IntermediateField.adjoin.finiteDimensional hα
    have hγi : IsIntegral F γ :=
      (IntermediateField.isIntegral_iff (x := (⟨γ, hγ⟩ : IntermediateField.adjoin F {α}))).1
        (IsIntegral.of_finite F _)
    exact hF γ β hγi hβ
  obtain ⟨a, ha⟩ := exists_valuation_sub_le_mul v p hα hconj hval hl
  exact ⟨a, ha.trans_lt hlε⟩

/-- **The distance to the base field is attained by a conjugate** (route C report, Proposition 3.4, and [Tem13, Proposition 3.1.7]). Let `F` be perfect, let conjugate elements over `F` have the same value, and let `α` be integral over `F`. Then some conjugate `α'` of `α` over `F` has `v (α' - α) = dist(α, F)`: the value `v (α' - α)` is at most `v (α - c)` for each `c ∈ F`, and for each `ε > v (α' - α)` some `c ∈ F` has `v (α - c) < ε`. So `max v (α_i - α) = dist(α, F)`. -/
theorem exists_isConjRoot_dist_eq [IsAlgClosed L] (p : ℕ) [Fact p.Prime] [CharP L p]
    [PerfectField F]
    (hF : ∀ x y : L, IsIntegral F x → IsConjRoot F x y → v y = v x) {α : L}
    (hα : IsIntegral F α) :
    ∃ α' : L, IsConjRoot F α α' ∧ (∀ c : F, v (α' - α) ≤ v (α - algebraMap F L c)) ∧
      ∀ ε : ℝ≥0, v (α' - α) < ε → ∃ c : F, v (α - algebraMap F L c) < ε := by
  classical
  set S := ((minpoly F α).aroots L).toFinset with hS
  have hαS : α ∈ S := by
    rw [hS, Multiset.mem_toFinset, mem_aroots]
    exact ⟨minpoly.ne_zero hα, minpoly.aeval F α⟩
  obtain ⟨α', hα'S, hmax⟩ := S.exists_max_image (fun β => v (β - α)) ⟨α, hαS⟩
  have hα'r : aeval α' (minpoly F α) = 0 := by
    rw [hS, Multiset.mem_toFinset, mem_aroots] at hα'S
    exact hα'S.2
  have hconj' : IsConjRoot F α α' := isConjRoot_of_aeval_eq_zero hα hα'r
  refine ⟨α', hconj', valuation_sub_le_of_isConjRoot v hF hα hconj', fun ε hε => ?_⟩
  refine exists_valuation_sub_lt_of_forall_isConjRoot v p hF hα (fun β hβ => hmax β ?_) hε
  rw [hS, Multiset.mem_toFinset, mem_aroots]
  exact ⟨minpoly.ne_zero hα, hβ.aeval_eq_zero⟩

/-- **The automorphisms of a field over `F` keep the values.** Let conjugate elements over `F` have the same value, let `E` be an intermediate field of `L | F`, and let `σ` be an automorphism of `E` over `F`. Then `v (σ z) = v z` for each `z ∈ E`. -/
theorem valuation_algEquiv_apply (hF : ∀ x y : L, IsIntegral F x → IsConjRoot F x y → v y = v x)
    {E : IntermediateField F L} (hE : Algebra.IsIntegral F E) (σ : E ≃ₐ[F] E) (z : E) :
    v (σ z : L) = v (z : L) := by
  have hz : IsIntegral F (z : L) := (IntermediateField.isIntegral_iff).1 (hE.isIntegral z)
  have h : IsConjRoot F (E.val z) (E.val (σ z)) :=
    (isConjRoot_algHom_iff_of_injective E.val.injective).2 (isConjRoot_of_algEquiv z σ)
  exact hF _ _ hz h

/-- **[Tem13, Lemma 3.1.6] for a Galois extension of prime degree** (route C report, Lemma 3.3). Let `F` be perfect, let conjugate elements over `F` have the same value, and let `F(α) | F` be Galois of prime degree `q`. Then each automorphism `σ ≠ 1` of `F(α)` over `F` has `v (σ α - α) = dist(α, F)`: the value is at most `v (α - c)` for each `c ∈ F`, and for each `ε > v (σ α - α)` some `c ∈ F` has `v (α - c) < ε`. In characteristic `p` this is the exact form, with no error term.

The group of `F(α) | F` has the prime order `q`, so `σ` generates it, and each conjugate of `α` is `σ ^ j α`. The identity `σ ^ (j + 1) α - α = σ ^ j (σ α - α) + (σ ^ j α - α)` and the invariance of the values give `v (σ ^ j α - α) ≤ v (σ α - α)`. Proposition 3.1.7 then gives the distance. -/
theorem dist_eq_of_isGalois_of_finrank_prime [IsAlgClosed L] (p : ℕ) [Fact p.Prime]
    [CharP L p] [PerfectField F]
    (hF : ∀ x y : L, IsIntegral F x → IsConjRoot F x y → v y = v x) {α : L}
    (hα : IsIntegral F α) [IsGalois F F⟮α⟯] {q : ℕ} (hq : q.Prime)
    (hdeg : Module.finrank F F⟮α⟯ = q) (σ : F⟮α⟯ ≃ₐ[F] F⟮α⟯) (hσ : σ ≠ 1) :
    (∀ c : F, v ((σ (AdjoinSimple.gen F α) : L) - α) ≤ v (α - algebraMap F L c)) ∧
      ∀ ε : ℝ≥0, v ((σ (AdjoinSimple.gen F α) : L) - α) < ε →
        ∃ c : F, v (α - algebraMap F L c) < ε := by
  classical
  have : FiniteDimensional F F⟮α⟯ := IntermediateField.adjoin.finiteDimensional hα
  have hint : Algebra.IsIntegral F F⟮α⟯ := Algebra.IsIntegral.of_finite F _
  set g := AdjoinSimple.gen F α with hg
  have hgα : (g : L) = α := AdjoinSimple.coe_gen F α
  have hσc : IsConjRoot F α (σ g : L) := by
    have h0 : IsConjRoot F (g : L) (σ g : L) :=
      (isConjRoot_algHom_iff_of_injective F⟮α⟯.val.injective).2 (isConjRoot_of_algEquiv g σ)
    rwa [hgα] at h0
  refine ⟨valuation_sub_le_of_isConjRoot v hF hα hσc, fun ε hε => ?_⟩
  set r := v ((σ g : L) - α) with hr
  -- The powers of `σ` move `α` by at most `r`.
  have hpow : ∀ j : ℕ, v (((σ ^ j) g : L) - α) ≤ r := by
    intro j
    induction j with
    | zero => simp [hgα]
    | succ j ih =>
      have e : (((σ ^ (j + 1)) g : L) - α) =
          (((σ ^ j) (σ g - g) : F⟮α⟯) : L) + (((σ ^ j) g : L) - α) := by
        rw [pow_succ, AlgEquiv.mul_apply, map_sub]
        push_cast
        ring
      rw [e]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ih)
      rw [valuation_algEquiv_apply v hF hint, AddSubgroupClass.coe_sub, hgα]
  -- Each conjugate of `α` is `σ ^ j α`.
  have hcard : Nat.card (F⟮α⟯ ≃ₐ[F] F⟮α⟯) = q := by
    rw [IsGalois.card_aut_eq_finrank, hdeg]
  have : Fact q.Prime := ⟨hq⟩
  have htop : Subgroup.zpowers σ = ⊤ := zpowers_eq_top_of_prime_card hcard hσ
  have hconj : ∀ β : L, IsConjRoot F α β → v (β - α) ≤ r := by
    intro β hβ
    have hβr : β ∈ (minpoly F α).aroots L := by
      rw [mem_aroots]
      exact ⟨minpoly.ne_zero hα, hβ.aeval_eq_zero⟩
    set ψ := (IntermediateField.algHomAdjoinIntegralEquiv F hα).symm ⟨β, hβr⟩ with hψ
    have hψg : ψ g = β := IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen F hα _
    set τ : F⟮α⟯ ≃ₐ[F] F⟮α⟯ := ψ.restrictNormal' F⟮α⟯ with hτ
    have hτg : (τ g : L) = β := by
      rw [← hψg]
      exact AlgHom.restrictNormal_commutes ψ F⟮α⟯ g
    have hτmem : τ ∈ Subgroup.zpowers σ := htop ▸ Subgroup.mem_top τ
    obtain ⟨j, hj⟩ := (IsOfFinOrder.mem_powers_iff_mem_zpowers
      (isOfFinOrder_of_finite σ)).2 hτmem
    rw [← hτg, ← hj]
    exact hpow j
  exact exists_valuation_sub_lt_of_forall_isConjRoot v p hF hα hconj hε

end Conj

/-! ### The Galois lemma -/

section Galois

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω] {F : Subfield Ω}

/-- **The group of the automorphisms that move `a` by at most `δ`** (route C report, Lemma 3.5, the group `H`). Let `F` be henselian. The automorphisms `σ` of the algebraic closure `F^a` of `F` in `Ω` over `F` with `v (σ a - a) ≤ δ` form a subgroup, because each `σ` keeps the values. -/
def distSubgroup (hF : T3AxSenTate.IsHenselianIn F) (a : algebraicClosure F Ω) (δ : ℝ≥0) :
    Subgroup (algebraicClosure F Ω ≃ₐ[F] algebraicClosure F Ω) where
  carrier := {σ | Valued.v ((σ a : Ω) - a) ≤ δ}
  one_mem' := by simp
  mul_mem' := by
    intro σ τ hσ hτ
    simp only [Set.mem_ofPred_eq, AlgEquiv.mul_apply] at hσ hτ ⊢
    have e : ((σ (τ a) : Ω) - a) = ((σ (τ a - a) : algebraicClosure F Ω) : Ω) + ((σ a : Ω) - a) := by
      rw [map_sub, AddSubgroupClass.coe_sub]
      ring
    rw [e]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ hσ)
    rw [T3DenseGenerator.valuation_algEquiv_apply_of_isConjRoot _ hF, AddSubgroupClass.coe_sub]
    exact hτ
  inv_mem' := by
    intro σ hσ
    simp only [Set.mem_ofPred_eq] at hσ ⊢
    have e : ((σ⁻¹ a : algebraicClosure F Ω) : Ω) - a =
        ((σ⁻¹ (a - σ a) : algebraicClosure F Ω) : Ω) := by
      rw [map_sub, AddSubgroupClass.coe_sub, ← AlgEquiv.mul_apply, inv_mul_cancel,
        AlgEquiv.one_apply]
    rw [e, T3DenseGenerator.valuation_algEquiv_apply_of_isConjRoot _ hF,
      AddSubgroupClass.coe_sub, Valuation.map_sub_swap]
    exact hσ

omit [IsAlgClosed Ω] in
theorem mem_distSubgroup_iff (hF : T3AxSenTate.IsHenselianIn F) (a : algebraicClosure F Ω) (δ : ℝ≥0)
    (σ : algebraicClosure F Ω ≃ₐ[F] algebraicClosure F Ω) :
    σ ∈ distSubgroup hF a δ ↔ Valued.v ((σ a : Ω) - a) ≤ δ :=
  Iff.rfl

/-- **The fixed field of `H` lies in `F(a)`** (route C report, Lemma 3.5, part (i), first half). The group `H` contains the automorphisms that fix `a`, so its fixed field is in `F(a)`. In particular it is finite over `F`. -/
theorem fixedField_distSubgroup_le [PerfectField F] (hF : T3AxSenTate.IsHenselianIn F)
    (a : algebraicClosure F Ω) (δ : ℝ≥0) :
    fixedField (distSubgroup hF a δ) ≤ F⟮a⟯ := by
  have : IsGalois F (algebraicClosure F Ω) := isGalois_iff.2 ⟨inferInstance, inferInstance⟩
  have hle : F⟮a⟯.fixingSubgroup ≤ distSubgroup hF a δ := by
    intro σ hσ
    have h : σ a = a :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ a (mem_adjoin_simple_self F a)
    rw [mem_distSubgroup_iff, h, sub_self, map_zero]
    exact zero_le
  calc fixedField (distSubgroup hF a δ) ≤ fixedField F⟮a⟯.fixingSubgroup := fixedField_le hle
    _ = F⟮a⟯ := InfiniteGalois.fixedField_fixingSubgroup _

/-- **The Galois lemma** (route C report, Lemma 3.5, part (ii), the Galois form of [Tem13, Lemma 3.1.3]). Let `F` be a perfect henselian subfield of `Ω`, let `a` be algebraic over `F`, and let `H` be the group of the automorphisms `σ` of `F^a` over `F` with `v (σ a - a) ≤ δ`. Then the fixed field `F'` of `H` has `dist(a, F') ≤ δ`: for each `ε > δ` some `c ∈ F'` has `v (a - c) < ε`.

The group `H` contains the open group of the automorphisms that fix `a`, so `H` is closed, and the group of `F^a` over `F'` is `H` (infinite Galois theory). So each conjugate of `a` over `F'` is `σ a` for some `σ ∈ H`, which has `v (σ a - a) ≤ δ`. The field `F'` is perfect, since it is algebraic over `F`, and conjugates over `F'` are conjugates over `F`, so they have the same value. Proposition 3.1.7 over `F'` gives the result. -/
theorem exists_mem_fixedField_valuation_sub_lt (p : ℕ) [Fact p.Prime] [CharP Ω p] [PerfectField F]
    (hF : T3AxSenTate.IsHenselianIn F)
    (a : algebraicClosure F Ω) {δ ε : ℝ≥0} (hε : δ < ε) :
    ∃ c ∈ fixedField (distSubgroup hF a δ), Valued.v ((a : Ω) - c) < ε := by
  set H := distSubgroup hF a δ with hH
  set F' := fixedField H with hF'
  have : IsAlgClosed (algebraicClosure F Ω) := IsAlgClosure.isAlgClosed F
  have : CharP (algebraicClosure F Ω) p :=
    (algebraMap (algebraicClosure F Ω) Ω).charP (algebraMap (algebraicClosure F Ω) Ω).injective p
  have : IsGalois F (algebraicClosure F Ω) := isGalois_iff.2 ⟨inferInstance, inferInstance⟩
  have : Algebra.IsAlgebraic F F' := Algebra.IsAlgebraic.tower_bot F F' (algebraicClosure F Ω)
  have : PerfectField F' := Algebra.IsAlgebraic.perfectField F
  have : Normal F' (algebraicClosure F Ω) :=
    Normal.tower_top_of_normal F F' (algebraicClosure F Ω)
  set w : Valuation (algebraicClosure F Ω) ℝ≥0 :=
    (Valued.v : Valuation Ω ℝ≥0).comap (algebraMap (algebraicClosure F Ω) Ω) with hw
  have hwv : ∀ x : (algebraicClosure F Ω), w x = Valued.v (x : Ω) := fun x => rfl
  -- The elements of `F^a` are integral over `F`.
  have hint : ∀ x : algebraicClosure F Ω, IsIntegral F x := fun x =>
    Algebra.IsIntegral.isIntegral x
  -- Conjugates over `F'` have the same value.
  have hF'v : ∀ x y : algebraicClosure F Ω, IsIntegral F' x → IsConjRoot F' x y →
      w y = w x := by
    intro x y _ hxy
    have h1 : IsConjRoot F x y := isConjRoot_of_isScalarTower (hint x) hxy
    have h2 : IsConjRoot F ((algebraicClosure F Ω).val x) ((algebraicClosure F Ω).val y) :=
      (isConjRoot_algHom_iff_of_injective (algebraicClosure F Ω).val.injective).2 h1
    rw [hwv, hwv]
    exact hF _ _ ((IntermediateField.isIntegral_iff).1 (hint x)) h2
  -- The group `H` is closed.
  have : FiniteDimensional F F⟮a⟯ := IntermediateField.adjoin.finiteDimensional (hint a)
  have hle : F⟮a⟯.fixingSubgroup ≤ H := by
    intro σ hσ
    have h : σ a = a :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ a (mem_adjoin_simple_self F a)
    rw [hH, mem_distSubgroup_iff, h, sub_self, map_zero]
    exact zero_le
  have hopen : IsOpen (H : Set ((algebraicClosure F Ω) ≃ₐ[F] (algebraicClosure F Ω))) :=
    Subgroup.isOpen_mono hle (IntermediateField.fixingSubgroup_isOpen F⟮a⟯)
  set Hc : ClosedSubgroup ((algebraicClosure F Ω) ≃ₐ[F] (algebraicClosure F Ω)) :=
    ⟨H, H.isClosed_of_isOpen hopen⟩ with hHc
  have hfix : F'.fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField Hc
  -- The conjugates of `a` over `F'` are near `a`.
  have hconj : ∀ b : (algebraicClosure F Ω), IsConjRoot F' a b → w (b - a) ≤ δ := by
    intro b hb
    obtain ⟨τ, hτ⟩ := hb.symm.exists_algEquiv
    have hmem : τ.restrictScalars F ∈ F'.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro y hy
      exact τ.commutes ⟨y, hy⟩
    rw [hfix, hH, mem_distSubgroup_iff] at hmem
    rw [hwv, AddSubgroupClass.coe_sub, ← hτ]
    exact hmem
  obtain ⟨c, hc⟩ := exists_valuation_sub_lt_of_forall_isConjRoot w p hF'v
    (hint a).tower_top hconj hε
  exact ⟨(c : algebraicClosure F Ω), c.2, hc⟩

end Galois

/-! ### The theorem of Ax and Sen and the split criterion -/

section AxSen

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω]

/-- **The theorem of Ax and Sen at one point** (route C report, Lemma 3.5 and Theorem 3.7, and Volume 9, Proposition 7.2.11 of the handbook, which is Proposition 6.8.8). Let `K ≤ H` be subfields of `Ω`, with `K` perfect and `H` henselian. Let `u ∈ H`, and let `α` be algebraic over `K`. Then for each `l > 1` some `a ∈ K^a ∩ H` has `v (u - a) ≤ l v (u - α)`.

Put `M = K^a ∩ H`. It is algebraic over the perfect field `K`, so it is perfect. A conjugate of `α` over `M` is a conjugate over `H` (`T3AxSenTate.isConjRoot_of_isConjRoot`), so it is at the distance at most `v (u - α)` from `α`. The almost trace over `M` with the factor `l` gives `a`. -/
theorem exists_mem_inf_valuation_sub_le (p : ℕ) [Fact p.Prime] [CharP Ω p] {K H : Subfield Ω}
    [PerfectField K] (hKH : K ≤ H) (hH : T3AxSenTate.IsHenselianIn H) {u : Ω} (hu : u ∈ H)
    {α : Ω} (hα : α ∈ algClosure K) {l : ℝ≥0} (hl : 1 < l) :
    ∃ a ∈ algClosure K ⊓ H, Valued.v (u - a) ≤ l * Valued.v (u - α) := by
  classical
  set M : IntermediateField K Ω :=
    algebraicClosure K Ω ⊓ H.toIntermediateField (fun x => hKH x.2) with hM
  have : Algebra.IsAlgebraic K M := ⟨fun x => (IntermediateField.isAlgebraic_iff).2
    (mem_algebraicClosure_iff.1 (IntermediateField.mem_inf.1 x.2).1)⟩
  have : PerfectField M := Algebra.IsAlgebraic.perfectField K
  have hMF : ∀ x ∈ algClosure K ⊓ H, x ∈ (algebraMap M Ω).range := fun x hx =>
    ⟨⟨x, IntermediateField.mem_inf.2 ⟨(Subfield.mem_inf.1 hx).1, (Subfield.mem_inf.1 hx).2⟩⟩,
      rfl⟩
  have hMK : ∀ m : M, (m : Ω) ∈ algClosure K := fun m => (IntermediateField.mem_inf.1 m.2).1
  have hαK : IsIntegral K α := hα
  have hαM : IsIntegral M α := hαK.tower_top
  set δ := Valued.v (u - α) with hδ
  -- The conjugates of `α` over `M` are near `α`.
  have hconj : ∀ β : Ω, IsConjRoot M α β → Valued.v (β - α) ≤ δ := by
    intro β hβ
    have h1 : IsConjRoot H α β := isConjRoot_of_isConjRoot hKH hMF hα hβ
    have h2 : IsConjRoot H (α - u) (β - u) := h1.sub_algebraMap ⟨u, hu⟩
    have hi : IsIntegral H (α - u) :=
      (isIntegral_of_le hKH hαK).sub (isIntegral_algebraMap (x := (⟨u, hu⟩ : H)))
    have h3 : Valued.v (β - u) = Valued.v (α - u) := hH _ _ hi h2
    calc Valued.v (β - α) = Valued.v ((β - u) + (u - α)) := by rw [sub_add_sub_cancel]
      _ ≤ max (Valued.v (β - u)) (Valued.v (u - α)) := Valuation.map_add _ _ _
      _ = δ := by rw [h3, Valuation.map_sub_swap, max_self]
  -- Conjugate elements of `M(α)` have the same value.
  have hval : ∀ γ ∈ IntermediateField.adjoin M {α}, ∀ β : Ω, IsConjRoot M γ β →
      Valued.v β = Valued.v γ := by
    intro γ hγ β hβ
    have hγK : γ ∈ algClosure K := by
      have hle : (IntermediateField.adjoin M {α}).toSubfield ≤ algClosure K := by
        rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
        rintro x (⟨m, rfl⟩ | hx)
        · exact hMK m
        · rw [Set.mem_singleton_iff.mp hx]
          exact hα
      exact hle hγ
    exact hH _ _ (isIntegral_of_le hKH hγK) (isConjRoot_of_isConjRoot hKH hMF hγK hβ)
  obtain ⟨a, ha⟩ := exists_valuation_sub_le_mul (Valued.v : Valuation Ω ℝ≥0) p hαM hconj hval hl
  refine ⟨(a : Ω), Subfield.mem_inf.2 ⟨hMK a, (IntermediateField.mem_inf.1 a.2).2⟩, ?_⟩
  have ha' : Valued.v (α - (a : Ω)) ≤ l * δ := ha
  calc Valued.v (u - a) = Valued.v ((u - α) + (α - (a : Ω))) := by rw [sub_add_sub_cancel]
    _ ≤ max (Valued.v (u - α)) (Valued.v (α - (a : Ω))) := Valuation.map_add _ _ _
    _ ≤ l * δ := max_le (le_mul_of_one_le_left zero_le hl.le) ha'

variable [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [CompleteSpace Ω]

/-- **The theorem of Ax and Sen, the form of a limit** (route C report, Theorem 3.7, and [Tem13, Remark 3.1.12(i)]). Let `k ≤ K` be subfields of `Ω`, with `k` perfect, `K` closed, and a valuation that is not trivial on `k`. If `x ∈ K` is a limit of elements that are algebraic over `k`, then `x` is a limit of elements of `k^a ∩ K`. -/
theorem isLimit_inf_of_isLimit (p : ℕ) [Fact p.Prime] [CharP Ω p] {k K : Subfield Ω}
    [PerfectField k] (hkK : k ≤ K) (hK : IsClosedField (Valued.v : Valuation Ω ℝ≥0).valuationSubring K)
    (hkv : ∃ x ∈ k, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1) {x : Ω} (hx : x ∈ K)
    (hxa : IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring (algClosure k) x) :
    IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring (algClosure k ⊓ K) x := by
  have hKc : IsClosed (K : Set Ω) := T3BaseChangeHR.isClosedField_iff.1 hK
  have hH : T3AxSenTate.IsHenselianIn K := T3ClosurePDegree.isHenselianIn_of_isClosed hKc
    (hkv.imp fun _ h => ⟨hkK h.1, h.2⟩)
  rw [T3BaseChangeHR.isLimit_iff_mem_closure, T3PDegreeAtMostM.mem_closure_iff_valuation] at hxa ⊢
  intro ε hε
  obtain ⟨α, hα, hαε⟩ := hxa (ε / 2) (half_pos hε)
  obtain ⟨a, ha, hav⟩ := exists_mem_inf_valuation_sub_le p hkK hH hx hα one_lt_two
  refine ⟨a, ha, hav.trans_lt ?_⟩
  have := mul_lt_mul_of_pos_left hαε (zero_lt_two : (0 : ℝ≥0) < 2)
  rwa [mul_div_cancel₀ ε two_ne_zero] at this

/-- **The theorem of Ax and Sen, the dense form** (route C report, Theorem 3.7, and [Tem13, Remark 3.1.12(i)]). Let `k ≤ K` be subfields of `Ω`, with `k` perfect, `K` closed, and a valuation that is not trivial on `k`. If `K` lies in the closure of `k^a`, then `k^a ∩ K` is dense in `K`. -/
theorem isLimit_inf_algClosure (p : ℕ) [Fact p.Prime] [CharP Ω p] {k K : Subfield Ω}
    [PerfectField k] (hkK : k ≤ K) (hK : IsClosedField (Valued.v : Valuation Ω ℝ≥0).valuationSubring K)
    (hkv : ∃ x ∈ k, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1)
    (hKa : ∀ x ∈ K, IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring (algClosure k) x) :
    ∀ x ∈ K, IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring (algClosure k ⊓ K) x := fun x hx =>
  isLimit_inf_of_isLimit p hkK hK hkv hx (hKa x hx)

/-- **The split criterion** (route C report, Corollary 3.6, and [Tem13, Corollary 3.1.11]). Let `k ≤ K` be closed subfields of `Ω`, with `k` perfect and a valuation that is not trivial on `k`. Then `K` is split over `k` if and only if `k` is algebraically closed in `K`.

If `x ∈ K` is algebraic over `k` and not in `k`, then its distance to `k` is positive and its distance to `k^a` is `0`. Conversely, let `T ∈ K` and let `α` be algebraic over `k`. The theorem of Ax and Sen at one point gives `a ∈ k^a ∩ K = k` with `v (T - a) ≤ l v (T - α)` for each `l > 1`. -/
theorem isSplitOver_iff (p : ℕ) [Fact p.Prime] [CharP Ω p] {k K : Subfield Ω} [PerfectField k]
    (hkK : k ≤ K) (hk : IsClosedField (Valued.v : Valuation Ω ℝ≥0).valuationSubring k)
    (hK : IsClosedField (Valued.v : Valuation Ω ℝ≥0).valuationSubring K)
    (hkv : ∃ x ∈ k, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1) :
    IsSplitOver (Valued.v : Valuation Ω ℝ≥0).valuationSubring k K ↔
      ∀ x ∈ K, IsAlgebraic k x → x ∈ k := by
  refine ⟨fun hs x hx halg => mem_of_isSplitOver hk hs hx halg, fun hcl T hT α hα z hz => ?_⟩
  have he := Valuation.isEquiv_valuation_valuationSubring (Valued.v : Valuation Ω ℝ≥0)
  have hKc : IsClosed (K : Set Ω) := T3BaseChangeHR.isClosedField_iff.1 hK
  have hH : T3AxSenTate.IsHenselianIn K := T3ClosurePDegree.isHenselianIn_of_isClosed hKc
    (hkv.imp fun _ h => ⟨hkK h.1, h.2⟩)
  have hz' : Valued.v (T - α) < Valued.v z := he.lt_iff_lt.2 hz
  obtain ⟨l, hl, hlz⟩ := exists_one_lt_mul_lt hz'
  have hαk : α ∈ algClosure k := mem_algebraicClosure_iff.2 hα
  obtain ⟨a, ha, hav⟩ := exists_mem_inf_valuation_sub_le p hkK hH hT hαk hl
  have hak : a ∈ k := hcl a (Subfield.mem_inf.1 ha).2
    (mem_algebraicClosure_iff.1 (Subfield.mem_inf.1 ha).1)
  exact ⟨a, hak, he.lt_iff_lt.1 (hav.trans_lt hlz)⟩

/-- **The closure of `k^a ∩ K` is algebraically closed in `K`** (route C report, Corollary 3.8, the form that Step 2 of the proof of [Tem13, Theorem 3.2.3] uses). Let `k ≤ K` be subfields of `Ω`, with `k` perfect, `K` closed, and a valuation that is not trivial on `k`. Let `L` be the closure of `k^a ∩ K`. Then each `x ∈ K` that is algebraic over `L` lies in `L`.

The field `L` lies in the closure of `k^a`, which is algebraically closed (`T3SplitDisc.isLimit_of_isIntegral`), so `x` is a limit of elements of `k^a`. The theorem of Ax and Sen at one point then shows that `x` is a limit of elements of `k^a ∩ K`. -/
theorem mem_limitField_of_isAlgebraic (p : ℕ) [Fact p.Prime] [CharP Ω p] {k K : Subfield Ω}
    [PerfectField k] (hkK : k ≤ K) (hK : IsClosedField (Valued.v : Valuation Ω ℝ≥0).valuationSubring K)
    (hkv : ∃ x ∈ k, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1) {x : Ω} (hx : x ∈ K)
    (halg : IsAlgebraic (T3SplitDisc.limitField (Valued.v : Valuation Ω ℝ≥0).valuationSubring (algClosure k ⊓ K)) x) :
    x ∈ T3SplitDisc.limitField (Valued.v : Valuation Ω ℝ≥0).valuationSubring (algClosure k ⊓ K) := by
  have : IsAlgClosed (algebraicClosure k Ω) := IsAlgClosure.isAlgClosed k
  have hrange : Set.range (algebraMap (algebraicClosure k Ω) Ω) = (algClosure k : Set Ω) := by
    ext y
    exact ⟨fun ⟨b, hb⟩ => hb ▸ b.2, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩
  have hL : ∀ b ∈ T3SplitDisc.limitField (Valued.v : Valuation Ω ℝ≥0).valuationSubring (algClosure k ⊓ K),
      IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring (Set.range (algebraMap (algebraicClosure k Ω) Ω)) b :=
    fun b hb =>
    hrange ▸ IsLimit.mono hb (fun y hy => (Subfield.mem_inf.1 hy).1)
  have hxa := T3SplitDisc.isLimit_of_isIntegral (Valued.v : Valuation Ω ℝ≥0).valuationSubring hL
    halg.isIntegral
  rw [hrange] at hxa
  exact isLimit_inf_of_isLimit p hkK hK hkv hx hxa

end AxSen

end T3SplitCriterion

end Singularity
