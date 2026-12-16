/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.PBasis.Degree
import Singularity.Valuation.T3CompletionDegree

/-!
# The `p`-monomials in the completion of a valued field

The steps of Theorem 16.4.2 and Proposition 17.6.2(a) of Volume 10 of the handbook that are about the completion, for any valued field. Let `K` be a field of characteristic `p` with a nontrivial valuation `v : K → ℝ≥0`, let `K̂` be its completion, let `k` be a perfect subfield of `K` and let `B` be a finite `p`-basis of `K` over `k`. Since `k` is perfect, `k K^p = K^p`, so `B` is a `p`-basis of `K` in the absolute sense.

Theorem 16.4.2 (`Singularity/Monomialization/Thick/Completion.lean`) is the case of a subfield of `Ω = HahnSeries ℝ κ` with the absolute value of `Ω`, and Proposition 17.6.2(a) (`Singularity/Monomialization/Main/FFinite.lean`) is the general case.

## Main results

* `pSubring_eq_pthPowers`: over a perfect field `k` of characteristic `p`, the ring `k K^p` is the field `K^p`.
* `finrank_pthPowers_eq`: `[K : K^p] = p^{|B|}` for a finite `p`-basis `B` over `k`.
* `ValuedCompletion.linearIndependent_of_le`: if nonzero `x_i ∈ K` satisfy `|∑_i c_i^p x_i| ≥ C max_i |c_i^p x_i|` for all `c_i ∈ K`, with `C > 0`, then they are linearly independent over `K̂^p`.
* `ValuedCompletion.exists_le_of_linearIndependent`: the converse.
* `ValuedCompletion.span_pMonomial`: the `p`-monomials of `B` span `K̂` over `K̂^p`.
* `ValuedCompletion.finrank_eq_iff`: `[K̂ : K̂^p] = [K : K^p]` exactly when the `p`-monomials of `B` are linearly independent over `K̂^p`.
* `ValuedCompletion.linearIndependent_iff_preservesPIndep`: the `p`-monomials of `B` are linearly independent over `K̂^p` exactly when `K̂/K` is separable in the sense of Definition 3.2.2.

## Proof

If `∑_i e_i^p x_i = 0` with `e_i ∈ K̂` and a nonzero term of largest value `M`, take `c_i ∈ K` close to `e_i`. Then `∑_i c_i^p x_i` has value less than `C M`, while its largest term has value `M`, against the inequality. Conversely, the coordinates in a basis over the complete field `K̂^p` are bounded (`exists_valuation_coeff_le`). The span of the monomials in `K̂` is closed and contains the dense subfield `K` (`span_image_eq_top`), so it is `K̂`. Then `[K̂ : K̂^p]` is the number `p^{|B|} = [K : K^p]` of the monomials exactly when they are linearly independent. The last equivalence is Mac Lane's criterion for a `p`-basis (`preservesPIndep_of_isPBasis`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Monomialization

open Module Singularity.Algebra Singularity.Algebra.MacLaneCriterion Singularity.T3CompletionDegree
open scoped NNReal

section PthPowers

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing k p]

/-- Over a perfect field `k` of characteristic `p`, the ring `k K^p` is the field `K^p`. -/
theorem pSubring_eq_pthPowers : pSubring (K := K) k p = (pthPowers K p).toSubring := by
  have : CharP k p := (algebraMap k K).charP (algebraMap k K).injective p
  rw [pSubring_eq_frobenius_range]
  ext x
  rw [Subfield.mem_toSubring, RingHom.mem_range, ← SetLike.mem_coe, coe_pthPowers_eq_range]
  rfl

/-- For a finite `p`-basis `B` of `K` over a perfect field `k`, the degree `[K : K^p]` is `p^{|B|}`. -/
theorem finrank_pthPowers_eq {B : Finset K} (hB : IsPBasis k p B) :
    finrank (pthPowers K p) K = p ^ B.card := by
  show finrank (pthPowers K p).toSubring K = _
  rw [← pSubring_eq_pthPowers (k := k)]
  exact finrank_pSubring_eq hB

end PthPowers

namespace ValuedCompletion

variable {K : Type*} [Field K] [Valued K ℝ≥0] [(Valued.v : Valuation K ℝ≥0).IsNontrivial] {p : ℕ}
  [hp : Fact p.Prime] [CharP K p]

/-- Theorem 16.4.2 and Proposition 17.6.2(a) of Volume 10, the proof that (i) implies (iii), for any finite family: if nonzero `x_i ∈ K` satisfy `C max_i |c_i^p x_i| ≤ |∑_i c_i^p x_i|` for all `c_i ∈ K`, with `C > 0`, then they are linearly independent over `K̂^p`. -/
theorem linearIndependent_of_le {ι : Type*} [Fintype ι] {b : ι → K} (hb0 : ∀ i, b i ≠ 0)
    {C : ℝ≥0} (hC0 : 0 < C)
    (hC : ∀ c : ι → K, C * Finset.univ.sup (fun i => Valued.v (c i ^ p * b i)) ≤
      Valued.v (∑ i, c i ^ p * b i)) :
    LinearIndependent (pthPowers (UniformSpace.Completion K) p)
      fun i => (b i : UniformSpace.Completion K) := by
  classical
  let f : K →+* UniformSpace.Completion K := UniformSpace.Completion.coeRingHom
  have hv : ∀ z : K, Valued.v (f z) = Valued.v z := Valued.valuedCompletion_apply
  set x : ι → UniformSpace.Completion K := fun i => f (b i)
  have hx0 : ∀ i, Valued.v (x i) ≠ 0 := fun i =>
    (Valuation.ne_zero_iff _).2 ((map_ne_zero f).2 (hb0 i))
  have hdense : ∀ (y : UniformSpace.Completion K) {γ : ℝ≥0}, 0 < γ →
      ∃ z : K, Valued.v (y - f z) < γ := fun y γ hγ => by
    let := rankOne (Valued.v : Valuation (UniformSpace.Completion K) ℝ≥0)
    let := Valued.toNormedField (UniformSpace.Completion K) ℝ≥0
    obtain ⟨z, hz⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt y
      (show (0 : ℝ) < γ by exact_mod_cast hγ)
    rw [dist_eq_norm, norm_eq] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hge : ∀ i, ∃ e, e ^ p = (g i : UniformSpace.Completion K) := fun i => by
    have h := (g i).2
    rwa [← SetLike.mem_coe, coe_pthPowers_eq_range] at h
  choose e he using hge
  have hsum : ∑ i, e i ^ p * x i = 0 := by
    rw [← hg]
    exact Finset.sum_congr rfl fun i _ => by rw [he]; rfl
  have hterm : ∀ i, e i ^ p * x i = 0 := by
    by_contra! hne
    obtain ⟨i₀, hi₀⟩ := hne
    set M := Finset.univ.sup fun i => Valued.v (e i ^ p * x i) with hM
    obtain ⟨β, -, hβ⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₀, Finset.mem_univ _⟩
      fun i => Valued.v (e i ^ p * x i)
    have hMβ : M = Valued.v (e β ^ p * x β) := hβ
    have hM0 : 0 < M := lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hi₀))
      (Finset.le_sup (f := fun i => Valued.v (e i ^ p * x i)) (Finset.mem_univ i₀))
    set ε := min M (C * M) with hε
    have hε0 : 0 < ε := lt_min hM0 (mul_pos hC0 hM0)
    have hc : ∀ i, ∃ c : K, Valued.v ((f c - e i) ^ p * x i) < ε := fun i => by
      have hxi : 0 < Valued.v (x i) := zero_lt_iff.2 (hx0 i)
      obtain ⟨c, hc⟩ := hdense (e i) (lt_min one_pos (div_pos hε0 hxi))
      refine ⟨c, ?_⟩
      rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_sub_swap]
      calc Valued.v (e i - f c) ^ p * Valued.v (x i) ≤ Valued.v (e i - f c) * Valued.v (x i) := by
            gcongr
            exact pow_le_of_le_one zero_le (hc.le.trans (min_le_left _ _)) hp.out.ne_zero
        _ < ε := (lt_div_iff₀ hxi).1 (hc.trans_le (min_le_right _ _))
    choose c hc using hc
    have hsum' : f (∑ i, c i ^ p * b i) = ∑ i, (f (c i) - e i) ^ p * x i := by
      simp only [sub_pow_char, sub_mul, Finset.sum_sub_distrib, hsum, sub_zero, map_sum, map_mul,
        map_pow]
      rfl
    have hlt : Valued.v (f (∑ i, c i ^ p * b i)) < ε := by
      rw [hsum']
      exact Valuation.map_sum_lt _ hε0.ne' fun i _ => hc i
    have hβeq : Valued.v (f (c β ^ p * b β)) = M := by
      rw [hMβ]
      refine Valuation.map_eq_of_sub_lt _ ?_
      have h : f (c β ^ p * b β) - e β ^ p * x β = (f (c β) - e β) ^ p * x β := by
        rw [sub_pow_char, sub_mul, map_mul, map_pow]
      rw [h]
      exact (hc β).trans_le ((min_le_left _ _).trans hMβ.le)
    have h2 : C * M ≤ C * Finset.univ.sup (fun i => Valued.v (c i ^ p * b i)) := by
      gcongr
      rw [← hβeq, hv]
      exact Finset.le_sup (f := fun i => Valued.v (c i ^ p * b i)) (Finset.mem_univ β)
    have h3 := h2.trans (hC c)
    rw [← hv] at h3
    exact lt_irrefl _ (h3.trans_lt (hlt.trans_le (min_le_right _ _)))
  intro i
  have h := hterm i
  rw [mul_eq_zero, or_iff_left ((Valuation.ne_zero_iff _).1 (hx0 i)),
    pow_eq_zero_iff hp.out.ne_zero] at h
  exact Subtype.ext (by rw [← he i, h, zero_pow hp.out.ne_zero]; rfl)

/-- Theorem 16.4.2 and Proposition 17.6.2(a) of Volume 10, the proof that (iii) implies (i), for any finite family: if `x_i ∈ K` are linearly independent over `K̂^p`, then there is `C > 0` with `C max_i |c_i^p x_i| ≤ |∑_i c_i^p x_i|` for all `c_i ∈ K`. -/
theorem exists_le_of_linearIndependent {ι : Type*} [Fintype ι] {b : ι → K}
    (h : LinearIndependent (pthPowers (UniformSpace.Completion K) p)
      fun i => (b i : UniformSpace.Completion K)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ c : ι → K,
      C * Finset.univ.sup (fun i => Valued.v (c i ^ p * b i)) ≤
        Valued.v (∑ i, c i ^ p * b i) := by
  classical
  let f : K →+* UniformSpace.Completion K := UniformSpace.Completion.coeRingHom
  have hv : ∀ z : K, Valued.v (f z) = Valued.v z := Valued.valuedCompletion_apply
  obtain ⟨C', hC'⟩ := exists_valuation_coeff_le h
  set X := Finset.univ.sup fun i => Valued.v (f (b i))
  refine ⟨(C' * X + 1)⁻¹, by positivity, fun c => ?_⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  refine Finset.sup_le fun i _ => ?_
  have h1 : Valued.v (f (c i) ^ p) ≤ C' * Valued.v (f (∑ j, c j ^ p * b j)) := by
    refine (hC' (fun j => f (c j) ^ p) (fun j => pow_mem_pthPowers p _) i).trans_eq ?_
    rw [map_sum f]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow]
    rfl
  calc Valued.v (c i ^ p * b i)
        = Valued.v (f (c i) ^ p) * Valued.v (f (b i)) := by
          rw [← hv, map_mul, map_pow, Valuation.map_mul]
    _ ≤ C' * Valued.v (f (∑ j, c j ^ p * b j)) * X :=
          mul_le_mul' h1 (Finset.le_sup (f := fun j => Valued.v (f (b j))) (Finset.mem_univ i))
    _ = C' * X * Valued.v (∑ j, c j ^ p * b j) := by
          rw [hv]
          ring
    _ ≤ (C' * X + 1) * Valued.v (∑ j, c j ^ p * b j) := by
          gcongr
          exact le_self_add

variable {k : Type*} [Field k] [Algebra k K] [PerfectRing k p]

/-- Theorem 16.4.2 and Proposition 17.6.2(a) of Volume 10, a step of the proof: the `p`-monomials of a finite `p`-basis `B` of `K` over a perfect field `k` span the completion `K̂` over `K̂^p`. -/
theorem span_pMonomial {B : Finset K} (hB : IsPBasis k p B) :
    Submodule.span (pthPowers (UniformSpace.Completion K) p)
      (Set.range fun α : B → Fin p => ((pMonomial B α : K) : UniformSpace.Completion K)) = ⊤ := by
  have hspan : Submodule.span (pthPowers K p) (Set.range (pMonomial (p := p) B)) = ⊤ :=
    eq_top_iff.2 ((span_subring_eq_top_congr (pSubring_eq_pthPowers (k := k)) _).1 hB.2)
  rw [show (fun α : B → Fin p => ((pMonomial B α : K) : UniformSpace.Completion K)) =
    UniformSpace.Completion.coeRingHom ∘ pMonomial (p := p) B from rfl, Set.range_comp]
  exact span_image_eq_top _ UniformSpace.Completion.denseRange_coe (Set.finite_range _) hspan

/-- Theorem 16.4.2 and Proposition 17.6.2(a) of Volume 10, (ii) is equivalent to (iii): for a finite `p`-basis `B` of `K` over a perfect field `k`, `[K̂ : K̂^p] = [K : K^p]` exactly when the `p`-monomials of `B` are linearly independent over `K̂^p`. -/
theorem finrank_eq_iff {B : Finset K} (hB : IsPBasis k p B) :
    finrank (pthPowers (UniformSpace.Completion K) p) (UniformSpace.Completion K) =
        finrank (pthPowers K p) K ↔
      LinearIndependent (pthPowers (UniformSpace.Completion K) p)
        fun α : B → Fin p => ((pMonomial B α : K) : UniformSpace.Completion K) := by
  classical
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, span_pMonomial hB, finrank_top,
    finrank_pthPowers_eq hB, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, eq_comm]

omit [(Valued.v : Valuation K ℝ≥0).IsNontrivial] in
/-- Theorem 16.4.2 and Proposition 17.6.2(a) of Volume 10, (iii) is equivalent to (iv): for a finite `p`-basis `B` of `K` over a perfect field `k`, the `p`-monomials of `B` are linearly independent over `K̂^p` exactly when `K̂/K` is separable in the sense of Definition 3.2.2. -/
theorem linearIndependent_iff_preservesPIndep {B : Finset K} (hB : IsPBasis k p B) :
    LinearIndependent (pthPowers (UniformSpace.Completion K) p)
        (fun α : B → Fin p => ((pMonomial B α : K) : UniformSpace.Completion K)) ↔
      PreservesPIndep p K (UniformSpace.Completion K) := by
  classical
  have : CharP k p := (algebraMap k K).charP (algebraMap k K).injective p
  have hB' : IsPBasis (⊥ : Subfield K) p B :=
    (isPBasis_congr (pSubring_eq_frobenius_range.trans (pSubring_bot p).symm) B).1 hB
  have hT : (pthPowers (UniformSpace.Completion K) p).toSubring =
      (frobenius (UniformSpace.Completion K) p).range := by
    ext x
    rw [Subfield.mem_toSubring, RingHom.mem_range, ← SetLike.mem_coe, coe_pthPowers_eq_range]
    rfl
  refine (linearIndependent_subring_congr hT _).trans ((isPIndependent_image_iff B).symm.trans ?_)
  exact ⟨preservesPIndep_of_isPBasis hB', fun h => IsPIndependent.image_of_preservesPIndep h hB'.1⟩

end ValuedCompletion

end Singularity.Monomialization
