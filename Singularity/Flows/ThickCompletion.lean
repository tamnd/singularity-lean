/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.LinearDisjoint
import Singularity.Flows.Bridge
import Singularity.Monomialization.Main.FFinite
import Singularity.Monomialization.PBasis.Degree
import Singularity.Monomialization.PBasis.MacLane
import Singularity.Monomialization.Thick.Completion

/-!
# Thickness and the completion

Proposition 18.4.4 of Volume 10 of the handbook, with the forms (iv) to (vii) about the completion. Let `K` be a field of characteristic `p` with a nontrivial rank one absolute value, given as a valued field structure `Valued K ℝ≥0`, and let `K̂` be the completion of `K`. Let `B` be a finite `p`-basis of `K` over a perfect subfield `k`, for instance `𝔽_p`, so that `B` is a `p`-basis of `K`, and write `g = ∑_α c_α B^α` with `c_α ∈ k K^p = K^p`. The following are equivalent:

1. the absolute value is thick: every additive derivation of `K` is bounded;
2. the partial derivatives `∂_b`, `b ∈ B`, are bounded;
3. there is `C` with `|c_α B^α| ≤ C |g|` for all `g ∈ K` and all `α`;
4. `B` is `p`-independent in `K̂`;
5. `[K̂ : K̂^p] = [K : K^p]`;
6. `K` and `K̂^p` are linearly disjoint over `K^p`;
7. `K̂/K` is separable.

The last assertion of Proposition 18.4.4, `K̂ = K̂^p[B]` for every absolute value, is `Singularity.span_pMonomial_completion_eq_top`.

## Main definitions

* `Singularity.completionRange K p`: the image of `K` in `K̂`, as an intermediate field of `K̂` over `K^p`.
* `Singularity.completionPthPowers K p`: the field `K̂^p`, as an intermediate field of `K̂` over `K^p`.

## Main results

* `Singularity.linearIndependent_completion_of_le`: if `|c_i^p b_i| ≤ C |∑_j c_j^p b_j|` for all families `c` in `K`, then the `b_i` stay linearly independent over `K̂^p`.
* `Singularity.exists_le_of_linearIndependent_completion`: conversely, if the `b_i` are linearly independent over `K̂^p`, the coordinates over `K^p` are bounded.
* `Singularity.linearDisjoint_completion_iff`: `K` and `K̂^p` are linearly disjoint over `K^p` exactly when a basis of `K` over `K^p` stays linearly independent over `K̂^p`.
* `Singularity.span_pMonomial_completion_eq_top`: the last assertion, the monomials `B^α` span `K̂` over `K̂^p`.
* `Singularity.isAbsolutelyThick_tfae_completion`: Proposition 18.4.4.

## Choices

Form (iv) is `IsPIndependent` over the prime field of `K̂` for the image of `B`, which is Definition 3.2.1. Form (v) compares the degrees `Module.finrank`. Form (vi) is `IntermediateField.LinearDisjoint` for the intermediate fields `completionRange K p` and `completionPthPowers K p` of `K̂` over `K^p`. Form (vii) is `PreservesPIndep p K K̂`, the separability of Definition 3.2.2 in the form of Mac Lane's criterion. For a subfield of `Ω` over a perfect field, the same equivalences are Theorem 16.4.2 (`Singularity.Monomialization.isThickValuation_tfae`).

## Proof

The forms (i), (ii) and (iii) are equivalent by Proposition 17.6.2(a) (`Singularity.Monomialization.isAbsolutelyThick_tfae`). For (iii) implies (iv), a relation `∑_α e_α^p B^α = 0` over `K̂^p` with a nonzero term of largest value `M` is approximated by `∑_α c_α^p B^α` with `c_α ∈ K` close to `e_α`. That sum has value below `M / (C + 1)`, while its term of index the largest one has value `M`, against (iii). For (iv) implies (iii), the coordinates in a basis of a space of finite dimension over the complete field `K̂^p` are bounded (`Singularity.T3CompletionDegree.exists_valuation_coeff_le`). The monomials `B^α` span `K̂` over `K̂^p`, because their span is closed and contains the dense subfield `K` (`Singularity.T3CompletionDegree.span_image_eq_top`). So (iv) and (v) both say that their number `[K : K^p]` is the degree `[K̂ : K̂^p]`. The monomials are a basis of `K` over `K^p`, and (vi) says that this basis stays linearly independent over `K̂^p` (`IntermediateField.LinearDisjoint.of_basis_left`), which is (iv). Form (iv) is (vii) by Mac Lane's criterion for a `p`-basis (`Singularity.preservesPIndep_of_isPBasis`).
-/

namespace Singularity

open Module Singularity.Algebra
open scoped NNReal

section Definitions

variable (K : Type*) [Field K] [Valued K ℝ≥0] (p : ℕ)

/-- The image of `K` in its completion `K̂`, as an intermediate field of `K̂` over `K^p`. -/
noncomputable def completionRange : IntermediateField (pthPowers K p) (UniformSpace.Completion K) :=
  (IsScalarTower.toAlgHom (pthPowers K p) K (UniformSpace.Completion K)).fieldRange

/-- The field `K̂^p` of the `p`-th powers of the completion, as an intermediate field of `K̂` over `K^p`. -/
noncomputable def completionPthPowers :
    IntermediateField (pthPowers K p) (UniformSpace.Completion K) :=
  (pthPowers (UniformSpace.Completion K) p).toIntermediateField fun x =>
    T3CompletionDegree.map_mem_pthPowers UniformSpace.Completion.coeRingHom x.2

end Definitions

variable {K : Type*} [Field K] [Valued K ℝ≥0] [(Valued.v : Valuation K ℝ≥0).IsNontrivial]
  {p : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- Proposition 18.4.4, (iii) implies (iv), for any finite family: if the nonzero `b_i ∈ K` satisfy `|c_i^p b_i| ≤ C |∑_j c_j^p b_j|` for all families `c` in `K` and all `i`, then they are linearly independent over `K̂^p`. -/
theorem linearIndependent_completion_of_le {ι : Type*} [Fintype ι] {b : ι → K}
    (hb0 : ∀ i, b i ≠ 0) {C : ℝ≥0}
    (hC : ∀ (c : ι → K) (i : ι), Valued.v (c i ^ p * b i) ≤ C * Valued.v (∑ j, c j ^ p * b j)) :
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
    let := T3CompletionDegree.rankOne (Valued.v : Valuation (UniformSpace.Completion K) ℝ≥0)
    let := Valued.toNormedField (UniformSpace.Completion K) ℝ≥0
    obtain ⟨z, hz⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt y
      (show (0 : ℝ) < γ by exact_mod_cast hγ)
    rw [dist_eq_norm, T3CompletionDegree.norm_eq] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hge : ∀ i, ∃ e, e ^ p = (g i : UniformSpace.Completion K) := fun i => by
    have h := (g i).2
    rwa [← SetLike.mem_coe, T3CompletionDegree.coe_pthPowers_eq_range] at h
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
    have hC1 : 0 < C + 1 := add_pos_of_nonneg_of_pos zero_le one_pos
    set ε := min M (M / (C + 1)) with hε
    have hε0 : 0 < ε := lt_min hM0 (div_pos hM0 hC1)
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
    have h3 : M ≤ C * ε := by
      rw [← hβeq, hv]
      refine (hC c β).trans ?_
      rw [← hv]
      gcongr
    have h4 : C * ε < M := by
      calc C * ε ≤ C * (M / (C + 1)) := by
            gcongr
            exact min_le_right _ _
        _ < M := by
            rw [mul_div_assoc', div_lt_iff₀ hC1, mul_add, mul_one, mul_comm]
            exact lt_add_of_pos_right _ hM0
    exact lt_irrefl _ (h3.trans_lt h4)
  intro i
  have h := hterm i
  rw [mul_eq_zero, or_iff_left ((Valuation.ne_zero_iff _).1 (hx0 i)),
    pow_eq_zero_iff hp.out.ne_zero] at h
  exact Subtype.ext (by rw [← he i, h, zero_pow hp.out.ne_zero]; rfl)

/-- Proposition 18.4.4, (iv) implies (iii), for any finite family: if the `b_i ∈ K` are linearly independent over `K̂^p`, then there is `C` with `|n_i| ≤ C |∑_j n_j b_j|` for all families `n` in `K^p` and all `i`. -/
theorem exists_le_of_linearIndependent_completion {ι : Type*} [Fintype ι] {b : ι → K}
    (h : LinearIndependent (pthPowers (UniformSpace.Completion K) p)
      fun i => (b i : UniformSpace.Completion K)) :
    ∃ C : ℝ≥0, ∀ n : ι → K, (∀ i, n i ∈ pthPowers K p) → ∀ i,
      Valued.v (n i) ≤ C * Valued.v (∑ j, n j * b j) := by
  obtain ⟨C, hC⟩ := T3CompletionDegree.exists_valuation_coeff_le h
  refine ⟨C, fun n hn i => ?_⟩
  have h1 := hC (fun j => (n j : UniformSpace.Completion K))
    (fun j => T3CompletionDegree.map_mem_pthPowers UniformSpace.Completion.coeRingHom (hn j)) i
  have hs : ((∑ j, n j * b j : K) : UniformSpace.Completion K) =
      ∑ j, (n j : UniformSpace.Completion K) * (b j : UniformSpace.Completion K) := by
    rw [show ((∑ j, n j * b j : K) : UniformSpace.Completion K) =
      UniformSpace.Completion.coeRingHom (∑ j, n j * b j) from rfl, map_sum]
    simp only [map_mul]
    rfl
  rwa [← hs, Valued.valuedCompletion_apply, Valued.valuedCompletion_apply] at h1

/-- Proposition 18.4.4, (vi) in the form of a basis: `K` and `K̂^p` are linearly disjoint over `K^p` exactly when a basis of `K` over `K^p` stays linearly independent over `K̂^p`. -/
theorem linearDisjoint_completion_iff {ι : Type*} (b : Basis ι (pthPowers K p) K) :
    (completionRange K p).LinearDisjoint (completionPthPowers K p) ↔
      LinearIndependent (pthPowers (UniformSpace.Completion K) p)
        fun i => (b i : UniformSpace.Completion K) := by
  let φ := IsScalarTower.toAlgHom (pthPowers K p) K (UniformSpace.Completion K)
  let a : Basis ι (pthPowers K p) (completionRange K p) :=
    b.map (AlgEquiv.ofInjectiveField φ).toLinearEquiv
  have ha : (completionRange K p).val ∘ a = fun i => (b i : UniformSpace.Completion K) := rfl
  constructor
  · intro H
    have h := H.linearIndependent_left a.linearIndependent
    rw [ha] at h
    exact h
  · intro h
    refine IntermediateField.LinearDisjoint.of_basis_left a ?_
    rw [ha]
    exact h

variable {k : Type*} [Field k] [Algebra k K] [CharP k p] [PerfectField k] [NeZero p]
  {B : Finset K} (hB : IsPBasis k p B)

include hB in
/-- Proposition 18.4.4, the last assertion: for a finite `p`-basis `B` of `K` over a perfect subfield `k`, the `p`-monomials `B^α` span `K̂` over `K̂^p`, that is `K̂ = K̂^p[B]`, so also `K̂ = K K̂^p`. -/
theorem span_pMonomial_completion_eq_top :
    Submodule.span (pthPowers (UniformSpace.Completion K) p)
      (Set.range fun α : B → Fin p => ((pMonomial B α : K) : UniformSpace.Completion K)) = ⊤ := by
  have hspan : Submodule.span (pthPowers K p) (Set.range (pMonomial (p := p) B)) = ⊤ :=
    eq_top_iff.2 ((span_subring_eq_top_congr (Monomialization.pSubring_eq_pthPowers (k := k)) _).1
      hB.2)
  rw [show (fun α : B → Fin p => ((pMonomial B α : K) : UniformSpace.Completion K)) =
    UniformSpace.Completion.coeRingHom ∘ pMonomial (p := p) B from rfl, Set.range_comp]
  exact T3CompletionDegree.span_image_eq_top _ UniformSpace.Completion.denseRange_coe
    (Set.finite_range _) hspan

/-- **Proposition 18.4.4** of Volume 10 (forms of thickness). Let `K` be a field of characteristic `p` with a nontrivial rank one absolute value, let `K̂` be its completion, and let `B` be a finite `p`-basis of `K` over a perfect subfield `k`, for instance `𝔽_p`. Write `g = ∑_α c_α B^α` with `c_α ∈ k K^p = K^p`. The following are equivalent: (i) the absolute value is thick; (ii) the partial derivatives `∂_b`, `b ∈ B`, are bounded; (iii) there is `C` with `|c_α B^α| ≤ C |g|` for all `g` and `α`; (iv) `B` is `p`-independent in `K̂`; (v) `[K̂ : K̂^p] = [K : K^p]`; (vi) `K` and `K̂^p` are linearly disjoint over `K^p`; (vii) `K̂/K` is separable. -/
theorem isAbsolutelyThick_tfae_completion [DecidableEq (UniformSpace.Completion K)] :
    List.TFAE [IsAbsolutelyThick (Valued.v : Valuation K ℝ≥0),
      ∀ b : B, ∃ C : ℝ≥0, ∀ g, Valued.v (pBasisPartial hB b g) ≤ C * Valued.v g,
      ∃ C : ℝ≥0, ∀ (g : K) (α : B → Fin p),
        Valued.v (((Module.Basis.mk hB.1 hB.2).repr g α : K) * pMonomial B α) ≤ C * Valued.v g,
      IsPIndependent (⊥ : Subfield (UniformSpace.Completion K)) p
        (B.image (algebraMap K (UniformSpace.Completion K))),
      finrank (pthPowers (UniformSpace.Completion K) p) (UniformSpace.Completion K) =
        finrank (pthPowers K p) K,
      (completionRange K p).LinearDisjoint (completionPthPowers K p),
      PreservesPIndep p K (UniformSpace.Completion K)] := by
  classical
  have hB' : IsPBasis (⊥ : Subfield K) p B :=
    (isPBasis_congr ((pSubring_eq_frobenius_range (k := k)).trans (pSubring_bot p).symm) B).1 hB
  have hk := Monomialization.pSubring_eq_pthPowers (k := k) (K := K) (p := p)
  let bas : Basis (B → Fin p) (pthPowers K p) K :=
    Basis.mk ((linearIndependent_subring_congr hk _).1 hB.1)
      ((span_subring_eq_top_congr hk _).1 hB.2)
  have hbas : ∀ α, bas α = pMonomial B α := fun α => Basis.mk_apply _ _ α
  have hT : (pthPowers (UniformSpace.Completion K) p).toSubring =
      (frobenius (UniformSpace.Completion K) p).range := by
    ext x
    rw [Subfield.mem_toSubring, RingHom.mem_range, ← SetLike.mem_coe,
      T3CompletionDegree.coe_pthPowers_eq_range]
    rfl
  have h4 : IsPIndependent (⊥ : Subfield (UniformSpace.Completion K)) p
        (B.image (algebraMap K (UniformSpace.Completion K))) ↔
      LinearIndependent (pthPowers (UniformSpace.Completion K) p)
        fun α : B → Fin p => ((pMonomial B α : K) : UniformSpace.Completion K) :=
    (isPIndependent_image_iff B).trans (linearIndependent_subring_congr hT _).symm
  have h34 : (∃ C : ℝ≥0, ∀ (g : K) (α : B → Fin p),
      Valued.v (((Module.Basis.mk hB.1 hB.2).repr g α : K) * pMonomial B α) ≤
        C * Valued.v g) →
      LinearIndependent (pthPowers (UniformSpace.Completion K) p)
        fun α : B → Fin p => ((pMonomial B α : K) : UniformSpace.Completion K) := by
    rintro ⟨C, hC⟩
    refine linearIndependent_completion_of_le (fun α => hB.1.ne_zero α) (C := C) fun c α => ?_
    have h := hC (∑ β, c β ^ p * pMonomial B β) α
    rwa [Monomialization.pBasis_repr_sum_pow hB c α] at h
  have h43 : LinearIndependent (pthPowers (UniformSpace.Completion K) p)
        (fun α : B → Fin p => ((pMonomial B α : K) : UniformSpace.Completion K)) →
      ∃ C : ℝ≥0, ∀ (g : K) (α : B → Fin p),
        Valued.v (((Module.Basis.mk hB.1 hB.2).repr g α : K) * pMonomial B α) ≤
          C * Valued.v g := by
    intro h
    obtain ⟨C, hC⟩ := exists_le_of_linearIndependent_completion h
    set X := Finset.univ.sup fun α : B → Fin p => Valued.v (pMonomial B α) with hX
    refine ⟨C * X, fun g α => ?_⟩
    have hmem : ∀ β, ((Module.Basis.mk hB.1 hB.2).repr g β : K) ∈ pthPowers K p := fun β => by
      have h : ((Module.Basis.mk hB.1 hB.2).repr g β : K) ∈ pSubring (K := K) k p :=
        ((Module.Basis.mk hB.1 hB.2).repr g β).2
      rw [pSubring_eq_frobenius_range (k := k)] at h
      obtain ⟨d, hd⟩ := h
      rw [← hd, frobenius_def]
      exact pow_mem_pthPowers p d
    have h1 := hC (fun β => ((Module.Basis.mk hB.1 hB.2).repr g β : K)) hmem α
    rw [sum_pBasis_repr hB g] at h1
    rw [Valuation.map_mul]
    calc Valued.v ((Module.Basis.mk hB.1 hB.2).repr g α : K) * Valued.v (pMonomial B α)
        ≤ C * Valued.v g * X :=
          mul_le_mul' h1 (Finset.le_sup (f := fun α : B → Fin p => Valued.v (pMonomial B α))
            (Finset.mem_univ α))
      _ = C * X * Valued.v g := by ring
  have h45 : LinearIndependent (pthPowers (UniformSpace.Completion K) p)
        (fun α : B → Fin p => ((pMonomial B α : K) : UniformSpace.Completion K)) ↔
      finrank (pthPowers (UniformSpace.Completion K) p) (UniformSpace.Completion K) =
        finrank (pthPowers K p) K := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
      span_pMonomial_completion_eq_top hB, finrank_top, finrank_eq_card_basis bas, eq_comm]
  have h46 : LinearIndependent (pthPowers (UniformSpace.Completion K) p)
        (fun α : B → Fin p => ((pMonomial B α : K) : UniformSpace.Completion K)) ↔
      (completionRange K p).LinearDisjoint (completionPthPowers K p) := by
    rw [linearDisjoint_completion_iff bas]
    simp only [hbas]
  have h47 : IsPIndependent (⊥ : Subfield (UniformSpace.Completion K)) p
        (B.image (algebraMap K (UniformSpace.Completion K))) ↔
      PreservesPIndep p K (UniformSpace.Completion K) :=
    ⟨preservesPIndep_of_isPBasis hB', fun h => IsPIndependent.image_of_preservesPIndep h hB'.1⟩
  have h13 := Monomialization.isAbsolutelyThick_tfae hB (Valued.v : Valuation K ℝ≥0)
  tfae_have 1 ↔ 2 := h13.out 0 1
  tfae_have 1 ↔ 3 := h13.out 0 2
  tfae_have 3 → 4 := fun h => h4.2 (h34 h)
  tfae_have 4 → 3 := fun h => h43 (h4.1 h)
  tfae_have 4 ↔ 5 := h4.trans h45
  tfae_have 4 ↔ 6 := h4.trans h46
  tfae_have 4 ↔ 7 := h47
  tfae_finish

end Singularity
