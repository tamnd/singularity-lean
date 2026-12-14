/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3CompletionDegree

/-!
# The `p`-degree of a dense purely inseparable step

This file is part of the Lean work on Target T5 (milestone S13, issue #678). It proves the count of `p`-degrees of Volume 9, Section 9.72 of the handbook, Part A, on the dense purely inseparable step of Question 3.45.16.

The valuations take values in `ℝ≥0`, as in `Singularity/Valuation/T3CompletionDegree.lean`. A valued field of rank one is a field `G` with an instance `Valued G ℝ≥0` whose valuation is not trivial. The completion is `UniformSpace.Completion G`, the field `G^p` is `Singularity.pthPowers G p`, and the `p`-degree `[G : G^p]` is `T3CompletionDegree.pDegree G p`.

## Main results

* `Singularity.T5DensePurelyInseparable.pDegree_completion_le`: Proposition 9.72.2, part 1. Let `G` be a valued field of rank one and characteristic `p` with `[G : G^p] = p ^ n`. Let `E` be a dense subfield with `G^p ⊆ E` and `[G : E] = p`. Then `[Ĝ : Ĝ^p] ≤ p ^ (n - 1)`. The field `E` is an intermediate field of `G / G^p`.
* `Singularity.T5DensePurelyInseparable.pthPowers_le_of_eq_top` and `Singularity.T5DensePurelyInseparable.finrank_eq_of_eq_top`: Lemma 9.72.1, part 1, in the part that Proposition 9.72.2 uses. If `G = E(z)` with `z ^ p ∈ E` and `z ∉ E`, then `G^p ⊆ E` and `[G : E] = p`.
* `Singularity.T5DensePurelyInseparable.pDegree_completion_le_of_denseStep` and `Singularity.T5DensePurelyInseparable.pDegree_completion_lt_of_denseStep`: Proposition 9.72.2, part 1, for the base `E` of a dense step `(E, z, G)`. Then `[Ĝ : Ĝ^p] ≤ p ^ (n - 1) < [G : G^p]`.
* `Singularity.T5DensePurelyInseparable.mem_of_pDegree_completion_eq`: a field `G` with `[Ĝ : Ĝ^p] = [G : G^p]` finite is not a dense top. This is the step of Proposition 9.72.3, part 2, that Corollary 9.72.4 uses.

## The proof

From `[G : G^p] = p ^ n` and `[G : E] = p`, the tower law gives `[E : G^p] = p ^ (n - 1)`. Let `b` be a basis of `E` over `G^p`. The span of `b` over `Ĝ^p` in `Ĝ` has finite dimension over the complete field `Ĝ^p`, so it is closed in `Ĝ` (`T3CompletionDegree.isClosed_submodule`). It contains `E`, because `G^p` maps into `Ĝ^p`, and `E` is dense in `Ĝ`. So the span is `Ĝ`, and `[Ĝ : Ĝ^p] ≤ p ^ (n - 1)`.

For a dense step, the set of `y ∈ G` with `y ^ p ∈ E` is a subfield of `G` in characteristic `p`. It contains `E` and `z`, so it is `G`. So `G^p ⊆ E`. The polynomial `X ^ p - z ^ p` over `E` is irreducible, because `z ^ p` is not a `p`-th power in `E`. It is the minimal polynomial of `z`, so `[G : E] = p`.

## The scope

* Proposition 9.72.2, parts 2 and 3, need a `p`-basis of `Ĝ` inside a `p`-basis of `G` and the density of `G^p(𝓑 \ {c})` in `G`. They are not proved.
* Lemma 9.72.1, parts 2 and 3, Propositions 9.72.3, 9.72.6, 9.72.7 and 9.72.8, Corollaries 9.72.4 and 9.72.5, Theorem 9.72.10 and the results of Part E are not proved. Corollary 9.72.4 is a statement on the chains of tools of Proposition 9.62.6. The file proves only the input `mem_of_pDegree_completion_eq` from Proposition 9.72.2.
* Question 3.45.16 is open. This file does not answer it, and it proves no case of M on (O).
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 9, Section 9.72: Lemma 9.72.1, part 1, Proposition 9.72.2, part 1, and Proposition 9.72.3, part 2.
* The handbook, Volume 9, Section 7.2: Lemma 7.2.2 and the quoted fact (F1).
-/

open scoped NNReal

namespace Singularity

namespace T5DensePurelyInseparable

open T3CompletionDegree Polynomial

section Count

variable {G : Type*} [Field G] {p : ℕ} [hp : Fact p.Prime]

/-- **The degree of the base over `G^p`.** Let `[G : G^p] = p ^ n` and let `E` be an intermediate field of `G / G^p` with `[G : E] = p`. Then `n ≥ 1` and `[E : G^p] = p ^ (n - 1)`. This is the first step of the proof of Proposition 9.72.2, part 1 (Volume 9 of the handbook). -/
theorem finrank_base (E : IntermediateField (pthPowers G p) G) {n : ℕ}
    (hn : pDegree G p = p ^ n) (hE : Module.finrank E G = p) :
    1 ≤ n ∧ Module.finrank (pthPowers G p) E = p ^ (n - 1) := by
  have h := Module.finrank_mul_finrank (pthPowers G p) E G
  have hn' : Module.finrank (pthPowers G p) G = p ^ n := hn
  rw [hE, hn'] at h
  have hp1 : 1 < p := hp.out.one_lt
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h0
    · rw [pow_zero] at h
      have := Nat.dvd_one.mp (Dvd.intro_left _ h)
      omega
    · exact h0
  refine ⟨hn1, ?_⟩
  have hpow : p ^ n = p ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn1]
  rw [hpow] at h
  exact Nat.eq_of_mul_eq_mul_right hp.out.pos h

variable [Valued G ℝ≥0] [(Valued.v : Valuation G ℝ≥0).IsNontrivial] [CharP G p]

/-- **Proposition 9.72.2, part 1** (Volume 9 of the handbook). Let `G` be a valued field of rank one and characteristic `p` with `[G : G^p] = p ^ n`. Let `E` be a dense subfield of `G` with `G^p ⊆ E` and `[G : E] = p`. Then `[Ĝ : Ĝ^p] ≤ p ^ (n - 1)`. The condition `G^p ⊆ E` is in the type: `E` is an intermediate field of `G / G^p`. -/
theorem pDegree_completion_le (E : IntermediateField (pthPowers G p) G)
    (hE : Dense (E : Set G)) {n : ℕ} (hn : pDegree G p = p ^ n)
    (hGE : Module.finrank E G = p) :
    pDegree (UniformSpace.Completion G) p ≤ p ^ (n - 1) := by
  classical
  obtain ⟨-, hr⟩ := finrank_base E hn hGE
  have : Module.Finite (pthPowers G p) E :=
    Module.finite_of_finrank_pos (hr ▸ pow_pos hp.out.pos _)
  set b := Module.finBasis (pthPowers G p) E
  set f : E →+* UniformSpace.Completion G :=
    UniformSpace.Completion.coeRingHom.comp (algebraMap E G) with hf_def
  have hf : DenseRange f :=
    UniformSpace.Completion.denseRange_coe.comp hE.denseRange_val
      (UniformSpace.Completion.continuous_coe G)
  set V := Submodule.span (pthPowers (UniformSpace.Completion G) p) (Set.range (f ∘ b)) with hV
  have : FiniteDimensional (pthPowers (UniformSpace.Completion G) p) V :=
    FiniteDimensional.span_of_finite _ (Set.finite_range _)
  have hclosed : IsClosed (V : Set (UniformSpace.Completion G)) := isClosed_submodule V
  have hrange : Set.range f ⊆ V := by
    rintro _ ⟨e, rfl⟩
    have he : e ∈ Submodule.span (pthPowers G p) (Set.range b) := b.span_eq ▸ Submodule.mem_top
    induction he using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => rw [map_zero]; exact V.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact V.add_mem hx hy
    | smul a x _ hx =>
      have h : f (a • x) = (⟨UniformSpace.Completion.coeRingHom (a : G),
          map_mem_pthPowers _ a.2⟩ : pthPowers (UniformSpace.Completion G) p) • f x := by
        show UniformSpace.Completion.coeRingHom ((a : G) * (x : G)) =
          UniformSpace.Completion.coeRingHom (a : G) * UniformSpace.Completion.coeRingHom (x : G)
        rw [map_mul]
      rw [h]
      exact V.smul_mem _ hx
  have htop : V = ⊤ := by
    have huniv : (Set.univ : Set (UniformSpace.Completion G)) ⊆ V := by
      rw [← hf.closure_range]
      exact closure_minimal hrange hclosed
    exact eq_top_iff.mpr fun x _ => huniv (Set.mem_univ x)
  unfold pDegree
  have h := finrank_range_le_card (R := pthPowers (UniformSpace.Completion G) p) (f ∘ b)
  rw [Set.finrank, ← hV, htop, finrank_top, Fintype.card_fin, hr] at h
  exact h

end Count

section Step

variable {G : Type*} [Field G] {p : ℕ} [hp : Fact p.Prime] [CharP G p]

/-- **The field of the elements with a `p`-th power in `E`.** In characteristic `p`, the set of the `y ∈ G` with `y ^ p ∈ E` is a subfield of `G`. -/
def rootSubfield (E : Subfield G) : Subfield G where
  carrier := {y | y ^ p ∈ E}
  mul_mem' {x y} hx hy := by
    show (x * y) ^ p ∈ E
    rw [mul_pow]
    exact E.mul_mem hx hy
  one_mem' := by
    show (1 : G) ^ p ∈ E
    rw [one_pow]
    exact E.one_mem
  add_mem' {x y} hx hy := by
    show (x + y) ^ p ∈ E
    rw [add_pow_char]
    exact E.add_mem hx hy
  zero_mem' := by
    show (0 : G) ^ p ∈ E
    rw [zero_pow hp.out.ne_zero]
    exact E.zero_mem
  neg_mem' {x} hx := by
    show (-x) ^ p ∈ E
    rw [neg_pow]
    exact E.mul_mem (E.pow_mem (E.neg_mem E.one_mem) p) hx
  inv_mem' x hx := by
    show x⁻¹ ^ p ∈ E
    rw [inv_pow]
    exact E.inv_mem hx

/-- **Lemma 9.72.1, part 1: `G^p ⊆ E`** (Volume 9 of the handbook). Let `G = E(z)` with `z ^ p ∈ E`. Then each `p`-th power of `G` lies in `E`, so `G^p ⊆ E`. -/
theorem pthPowers_le_of_eq_top (E : Subfield G) (z : G)
    (hG : Subfield.closure (insert z (E : Set G)) = ⊤) (hz : z ^ p ∈ E) :
    pthPowers G p ≤ E := by
  have hle : Subfield.closure (insert z (E : Set G)) ≤ rootSubfield (p := p) E := by
    refine Subfield.closure_le.mpr ?_
    rintro y (rfl | hy)
    · exact hz
    · exact E.pow_mem hy p
  rw [hG] at hle
  intro y hy
  rw [← SetLike.mem_coe, coe_pthPowers_eq_range] at hy
  obtain ⟨x, rfl⟩ := hy
  exact hle (Subfield.mem_top x)

/-- **Lemma 9.72.1, part 1: `[G : E] = p`** (Volume 9 of the handbook). Let `G = E(z)` with `z ^ p ∈ E` and `z ∉ E`. Then `[G : E] = p`. The field `E` is given as an intermediate field `L` over some field `K` with `L = E` as subfields. -/
theorem finrank_eq_of_eq_top {K : Type*} [Field K] [Algebra K G] (E : Subfield G) (z : G)
    (hG : Subfield.closure (insert z (E : Set G)) = ⊤) (hz : z ^ p ∈ E) (hzE : z ∉ E)
    (L : IntermediateField K G) (hL : L.toSubfield = E) :
    Module.finrank L G = p := by
  have htop : IntermediateField.adjoin L {z} = ⊤ := by
    refine eq_top_iff.mpr fun y _ => ?_
    have hy : y ∈ (IntermediateField.adjoin L {z}).toSubfield := by
      rw [IntermediateField.adjoin_toSubfield, Set.union_singleton]
      have hr : Set.range (algebraMap L G) = (E : Set G) := by
        rw [← hL]
        exact Subtype.range_coe
      rw [hr, hG]
      exact Subfield.mem_top y
    exact hy
  let a : L := ⟨z ^ p, show z ^ p ∈ L.toSubfield from hL ▸ hz⟩
  have ha : ∀ c : L, c ^ p ≠ a := by
    intro c hc
    have hc' : (c : G) ^ p = z ^ p := congrArg Subtype.val hc
    have hcz : (c : G) = z := frobenius_inj G p hc'
    apply hzE
    rw [← hcz, ← hL]
    exact c.2
  have hirr : Irreducible (X ^ p - C a) := X_pow_sub_C_irreducible_of_prime hp.out ha
  have hmonic : (X ^ p - C a).Monic := monic_X_pow_sub_C a hp.out.ne_zero
  have haev : aeval z (X ^ p - C a) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  have hmin : minpoly L z = X ^ p - C a := (minpoly.eq_of_irreducible_of_monic hirr haev hmonic).symm
  have hint : IsIntegral L z := ⟨_, hmonic, by rw [← aeval_def]; exact haev⟩
  rw [← IntermediateField.finrank_top', ← htop, IntermediateField.adjoin.finrank hint, hmin,
    natDegree_X_pow_sub_C]

variable [Valued G ℝ≥0] [(Valued.v : Valuation G ℝ≥0).IsNontrivial]

/-- **Proposition 9.72.2, part 1, for a dense step** (Volume 9 of the handbook). Let `(E, z, G)` be a dense step: `G` is a valued field of rank one and characteristic `p`, `E` is a dense subfield, `G = E(z)`, `z ^ p ∈ E` and `z ∉ E`. If `[G : G^p] = p ^ n`, then `[Ĝ : Ĝ^p] ≤ p ^ (n - 1)`. -/
theorem pDegree_completion_le_of_denseStep (E : Subfield G) (hE : Dense (E : Set G)) (z : G)
    (hG : Subfield.closure (insert z (E : Set G)) = ⊤) (hz : z ^ p ∈ E) (hzE : z ∉ E) {n : ℕ}
    (hn : pDegree G p = p ^ n) :
    1 ≤ n ∧ pDegree (UniformSpace.Completion G) p ≤ p ^ (n - 1) := by
  have hle := pthPowers_le_of_eq_top E z hG hz
  let L : IntermediateField (pthPowers G p) G := E.toIntermediateField fun x => hle x.2
  have hGE : Module.finrank L G = p := finrank_eq_of_eq_top E z hG hz hzE L rfl
  exact ⟨(finrank_base L hn hGE).1, pDegree_completion_le L hE hn hGE⟩

/-- **A dense top has a deficient `p`-degree** (Volume 9 of the handbook, Proposition 9.72.2, parts 1 and 3, from left to right). If `(E, z, G)` is a dense step and `[G : G^p] = p ^ n`, then `[Ĝ : Ĝ^p] < [G : G^p]`. -/
theorem pDegree_completion_lt_of_denseStep (E : Subfield G) (hE : Dense (E : Set G)) (z : G)
    (hG : Subfield.closure (insert z (E : Set G)) = ⊤) (hz : z ^ p ∈ E) (hzE : z ∉ E) {n : ℕ}
    (hn : pDegree G p = p ^ n) :
    pDegree (UniformSpace.Completion G) p < pDegree G p := by
  obtain ⟨hn1, h⟩ := pDegree_completion_le_of_denseStep E hE z hG hz hzE hn
  rw [hn]
  exact h.trans_lt (Nat.pow_lt_pow_right hp.out.one_lt (by omega))

/-- **At full `p`-degree there is no dense top** (Volume 9 of the handbook, the step of Proposition 9.72.3, part 2, that Corollary 9.72.4 uses). Let `[G : G^p] = p ^ n` and `[Ĝ : Ĝ^p] = [G : G^p]`. Let `E` be a dense subfield of `G` and let `z ∈ G` with `G = E(z)` and `z ^ p ∈ E`. Then `z ∈ E`. So `G` is not the top of a dense step. -/
theorem mem_of_pDegree_completion_eq {n : ℕ} (hn : pDegree G p = p ^ n)
    (hfull : pDegree (UniformSpace.Completion G) p = pDegree G p) (E : Subfield G)
    (hE : Dense (E : Set G)) (z : G) (hG : Subfield.closure (insert z (E : Set G)) = ⊤)
    (hz : z ^ p ∈ E) : z ∈ E := by
  by_contra hzE
  have h := pDegree_completion_lt_of_denseStep E hE z hG hz hzE hn
  omega

end Step

end T5DensePurelyInseparable

end Singularity
