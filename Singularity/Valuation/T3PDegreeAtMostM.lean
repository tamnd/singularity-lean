/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3CompletionPBasis

/-!
# The `p`-degree in the completed perfect closure

This file is part of the Lean work on Target T3 (milestone S11, issue #673), step B5 of the proof tree, the case `d ≤ m`. It proves Lemma 7.2.8 (Lemma 6.8.5) and Theorem 7.2.9 (Theorem 6.8.6) of Volume 9 of the handbook. Let `M` be a complete valued field of rank one and characteristic `p` with a finite `p`-degree, and let `P` be the completion of the perfect closure of `M`. Then each complete field `N` with `M ⊆ N ⊆ P` has `[N : N^p] ≤ [M : M^p]`.

The fields are subfields of one complete valued field `Ω` with values in `ℝ≥0`. In the handbook `Ω` is the field `P`. The perfect closure of `M` in `Ω` is the set `rootSet M p` of the `x` with `x ^ p ^ n ∈ M` for some `n`. The condition `N ⊆ P` is `N ⊆ closure (rootSet M p)`. A subfield gets the valuation and the topology of `Ω` (`subfieldValued`).

## Main results

* `Singularity.T3PDegreeAtMostM.subfieldValued`: the valued structure of a subfield of `Ω`, with the topology of a subspace.
* `Singularity.T3PDegreeAtMostM.not_linearIndependent_of_mem_closure`: Lemma 7.2.8 (Lemma 6.8.5). Let `M ⊆ N` be closed subfields, and let `w` be a finite family in `N` with `w i₀ = 1` such that each `c ∈ M` is `∑ m_i ^ p w_i` with `m_i ∈ M`. If some `u ∈ N` is not in `M` but is in the closure of the perfect closure of `M`, then `w` is not linearly independent over `N^p`.
* `Singularity.T3PDegreeAtMostM.pDegree_adjoinClosure_le`: the step of the proof of Theorem 7.2.9. Let `L` be closed with a finite `p`-degree, and let `u ∉ L` be in the closure of the perfect closure of `L`. Then the closure of `L(u)` has a `p`-degree at most `[L : L^p]`.
* `Singularity.T3PDegreeAtMostM.finiteDimensional_and_pDegree_le`: Theorem 7.2.9 (Theorem 6.8.6). Let `M ⊆ N` be closed subfields, let `M` have a finite `p`-degree, and let `N` be in the closure of the perfect closure of `M`. Then `N` has a finite `p`-degree, and `[N : N^p] ≤ [M : M^p]`.

## The proof

For Lemma 7.2.8, assume that `w` is linearly independent over `N^p`. Lemma 7.2.7 (`Singularity.T3CompletionDegree.exists_valuation_sub_pow_le`) gives `C`. For each `c ∈ M` and `y ∈ N` there is `m ∈ M` with `v (y - m) ^ p ≤ C' v (y ^ p - c)`, where `C' = C + 1`. By induction on `n`, for each `c ∈ M` there is `m ∈ M` with `v (u - m) ^ (p ^ n) ≤ C' ^ (p ^ n - 1) v (u ^ (p ^ n) - c)`. Let `a ^ (p ^ n) ∈ M` with `v (u - a)` small, and take `c = a ^ (p ^ n)`. Then `v (u - m) ≤ C' v (u - a)`. So `u` is in the closure of `M`, which is `M`. This is false. This proof is the proof of the handbook in a multiplicative form. It does not use the distances `D_n` and it does not need the roots of the elements of `M`. It does not need that `u` is outside each `M^{1/p^n}`. It needs only `u ∉ M`.

For Theorem 7.2.9, the handbook takes a maximal element of a family of fields with Zorn's lemma. Here the proof adds the elements one at a time. Let `L` be closed with a `p`-basis `b`, and let `u ∉ L`. Let `L'` be the closure of `L(u)`. By Lemma 7.2.8, `b` is not `p`-independent in `L'`. The span of the `p`-monomials of `b ∪ {u}` over `L'^p` is a field. It is closed, because it has a finite dimension (`Singularity.T3CompletionDegree.isClosed_submodule`). It contains `L` and `u`, so it is `L'`. A subset `C` of `b ∪ {u}` is a `p`-basis of `L'`. If `C` had more elements than `b`, then `C = b ∪ {u}` and `b` would be `p`-independent in `L'`. So `[L' : L'^p] ≤ p ^ |b| = [L : L^p]`. By induction, each finite subset of `N` is in a closed field `L` with `M ⊆ L ⊆ N` and `[L : L^p] ≤ [M : M^p]`. A family in `N` that is linearly independent over `N^p` is linearly independent over `L^p` in such an `L`. So it has at most `[M : M^p]` elements.

## The scope

* The handbook states Lemma 7.2.8 for `u` in the completion `P` of the perfect closure, outside each `M^{1/p^n}`. Here `u` is in the closure of the perfect closure of `M` in `Ω`, and `u ∉ M`. This is a stronger statement. The family `w` is the family of the `p`-monomials `b^α` in the handbook.
* The fields are subfields of a complete field `Ω`, and they are closed in `Ω`. A complete field `N` with `M ⊆ N ⊆ P` of the handbook is such a subfield for `Ω = P`.
* Theorem 7.3.12 (Theorem 6.8.3), Lemma 7.2.10 (Lemma 6.8.7), Proposition 7.2.11 (Proposition 6.8.8, the theorem of Ax, Sen and Tate), Theorem 7.2.12 (Theorem 6.8.9) and Corollary 7.2.13 (Corollary 6.8.10) are not proved here.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.2: Lemma 7.2.7 (Lemma 6.8.4), Lemma 7.2.8 (Lemma 6.8.5) and Theorem 7.2.9 (Theorem 6.8.6).
* The handbook, Volume 9, Section 6.8: the case `d ≤ m`.
* The handbook, Volume 1, Definition 6.2.1 and Lemma 6.2.2 (the `p`-bases).
-/

open scoped NNReal Topology

open Module Singularity.Algebra Singularity.T3CompletionDegree

namespace Singularity

namespace T3PDegreeAtMostM

section PBasis

variable {p : ℕ} [hp : Fact p.Prime]

/-- **A subset of a `p`-independent set is `p`-independent.** Volume 1, Lemma 6.2.2 of the handbook, for the prime field. -/
theorem isPIndependent_of_subset {K : Type*} [Field K] [CharP K p] {B T : Finset K}
    (hB : IsPIndependent (⊥ : Subfield K) p B) (hTB : T ⊆ B) :
    IsPIndependent (⊥ : Subfield K) p T := by
  classical
  rw [isPIndependent_iff] at hB ⊢
  intro t ht hmem
  exact hB t (hTB ht) (IntermediateField.adjoin.mono _ _ _
    (Finset.coe_subset.mpr (Finset.erase_subset_erase t hTB)) hmem)

omit hp in
/-- **The `p`-monomials of an image.** Let `f : K →+* K'` and let `B` be a finite set in `K`. If the `p`-monomials of `f B` are linearly independent over a ring `R`, then so are the images under `f` of the `p`-monomials of `B`. -/
theorem linearIndependent_map_pMonomial {K K' R : Type*} [Field K] [Field K'] [Semiring R]
    [Module R K'] [DecidableEq K'] (f : K →+* K') (B : Finset K)
    (h : LinearIndependent R (pMonomial (p := p) (B.image f))) :
    LinearIndependent R fun α => f (pMonomial (p := p) B α) := by
  let e : B ≃ B.image f := Equiv.ofBijective (fun x => ⟨f x, Finset.mem_image_of_mem f x.2⟩)
    ⟨fun x y hxy => Subtype.ext (f.injective (congrArg Subtype.val hxy)), fun y => by
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  let E : (B → Fin p) → (B.image f → Fin p) := fun α => α ∘ e.symm
  have hE : Function.Injective E := fun α β hαβ => by
    funext x
    have h1 := congrFun hαβ (e x)
    simpa [E] using h1
  have heq : (fun α => f (pMonomial (p := p) B α)) = pMonomial (p := p) (B.image f) ∘ E := by
    funext α
    simp only [Function.comp_apply, pMonomial, map_prod, map_pow, E]
    exact Fintype.prod_equiv e _ _ fun x => by simp [e]; rfl
  rw [heq]
  exact h.comp E hE

end PBasis

section Subfield

variable {Ω : Type*} [Field Ω]

/-- **Linear independence goes down to a smaller field.** Let `L ⊆ N` be subfields of `Ω`, and let `g` be a family in `L`. If `g` is linearly independent over `N^p` in `N`, then it is linearly independent over `L^p` in `L`, since `L^p ⊆ N^p`. -/
theorem linearIndependent_of_inclusion {p : ℕ} {L N : Subfield Ω} (h : L ≤ N) {ι : Type*}
    {g : ι → L} (hg : LinearIndependent (pthPowers N p) fun i => Subfield.inclusion h (g i)) :
    LinearIndependent (pthPowers L p) g := by
  rw [linearIndependent_iff'] at hg ⊢
  intro t c hsum i hi
  have h1 := hg t (fun j => ⟨Subfield.inclusion h (c j), map_mem_pthPowers _ (c j).2⟩) ?_ i hi
  · apply Subtype.ext
    apply Subtype.ext
    have h2 := congrArg (fun x : pthPowers N p => ((x : N) : Ω)) h1
    exact h2
  · have h2 := congrArg (fun x : L => (x : Ω)) hsum
    apply Subtype.ext
    simp at h2 ⊢
    exact h2

/-- **The perfect closure of `M` in `Ω`.** The set of the `x ∈ Ω` with `x ^ p ^ n ∈ M` for some `n`. In the handbook it is the field `M^{1/p^∞}`. -/
def rootSet (M : Subfield Ω) (p : ℕ) : Set Ω :=
  {x | ∃ n : ℕ, x ^ p ^ n ∈ M}

theorem rootSet_mono {p : ℕ} {M L : Subfield Ω} (h : M ≤ L) : rootSet M p ⊆ rootSet L p :=
  fun _ ⟨n, hn⟩ => ⟨n, h hn⟩

variable [Valued Ω ℝ≥0]

/-- **The closure of `L(u)`.** For a subfield `L` of `Ω` and `u ∈ Ω`, the closure in `Ω` of the field that `L` and `u` generate. -/
noncomputable def adjoinClosure (L : Subfield Ω) (u : Ω) : Subfield Ω :=
  (Subfield.closure (insert u (L : Set Ω))).topologicalClosure

theorem le_adjoinClosure (L : Subfield Ω) (u : Ω) : L ≤ adjoinClosure L u := fun _ hx =>
  Subfield.le_topologicalClosure _ (Subfield.subset_closure (Set.mem_insert_of_mem u hx))

theorem mem_adjoinClosure (L : Subfield Ω) (u : Ω) : u ∈ adjoinClosure L u :=
  Subfield.le_topologicalClosure _ (Subfield.subset_closure (Set.mem_insert u _))

theorem isClosed_adjoinClosure (L : Subfield Ω) (u : Ω) :
    IsClosed (adjoinClosure L u : Set Ω) :=
  Subfield.isClosed_topologicalClosure _

theorem adjoinClosure_le {L N : Subfield Ω} {u : Ω} (hLN : L ≤ N) (huN : u ∈ N)
    (hN : IsClosed (N : Set Ω)) : adjoinClosure L u ≤ N :=
  Subfield.topologicalClosure_minimal _ (Subfield.closure_le.mpr (Set.insert_subset huN hLN)) hN

variable [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]

/-- **The closure in terms of the valuation.** A point `x` is in the closure of a set `s` if and only if for each `ε > 0` some `y ∈ s` has `v (x - y) < ε`. -/
theorem mem_closure_iff_valuation {s : Set Ω} {x : Ω} :
    x ∈ closure s ↔ ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ s, Valued.v (x - y) < ε := by
  let := rankOne (Valued.v : Valuation Ω ℝ≥0)
  let := Valued.toNormedField Ω ℝ≥0
  refine Metric.mem_closure_iff.trans ⟨fun h ε hε => ?_, fun h ε hε => ?_⟩
  · obtain ⟨y, hy, hd⟩ := h ε (by exact_mod_cast hε)
    refine ⟨y, hy, ?_⟩
    rw [dist_eq_norm, norm_eq] at hd
    exact_mod_cast hd
  · obtain ⟨y, hy, hd⟩ := h ⟨ε, hε.le⟩ hε
    refine ⟨y, hy, ?_⟩
    rw [dist_eq_norm, norm_eq]
    exact_mod_cast hd

/-- **The valued structure of a subfield.** A subfield `N` of `Ω` is a valued field with the restriction of the valuation of `Ω` (`subfieldValued_v`). Its topology is the topology of `N` as a subspace of `Ω`. The structure comes from the norm of `Ω` (`Valued.toNormedField`) and `NormedField.toValued`. -/
@[instance_reducible]
noncomputable def subfieldValued (N : Subfield Ω) : Valued N ℝ≥0 :=
  letI := rankOne (Valued.v : Valuation Ω ℝ≥0)
  letI := Valued.toNormedField Ω ℝ≥0
  NormedField.toValued

/-- **The valuation of a subfield.** The valuation of `subfieldValued N` is the valuation of `Ω`. -/
theorem subfieldValued_v (N : Subfield Ω) (x : N) :
    (subfieldValued N).v x = Valued.v (x : Ω) := by
  let := rankOne (Valued.v : Valuation Ω ℝ≥0)
  let := Valued.toNormedField Ω ℝ≥0
  apply NNReal.eq
  exact norm_eq (x : Ω)

/-- **The uniform structure of a subfield.** The uniform structure of `subfieldValued N` is the uniform structure of `N` as a subspace of `Ω`. -/
theorem subfieldValued_uniformSpace (N : Subfield Ω) :
    (subfieldValued N).toUniformSpace = instUniformSpaceSubtype :=
  rfl

/-- **The valuation of a subfield is not trivial.** If some `x ∈ N` has `v x ≠ 0` and `v x ≠ 1`, then the valuation of `subfieldValued N` is not trivial. -/
theorem isNontrivial_subfieldValued {N : Subfield Ω}
    (h : ∃ x ∈ N, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1) : ((subfieldValued N).v).IsNontrivial := by
  obtain ⟨x, hx, h0, h1⟩ := h
  exact ⟨⟨⟨x, hx⟩, by rw [subfieldValued_v]; exact h0, by rw [subfieldValued_v]; exact h1⟩⟩

variable [CompleteSpace Ω] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]

/-- **An element of the completed perfect closure.** Volume 9, Lemma 7.2.8 (Lemma 6.8.5), of the handbook, in a stronger form. Let `M ⊆ N` be closed subfields of a complete valued field `Ω` of characteristic `p`, with a valuation of `M` that is not trivial. Let `w` be a finite family in `N` with `w i₀ = 1`, such that each `c ∈ M` is a sum `∑ i, m i ^ p * w i` with all `m i ∈ M`. Let `u ∈ N` be in the closure of the perfect closure `rootSet M p` of `M`, with `u ∉ M`. Then `w` is not linearly independent over `N^p`. In the handbook `w` is the family of the `p`-monomials `b^α` of a family `b` with `M = M^p(b)`, so `b` is not `p`-independent in `N`. -/
theorem not_linearIndependent_of_mem_closure {M N : Subfield Ω} (hMN : M ≤ N)
    (hM : IsClosed (M : Set Ω)) (hN : IsClosed (N : Set Ω))
    (hMv : ∃ x ∈ M, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → N) {i₀ : ι} (hw₀ : w i₀ = 1)
    (hspan : ∀ c ∈ M, ∃ m : ι → Ω, (∀ i, m i ∈ M) ∧ c = ∑ i, m i ^ p * (w i : Ω))
    {u : Ω} (huN : u ∈ N) (huM : u ∉ M) (hu : u ∈ closure (rootSet M p)) :
    ¬ LinearIndependent (pthPowers N p) w := by
  intro hw
  let := subfieldValued N
  have : (Valued.v : Valuation N ℝ≥0).IsNontrivial :=
    isNontrivial_subfieldValued (let ⟨x, hx, h⟩ := hMv; ⟨x, hMN hx, h⟩)
  have : CompleteSpace N := hN.completeSpace_coe
  have hv : ∀ x : N, Valued.v x = Valued.v (x : Ω) := subfieldValued_v N
  obtain ⟨C, hC⟩ := exists_valuation_sub_pow_le (p := p) hw hw₀ {x : N | (x : Ω) ∈ M} (by
    intro c hc
    obtain ⟨m, hm, hcm⟩ := hspan (c : Ω) hc
    refine ⟨fun i => ⟨m i, hMN (hm i)⟩, hm, Subtype.ext ?_⟩
    rw [hcm]
    simp)
  set C' : ℝ≥0 := C + 1 with hC'
  have hC1 : 1 ≤ C' := le_add_of_nonneg_left zero_le
  have hC0 : 0 < C' := zero_lt_one.trans_le hC1
  -- One step: compare `y` with an element of `M`.
  have step : ∀ c ∈ M, ∀ y ∈ N, ∃ m ∈ M, Valued.v (y - m) ^ p ≤ C' * Valued.v (y ^ p - c) := by
    intro c hc y hy
    obtain ⟨m, hm, h⟩ := hC ⟨c, hMN hc⟩ hc ⟨y, hy⟩
    rw [hv, hv] at h
    push_cast at h
    refine ⟨(m : Ω), hm, ?_⟩
    have e1 : (y - (m : Ω)) ^ p = (y ^ p - c) + (c - (m : Ω) ^ p) := by
      rw [sub_pow_char]
      ring
    rw [← map_pow, e1]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · exact le_mul_of_one_le_left zero_le hC1
    · rw [Valuation.map_sub_swap _ c (y ^ p)] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le) zero_le)
  -- The induction on `n`.
  have ind : ∀ n : ℕ, ∀ c ∈ M, ∃ m ∈ M,
      Valued.v (u - m) ^ p ^ n ≤ C' ^ (p ^ n - 1) * Valued.v (u ^ p ^ n - c) := by
    intro n
    induction n with
    | zero =>
      intro c hc
      exact ⟨c, hc, by simp⟩
    | succ n ih =>
      intro c hc
      obtain ⟨m₁, hm₁, h₁⟩ := step c hc (u ^ p ^ n) (pow_mem huN _)
      obtain ⟨m, hm, h⟩ := ih m₁ hm₁
      refine ⟨m, hm, ?_⟩
      have hexp : (p ^ n - 1) * p + 1 ≤ p ^ (n + 1) - 1 := by
        obtain ⟨a, ha⟩ : ∃ a, p ^ n = a + 1 :=
          ⟨p ^ n - 1, (Nat.succ_pred_eq_of_pos (pow_pos hp.out.pos n)).symm⟩
        have h2 := hp.out.two_le
        rw [pow_succ, ha, Nat.add_sub_cancel]
        have h3 : (a + 1) * p = a * p + p := by ring
        rw [h3]
        omega
      calc Valued.v (u - m) ^ p ^ (n + 1) = (Valued.v (u - m) ^ p ^ n) ^ p := by
            rw [pow_succ, pow_mul]
        _ ≤ (C' ^ (p ^ n - 1) * Valued.v (u ^ p ^ n - m₁)) ^ p := pow_le_pow_left₀ zero_le h p
        _ = C' ^ ((p ^ n - 1) * p) * Valued.v (u ^ p ^ n - m₁) ^ p := by rw [mul_pow, pow_mul]
        _ ≤ C' ^ ((p ^ n - 1) * p) * (C' * Valued.v ((u ^ p ^ n) ^ p - c)) :=
            mul_le_mul_right h₁ _
        _ = C' ^ ((p ^ n - 1) * p + 1) * Valued.v (u ^ p ^ (n + 1) - c) := by
            rw [← pow_mul, ← pow_succ, pow_succ C' ((p ^ n - 1) * p), mul_assoc]
        _ ≤ C' ^ (p ^ (n + 1) - 1) * Valued.v (u ^ p ^ (n + 1) - c) :=
            mul_le_mul_left (pow_le_pow_right₀ hC1 hexp) _
  -- So `u` is in the closure of `M`.
  apply huM
  rw [← SetLike.mem_coe, ← hM.closure_eq, mem_closure_iff_valuation]
  rw [mem_closure_iff_valuation] at hu
  intro ε hε
  obtain ⟨a, ⟨n, han⟩, hua⟩ := hu (ε / C') (div_pos hε hC0)
  obtain ⟨m, hm, h⟩ := ind n _ han
  refine ⟨m, hm, ?_⟩
  have hpn : p ^ n ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have h2 : Valued.v (u - m) ^ p ^ n ≤ (C' * Valued.v (u - a)) ^ p ^ n := by
    calc Valued.v (u - m) ^ p ^ n ≤ C' ^ (p ^ n - 1) * Valued.v (u ^ p ^ n - a ^ p ^ n) := h
      _ = C' ^ (p ^ n - 1) * Valued.v (u - a) ^ p ^ n := by rw [← sub_pow_char_pow, map_pow]
      _ ≤ C' ^ p ^ n * Valued.v (u - a) ^ p ^ n :=
          mul_le_mul_left (pow_le_pow_right₀ hC1 (Nat.sub_le _ _)) _
      _ = (C' * Valued.v (u - a)) ^ p ^ n := (mul_pow _ _ _).symm
  have h3 : Valued.v (u - m) ≤ C' * Valued.v (u - a) := le_of_pow_le_pow_left₀ hpn zero_le h2
  calc Valued.v (u - m) ≤ C' * Valued.v (u - a) := h3
    _ < C' * (ε / C') := mul_lt_mul_of_pos_left hua hC0
    _ = ε := mul_div_cancel₀ ε hC0.ne'

/-- **The step of Theorem 7.2.9.** Volume 9, Theorem 7.2.9 (Theorem 6.8.6), of the handbook, Case 1 and Case 2 of the proof together. Let `L` be a closed subfield of `Ω` with a valuation that is not trivial and a finite `p`-degree. Let `u ∉ L` be in the closure of the perfect closure of `L`. Then the closure `L'` of `L(u)` has a finite `p`-degree, and `[L' : L'^p] ≤ [L : L^p]`. -/
theorem pDegree_adjoinClosure_le {L : Subfield Ω} (hL : IsClosed (L : Set Ω))
    (hLv : ∃ x ∈ L, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1) [FiniteDimensional (pthPowers L p) L]
    {u : Ω} (huL : u ∉ L) (hu : u ∈ closure (rootSet L p)) :
    FiniteDimensional (pthPowers (adjoinClosure L u) p) (adjoinClosure L u) ∧
      pDegree (adjoinClosure L u) p ≤ pDegree L p := by
  classical
  set L' := adjoinClosure L u with hL'def
  have hLL' : L ≤ L' := le_adjoinClosure L u
  have hL'c : IsClosed (L' : Set Ω) := isClosed_adjoinClosure L u
  have huL' : u ∈ L' := mem_adjoinClosure L u
  obtain ⟨b, hb⟩ := exists_isPBasis_bot (p := p) (K := L)
  obtain ⟨-, hbspan⟩ := (isPBasis_bot_iff b).mp hb
  let f : L →+* L' := Subfield.inclusion hLL'
  -- Lemma 7.2.8: `b` is not `p`-independent in `L'`.
  have hnot : ¬ LinearIndependent (pthPowers L' p) fun α => f (pMonomial (p := p) b α) := by
    refine not_linearIndependent_of_mem_closure hLL' hL hL'c hLv
      (fun α => f (pMonomial (p := p) b α)) (i₀ := fun _ => ⟨0, hp.out.pos⟩) ?_ ?_ huL' huL hu
    · simp [pMonomial]
    · intro c hc
      have hc' : (⟨c, hc⟩ : L) ∈ Submodule.span (pthPowers L p)
          (Set.range (pMonomial (p := p) b)) := hbspan ▸ Submodule.mem_top
      obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hc'
      have hr : ∀ α, ∃ r : L, r ^ p = (g α : L) := fun α => by
        have h1 : (g α : L) ∈ (pthPowers L p : Set L) := (g α).2
        rw [coe_pthPowers_eq_range] at h1
        exact h1
      choose r hr using hr
      refine ⟨fun α => (r α : Ω), fun α => (r α).2, ?_⟩
      calc c = ((⟨c, hc⟩ : L) : Ω) := rfl
        _ = ((∑ α, g α • pMonomial (p := p) b α : L) : Ω) := by rw [hg]
        _ = ∑ α, (r α : Ω) ^ p * ((f (pMonomial (p := p) b α) : L') : Ω) := by
          rw [AddSubmonoidClass.coe_finsetSum]
          refine Finset.sum_congr rfl fun α _ => ?_
          have e : ((g α • pMonomial (p := p) b α : L) : Ω) =
              ((g α : L) : Ω) * ((pMonomial (p := p) b α : L) : Ω) := rfl
          rw [e, ← hr α]
          push_cast
          rfl
  -- The `p`-monomials of `b ∪ {u}` span `L'` over `L'^p`.
  let := subfieldValued L'
  have : (Valued.v : Valuation L' ℝ≥0).IsNontrivial :=
    isNontrivial_subfieldValued (let ⟨x, hx, h⟩ := hLv; ⟨x, hLL' hx, h⟩)
  have : CompleteSpace L' := hL'c.completeSpace_coe
  set u' : L' := ⟨u, huL'⟩ with hu'
  set B' : Finset L' := insert u' (b.image f) with hB'
  have hspan : Submodule.span (pthPowers L' p) (Set.range (pMonomial (p := p) B')) = ⊤ := by
    set V := Submodule.span (pthPowers L' p) (Set.range (pMonomial (p := p) B')) with hV
    set E' := IntermediateField.adjoin (pSubring (K := L') (⊥ : Subfield L') p) (B' : Set L')
      with hE'
    have hmem : ∀ x : L', x ∈ V ↔ x ∈ E' := by
      intro x
      rw [hV, ← mem_span_pSubring_bot_iff, span_pMonomial_eq, Subalgebra.mem_toSubmodule,
        ← adjoin_toSubalgebra_pSubring]
      rfl
    have : FiniteDimensional (pthPowers L' p) V :=
      FiniteDimensional.span_of_finite _ (Set.finite_range _)
    have hVc : IsClosed (V : Set L') := isClosed_submodule V
    have hEc : IsClosed (E' : Set L') := by
      convert hVc using 1
      ext x
      exact (hmem x).symm
    let S : Subfield Ω := E'.toSubfield.map L'.subtype
    have hSc : IsClosed (S : Set Ω) := by
      have h1 : (S : Set Ω) = Subtype.val '' (E' : Set L') := by
        ext x
        simp [S]
      rw [h1]
      exact hL'c.isClosedMap_subtype_val _ hEc
    have hfE : ∀ x : L, f x ∈ E' := by
      intro x
      have hx : x ∈ Submodule.span (pthPowers L p) (Set.range (pMonomial (p := p) b)) :=
        hbspan ▸ Submodule.mem_top
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨α, rfl⟩ := hy
        simp only [pMonomial, map_prod, map_pow]
        exact prod_mem fun i _ => pow_mem (IntermediateField.subset_adjoin _ _
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f i.2)))) _
      | zero => rw [map_zero]; exact zero_mem _
      | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
      | smul a y _ hy =>
        have ha : (a : L) ∈ (pthPowers L p : Set L) := a.2
        rw [coe_pthPowers_eq_range] at ha
        obtain ⟨r, hr⟩ := ha
        have e : f (a • y) = f r ^ p * f y := by
          show f ((a : L) * y) = _
          rw [map_mul, ← hr, map_pow]
        rw [e]
        exact mul_mem (E'.algebraMap_mem ⟨f r ^ p, pow_mem_pSubring _⟩) hy
    have hLS : Subfield.closure (insert u (L : Set Ω)) ≤ S := by
      rw [Subfield.closure_le]
      rintro x (rfl | hx)
      · exact ⟨u', IntermediateField.subset_adjoin _ _
          (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)), rfl⟩
      · exact ⟨f ⟨x, hx⟩, hfE ⟨x, hx⟩, rfl⟩
    have hL'S : L' ≤ S := Subfield.topologicalClosure_minimal _ hLS hSc
    rw [eq_top_iff]
    intro x _
    rw [hmem]
    obtain ⟨y, hy, hyx⟩ := hL'S x.2
    have hyx' : y = x := Subtype.ext hyx
    rw [← hyx']
    exact hy
  -- A subset of `b ∪ {u}` is a `p`-basis of `L'`.
  obtain ⟨C, hCB, hC, hdeg⟩ := exists_isPBasis_subset hspan
  have hfin : FiniteDimensional (pthPowers L' p) L' :=
    ⟨⟨Finset.univ.image (pMonomial (p := p) B'), by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      exact hspan⟩⟩
  refine ⟨hfin, ?_⟩
  rw [hdeg, pDegree_eq_of_isPBasis hb]
  refine Nat.pow_le_pow_right hp.out.pos ?_
  by_contra hlt
  push Not at hlt
  have hcardB' : B'.card ≤ b.card + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
  have hCB' : C = B' := Finset.eq_of_subset_of_card_le hCB (by omega)
  have hind : IsPIndependent (⊥ : Subfield L') p (b.image f) :=
    isPIndependent_of_subset (hCB' ▸ hC.1) (Finset.subset_insert _ _)
  exact hnot (linearIndependent_map_pMonomial f b ((isPIndependent_bot_iff _).mp hind))

/-- **The finite subsets of `N`.** Volume 9, Theorem 7.2.9 (Theorem 6.8.6), of the handbook, the induction that replaces Zorn's lemma. Let `M ⊆ N` be closed subfields of `Ω`, where `M` has a valuation that is not trivial and a finite `p`-degree, and `N` is in the closure of the perfect closure of `M`. Then each finite subset `S` of `N` is in a closed field `L` with `M ⊆ L ⊆ N`, a finite `p`-degree and `[L : L^p] ≤ [M : M^p]`. -/
theorem exists_le_of_finset {M N : Subfield Ω} (hMN : M ≤ N)
    (hM : IsClosed (M : Set Ω)) (hN : IsClosed (N : Set Ω))
    (hMv : ∃ x ∈ M, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1) [FiniteDimensional (pthPowers M p) M]
    (hNP : (N : Set Ω) ⊆ closure (rootSet M p)) (S : Finset Ω) (hS : (S : Set Ω) ⊆ N) :
    ∃ L : Subfield Ω, M ≤ L ∧ L ≤ N ∧ IsClosed (L : Set Ω) ∧ (S : Set Ω) ⊆ L ∧
      FiniteDimensional (pthPowers L p) L ∧ pDegree L p ≤ pDegree M p := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨M, le_rfl, hMN, hM, by simp, inferInstance, le_rfl⟩
  | insert u S _ ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hS
    obtain ⟨L, hML, hLN, hL, hSL, hLfin, hLdeg⟩ := ih hS.2
    by_cases huL : u ∈ L
    · refine ⟨L, hML, hLN, hL, ?_, hLfin, hLdeg⟩
      rw [Finset.coe_insert]
      exact Set.insert_subset huL hSL
    · have := hLfin
      have hu : u ∈ closure (rootSet L p) := closure_mono (rootSet_mono hML) (hNP hS.1)
      obtain ⟨hfin, hdeg⟩ :=
        pDegree_adjoinClosure_le hL (let ⟨x, hx, h⟩ := hMv; ⟨x, hML hx, h⟩) huL hu
      refine ⟨adjoinClosure L u, hML.trans (le_adjoinClosure L u), adjoinClosure_le hLN hS.1 hN,
        isClosed_adjoinClosure L u, ?_, hfin, hdeg.trans hLdeg⟩
      rw [Finset.coe_insert]
      exact Set.insert_subset (mem_adjoinClosure L u) (hSL.trans (le_adjoinClosure L u))

/-- **The `p`-degree in the completed perfect closure.** Volume 9, Theorem 7.2.9 (Theorem 6.8.6), of the handbook. Let `Ω` be a complete valued field of characteristic `p` with values in `ℝ≥0`. Let `M ⊆ N` be closed subfields of `Ω`, where the valuation of `M` is not trivial and `[M : M^p]` is finite. Let `N` be in the closure of the perfect closure `rootSet M p` of `M`. Then `[N : N^p]` is finite, and `[N : N^p] ≤ [M : M^p]`. In the handbook `Ω` is the completion `P` of the perfect closure of `M`. -/
theorem finiteDimensional_and_pDegree_le {M N : Subfield Ω} (hMN : M ≤ N)
    (hM : IsClosed (M : Set Ω)) (hN : IsClosed (N : Set Ω))
    (hMv : ∃ x ∈ M, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1) [FiniteDimensional (pthPowers M p) M]
    (hNP : (N : Set Ω) ⊆ closure (rootSet M p)) :
    FiniteDimensional (pthPowers N p) N ∧ pDegree N p ≤ pDegree M p := by
  classical
  have H : ∀ s : Finset N, (LinearIndependent (pthPowers N p) fun i : s => (i : N)) →
      s.card ≤ pDegree M p := by
    intro s hs
    obtain ⟨L, -, hLN, -, hsL, hLfin, hLdeg⟩ := exists_le_of_finset hMN hM hN hMv hNP
      (s.image Subtype.val) (by
        intro x hx
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
        exact y.2)
    have := hLfin
    let g : s → L := fun i => ⟨((i : N) : Ω), hsL (Finset.mem_image_of_mem _ i.2)⟩
    have hg : LinearIndependent (pthPowers L p) g := linearIndependent_of_inclusion hLN hs
    have h1 := hg.fintype_card_le_finrank
    rw [Fintype.card_coe] at h1
    exact h1.trans hLdeg
  have hrank := rank_le H
  have hfin : FiniteDimensional (pthPowers N p) N :=
    Module.rank_lt_aleph0_iff.mp (hrank.trans_lt Cardinal.natCast_lt_aleph0)
  exact ⟨hfin, finrank_le_of_rank_le hrank⟩

end Subfield

end T3PDegreeAtMostM

end Singularity
