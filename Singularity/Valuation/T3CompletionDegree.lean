/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3StepCriterion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Topology.Algebra.Valued.ValuedField

/-!
# The completion and its `p`-degree

This file is part of the Lean work on Target T3 (milestone S11, issue #673), step B3 of the proof tree. It proves the first facts of Volume 9, Section 7.2 of the handbook on the completion `F̂` of a valued field `F` of rank one and characteristic `p` and on its `p`-degree `[F̂ : F̂^p]`.

The valuations take values in `ℝ≥0`, as in `Singularity/Valuation/StepByPthRoot.lean`. A valued field is a field `K` with an instance `Valued K ℝ≥0`. Rank one means that the valuation is not trivial (`Valued.v.IsNontrivial`). The completion is `UniformSpace.Completion F` with the valuation `Valued.valuedCompletion` of the library. The field `F^p` is `Singularity.pthPowers F p`.

## Main definitions

* `Singularity.T3CompletionDegree.pDegree F p`: the `p`-degree `[F : F^p]`, that is `Module.finrank (pthPowers F p) F`. It is `0` if the degree is infinite. `IsAnalyticRegime F p m` is `pDegree F p = p ^ (m + 1)` (`isAnalyticRegime_iff`).

## Main results

* `Singularity.T3CompletionDegree.charP_completion`: the completion `F̂` of a field of characteristic `p` has characteristic `p`.
* `Singularity.T3CompletionDegree.isClosed_pthPowers` and `Singularity.T3CompletionDegree.completeSpace_pthPowers`: in a complete valued field `K` of rank one and characteristic `p`, the subfield `K^p` is closed and complete (Lemma 7.2.2, part 1).
* `Singularity.T3CompletionDegree.closure_image_pthPowers`: the closure in `F̂` of the image of `F^p` is `F̂^p`. So `F^p` is dense in `F̂^p`, and `F̂^p` is closed in `F̂`.
* `Singularity.T3CompletionDegree.isClosed_submodule`: in a complete valued field `K` of rank one and characteristic `p`, each subspace of finite dimension over `K^p` is closed (fact (F1) in the form that Lemma 7.2.2, part 2, uses).
* `Singularity.T3CompletionDegree.span_image_eq_top`: Lemma 7.2.2, part 2. If `f : E →+* K` has a dense image and a finite set `s` spans `E` over `E^p`, then `f '' s` spans `K` over `K^p`.
* `Singularity.T3CompletionDegree.finiteDimensional_and_pDegree_le` and `Singularity.T3CompletionDegree.pDegree_completion_le`: Lemma 7.2.3, parts 1 and 2 (Lemma 6.1.3). If `[F : F^p]` is finite, then `[F̂ : F̂^p]` is finite and `[F̂ : F̂^p] ≤ [F : F^p]`.
* `Singularity.T3CompletionDegree.pDegree_completion_le_of_isAnalyticRegime`: the bound `d ≤ m + 1` of Lemma 7.2.3, part 2.
* `Singularity.T3CompletionDegree.exists_valuation_coeff_le`: the equivalence of norms of Lemma 7.2.7 (Lemma 6.8.4). For a finite family `b` that is linearly independent over `K^p` in a complete field `K`, there is `C` with `v (n i) ≤ C * v (∑ j, n j * b j)` for all coefficients `n j ∈ K^p`.
* `Singularity.T3CompletionDegree.exists_valuation_sub_pow_le`: Lemma 7.2.7 (Lemma 6.8.4) in the multiplicative form. There is `C` such that for each `c ∈ M` and each `y ∈ N` some `m ∈ M` has `v (c - m ^ p) ≤ C * v (c - y ^ p)`. In additive notation this gives `ν(c - y^p) ≤ dist(c, M^p) + C`.

* `Singularity.T3CompletionDegree.exists_pos_le_valuation_sub_pow`: Lemma 6.11.12, part 1, and the first claim of Proposition 6.11.11, part 6. If `s ∈ K` is not a `p`-th power in a complete field `K`, then there is `ε > 0` with `ε ≤ v (s - b ^ p)` for each `b`. So `dist(s, K^p)` is finite.
* `Singularity.T3CompletionDegree.valuation_sub_pow_eq_of_lt`: the second claim of Proposition 6.11.11, part 6. If `v (s' - s) < ε` for such a bound `ε`, then `v (s' - b ^ p) = v (s - b ^ p)` for each `b`.

## The proof

The map `x ↦ x ^ p` satisfies `v (x ^ p - y ^ p) = v (x - y) ^ p`. So it is uniformly inducing, and its image `K^p` is complete in a complete field `K`, hence closed. For the completion, the image of `F` is dense in `F̂` and the map `x ↦ x ^ p` is continuous. So each `y ^ p` with `y ∈ F̂` is a limit of elements `x ^ p` with `x ∈ F`.

For the `p`-degree, the valuation gives a norm on `K` (`Valued.toNormedField`) with the same topology. The subfield `K^p` with this norm is a complete nontrivially normed field: it contains `x ^ p` with `v x ≠ 0, 1`, and it is closed. So each subspace of `K` of finite dimension over `K^p` is closed (`Submodule.closed_of_finiteDimensional`). Let `b` be a basis of `E` over `E^p`. The span `V` of `f ∘ b` over `K^p` contains `f x` for each `x ∈ E`, because `f` maps `E^p` into `K^p`. The span `V` is closed and contains a dense set, so `V = K`. So `[K : K^p] ≤ |b| = [E : E^p]`.

For Lemma 7.2.7, the coordinates in a basis of a space of finite dimension over a complete nontrivially normed field are continuous linear maps (`LinearEquiv.toContinuousLinearEquiv`). The norm of the inverse map gives the constant.

## The scope

* The file proves Lemma 7.2.2, parts 1 and 2, Lemma 7.2.3, parts 1 and 2, in the form of a bound for `[F̂ : F̂^p]`, and Lemma 7.2.7. The statement of Lemma 7.2.3, part 2, on the maximal `p`-independent subfamilies follows from Lemma 7.2.2, part 3, which the repository has in `Singularity/Algebra/PIndependence.lean` in the language of `pSubring`. `Singularity/Valuation/T3CompletionPBasis.lean` gives the link between `pSubring` and `pthPowers` and proves this statement.
* Lemma 7.2.3, part 3 (`s ≤ d`), needs the fundamental inequality for `F̂ / F̂^p`. `Singularity/Valuation/T3CompletionPBasis.lean` proves it.
* Lemma 7.2.1 of the handbook is a statement on the value group in the wild case. It is not proved here. The file proves the facts on `F̂` that the task lists under Lemma 6.1.1.
* Lemma 7.2.8, Theorem 7.2.9, Proposition 7.2.11, Theorems 7.2.15 and 7.2.16 and Corollary 7.2.18 are not proved. They need the perfect closure with its valuation, its completion, henselizations and infinite Galois theory.
* Proposition 6.11.11, part 2, is proved only in its first claim, that `𝔽^p` is closed (`isClosed_pthPowers`). The claims on the automorphisms of `𝔽` and the openness of `𝒮` are not proved. Proposition 6.11.11, part 5, needs Proposition 3.50.7 and Lemma 3.50.10 and is not proved. Proposition 6.11.11, part 6, and Lemma 6.11.12, part 1, are proved with a positive bound `ε` in place of the constant `C_s` of the handbook.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.2: Lemma 7.2.2, Lemma 7.2.3 (Lemma 6.1.3) and Lemma 7.2.7 (Lemma 6.8.4), and the quoted fact (F1).
* The handbook, Volume 9, Section 6.11: Definition 6.11.7, the analytic regime, Proposition 6.11.11, parts 2 and 6, and Lemma 6.11.12, part 1.
* N. Bourbaki, Topological Vector Spaces, Chapter I, Section 2, Theorem 2.
-/

open scoped NNReal Topology

open Filter

namespace Singularity

namespace T3CompletionDegree

section PDegree

variable (F : Type*) [Field F]

/-- **The `p`-degree.** The degree `[F : F^p]` of `F` over the subfield `pthPowers F p`. If the degree is infinite, then the value is `0`, as for `Module.finrank`. The condition `IsAnalyticRegime F p m` is `pDegree F p = p ^ (m + 1)`. -/
noncomputable def pDegree (p : ℕ) : ℕ :=
  Module.finrank (pthPowers F p) F

variable {F}

/-- **The analytic regime and the `p`-degree.** `IsAnalyticRegime F p m` holds if and only if `pDegree F p = p ^ (m + 1)`. -/
theorem isAnalyticRegime_iff (p m : ℕ) : IsAnalyticRegime F p m ↔ pDegree F p = p ^ (m + 1) :=
  Iff.rfl

/-- **A ring homomorphism maps `F^p` into `K^p`.** For a ring homomorphism `f : F →+* K` and `x ∈ F^p`, the element `f x` is in `K^p`. -/
theorem map_mem_pthPowers {K : Type*} [Field K] (f : F →+* K) {p : ℕ} {x : F}
    (hx : x ∈ pthPowers F p) : f x ∈ pthPowers K p := by
  have hle : pthPowers F p ≤ (pthPowers K p).comap f := by
    refine Subfield.closure_le.mpr ?_
    rintro _ ⟨y, rfl⟩
    show f (y ^ p) ∈ pthPowers K p
    rw [map_pow]
    exact pow_mem_pthPowers p (f y)
  exact hle hx

/-- **The field `F^p` is the image of the Frobenius map.** In characteristic `p`, the set `F^p` is the set of the `p`-th powers. -/
theorem coe_pthPowers_eq_range {p : ℕ} [Fact p.Prime] [CharP F p] :
    (pthPowers F p : Set F) = Set.range fun x : F => x ^ p := by
  ext x
  constructor
  · intro hx
    obtain ⟨b, hb⟩ := T3StepCriterion.exists_pow_eq_of_mem_pthPowers hx
    exact ⟨b, hb⟩
  · rintro ⟨b, rfl⟩
    exact pow_mem_pthPowers p b

end PDegree

section Norm

variable {K : Type*} [Field K]

/-- **A valuation with values in `ℝ≥0` has rank at most one.** The inclusion of the group of values into `ℝ≥0` is the embedding of the value group. -/
@[instance_reducible]
noncomputable def rankLeOne (v : Valuation K ℝ≥0) : v.RankLeOne where
  hom' := MonoidWithZeroHom.ValueGroup₀.embedding
  strictMono' := MonoidWithZeroHom.ValueGroup₀.embedding_strictMono

/-- **A nontrivial valuation with values in `ℝ≥0` has rank one.** -/
@[instance_reducible]
noncomputable def rankOne (v : Valuation K ℝ≥0) [h : v.IsNontrivial] : v.RankOne :=
  { rankLeOne v, h with }

variable [Valued K ℝ≥0] [(Valued.v : Valuation K ℝ≥0).IsNontrivial]

/-- **The norm of a valued field.** For the normed field of `Valued.toNormedField` and the rank one structure `rankOne`, the norm of `x` is the value `v x`, as a real number. -/
theorem norm_eq (x : K) :
    letI := rankOne (Valued.v : Valuation K ℝ≥0)
    letI := Valued.toNormedField K ℝ≥0
    ‖x‖ = ((Valued.v x : ℝ≥0) : ℝ) := by
  show ((MonoidWithZeroHom.ValueGroup₀.embedding (Valued.v.restrict x) : ℝ≥0) : ℝ) = _
  rw [Valuation.embedding_restrict]

end Norm

section Complete

variable {K : Type*} [Field K] [Valued K ℝ≥0] [hK : (Valued.v : Valuation K ℝ≥0).IsNontrivial]
  {p : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- **The Frobenius map is a uniform embedding.** For a valued field of characteristic `p` with values in `ℝ≥0`, the map `x ↦ x ^ p` is uniformly inducing, since `v (x ^ p - y ^ p) = v (x - y) ^ p`. -/
theorem isUniformInducing_pow : IsUniformInducing fun x : K => x ^ p := by
  let := rankOne (Valued.v : Valuation K ℝ≥0)
  let := Valued.toNormedField K ℝ≥0
  have hd : ∀ a b : K, dist (a ^ p) (b ^ p) = dist a b ^ p := by
    intro a b
    rw [dist_eq_norm, dist_eq_norm, ← sub_pow_char, norm_pow]
  have hp0 : p ≠ 0 := hp.out.ne_zero
  rw [Metric.isUniformInducing_iff]
  refine ⟨Metric.uniformContinuous_iff.mpr fun ε hε => ⟨min 1 ε, lt_min one_pos hε, ?_⟩,
    fun δ hδ => ⟨δ ^ p, pow_pos hδ p, ?_⟩⟩
  · intro a b hab
    rw [hd]
    calc dist a b ^ p ≤ dist a b :=
          pow_le_of_le_one dist_nonneg ((hab.trans_le (min_le_left _ _)).le) hp0
      _ < ε := hab.trans_le (min_le_right _ _)
  · intro a b hab
    rw [hd] at hab
    exact lt_of_pow_lt_pow_left₀ p hδ.le hab

/-- **`K^p` is closed in a complete field.** Volume 9, Lemma 7.2.2, part 1, of the handbook. Let `K` be a complete valued field of rank one and characteristic `p`. Then `K^p` is closed in `K`. -/
theorem isClosed_pthPowers [CompleteSpace K] : IsClosed (pthPowers K p : Set K) := by
  let := rankOne (Valued.v : Valuation K ℝ≥0)
  let := Valued.toNormedField K ℝ≥0
  rw [coe_pthPowers_eq_range]
  exact (isUniformInducing_pow (K := K) (p := p)).isComplete_range.isClosed

/-- **`K^p` is complete.** Volume 9, Lemma 7.2.2, part 1, of the handbook. The subfield `K^p` of a complete valued field of rank one and characteristic `p` is complete. -/
theorem completeSpace_pthPowers [CompleteSpace K] : CompleteSpace (pthPowers K p) :=
  (isClosed_pthPowers (K := K) (p := p)).completeSpace_coe

/-- **A finite dimensional subspace over `K^p` is closed.** Let `K` be a complete valued field of rank one and characteristic `p`. Each subspace of `K` over `K^p` of finite dimension is closed in `K`. This is fact (F1) of Volume 9, Section 7.2, of the handbook in the form that the proof of Lemma 7.2.2, part 2, uses. The proof uses the closedness of finite dimensional subspaces over a complete nontrivially normed field (`Submodule.closed_of_finiteDimensional`). -/
theorem isClosed_submodule [CompleteSpace K] (V : Submodule (pthPowers K p) K)
    [FiniteDimensional (pthPowers K p) V] : IsClosed (V : Set K) := by
  let := rankOne (Valued.v : Valuation K ℝ≥0)
  let : NormedField K := Valued.toNormedField K ℝ≥0
  obtain ⟨x, hx0, hx1⟩ := hK.exists_val_nontrivial
  let : NontriviallyNormedField (pthPowers K p) := by
    refine NontriviallyNormedField.ofNormNeOne ⟨⟨x ^ p, pow_mem_pthPowers p x⟩, ?_, ?_⟩
    · intro h
      have h' : x ^ p = 0 := congrArg Subtype.val h
      exact hx0 (by rw [pow_eq_zero_iff hp.out.ne_zero] at h'; rw [h', map_zero])
    · show ‖x ^ p‖ ≠ 1
      rw [norm_eq, map_pow]
      intro h
      exact hx1 ((T3StepCriterion.pow_eq_one_iff_of_ne_zero hp.out.ne_zero).mp
        (by exact_mod_cast h))
  have : CompleteSpace (pthPowers K p) := completeSpace_pthPowers
  exact V.closed_of_finiteDimensional

end Complete

section Dense

variable {K : Type*} [Field K] [Valued K ℝ≥0] [hK : (Valued.v : Valuation K ℝ≥0).IsNontrivial]
  {p : ℕ} [hp : Fact p.Prime] [CharP K p] [CompleteSpace K]
  {E : Type*} [Field E]

/-- **The span over `K^p` of a dense subfield.** Volume 9, Lemma 7.2.2, part 2, of the handbook, in the form of a span. Let `K` be a complete valued field of rank one and characteristic `p`, and let `f : E →+* K` have a dense image. If a finite set `s` spans `E` over `E^p`, then `f '' s` spans `K` over `K^p`. For the `p`-monomials `s` of a finite family `B` with `E = E^p(B)`, this says `K = K^p(f B)`. -/
theorem span_image_eq_top (f : E →+* K) (hf : DenseRange f) {s : Set E} (hs : s.Finite)
    (hspan : Submodule.span (pthPowers E p) s = ⊤) :
    Submodule.span (pthPowers K p) (f '' s) = ⊤ := by
  set V := Submodule.span (pthPowers K p) (f '' s) with hV
  have : FiniteDimensional (pthPowers K p) V := FiniteDimensional.span_of_finite _ (hs.image f)
  have hclosed : IsClosed (V : Set K) := isClosed_submodule V
  have hrange : Set.range f ⊆ V := by
    rintro _ ⟨e, rfl⟩
    have he : e ∈ Submodule.span (pthPowers E p) s := hspan ▸ Submodule.mem_top
    induction he using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (Set.mem_image_of_mem f hx)
    | zero => rw [map_zero]; exact V.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact V.add_mem hx hy
    | smul a x _ hx =>
      have h : f (a • x) = (⟨f a, map_mem_pthPowers f a.2⟩ : pthPowers K p) • f x := by
        show f ((a : E) * x) = f a * f x
        rw [map_mul]
      rw [h]
      exact V.smul_mem _ hx
  have huniv : (Set.univ : Set K) ⊆ V := by
    rw [← hf.closure_range]
    exact closure_minimal hrange hclosed
  exact eq_top_iff.mpr fun x _ => huniv (Set.mem_univ x)

/-- **The `p`-degree goes down to a dense image.** Volume 9, Lemma 7.2.3, parts 1 and 2, of the handbook (Lemma 6.1.3), in a general form. Let `K` be a complete valued field of rank one and characteristic `p`, and let `f : E →+* K` have a dense image. If `E` has a finite `p`-degree, then `K` has a finite `p`-degree and `[K : K^p] ≤ [E : E^p]`. -/
theorem finiteDimensional_and_pDegree_le (f : E →+* K) (hf : DenseRange f)
    [FiniteDimensional (pthPowers E p) E] :
    FiniteDimensional (pthPowers K p) K ∧ pDegree K p ≤ pDegree E p := by
  classical
  set b := Module.finBasis (pthPowers E p) E
  have hspan : Submodule.span (pthPowers K p) (Set.range (f ∘ b)) = ⊤ := by
    rw [Set.range_comp]
    exact span_image_eq_top f hf (Set.finite_range b) b.span_eq
  refine ⟨⟨⟨(Finset.univ.image (f ∘ b)), ?_⟩⟩, ?_⟩
  · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact hspan
  · unfold pDegree
    have h := finrank_range_le_card (R := pthPowers K p) (f ∘ b)
    rw [Set.finrank, hspan, finrank_top, Fintype.card_fin] at h
    exact h

end Dense

section NormEquiv

variable {K : Type*} [Field K] [Valued K ℝ≥0] [hK : (Valued.v : Valuation K ℝ≥0).IsNontrivial]
  {p : ℕ} [hp : Fact p.Prime] [CharP K p] [CompleteSpace K]

/-- **The coordinates are bounded.** Volume 9, Lemma 7.2.7, of the handbook, the equivalence of norms in its proof. Let `K` be a complete valued field of rank one and characteristic `p`, and let `b` be a finite family in `K` that is linearly independent over `K^p`. Then there is `C` such that `v (n i) ≤ C * v (∑ j, n j * b j)` for each family `n` in `K^p` and each index `i`. The proof uses the continuity of the coordinates in a basis of a space of finite dimension over a complete nontrivially normed field (`LinearEquiv.toContinuousLinearEquiv`). -/
theorem exists_valuation_coeff_le {ι : Type*} [Fintype ι] {b : ι → K}
    (hb : LinearIndependent (pthPowers K p) b) :
    ∃ C : ℝ≥0, ∀ n : ι → K, (∀ i, n i ∈ pthPowers K p) → ∀ i,
      Valued.v (n i) ≤ C * Valued.v (∑ j, n j * b j) := by
  let := rankOne (Valued.v : Valuation K ℝ≥0)
  let : NormedField K := Valued.toNormedField K ℝ≥0
  obtain ⟨x, hx0, hx1⟩ := hK.exists_val_nontrivial
  let : NontriviallyNormedField (pthPowers K p) := by
    refine NontriviallyNormedField.ofNormNeOne ⟨⟨x ^ p, pow_mem_pthPowers p x⟩, ?_, ?_⟩
    · intro h
      have h' : x ^ p = 0 := congrArg Subtype.val h
      exact hx0 (by rw [pow_eq_zero_iff hp.out.ne_zero] at h'; rw [h', map_zero])
    · show ‖x ^ p‖ ≠ 1
      rw [norm_eq, map_pow]
      intro h
      exact hx1 ((T3StepCriterion.pow_eq_one_iff_of_ne_zero hp.out.ne_zero).mp
        (by exact_mod_cast h))
  have : CompleteSpace (pthPowers K p) := completeSpace_pthPowers
  let : NormedSpace (pthPowers K p) K :=
    { (inferInstance : Module (pthPowers K p) K) with
      norm_smul_le := fun c y => by
        show ‖(c : K) * y‖ ≤ ‖(c : K)‖ * ‖y‖
        exact (norm_mul _ _).le }
  set V := Submodule.span (pthPowers K p) (Set.range b)
  let B : Module.Basis ι (pthPowers K p) V := Module.Basis.span hb
  have : FiniteDimensional (pthPowers K p) V := Module.Finite.of_basis B
  let e : V ≃L[pthPowers K p] (ι → pthPowers K p) := B.equivFun.toContinuousLinearEquiv
  refine ⟨‖(e : V →L[pthPowers K p] (ι → pthPowers K p))‖₊, fun n hn i => ?_⟩
  let c : ι → pthPowers K p := fun j => ⟨n j, hn j⟩
  let y : V := B.equivFun.symm c
  have hy : (y : K) = ∑ j, n j * b j := by
    simp only [y, Module.Basis.equivFun_symm_apply, Submodule.coe_sum, Submodule.coe_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    show n j * ((Module.Basis.span hb j : V) : K) = n j * b j
    rw [Module.Basis.span_apply]
  have hey : e y = c := B.equivFun.apply_symm_apply c
  have h1 : ‖c i‖ ≤ ‖e y‖ := by
    rw [hey]
    exact norm_le_pi_norm c i
  have h2 : ‖e y‖ ≤ ‖(e : V →L[pthPowers K p] (ι → pthPowers K p))‖ * ‖y‖ :=
    (e : V →L[pthPowers K p] (ι → pthPowers K p)).le_opNorm y
  have h3 : ‖c i‖ = ((Valued.v (n i) : ℝ≥0) : ℝ) := norm_eq (n i)
  have h4 : ‖y‖ = ((Valued.v (∑ j, n j * b j) : ℝ≥0) : ℝ) := by
    rw [← norm_eq, ← hy]
    rfl
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnnorm, ← h3, ← h4]
  exact h1.trans h2

/-- **The distances to the `p`-th powers are comparable.** Volume 9, Lemma 7.2.7 (Lemma 6.8.4), of the handbook, in multiplicative form. Let `K` be a complete valued field of rank one and characteristic `p`. Let `w` be a finite family in `K` that is linearly independent over `K^p`, with `w i₀ = 1`. Let `M` be a subset of `K` such that each `c ∈ M` is a sum `∑ i, m i ^ p * w i` with all `m i ∈ M`. Then there is `C` with this property: for each `c ∈ M` and each `y ∈ K` there is `m ∈ M` with `v (c - m ^ p) ≤ C * v (c - y ^ p)`. In the handbook `w` is the family of monomials `b^α` and `M = M^p(b)`. In additive notation the result is `ν(c - y^p) ≤ dist(c, M^p) + C`. -/
theorem exists_valuation_sub_pow_le {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → K}
    (hw : LinearIndependent (pthPowers K p) w) {i₀ : ι} (hw₀ : w i₀ = 1) (M : Set K)
    (hM : ∀ c ∈ M, ∃ m : ι → K, (∀ i, m i ∈ M) ∧ c = ∑ i, m i ^ p * w i) :
    ∃ C : ℝ≥0, ∀ c ∈ M, ∀ y : K, ∃ m ∈ M,
      Valued.v (c - m ^ p) ≤ C * Valued.v (c - y ^ p) := by
  obtain ⟨C, hC⟩ := exists_valuation_coeff_le (p := p) hw
  refine ⟨1 + C, fun c hc y => ?_⟩
  obtain ⟨m, hmM, rfl⟩ := hM c hc
  refine ⟨m i₀, hmM i₀, ?_⟩
  set n : ι → K := fun i => m i ^ p - if i = i₀ then y ^ p else 0 with hn
  have hnmem : ∀ i, n i ∈ pthPowers K p := by
    intro i
    refine sub_mem (pow_mem_pthPowers p _) ?_
    split_ifs
    · exact pow_mem_pthPowers p _
    · exact zero_mem _
  have hsum : ∑ j, n j * w j = ∑ i, m i ^ p * w i - y ^ p := by
    simp [hn, sub_mul, Finset.sum_sub_distrib, ite_mul, hw₀]
  have hb := hC n hnmem i₀
  rw [hsum] at hb
  have hni : n i₀ = m i₀ ^ p - y ^ p := by simp [hn]
  rw [hni] at hb
  set a := ∑ i, m i ^ p * w i
  have ha : a - m i₀ ^ p = (a - y ^ p) - (m i₀ ^ p - y ^ p) := by ring
  rw [ha]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))
  · exact hb.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))

/-- **The distance to the `p`-th powers is finite.** Volume 9, Lemma 6.11.12, part 1, of the handbook, and the first claim of Proposition 6.11.11, part 6. Let `K` be a complete valued field of rank one and characteristic `p`, and let `s ∈ K` not be a `p`-th power. Then there is `ε > 0` with `ε ≤ v (s - b ^ p)` for each `b ∈ K`. In additive notation, `ν(s - b^p)` is bounded above, so `dist(s, K^p)` is finite. The proof uses that `K^p` is closed. -/
theorem exists_pos_le_valuation_sub_pow {s : K} (hs : s ∉ pthPowers K p) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ b : K, ε ≤ Valued.v (s - b ^ p) := by
  let _ := rankOne (Valued.v : Valuation K ℝ≥0)
  let _ : NormedField K := Valued.toNormedField K ℝ≥0
  have ho : IsOpen (pthPowers K p : Set K)ᶜ := (isClosed_pthPowers (p := p)).isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho s hs
  refine ⟨⟨ε, hε.le⟩, hε, fun b => ?_⟩
  refine not_lt.mp fun h => ?_
  have hy : b ^ p ∈ Metric.ball s ε := by
    rw [Metric.mem_ball, dist_comm, dist_eq_norm, norm_eq]
    exact NNReal.coe_lt_coe.mpr h
  exact hball hy (pow_mem_pthPowers p b)

end NormEquiv

section Distance

variable {K : Type*} [Field K] [Valued K ℝ≥0] {p : ℕ}

/-- **Near elements have the same distances to the `p`-th powers.** Volume 9, Proposition 6.11.11, part 6, the second claim, of the handbook. Let `ε ≤ v (s - b ^ p)` for each `b`, and let `v (s' - s) < ε`. Then `v (s' - b ^ p) = v (s - b ^ p)` for each `b`. -/
theorem valuation_sub_pow_eq_of_lt {ε : ℝ≥0} {s s' : K}
    (hε : ∀ b : K, ε ≤ Valued.v (s - b ^ p)) (hs' : Valued.v (s' - s) < ε) (b : K) :
    Valued.v (s' - b ^ p) = Valued.v (s - b ^ p) := by
  have h : s' - b ^ p = (s' - s) + (s - b ^ p) := by ring
  rw [h]
  exact Valuation.map_add_eq_of_lt_right _ (hs'.trans_le (hε b))

end Distance

section Completion

variable {F : Type*} [Field F] [Valued F ℝ≥0] {p : ℕ}

/-- **The completion has characteristic `p`.** Volume 9, Lemma 7.2.1 (Lemma 6.1.1) in the form of the task: the completion `F̂` of a valued field of characteristic `p` is a field of characteristic `p`. -/
instance charP_completion [CharP F p] : CharP (UniformSpace.Completion F) p :=
  charP_of_injective_ringHom (f := UniformSpace.Completion.coeRingHom)
    (UniformSpace.Completion.coe_injective F) p

/-- **The valuation of the completion is nontrivial.** If the valuation of `F` is not trivial, then the valuation of `F̂` is not trivial. -/
instance isNontrivial_completion [h : (Valued.v : Valuation F ℝ≥0).IsNontrivial] :
    (Valued.v : Valuation (UniformSpace.Completion F) ℝ≥0).IsNontrivial := by
  obtain ⟨x, hx⟩ := h.exists_val_nontrivial
  exact ⟨⟨x, by rwa [Valued.valuedCompletion_apply]⟩⟩

variable [(Valued.v : Valuation F ℝ≥0).IsNontrivial] [Fact p.Prime] [CharP F p]

/-- **`F̂^p` is closed in `F̂`.** Volume 9, Lemma 7.2.2, part 1, of the handbook for `F̂`. -/
theorem isClosed_pthPowers_completion :
    IsClosed (pthPowers (UniformSpace.Completion F) p : Set (UniformSpace.Completion F)) :=
  isClosed_pthPowers

/-- **`F^p` is dense in `F̂^p`.** The closure in `F̂` of the image of `F^p` is `F̂^p`. So `F^p` is dense in `F̂^p` and `F̂^p` is closed in `F̂`. -/
theorem closure_image_pthPowers :
    closure (((↑) : F → UniformSpace.Completion F) '' (pthPowers F p : Set F)) =
      (pthPowers (UniformSpace.Completion F) p : Set (UniformSpace.Completion F)) := by
  refine le_antisymm (closure_minimal ?_ isClosed_pthPowers_completion) ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact map_mem_pthPowers UniformSpace.Completion.coeRingHom hx
  · rw [coe_pthPowers_eq_range]
    rintro _ ⟨y, rfl⟩
    refine map_mem_closure (f := fun z : UniformSpace.Completion F => z ^ p) (continuous_pow p)
      (UniformSpace.Completion.denseRange_coe y) ?_
    rintro _ ⟨x, rfl⟩
    refine ⟨x ^ p, pow_mem_pthPowers p x, ?_⟩
    exact map_pow UniformSpace.Completion.coeRingHom x p

/-- **The `p`-degree of the completion.** Volume 9, Lemma 7.2.3, parts 1 and 2, of the handbook (Lemma 6.1.3). Let `F` be a valued field of rank one and characteristic `p` with a finite `p`-degree. Then `F̂` has a finite `p`-degree and `[F̂ : F̂^p] ≤ [F : F^p]`. -/
theorem pDegree_completion_le [FiniteDimensional (pthPowers F p) F] :
    FiniteDimensional (pthPowers (UniformSpace.Completion F) p) (UniformSpace.Completion F) ∧
      pDegree (UniformSpace.Completion F) p ≤ pDegree F p :=
  finiteDimensional_and_pDegree_le UniformSpace.Completion.coeRingHom
    UniformSpace.Completion.denseRange_coe

/-- **The bound `d ≤ m + 1`.** Volume 9, Lemma 7.2.3, part 2, of the handbook. If `[F : F^p] = p ^ (m + 1)`, then `[F̂ : F̂^p] ≤ p ^ (m + 1)`, and the degree is finite. -/
theorem pDegree_completion_le_of_isAnalyticRegime {m : ℕ} (h : IsAnalyticRegime F p m) :
    FiniteDimensional (pthPowers (UniformSpace.Completion F) p) (UniformSpace.Completion F) ∧
      pDegree (UniformSpace.Completion F) p ≤ p ^ (m + 1) := by
  have : FiniteDimensional (pthPowers F p) F :=
    Module.finite_of_finrank_pos (h.symm ▸ pow_pos (Fact.out : p.Prime).pos _)
  obtain ⟨h1, h2⟩ := pDegree_completion_le (F := F) (p := p)
  exact ⟨h1, h2.trans_eq h⟩

end Completion

end T3CompletionDegree

end Singularity
