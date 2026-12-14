/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3PBasisClosure
import Singularity.Valuation.T3RationalSetting
import Singularity.Valuation.T3DenseGenerator
import Singularity.Valuation.T3PDegreeAtMostM
import Singularity.Valuation.T3LogDerivationModule

/-!
# The density route: lemmas on dense subfields

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box D13 of the proof tree. It proves the lemmas on complete fields of the third route to Theorem 7.12.17 of Volume 9 of the handbook, the completion descent of Theorem 7.12.22. They are Lemmas 7.12.19, 7.12.20 and 7.12.21 of the handbook, and Theorems 8, 9 and 10 of part C13 of the research notes of package C (C13.15, C13.16 and C13.19). The file also proves the finite generation that the proof of Lemma 6.7.3, part 2, by Nakayama's lemma needs.

## Main results

* `Singularity.T3DensityRoute.isClosed_submodule_of_isClosed`, `continuous_coord_of_isClosed`: Lemma 7.12.18, part 2. Over a closed subfield `H` of a complete field `G` of rank one, each subspace of `G` of finite dimension is closed, and the coordinates of a finite basis are continuous.
* `Singularity.T3DensityRoute.topologicalClosure_eq_of_dense_adjoin_pthRoot`: Lemma 7.12.20, the completion descent (Theorem 9, C13.16). Let `G` be a complete valued field of rank one and characteristic `p`, let `E'` be a closed subfield with `E' ≠ G`, let `H₀ ⊆ E'` be a subfield, and let `θ ∈ G` with `θ ^ p ∈ H₀` such that `H₀(θ)` is dense in `G`. Then the closure of `H₀` is `E'`.
* `Singularity.T3DensityRoute.denseSubfield_comap_of_dense_adjoin_pthRoot`: in the situation of Lemma 7.12.20, `H₀` is dense in `E'`.
* `Singularity.T3DensityRoute.relfinrank_eq_of_dense_adjoin_pthRoot`: in the situation of Lemma 7.12.20, `[G : E'] = p`.
* `Singularity.T3DensityRoute.algebraicIndependent_of_dense_of_pDegree`: Lemma 7.12.21 (Theorem 10, C13.19). Let `k` be perfect, and let `K` be a complete valued field of rank one and characteristic `p` with `[K : K^p] = p ^ n`. If `k(w_1, ..., w_n)` is dense in `K`, then `w` is algebraically independent over `k` and `w` is a `p`-basis of `K`.
* `Singularity.T3DensityRoute.algebraicIndependent_of_dense_of_pDegree_of_isClosed`: Lemma 7.12.21 for a closed subfield `E'` of a complete field `G`.
* `Singularity.T3DensityRoute.isRationalCompleteField_of_dense_of_pDegree`: Lemma 7.12.21 and Step 0 of the proof of Theorem 7.12.22, the rational complete field. With the conditions of Definition 6.11.7 on the valuation and the values, `K` is a rational complete field over `w`.
* `Singularity.T3DensityRoute.denseSubfield_closure_of_span`: Lemma 7.12.19 (Theorem 8, C13.15) in a general form. Let `R` be a subring of a field `F` with `F = Frac R`, let `v ≤ 1` on `R`, and let `u_1, ..., u_n ∈ R` have `v (u_i) < 1`. If each element of `R` is in `k₀ + (u)` for a subfield `k₀`, then `k₀(u)` is dense in `F`.
* `Singularity.T3DensityRoute.denseSubfield_of_maximalIdeal_span`: Lemma 7.12.19 (Theorem 8, C13.15). Let `R` be a local subring of `F` with `F = Frac R`, with `v ≤ 1` on `R` and `v < 1` on `m_R`, with `m_R = (u_1, ..., u_n)`, and such that `k → R/m_R` is surjective. Then `k(u)` is dense in `F`.
* `Singularity.T3DensityRoute.span_range_apply_fg`: the first step of the proof of Lemma 6.7.3, part 2. If `R` is essentially of finite type over `k`, then the `R`-span of `D(R)` is finitely generated. This is the hypothesis `hfg` of `T3LogDerivationModule.apply_mem_logModule`.
* `Singularity.T3DensityRoute.apply_mem_logModule_of_essFiniteType`: Lemma 6.7.3, part 2, `D(R) ⊆ J_R(D)`, for a local ring essentially of finite type over `k` with residue field `k`, without the hypothesis `hfg`.

## The proof

For Lemma 7.12.20, let `C` be the closure of `H₀`. Then `C ⊆ E'`. The element `θ` is a root of `X ^ p - θ ^ p` over `C`. The field `C(θ)` is a finite extension of the closed field `C`, so it is closed (Lemma 7.12.18, part 3, and fact (F1) of Section 7.2, `T3PBasisClosure.isClosed_closure_union`). It contains the dense field `H₀(θ)`, so `C(θ) = G`. Since `C ⊆ E' ≠ G`, the element `θ` is not in `C`. The Frobenius map is injective in characteristic `p`, so `θ ^ p` is not a `p`-th power in `C`, and `X ^ p - θ ^ p` is irreducible over `C`. So `[G : C] = p`. Then `[G : C] = [G : E'] [E' : C]` with `[G : E'] ≠ 1` gives `[E' : C] = 1`, so `C = E'`. This proof does not use the continuity of the coordinates (Lemma 7.12.18, parts 1 and 2), which the proof in the handbook uses.

For Lemma 7.12.21, the field `k(w)` is dense, so `w` is a `p`-basis of `K` (`T3RationalComplete.isPBasisFamily_of_dense`). The `p ^ n` monomials of `w` stay linearly independent over `L^p` in the field `L = k(w)`. Fact (F3) of Section 7.2 gives `[L : L^p] = p ^ d` with `d = trdeg_k L`. So `n ≤ d`. The field `L` is algebraic over `k[w]`, so the `n` elements `w` are a transcendence basis of `L` over `k`.

For Lemma 7.12.19, put `I = (u_1, ..., u_n)` and `q = max v(u_i) < 1`. Then `v ≤ q ^ N` on `I ^ N`. Each element of `I ^ N` is congruent modulo `I ^ (N + 1)` to an element of `k₀(u) ∩ R`, by induction on `N`. So each `r ∈ R` is congruent modulo `I ^ N` to an element of `k₀(u) ∩ R`. Write `z = a / b` and approximate `a` and `b`. When `q ^ N < v(b) ^ 2 v(y)`, the quotient of the approximations is closer to `z` than `v(y)`.

## The scope

* Lemma 7.12.20 uses that `G` has characteristic `p`. The audit of package C proposes the count `[G : C] = [G : E'] [E' : C] ≤ p` with `[G : E'] ≥ 2`. That count alone is not sufficient: the proof also needs that `[G : C]` is `1` or `p`, and this uses the injective Frobenius map. The Lean form does not need the hypothesis `[G : E'] = p` of the handbook, or that `θ ∉ E'`: it needs only `E' ≠ G`, and `[G : E'] = p` follows.
* Lemma 7.12.21 does not need that the valuation is trivial on `k`. The conditions of Definition 6.11.7 on the residue field, on the values `v(w_i)` and on the rational rank of the values do not follow from the density and the `p`-degree. The theorem `isRationalCompleteField_of_dense_of_pDegree` takes them as hypotheses, as Step 0 of the proof of Theorem 7.12.22 does. It derives the algebraic independence and that `v(w_i) ≠ 0`.
* Lemma 7.12.19 does not need that `R` is noetherian. The general form does not need that `R` is local. The residue condition is the surjectivity of `k → R/m_R`.
* Lemma 7.12.18, part 2, is `isClosed_submodule_of_isClosed` and `continuous_coord_of_isClosed`. Part 3 is used in the form of fact (F1), `T3PBasisClosure.isClosed_closure_union`, for a field `C(T)` with `T` finite and integral over `C`. Part 1 is not stated in this file. The proofs here do not need parts 1 and 2.
* This file does not prove Theorem 7.12.22, and it does not connect the lemmas to the boxes D8 and D12 of #673.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Lemmas 7.12.18 (parts 2 and 3), 7.12.19, 7.12.20 and 7.12.21, Theorem 7.12.22 (Step 0), Theorem 7.12.17, Lemma 6.7.3, part 2, Definition 6.11.7, Lemma 7.4.10, part 1, and facts (F1) and (F3) of Section 7.2.
* The research notes of package C, part C13, Theorems 8, 9 and 10 (C13.15, C13.16 and C13.19).
-/

open scoped NNReal Polynomial

open Polynomial Module

namespace Singularity

namespace T3DensityRoute

open T3RationalComplete

/-! ### Lemma 7.12.20: the completion descent -/

section Frobenius

variable {G : Type*} [Field G] {p : ℕ} [hp : Fact p.Prime] [CharP G p]

/-- **The `p`-th powers of `H₀(θ)`.** Let `H₀` be a subfield of `G` and let `θ ^ p ∈ H₀`. Then `c ^ p ∈ H₀` for each `c ∈ H₀(θ)`. The Frobenius map is a map of fields, and it maps the generators of `H₀(θ)` into `H₀`. -/
theorem pow_mem_of_mem_closure_insert {H₀ : Subfield G} {θ c : G} (hθ : θ ^ p ∈ H₀)
    (hc : c ∈ Subfield.closure (insert θ (H₀ : Set G))) : c ^ p ∈ H₀ := by
  have hle : Subfield.closure (insert θ (H₀ : Set G)) ≤ H₀.comap (frobenius G p) := by
    rw [Subfield.closure_le]
    rintro w (rfl | hw)
    · rw [SetLike.mem_coe, Subfield.mem_comap, frobenius_def]
      exact hθ
    · rw [SetLike.mem_coe, Subfield.mem_comap, frobenius_def]
      exact pow_mem hw p
  have h := hle hc
  rwa [Subfield.mem_comap, frobenius_def] at h

end Frobenius

/-! ### Lemma 7.12.18: coordinates over a closed subfield -/

section Coordinates

variable {G : Type*} [Field G] [Valued G ℝ≥0] [(Valued.v : Valuation G ℝ≥0).IsNontrivial]
  [CompleteSpace G]

/-- **A finite dimensional subspace over a closed subfield is closed.** Volume 9, Lemma 7.12.18, part 2, of the handbook, the first claim. Let `G` be a complete valued field of rank one, and let `H` be a closed subfield with a value that is not `0` or `1`. Then each subspace of `G` over `H` of finite dimension is closed in `G`. The proof uses `Submodule.closed_of_finiteDimensional` of Mathlib. -/
theorem isClosed_submodule_of_isClosed {H : Subfield G} (hHc : IsClosed (H : Set G))
    (hHv : ∃ x ∈ H, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1) (V : Submodule H G)
    [FiniteDimensional H V] : IsClosed (V : Set G) := by
  let := T3CompletionDegree.rankOne (Valued.v : Valuation G ℝ≥0)
  let : NormedField G := Valued.toNormedField G ℝ≥0
  obtain ⟨x, hxH, hx0, hx1⟩ := hHv
  let : NontriviallyNormedField H := by
    refine NontriviallyNormedField.ofNormNeOne ⟨⟨x, hxH⟩, ?_, ?_⟩
    · intro h
      have h' : x = 0 := congrArg Subtype.val h
      exact hx0 (by rw [h', map_zero])
    · show ‖x‖ ≠ 1
      rw [T3CompletionDegree.norm_eq]
      exact_mod_cast hx1
  have : CompleteSpace H := hHc.completeSpace_coe
  exact V.closed_of_finiteDimensional

/-- **The coordinates over a closed subfield are continuous.** Volume 9, Lemma 7.12.18, part 2, of the handbook, the second claim. Let `G` be a complete valued field of rank one, let `H` be a closed subfield with a value that is not `0` or `1`, and let `b` be a finite basis of a subspace `V` of `G` over `H`. Then each coordinate map `V → H` of `b` is continuous. -/
theorem continuous_coord_of_isClosed {H : Subfield G} (hHc : IsClosed (H : Set G))
    (hHv : ∃ x ∈ H, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1) {V : Submodule H G} {ι : Type*} [Finite ι]
    (b : Basis ι H V) (i : ι) : Continuous (b.coord i) := by
  let := T3CompletionDegree.rankOne (Valued.v : Valuation G ℝ≥0)
  let : NormedField G := Valued.toNormedField G ℝ≥0
  obtain ⟨x, hxH, hx0, hx1⟩ := hHv
  let : NontriviallyNormedField H := by
    refine NontriviallyNormedField.ofNormNeOne ⟨⟨x, hxH⟩, ?_, ?_⟩
    · intro h
      have h' : x = 0 := congrArg Subtype.val h
      exact hx0 (by rw [h', map_zero])
    · show ‖x‖ ≠ 1
      rw [T3CompletionDegree.norm_eq]
      exact_mod_cast hx1
  have : CompleteSpace H := hHc.completeSpace_coe
  have : FiniteDimensional H V := Module.Finite.of_basis b
  exact (b.coord i).continuous_of_finiteDimensional

end Coordinates

section Closure

variable {G : Type*} [Field G] [Valued G ℝ≥0] [(Valued.v : Valuation G ℝ≥0).IsNontrivial]
  [CompleteSpace G] {p : ℕ} [hp : Fact p.Prime] [CharP G p]

/-- **The degree of `G` over the closure of `H₀`.** Volume 9, Lemma 7.12.20 of the handbook, the degree count in the proof of the completion descent, and Theorem 9 of part C13 of the research notes of package C (C13.16). Let `G` be a complete valued field of rank one and characteristic `p`, let `H₀` be a subfield, and let `θ ^ p ∈ H₀` such that `H₀(θ)` is dense in `G`. If the closure `C` of `H₀` is not `G`, then `[G : C] = p`. -/
theorem relfinrank_topologicalClosure_eq {H₀ : Subfield G} {θ : G} (hθ : θ ^ p ∈ H₀)
    (hd : DenseSubfield (Valued.v : Valuation G ℝ≥0) (Subfield.closure (insert θ (H₀ : Set G))))
    (hC : H₀.topologicalClosure ≠ ⊤) : H₀.topologicalClosure.relfinrank ⊤ = p := by
  set Cl := H₀.topologicalClosure with hCl
  have hH₀C : H₀ ≤ Cl := Subfield.le_topologicalClosure H₀
  have hθC : θ ^ p ∈ Cl := hH₀C hθ
  -- The element `θ` is a root of `X ^ p - θ ^ p` over `C`.
  have haeval : aeval θ (X ^ p - Polynomial.C (⟨θ ^ p, hθC⟩ : Cl)) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  have hint : IsIntegral Cl θ := ⟨_, monic_X_pow_sub_C _ hp.out.ne_zero, haeval⟩
  -- The valuation of `C` is not trivial.
  have hCv : ∃ x ∈ Cl, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1 := by
    obtain ⟨y, hy0, hy1⟩ := exists_ne_zero_valuation_lt (K := G) zero_lt_one
    obtain ⟨c, hc, -, hcv⟩ := hd.exists_valuation_sub_lt hy0
    refine ⟨c ^ p, hH₀C (pow_mem_of_mem_closure_insert hθ hc), ?_, ?_⟩
    · rw [map_pow, hcv]
      exact pow_ne_zero _ ((Valuation.ne_zero_iff _).mpr hy0)
    · rw [map_pow, hcv]
      exact (pow_lt_one₀ zero_le hy1 hp.out.ne_zero).ne
  -- Lemma 7.12.18, part 3, and fact (F1): the field `C(θ)` is closed, so it is `G`.
  have hDc : IsClosed (Subfield.closure ((Cl : Set G) ∪ (({θ} : Finset G) : Set G)) : Set G) :=
    T3PBasisClosure.isClosed_closure_union (Subfield.isClosed_topologicalClosure H₀) hCv {θ}
      fun t ht => by
        rw [Finset.mem_singleton.mp ht]
        exact hint
  rw [Finset.coe_singleton, Set.union_singleton] at hDc
  have hle : Subfield.closure (insert θ (H₀ : Set G)) ≤ Subfield.closure (insert θ (Cl : Set G)) :=
    Subfield.closure_le.mpr fun x hx =>
      Subfield.subset_closure (Set.insert_subset_insert (SetLike.coe_subset_coe.mpr hH₀C) hx)
  have hDtop : Subfield.closure (insert θ (Cl : Set G)) = ⊤ :=
    eq_top_iff.mpr fun z _ => mem_of_isClosed_of_dense hd hDc (fun x hx => hle hx) z
  -- The element `θ` is not in `C`.
  have hθn : θ ∉ Cl := by
    intro h
    apply hC
    rw [eq_top_iff, ← hDtop]
    exact Subfield.closure_le.mpr (Set.insert_subset h subset_rfl)
  -- So `X ^ p - θ ^ p` is irreducible over `C`, and it is the minimal polynomial of `θ`.
  have hirr : Irreducible (X ^ p - Polynomial.C (⟨θ ^ p, hθC⟩ : Cl)) := by
    refine X_pow_sub_C_irreducible_of_prime hp.out fun b hb => hθn ?_
    have h : (b : G) ^ p = θ ^ p := by simpa using congrArg Subtype.val hb
    have hbθ : (b : G) = θ := frobenius_inj G p (by rw [frobenius_def, frobenius_def]; exact h)
    rw [← hbθ]
    exact b.2
  have hmin : X ^ p - Polynomial.C (⟨θ ^ p, hθC⟩ : Cl) = minpoly Cl θ :=
    minpoly.eq_of_irreducible_of_monic hirr haeval (monic_X_pow_sub_C _ hp.out.ne_zero)
  have hrel := T3ClosurePDegree.relfinrank_closure_insert hint
  rw [hDtop, ← hmin, natDegree_X_pow_sub_C] at hrel
  exact hrel

/-- **Lemma 7.12.20, the completion descent.** Volume 9, Lemma 7.12.20 of the handbook, and Theorem 9 of part C13 of the research notes of package C (C13.16). Let `G` be a complete valued field of rank one and characteristic `p`, let `E'` be a closed subfield with `E' ≠ G`, let `H₀ ⊆ E'` be a subfield, and let `θ ∈ G` with `θ ^ p ∈ H₀` such that `H₀(θ)` is dense in `G`. Then the closure of `H₀` is `E'`. The proof uses Lemma 7.12.18, part 3, in the form of fact (F1) of Section 7.2 (`T3PBasisClosure.isClosed_closure_union`) and the count `[G : C] = [G : E'] [E' : C] = p`. -/
theorem topologicalClosure_eq_of_dense_adjoin_pthRoot {E' H₀ : Subfield G} {θ : G}
    (hE'c : IsClosed (E' : Set G)) (hE' : E' ≠ ⊤) (hH₀ : H₀ ≤ E') (hθ : θ ^ p ∈ H₀)
    (hd : DenseSubfield (Valued.v : Valuation G ℝ≥0) (Subfield.closure (insert θ (H₀ : Set G)))) :
    H₀.topologicalClosure = E' := by
  have hCE : H₀.topologicalClosure ≤ E' := Subfield.topologicalClosure_minimal H₀ hH₀ hE'c
  have hC : H₀.topologicalClosure ≠ ⊤ := fun h => hE' (top_le_iff.mp (h ▸ hCE))
  have hrel := relfinrank_topologicalClosure_eq hθ hd hC
  rw [← Subfield.relfinrank_mul_relfinrank hCE le_top] at hrel
  have hpr : (H₀.topologicalClosure.relfinrank E' * E'.relfinrank ⊤).Prime := hrel ▸ hp.out
  have h1 : E'.relfinrank ⊤ ≠ 1 := fun h =>
    hE' (top_le_iff.mp (Subfield.relfinrank_eq_one_iff.mp h))
  rcases Nat.prime_mul_iff.mp hpr with ⟨-, h⟩ | ⟨-, h⟩
  · exact absurd h h1
  · exact le_antisymm hCE (Subfield.relfinrank_eq_one_iff.mp h)

/-- **The index of `E'`.** Volume 9, Lemma 7.12.20 of the handbook. In the situation of Lemma 7.12.20 (`topologicalClosure_eq_of_dense_adjoin_pthRoot`), the degree `[G : E']` is `p`. So the theorem does not need the hypothesis that `[G : E']` is finite. -/
theorem relfinrank_eq_of_dense_adjoin_pthRoot {E' H₀ : Subfield G} {θ : G}
    (hE'c : IsClosed (E' : Set G)) (hE' : E' ≠ ⊤) (hH₀ : H₀ ≤ E') (hθ : θ ^ p ∈ H₀)
    (hd : DenseSubfield (Valued.v : Valuation G ℝ≥0) (Subfield.closure (insert θ (H₀ : Set G)))) :
    E'.relfinrank ⊤ = p := by
  have h := topologicalClosure_eq_of_dense_adjoin_pthRoot hE'c hE' hH₀ hθ hd
  have hrel := relfinrank_topologicalClosure_eq hθ hd (by rw [h]; exact hE')
  rwa [h] at hrel

/-- **Lemma 7.12.20, the density in `E'`.** Volume 9, Lemma 7.12.20 of the handbook, the first claim. In the situation of Lemma 7.12.20 (`topologicalClosure_eq_of_dense_adjoin_pthRoot`), the field `H₀` is dense in `E'` for the restriction of the valuation of `G` to `E'`. -/
theorem denseSubfield_comap_of_dense_adjoin_pthRoot {E' H₀ : Subfield G} {θ : G}
    (hE'c : IsClosed (E' : Set G)) (hE' : E' ≠ ⊤) (hH₀ : H₀ ≤ E') (hθ : θ ^ p ∈ H₀)
    (hd : DenseSubfield (Valued.v : Valuation G ℝ≥0) (Subfield.closure (insert θ (H₀ : Set G)))) :
    DenseSubfield ((Valued.v : Valuation G ℝ≥0).comap E'.subtype) (H₀.comap E'.subtype) := by
  have h := topologicalClosure_eq_of_dense_adjoin_pthRoot hE'c hE' hH₀ hθ hd
  intro z y hy
  have hz : (z : G) ∈ H₀.topologicalClosure := by
    rw [h]
    exact z.2
  have hz' : (z : G) ∈ closure (H₀ : Set G) := hz
  have hy0 : 0 < Valued.v (y : G) :=
    pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr fun h0 => hy (Subtype.ext h0))
  obtain ⟨c, hc, hzc⟩ := T3PDegreeAtMostM.mem_closure_iff_valuation.mp hz' _ hy0
  exact ⟨⟨c, hH₀ hc⟩, hc, hzc⟩

end Closure

/-! ### Lemma 7.12.21: algebraic independence from density and the `p`-degree -/

section Independence

variable (k : Type*) [Field k] {p : ℕ} [hp : Fact p.Prime] [ExpChar k p] [PerfectRing k p]

/-- **Lemma 7.12.21, algebraic independence.** Volume 9, Lemma 7.12.21 of the handbook, Lemma 7.4.10, part 1, and Theorem 10 of part C13 of the research notes of package C (C13.19). Let `k` be a perfect field, and let `K` be a field over `k` of characteristic `p` with a valuation `v` of rank one that is not trivial, such that `K` is complete for `v` and `[K : K^p] = p ^ n`. Let `w_1, ..., w_n ∈ K` be such that `k(w)` is dense in `K`. Then `w` is algebraically independent over `k`, and `w` is a `p`-basis of `K`. The proof uses fact (F3) of Section 7.2 (`T3RationalDense.finrank_pthPowers`). -/
theorem algebraicIndependent_of_dense_of_pDegree {K : Type*} [Field K] [CharP K p] [Algebra k K]
    (v : Valuation K ℝ≥0) [v.IsNontrivial] (hcomp : IsSequentiallyComplete v) {ι : Type*}
    [Fintype ι] [DecidableEq ι] {w : ι → K}
    (hd : DenseSubfield v (IntermediateField.adjoin k (Set.range w)).toSubfield)
    (hdeg : finrank (pthPowers K p) K = p ^ Fintype.card ι) :
    AlgebraicIndependent k w ∧ IsPBasisFamily p w := by
  let : Valued K ℝ≥0 := Valued.mk' v
  have : (Valued.v : Valuation K ℝ≥0).IsNontrivial := ‹v.IsNontrivial›
  have := T3RationalDense.completeSpace_of_isSequentiallyComplete (L := K) hcomp
  have hP : IsPBasisFamily p w := isPBasisFamily_of_dense k hd hdeg
  refine ⟨?_, hP⟩
  set L := IntermediateField.adjoin k (Set.range w) with hL
  set w' : ι → L := adjoinRangeElem k w with hw'
  have hw : (algebraMap L K) ∘ w' = w := funext fun _ => rfl
  -- The `p`-monomials of `w` are linearly independent over `L^p`.
  have hli : LinearIndependent (pthPowers L p) (pmon p w') :=
    T3RationalDense.linearIndependent_pmon_of_map (algebraMap L K) w' (by rw [hw]; exact hP.1)
  have : CharP L p := (algebraMap L K).charP (algebraMap L K).injective p
  have : PerfectField k := PerfectRing.toPerfectField k p
  have : Algebra.EssFiniteType k L :=
    IntermediateField.essFiniteType_iff.mpr
      (IntermediateField.fg_adjoin_of_finite (Set.finite_range w))
  -- The field `L` is algebraic over `k[w]`, so `trdeg_k L` is finite.
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range w')) L := by
    refine IntermediateField.isAlgebraic_adjoin_iff_top.mp ⟨fun a => ?_⟩
    have ha : a ∈ IntermediateField.adjoin k (Set.range w') := by
      rw [hw', adjoin_range_adjoinRangeElem]
      exact IntermediateField.mem_top
    exact isAlgebraic_algebraMap (⟨a, ha⟩ : IntermediateField.adjoin k (Set.range w'))
  have htr : Algebra.trdeg k L < Cardinal.aleph0 :=
    (Algebra.IsAlgebraic.trdeg_le_cardinalMk k (Set.range w')).trans_lt
      (Cardinal.lt_aleph0_of_finite _)
  obtain ⟨d, hdd⟩ := Cardinal.lt_aleph0.mp htr
  -- Fact (F3): `[L : L^p] = p ^ d`, so `n ≤ d`.
  have hfr : finrank (pthPowers L p) L = p ^ d :=
    T3RationalDense.finrank_pthPowers (k := k) hdd
  have : Module.Finite (pthPowers L p) L :=
    Module.finite_of_finrank_pos (by rw [hfr]; exact pow_pos hp.out.pos d)
  have hle : Fintype.card (ι → Fin p) ≤ finrank (pthPowers L p) L := hli.fintype_card_le_finrank
  rw [hfr, Fintype.card_fun, Fintype.card_fin] at hle
  have hcard : Fintype.card ι ≤ d := (pow_le_pow_iff_right₀ hp.out.one_lt).mp hle
  -- So `w` is a transcendence basis of `L` over `k`.
  have hb : IsTranscendenceBasis k w' :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k w' (by
      rw [Cardinal.mk_fintype, hdd, Cardinal.lift_natCast, Cardinal.lift_natCast]
      exact_mod_cast hcard)
  have h := hb.1.map' (f := IsScalarTower.toAlgHom k L K) (algebraMap L K).injective
  exact h

/-- **Lemma 7.12.21 for a closed subfield.** Volume 9, Lemma 7.12.21 of the handbook with `N = E'`, as Step 0 of the proof of Theorem 7.12.22 uses it, and Theorem 10 of part C13 of the research notes of package C (C13.19). Let `G` be a complete valued field of rank one and characteristic `p` over a perfect field `k`, and let `E'` be a closed intermediate field with a value that is not `0` or `1`, and with `[E' : E'^p] = p ^ n`. Let `w_1, ..., w_n ∈ E'` be such that `k(w)` is dense in `E'`. Then `w` is algebraically independent over `k`, and `w` is a `p`-basis of `E'`. -/
theorem algebraicIndependent_of_dense_of_pDegree_of_isClosed {G : Type*} [Field G] [CharP G p]
    [Algebra k G] [Valued G ℝ≥0] [CompleteSpace G] (E' : IntermediateField k G)
    (hE'c : IsClosed (E' : Set G)) (hE'v : ∃ x ∈ E', Valued.v x ≠ 0 ∧ Valued.v x ≠ 1)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → E'}
    (hd : DenseSubfield ((Valued.v : Valuation G ℝ≥0).comap (algebraMap E' G))
      (IntermediateField.adjoin k (Set.range w)).toSubfield)
    (hdeg : finrank (pthPowers E' p) E' = p ^ Fintype.card ι) :
    AlgebraicIndependent k w ∧ IsPBasisFamily p w := by
  obtain ⟨x, hxE, hx0, hx1⟩ := hE'v
  have : (Valued.v : Valuation G ℝ≥0).IsNontrivial := ⟨⟨x, hx0, hx1⟩⟩
  have : ((Valued.v : Valuation G ℝ≥0).comap (algebraMap E' G)).IsNontrivial :=
    ⟨⟨⟨x, hxE⟩, hx0, hx1⟩⟩
  have : CharP E' p := (algebraMap E' G).charP (algebraMap E' G).injective p
  have hcomp : IsSequentiallyComplete ((Valued.v : Valuation G ℝ≥0).comap (algebraMap E' G)) :=
    T3DenseGenerator.isSequentiallyComplete_of_isApprox _
      T3RationalSetting.isSequentiallyComplete_of_completeSpace E' fun y hy =>
        hE'c.closure_subset (T3PDegreeAtMostM.mem_closure_iff_valuation.mpr hy)
  exact algebraicIndependent_of_dense_of_pDegree k _ hcomp hd hdeg

/-- **Lemma 7.12.21, the rational complete field.** Volume 9, Lemma 7.12.21 and Step 0 of the proof of Theorem 7.12.22 of the handbook, Definition 6.11.7, and Theorem 10 of part C13 of the research notes of package C (C13.19). Let `k` be a perfect field, and let `K` be a field over `k` of characteristic `p` with a valuation `v` of rank one that is not trivial, such that `K` is complete for `v` and `[K : K^p] = p ^ (m + 1)`. Let `w_0, ..., w_m ∈ K` be such that `k(w)` is dense in `K`. Let `v` be trivial on `k`, let the residue field be `k`, let the values `v(w_1), ..., v(w_m)` be multiplicatively independent, and let each nonzero value have a positive power in the group that they generate. Then `K` is a rational complete field of rational rank `m` over `k`, with the rational coordinate system `w`. The density and the `p`-degree give the algebraic independence (`algebraicIndependent_of_dense_of_pDegree`) and `v(w_i) ≠ 0`. The other conditions of Definition 6.11.7 are hypotheses: they do not follow from the density and the `p`-degree. -/
theorem isRationalCompleteField_of_dense_of_pDegree {K : Type*} [Field K] [CharP K p]
    [Algebra k K] (v : Valuation K ℝ≥0) [hv : v.IsNontrivial] {m : ℕ} {w : Fin (m + 1) → K}
    (hk : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) (hcomp : IsSequentiallyComplete v)
    (hres : ∀ x : K, v x = 1 → ∃ c : k, v (x - algebraMap k K c) < 1)
    (hd : DenseSubfield v (IntermediateField.adjoin k (Set.range w)).toSubfield)
    (hdeg : IsAnalyticRegime K p m)
    (hmul : ∀ a : Fin m → ℤ, ∏ i, v (w i.succ) ^ a i = 1 → a = 0)
    (hrank : ∀ x : K, x ≠ 0 → ∃ n : ℕ, 0 < n ∧
      ∃ a : Fin m → ℤ, v x ^ n = ∏ i, v (w i.succ) ^ a i) :
    IsRationalCompleteField k v m := by
  have hdeg' : finrank (pthPowers K p) K = p ^ Fintype.card (Fin (m + 1)) := by
    rw [Fintype.card_fin]
    exact hdeg
  obtain ⟨hai, -⟩ := algebraicIndependent_of_dense_of_pDegree k v hcomp hd hdeg'
  refine ⟨hk, hv.exists_val_nontrivial, hcomp, hres, w,
    ⟨le_top, hai, fun i => (Valuation.ne_zero_iff v).mpr (hai.ne_zero i.succ), hmul,
      T3RationalDense.denseSubfield_comap_top_iff.mpr hd⟩, hrank⟩

end Independence

/-! ### Lemma 7.12.19: density from the parameters of a local ring -/

section Parameters

variable {F : Type*} [Field F] (v : Valuation F ℝ≥0) {R : Subring F} {ι : Type*} [Fintype ι]
  {u : ι → R}

/-- **The value on the ideal `(u)`.** Let `v ≤ 1` on `R`, and let `v(u_i) ≤ q` for each `i`. Then `v ≤ q` on the ideal `(u_1, ..., u_n)` of `R`. -/
theorem valuation_le_of_mem_span (hR : ∀ r : R, v r ≤ 1) {q : ℝ≥0} (hq : ∀ i, v (u i) ≤ q)
    {x : R} (hx : x ∈ Ideal.span (Set.range u)) : v x ≤ q := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hx
  push_cast
  refine v.map_sum_le fun i _ => ?_
  rw [map_mul]
  calc v (c i) * v (u i) ≤ 1 * q := mul_le_mul' (hR _) (hq i)
    _ = q := one_mul q

/-- **The value on the powers of `(u)`.** Let `v ≤ 1` on `R`, and let `v(u_i) ≤ q` for each `i`. Then `v ≤ q ^ N` on the ideal `(u_1, ..., u_n) ^ N` of `R`. -/
theorem valuation_le_pow_of_mem_pow (hR : ∀ r : R, v r ≤ 1) {q : ℝ≥0} (hq : ∀ i, v (u i) ≤ q)
    (N : ℕ) {x : R} (hx : x ∈ Ideal.span (Set.range u) ^ N) : v x ≤ q ^ N := by
  induction N generalizing x with
  | zero =>
    rw [pow_zero]
    exact hR x
  | succ N ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on (C := fun y : R => v (y : F) ≤ q ^ (N + 1)) hx
      (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · rw [Subring.coe_mul, map_mul, pow_succ]
      exact mul_le_mul' (ih ha) (valuation_le_of_mem_span v hR hq hb)
    · rw [Subring.coe_add]
      exact v.map_add_le ha hb

variable {k₀ : Subfield F}

/-- **One step of the approximation.** Let each element of `R` be congruent modulo `I = (u_1, ..., u_n)` to an element of `R` in the subfield `k₀`. Then each element of `I ^ N` is congruent modulo `I ^ (N + 1)` to an element of `R` in the field `k₀(u)`. -/
theorem exists_sub_mem_pow_succ
    (hres : ∀ r : R, ∃ c : R, (c : F) ∈ k₀ ∧ r - c ∈ Ideal.span (Set.range u)) (N : ℕ) {x : R}
    (hx : x ∈ Ideal.span (Set.range u) ^ N) :
    ∃ P : R, (P : F) ∈ Subfield.closure ((k₀ : Set F) ∪ Set.range fun i => (u i : F)) ∧
      x - P ∈ Ideal.span (Set.range u) ^ (N + 1) := by
  set K₀ := Subfield.closure ((k₀ : Set F) ∪ Set.range fun i => (u i : F)) with hK₀
  set I := Ideal.span (Set.range u) with hI
  have huK : ∀ i, (u i : F) ∈ K₀ := fun i => Subfield.subset_closure (Or.inr ⟨i, rfl⟩)
  have huI : ∀ i, u i ∈ I := fun i => Ideal.subset_span (Set.mem_range_self i)
  induction N generalizing x with
  | zero =>
    obtain ⟨c, hc, hxc⟩ := hres x
    refine ⟨c, Subfield.subset_closure (Or.inl hc), ?_⟩
    rw [zero_add, pow_one]
    exact hxc
  | succ N ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on
      (C := fun y : R => ∃ P : R, (P : F) ∈ K₀ ∧ y - P ∈ I ^ (N + 1 + 1)) hx
      (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hb
      choose P hP hPe using fun i => ih (Ideal.mul_mem_right (c i) _ ha)
      refine ⟨∑ i, P i * u i, ?_, ?_⟩
      · push_cast
        exact sum_mem fun i _ => mul_mem (hP i) (huK i)
      · have h : a * ∑ i, c i * u i - ∑ i, P i * u i = ∑ i, (a * c i - P i) * u i := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [h]
        refine Ideal.sum_mem _ fun i _ => ?_
        rw [pow_succ _ (N + 1)]
        exact Ideal.mul_mem_mul (hPe i) (huI i)
    · obtain ⟨P, hP, hPe⟩ := ha
      obtain ⟨P', hP', hPe'⟩ := hb
      refine ⟨P + P', ?_, ?_⟩
      · push_cast
        exact add_mem hP hP'
      · have h : a + b - (P + P') = (a - P) + (b - P') := by ring
        rw [h]
        exact add_mem hPe hPe'

/-- **The approximation.** Let each element of `R` be congruent modulo `I = (u_1, ..., u_n)` to an element of `R` in the subfield `k₀`. Then for each `N`, each element of `R` is congruent modulo `I ^ N` to an element of `R` in the field `k₀(u)`. -/
theorem exists_sub_mem_pow
    (hres : ∀ r : R, ∃ c : R, (c : F) ∈ k₀ ∧ r - c ∈ Ideal.span (Set.range u)) (N : ℕ) (x : R) :
    ∃ P : R, (P : F) ∈ Subfield.closure ((k₀ : Set F) ∪ Set.range fun i => (u i : F)) ∧
      x - P ∈ Ideal.span (Set.range u) ^ N := by
  induction N with
  | zero =>
    refine ⟨0, zero_mem _, ?_⟩
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ N ih =>
    obtain ⟨P, hP, hPe⟩ := ih
    obtain ⟨P', hP', hPe'⟩ := exists_sub_mem_pow_succ hres N hPe
    refine ⟨P + P', ?_, ?_⟩
    · push_cast
      exact add_mem hP hP'
    · have h : x - (P + P') = x - P - P' := by ring
      rw [h]
      exact hPe'

/-- **Lemma 7.12.19, the general form.** Volume 9, Lemma 7.12.19 of the handbook, and Theorem 8 of part C13 of the research notes of package C (C13.15). Let `R` be a subring of a field `F` such that each element of `F` is a quotient of elements of `R`, let `v ≤ 1` on `R`, and let `u_1, ..., u_n ∈ R` have `v(u_i) < 1`. Let `k₀` be a subfield of `F` such that each element of `R` is congruent modulo `(u_1, ..., u_n)` to an element of `R` in `k₀`. Then `k₀(u)` is dense in `F`. -/
theorem denseSubfield_closure_of_span (hR : ∀ r : R, v r ≤ 1) (hu : ∀ i, v (u i) < 1)
    (hres : ∀ r : R, ∃ c : R, (c : F) ∈ k₀ ∧ r - c ∈ Ideal.span (Set.range u))
    (hfrac : ∀ z : F, ∃ a b : R, (b : F) ≠ 0 ∧ z = a / b) :
    DenseSubfield v (Subfield.closure ((k₀ : Set F) ∪ Set.range fun i => (u i : F))) := by
  intro z y hy
  set q : ℝ≥0 := Finset.univ.sup fun i => v (u i) with hqdef
  have hq : ∀ i, v (u i) ≤ q := fun i =>
    Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ i)
  have hq1 : q < 1 := (Finset.sup_lt_iff zero_lt_one).mpr fun i _ => hu i
  obtain ⟨a, b, hb, rfl⟩ := hfrac z
  have hvb : 0 < v (b : F) := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff v).mpr hb)
  have hvy : 0 < v y := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff v).mpr hy)
  obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one (lt_min hvb (mul_pos (mul_pos hvb hvb) hvy)) hq1
  obtain ⟨P, hP, hPe⟩ := exists_sub_mem_pow hres N a
  obtain ⟨Q, hQ, hQe⟩ := exists_sub_mem_pow hres N b
  have hva : v ((a : F) - P) ≤ q ^ N := by
    have h := valuation_le_pow_of_mem_pow v hR hq N hPe
    push_cast at h
    exact h
  have hvb' : v ((b : F) - Q) ≤ q ^ N := by
    have h := valuation_le_pow_of_mem_pow v hR hq N hQe
    push_cast at h
    exact h
  -- The approximation `Q` of `b` has the value of `b`.
  have hvQ : v (Q : F) = v b := by
    have h : v ((b : F) - Q) < v b := hvb'.trans_lt (hN.trans_le (min_le_left _ _))
    rw [show (Q : F) = b - (b - Q) by ring]
    exact Valuation.map_sub_eq_of_lt_left v h
  have hQ0 : (Q : F) ≠ 0 := (Valuation.ne_zero_iff v).mp (by rw [hvQ]; exact hvb.ne')
  refine ⟨P / Q, div_mem hP hQ, ?_⟩
  have key : (a : F) / b - P / Q = (((a : F) - P) * b - a * ((b : F) - Q)) / (b * Q) := by
    rw [div_sub_div _ _ hb hQ0]
    congr 1
    ring
  have hnum : v (((a : F) - P) * b - a * ((b : F) - Q)) ≤ q ^ N := by
    refine v.map_sub_le ?_ ?_
    · rw [map_mul]
      calc v ((a : F) - P) * v (b : F) ≤ q ^ N * 1 := mul_le_mul' hva (hR b)
        _ = q ^ N := mul_one _
    · rw [map_mul]
      calc v (a : F) * v ((b : F) - Q) ≤ 1 * q ^ N := mul_le_mul' (hR a) hvb'
        _ = q ^ N := one_mul _
  rw [key, map_div₀, map_mul, hvQ, div_lt_iff₀ (mul_pos hvb hvb)]
  calc v (((a : F) - P) * b - a * ((b : F) - Q)) ≤ q ^ N := hnum
    _ < v (b : F) * v (b : F) * v y := hN.trans_le (min_le_right _ _)
    _ = v y * (v (b : F) * v (b : F)) := mul_comm _ _

/-- **Lemma 7.12.19, density from the parameters of a local ring.** Volume 9, Lemma 7.12.19 of the handbook, and Theorem 8 of part C13 of the research notes of package C (C13.15). Let `k` be a field, let `F` be a field over `k` with a valuation `v` with values in `ℝ≥0`, and let `R` be a local subring of `F` such that each element of `F` is a quotient of elements of `R`. Let `v ≤ 1` on `R` and `v < 1` on the maximal ideal `m_R`, let `m_R = (u_1, ..., u_n)`, and let the map `k → R/m_R` be surjective. Then `k(u)` is dense in `F`. The ring `R` does not need to be noetherian. -/
theorem denseSubfield_of_maximalIdeal_span {k : Type*} [Field k] [Algebra k F] [IsLocalRing R]
    (hR : ∀ r : R, v r ≤ 1) (hm : ∀ r ∈ IsLocalRing.maximalIdeal R, v (r : F) < 1)
    (hspan : IsLocalRing.maximalIdeal R = Ideal.span (Set.range u))
    (hres : ∀ r : R, ∃ c : k, ∃ m ∈ IsLocalRing.maximalIdeal R, (r : F) = algebraMap k F c + m)
    (hfrac : ∀ z : F, ∃ a b : R, (b : F) ≠ 0 ∧ z = a / b) :
    DenseSubfield v (IntermediateField.adjoin k (Set.range fun i => (u i : F))).toSubfield := by
  have hu : ∀ i, v (u i) < 1 := fun i =>
    hm _ (by rw [hspan]; exact Ideal.subset_span (Set.mem_range_self i))
  have hres' : ∀ r : R, ∃ c : R, (c : F) ∈ (algebraMap k F).fieldRange ∧
      r - c ∈ Ideal.span (Set.range u) := fun r => by
    obtain ⟨c, m, hm', hr⟩ := hres r
    refine ⟨r - m, RingHom.mem_fieldRange.mpr ⟨c, ?_⟩, ?_⟩
    · push_cast
      rw [hr]
      ring
    · rw [sub_sub_cancel, ← hspan]
      exact hm'
  refine T3RationalDense.denseSubfield_mono (denseSubfield_closure_of_span v hR hu hres' hfrac) ?_
  rw [Subfield.closure_le]
  rintro x (hx | ⟨i, rfl⟩)
  · obtain ⟨c, rfl⟩ := RingHom.mem_fieldRange.mp hx
    exact (IntermediateField.adjoin k _).algebraMap_mem c
  · exact IntermediateField.subset_adjoin k _ (Set.mem_range_self i)

end Parameters

/-! ### Lemma 6.7.3, part 2: the span of `D(R)` is finitely generated -/

section Derivations

open Submodule

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (R : Subalgebra k K)
  (D : Derivation k K K)

/-- **The derivation on a subalgebra of finite type.** Let `σ` be a finite set of elements of `R`. Then `D a` is in the `R`-span of the elements `D s` with `s ∈ σ`, for each `a ∈ k[σ]`. This is the Leibniz rule. -/
theorem apply_mem_span_of_mem_adjoin (σ : Set R) {a : R} (ha : a ∈ Algebra.adjoin k σ) :
    D a ∈ span R ((fun y : R => D y) '' σ) := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact subset_span ⟨x, hx, rfl⟩
  | algebraMap c =>
    rw [Subalgebra.coe_algebraMap, D.map_algebraMap]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [Subalgebra.coe_add, map_add]
    exact add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [Subalgebra.coe_mul, Derivation.leibniz]
    exact add_mem (smul_mem _ x hy) (smul_mem _ y hx)

/-- **The span of `D(R)` is finitely generated.** Volume 9, Lemma 6.7.3, part 2, of the handbook, the first step of the proof by Nakayama's lemma. Let `R` be a `k`-subalgebra of `K` that is essentially of finite type over `k`, and let `D` be a `k`-derivation of `K`. Then the `R`-span of `D(R)` is finitely generated. Let `R` be the localization of `k[σ]` with `σ` finite. For `f = a / g` with `a, g ∈ k[σ]` and `g` a unit of `R`, the Leibniz rule gives `D f = g⁻¹ D a - (f g⁻¹) D g`. So the `R`-span of `D(R)` is the `R`-span of the finite set `D(σ)`. This is the hypothesis `hfg` of `T3LogDerivationModule.apply_mem_logModule`. -/
theorem span_range_apply_fg [Algebra.EssFiniteType k R] :
    (span R (Set.range fun f : R => D f)).FG := by
  classical
  obtain ⟨σ, hσ⟩ := (Algebra.essFiniteType_iff k R).mp ‹Algebra.EssFiniteType k R›
  set N := span R ((fun y : R => D y) '' (σ : Set R)) with hN
  have hmem : ∀ f : R, D f ∈ N := by
    intro f
    obtain ⟨t, ht, htu, hft⟩ := hσ f
    have h1 : (t : K) * D f = D (f * t : R) - (f : K) * D t := by
      rw [Subalgebra.coe_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      ring
    have h2 : (t : K) * D f ∈ N := by
      rw [h1]
      exact sub_mem (apply_mem_span_of_mem_adjoin R D _ hft)
        (smul_mem N f (apply_mem_span_of_mem_adjoin R D _ ht))
    have hinv : ((↑htu.unit⁻¹ : R) : K) * (t : K) = 1 := by
      rw [← Subalgebra.coe_mul, htu.val_inv_mul, Subalgebra.coe_one]
    have h3 := smul_mem N (↑htu.unit⁻¹ : R) h2
    rwa [Subalgebra.smul_def, smul_eq_mul, ← mul_assoc, hinv, one_mul] at h3
  refine ⟨σ.image fun y : R => D y, le_antisymm ?_ ?_⟩
  · rw [Finset.coe_image]
    exact span_mono (Set.image_subset_range _ _)
  · rw [span_le]
    rintro _ ⟨f, rfl⟩
    rw [Finset.coe_image]
    exact hmem f

/-- **Lemma 6.7.3, part 2, for a ring essentially of finite type.** Volume 9, Lemma 6.7.3, part 2, of the handbook, the proof by Nakayama's lemma. Let `R` be a `k`-subalgebra of `K` that is essentially of finite type over `k`, and let `D` be a `k`-derivation of `K`. Let the ideal of `R` spanned by `t` and the `x j` be in the Jacobson radical (for example, let `R` be local and let these elements span its maximal ideal), and let each element of `R` be a constant of `k` modulo this ideal. Then `D(R) ⊆ J_R(D)`. The ring `R` does not need to be regular. -/
theorem apply_mem_logModule_of_essFiniteType [Algebra.EssFiniteType k R] {ι : Type*}
    (x : ι → R) (hx : ∀ j, (x j : K) ≠ 0) (t : R)
    (hY : Ideal.span (insert t (Set.range x)) ≤ Ideal.jacobson ⊥)
    (hres : ∀ f : R, ∃ c : k, f - algebraMap k R c ∈ Ideal.span (insert t (Set.range x)))
    (f : R) : D f ∈ T3LogDerivationModule.logModule R D (fun j => (x j : K)) t :=
  T3LogDerivationModule.apply_mem_logModule R D x hx t hY hres (span_range_apply_fg R D) f

end Derivations

end T3DensityRoute

end Singularity
