/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Patching.Glue
import Singularity.Patching.Slice

/-!
# The four statements of the proof

This file states Definition 10.4.1 of Volume 10 of the handbook, the four statements of the descending induction, and the three implications between them that the proof of Section 10.4 establishes. From here on "sees" and "matches" mean the interior versions: a set is contained in the interior of the visible set, resp. of the matching set. Log functions on `L_∅` are pulled back to `L_{[i]}` along the base projection.

## Main definitions

* `PatchingSystem.SphereFilling i k`: `Sph(i, k)`, filling spheres.
* `PatchingSystem.HypersurfaceJoin i k`: `Hyp(i, k)`, joining across a hypersurface.
* `PatchingSystem.PointFilling i k`: `Pt(i, k)`, filling near one level fibre.
* `PatchingSystem.GlobalModels k`: `Glob(k)`, global models.
* `PatchingSystem.FamilyPrincipalizationAt i`: the hypothesis P7 on `L_{[i]}` on its own.
* `PatchingSystem.PointFillingHypotheses`: the hypotheses P1, P2, P4, P5 and P6 of Proposition 10.4.4, with `PatchingSystem.Hypotheses.pointFillingHypotheses`.
* `Patching.HypersurfaceJoinOfSphereFilling`: the statement of Proposition 10.4.2.
* `Patching.SphereFillingOfPointFilling`: the statement of Proposition 10.4.3.
* `Patching.PointFillingHolds`: the statement of Proposition 10.4.4.

## Main results

* `PatchingSystem.boxSet_zero`, `PatchingSystem.boxBoundary_zero`: for `i = 0` the box set is the set itself and its boundary is empty.
* `PatchingSystem.sphereFilling_of_le`: `Sph(i, k)` is vacuous for `k ≥ D`, by Lemma 10.3.1(b).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u v

open Set

namespace Singularity

namespace Patching

/-- A fixed box, `[-3/4, -1/4]` in every coordinate. It is used where the box does not matter, for `i = 0`. -/
noncomputable def Box.std : Box :=
  ⟨fun _ => -3 / 4, fun _ => -1 / 4, fun _ => by norm_num, fun _ => by norm_num,
    fun _ => by norm_num⟩

namespace PatchingSystem

variable (G : PatchingSystem.{u, v})

/-- `Sph(i, k)`, filling spheres. For a saturated `K` with `k` independent levels, a box `B`, `Ξ ∈ M_{[i+1]}` and `λ ∈ Φ_∅`: if `Ξ` sees `λ` on `∂Box_{i+1}(K, B)`, then some `Ξ'` sees `λ` on `Box_{i+1}(K, B)` and matches `Ξ` on `∂Box_{i+1}(K, B)`. -/
def SphereFilling (i k : ℕ) : Prop :=
  ∀ K : Set (G.L ∅), G.IsSaturated K → G.HasIndepLevels K k →
  ∀ (B : Box) (Ξ : G.M (cubeVars (i + 1))) (lam : G.L ∅ → ℝ), lam ∈ G.Φ ∅ →
    G.boxBoundary (i + 1) K B ⊆ interior (G.Vis Ξ (fun z => lam (G.base z))) →
    ∃ Ξ' : G.M (cubeVars (i + 1)),
      G.boxSet (i + 1) K B ⊆ interior (G.Vis Ξ' (fun z => lam (G.base z))) ∧
      G.boxBoundary (i + 1) K B ⊆ interior (G.Mt Ξ' Ξ)

/-- `Hyp(i, k)`, joining across a hypersurface. For a saturated `K` with `k` independent levels, a box `B`, `ψ ∈ PL_∅`, `x < y`, `λ ∈ Φ_∅` and `s, t ∈ M_{[i]}`, with `λ' = λ + ψ⁺ + ψ⁻`: if `s` sees `λ'` on `Box_i(K ∩ {ψ ≤ y}, B)`, `t` sees `λ'` on `Box_i(K ∩ {ψ ≥ x}, B)` and `s` matches `t` on `∂Box_i(K ∩ {x ≤ ψ ≤ y}, B)`, then there are `x < x' < y' < y` and `r` that sees `λ'` on `Box_i(K ∩ {ψ ≥ x}, B)`, matches `s` on `Box_i(K ∩ {x ≤ ψ ≤ x'}, B)`, and matches `t` on `Box_i(K ∩ {ψ ≥ y'}, B)` and on `∂Box_i(K ∩ {ψ ≥ x}, B)`. -/
def HypersurfaceJoin (i k : ℕ) : Prop :=
  ∀ K : Set (G.L ∅), G.IsSaturated K → G.HasIndepLevels K k →
  ∀ (B : Box) (ψ : G.PLFun ∅) (x y : ℝ), x < y → ∀ lam : G.L ∅ → ℝ, lam ∈ G.Φ ∅ →
  ∀ s t : G.M (cubeVars i),
    G.boxSet i (K ∩ {z | ψ.eval z ≤ y}) B ⊆
      interior (G.Vis s (fun z => G.weight lam ψ (G.base z))) →
    G.boxSet i (K ∩ {z | x ≤ ψ.eval z}) B ⊆
      interior (G.Vis t (fun z => G.weight lam ψ (G.base z))) →
    G.boxBoundary i (K ∩ {z | x ≤ ψ.eval z ∧ ψ.eval z ≤ y}) B ⊆ interior (G.Mt s t) →
    ∃ (x' y' : ℝ) (r : G.M (cubeVars i)), x < x' ∧ x' < y' ∧ y' < y ∧
      G.boxSet i (K ∩ {z | x ≤ ψ.eval z}) B ⊆
        interior (G.Vis r (fun z => G.weight lam ψ (G.base z))) ∧
      G.boxSet i (K ∩ {z | x ≤ ψ.eval z ∧ ψ.eval z ≤ x'}) B ⊆ interior (G.Mt r s) ∧
      G.boxSet i (K ∩ {z | y' ≤ ψ.eval z}) B ⊆ interior (G.Mt r t) ∧
      G.boxBoundary i (K ∩ {z | x ≤ ψ.eval z}) B ⊆ interior (G.Mt r t)

/-- `Pt(i, k)`, filling near one level fibre. For a saturated `K` with `k` independent levels and `w ∈ K` there is `Ψ ∈ Φ_∅` such that for every box `B`, `Ξ ∈ M_{[i+1]}` and `λ ∈ Φ_∅`: if `Ξ` sees `λ` and `Ψ` on `∂Box_{i+1}(Fib(w), B)`, then some `Ξ'` sees `λ` on `Box_{i+1}(Fib(w), B)` and matches `Ξ` on `∂Box_{i+1}(Fib(w), B)`. -/
def PointFilling (i k : ℕ) : Prop :=
  ∀ K : Set (G.L ∅), G.IsSaturated K → G.HasIndepLevels K k → ∀ w ∈ K,
  ∃ Ψ ∈ G.Φ ∅, ∀ (B : Box) (Ξ : G.M (cubeVars (i + 1))) (lam : G.L ∅ → ℝ), lam ∈ G.Φ ∅ →
    G.boxBoundary (i + 1) (G.levelFibre w) B ⊆
      interior (G.Vis Ξ (fun z => lam (G.base z))) ∩
        interior (G.Vis Ξ (fun z => Ψ (G.base z))) →
    ∃ Ξ' : G.M (cubeVars (i + 1)),
      G.boxSet (i + 1) (G.levelFibre w) B ⊆ interior (G.Vis Ξ' (fun z => lam (G.base z))) ∧
      G.boxBoundary (i + 1) (G.levelFibre w) B ⊆ interior (G.Mt Ξ' Ξ)

/-- `Glob(k)`, global models. For a saturated `K` with `k` independent levels and `λ ∈ Φ_∅`, some model sees `λ` on `K`; and for `ψ ∈ PL_∅`, `a' < a` and `s₀` that sees `λ` and `ψ` on `K ∩ {ψ ≤ a}`, some `s` sees `λ` on `K` and matches `s₀` on `K ∩ {ψ ≤ a'}`. -/
def GlobalModels (k : ℕ) : Prop :=
  ∀ K : Set (G.L ∅), G.IsSaturated K → G.HasIndepLevels K k →
  ∀ lam : G.L ∅ → ℝ, lam ∈ G.Φ ∅ →
    (∃ s : G.M ∅, K ⊆ interior (G.Vis s lam)) ∧
    ∀ (ψ : G.PLFun ∅) (a' a : ℝ) (s₀ : G.M ∅), a' < a →
      K ∩ {z | ψ.eval z ≤ a} ⊆ interior (G.Vis s₀ lam) ∩ interior (G.VisPL s₀ ψ) →
      ∃ s : G.M ∅, K ⊆ interior (G.Vis s lam) ∧
        K ∩ {z | ψ.eval z ≤ a'} ⊆ interior (G.Mt s s₀)

variable {G}

theorem base_zero (z : G.L (cubeVars 0)) : G.base z = z :=
  G.proj_self _ z

/-- For `i = 0` the box set over `K` is `K`. -/
theorem boxSet_zero (K : Set (G.L ∅)) (B : Box) : G.boxSet 0 K B = K := by
  ext z
  constructor
  · rintro ⟨h, -⟩
    rwa [base_zero] at h
  · intro h
    refine ⟨?_, fun l hl => absurd hl (Nat.not_lt_zero l)⟩
    rw [base_zero]
    exact h

/-- For `i = 0` the boundary of a box set is empty. -/
theorem boxBoundary_zero (K : Set (G.L ∅)) (B : Box) : G.boxBoundary 0 K B = ∅ := by
  ext z
  constructor
  · rintro ⟨-, l, hl, -⟩
    exact absurd hl (Nat.not_lt_zero l)
  · intro h
    exact h.elim

/-- The family principalization hypothesis P7 on `L_{[i]}` on its own. It is the field `familyPrincipalization` of `Hypotheses` at `i`. -/
def FamilyPrincipalizationAt (i : ℕ) : Prop :=
  ∀ (n : ℕ) (K₀ : Set (G.L (cubeVars i))) (K : Fin n → Set (G.L (cubeVars i)))
    (ψ : G.PLFun (cubeVars i)) (a' a : ℝ) (f : G.L (cubeVars i) → ℝ) (s₀ : G.M (cubeVars i))
    (s : Fin n → G.M (cubeVars i)),
    a' < a → f ∈ G.Φ (cubeVars i) → G.IsSaturated K₀ → (∀ l, G.IsSaturated (K l)) →
    K₀ ⊆ interior (G.VisPL s₀ ψ) → (∀ l, K l ⊆ interior (G.VisPL (s l) ψ)) →
    (∀ l, K l ∩ {z | ψ.eval z ≤ a} ⊆ K₀ ∩ interior (G.Mt (s l) s₀)) →
    ∃ (t₀ : G.M (cubeVars i)) (t : Fin n → G.M (cubeVars i)),
      (K₀ ⊆ interior (G.Vis t₀ f) ∩ interior (G.Vis t₀ (G.logFn s₀)) ∧
        K₀ ∩ interior (G.Vis s₀ f) ⊆ interior (G.Vis s₀ (G.logFn t₀))) ∧
      ∀ l, K l ⊆ interior (G.Vis (t l) f) ∩ interior (G.Vis (t l) (G.logFn (s l))) ∧
        K l ∩ interior (G.Vis (s l) f) ⊆ interior (G.Vis (s l) (G.logFn (t l))) ∧
        K l ∩ {z | ψ.eval z ≤ a'} ⊆ interior (G.Mt (t l) t₀)

/-- The hypotheses of Proposition 10.4.4: P1, P2, P4, P5 and P6 of Definition 10.1.9. -/
structure PointFillingHypotheses : Prop where
  /-- P1 (gluing). -/
  gluing : G.GluingProperty
  /-- P2 (slice gluing). -/
  sliceGluing : G.SliceGluingProperty
  /-- P4 (local box condition). -/
  localBox : ∀ (i : ℕ) (w : G.L ∅) (Ξ : G.M (cubeVars i)) (f : G.L ∅ → ℝ), f ∈ G.Φ ∅ →
    ∀ (Q : Set (Fin i → ℝ)) (B : Box), IsCompact Q → Q.Nonempty →
    (∀ r ∈ Q, ∀ l, -1 < r l ∧ r l < 0) →
    (∀ z : G.L (cubeVars i), G.base z ∈ G.levelFibre w → G.cubeCoords i z ∈ Q →
      z ∈ interior (G.Vis Ξ (fun z => f (G.base z)))) →
    ∃ (U : Finset Var) (c : Var → ℝ) (W : G.M (cubeVars i ∪ U)),
      (∀ u ∈ U, u.IsAux) ∧ (∀ u ∈ U, -u.bound < c u ∧ c u < 0) ∧
      ∀ z : G.L (cubeVars i ∪ U), G.base z ∈ G.levelFibre w →
        (∀ u ∈ U, G.coord _ u z = c u) →
        (∀ l < i, G.coord _ (Var.cube l) z ∈ Set.Icc (B.lo l) (B.hi l)) →
        z ∈ G.Vis W (fun z => f (G.base z)) ∧
          (G.cubeCoords i z ∈ Q → G.radius (G.res Finset.subset_union_left Ξ) W z)
  /-- P5 (extension by a variable). -/
  extension : ∀ {S : Finset Var} (t W : G.M S) (K₀ : Set (G.L S)), K₀ ⊆ G.Val t →
    (∀ z ∈ K₀, G.radius t W z) →
    ∃ (v : Var) (_ : v ∉ S) (l₀ l₁ : ℝ) (X : G.M (insert v S)),
      -v.bound < l₀ ∧ l₀ < l₁ ∧ l₁ < -1 ∧ ∀ u : G.L (insert v S),
        (G.proj (Finset.subset_insert v S) u ∈ K₀ → l₀ ≤ G.coord _ v u →
          u ∈ G.Vis X (fun u => G.logFn t (G.proj (Finset.subset_insert v S) u))) ∧
        (G.proj (Finset.subset_insert v S) u ∈ G.Val t → -1 ≤ G.coord _ v u →
          u ∈ G.Mt X (G.res (Finset.subset_insert v S) t)) ∧
        (G.proj (Finset.subset_insert v S) u ∈ K₀ → l₀ ≤ G.coord _ v u → G.coord _ v u ≤ l₁ →
          u ∈ G.Mt X (G.res (Finset.subset_insert v S) W))
  /-- P6 (independent thickening). -/
  thickening : ∀ {S : Finset Var} (Z : G.M S) (ψ : G.L S → ℝ), ψ ∈ G.Φ S →
    ∀ C : Set (G.L S), C ⊆ G.Vis Z ψ →
    (∀ z ∈ C, ∃ f : Fin (S.card + 1) → (G.L S → ℝ), (∀ j, f j ∈ G.Φ S) ∧
      (∀ j, z ∈ G.Vis Z (f j)) ∧ LinearIndependent ℚ (fun j => f j z)) →
    ∃ Z' : G.M S, C ⊆ interior (G.Vis Z' ψ) ∧ G.Vis Z ψ ⊆ G.Mt Z' Z

/-- P1 to P8 contain the hypotheses of Proposition 10.4.4. -/
theorem Hypotheses.pointFillingHypotheses {D : ℕ} (hG : G.Hypotheses D) :
    G.PointFillingHypotheses :=
  ⟨hG.gluing, hG.sliceGluing, hG.localBox, hG.extension, hG.thickening⟩

/-- `Sph(i, k)` holds for `k ≥ D`: by Lemma 10.3.1(b) the set `K` is empty. -/
theorem sphereFilling_of_le {D : ℕ} (hG : G.Hypotheses D) {i k : ℕ} (hk : D ≤ k) :
    G.SphereFilling i k := by
  intro K _ hKk B Ξ lam _ _
  have he : K = ∅ := eq_empty_of_indepLevels_ge hG hKk hk
  subst he
  exact ⟨Ξ, fun z hz => (notMem_empty _ hz.1).elim, fun z hz => (notMem_empty _ hz.1.1).elim⟩

end PatchingSystem

open PatchingSystem

/-- The statement of Proposition 10.4.2 (spheres give joins): for a patching system that satisfies P1 and P2, `Sph(i, k + 1)` implies `Hyp(i, k)`. The book proves it with Lemmas 10.3.1(c), 10.3.5(a) and 10.3.6. It is proved as `Patching.hypersurfaceJoinOfSphereFilling` in `Singularity.Patching.HypersurfaceJoin`. -/
def HypersurfaceJoinOfSphereFilling : Prop :=
  ∀ G : PatchingSystem.{u, v}, G.GluingProperty → G.SliceGluingProperty → ∀ i k : ℕ,
    G.SphereFilling i (k + 1) → G.HypersurfaceJoin i k

/-- The statement of Proposition 10.4.3 (point fillings and joins give spheres): for a patching system that satisfies P1, and P7 on `L_{[i+1]}`, `Pt(i, k)` and `Hyp(i + 1, k)` imply `Sph(i, k)`. The book proves it with Lemmas 10.3.1(e), 10.3.2, 10.3.4 and 10.3.5. It is proved as `Patching.sphereFillingOfPointFilling` in `Singularity.Patching.SphereFilling`. -/
def SphereFillingOfPointFilling : Prop :=
  ∀ G : PatchingSystem.{u, v}, G.GluingProperty → ∀ i k : ℕ,
    G.FamilyPrincipalizationAt (i + 1) → G.PointFilling i k → G.HypersurfaceJoin (i + 1) k →
    G.SphereFilling i k

/-- The statement of Proposition 10.4.4 (filling near a level fibre): for a patching system that satisfies P1, P2, P4, P5 and P6, `Pt(i, k)` holds whenever `i + 1 ≤ k`. The book proves it with Lemmas 10.3.1(a), 10.3.1(d) and 10.3.6. It is proved as `Patching.pointFillingHolds` in `Singularity.Patching.PointFilling`. -/
def PointFillingHolds : Prop :=
  ∀ G : PatchingSystem.{u, v}, G.PointFillingHypotheses → ∀ i k : ℕ, i + 1 ≤ k →
    G.PointFilling i k

end Patching

end Singularity
