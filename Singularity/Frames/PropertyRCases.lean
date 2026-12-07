/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.PropertyR

/-!
# Proved cases of Question 8.4.3

Question 8.4.3 of Volume 10 asks whether Statements M, F and C give the three clauses of property (R) at a valuative point (Definition 8.4.1). The book answers some cases. This file proves clause (R2) for `i = 0`, at every point of the link of every frame (Step (5a) after Question 8.4.3), and clause (R3) at the points of codimension `0` (Step 3), in particular at every point when `m(A) = 0`.

For `i = 0` there are no cube coordinates. Take no auxiliary variables, the cube frame `C` itself, and `W = Ξ`. The hypothesis of (R2) says that `Ξ` controls `J` at every point over the level fibre. Control includes goodness (Definition 9.2.3), and `ρ(Ξ, Ξ; z)` holds with no flows at all (the remark after Definition 11.1.8).

Clause (R3) asks for a new flow only when the codimension at the centre is positive, so it holds where the codimension is `0`. The centre of a point of the link lies in the support of `π`, since `|π|_w = e⁻¹ < 1`, and the codimension there is at most `m(A)`, the largest codimension on the support of `π`. So (R3) holds at every point of the link when `m(A) = 0`.

The relation `ρ` asks for an embedding of the local ring of the normalized blowup at the centre of the point into the function field of `X`, over the local ring of `X`. The normalized blowup of an integral scheme along a nonzero ideal is integral and birational to it, but the library has no normalization of a scheme, so this embedding is the named hypothesis `NormalizedBlowupStalksEmbed`.

## Main results

* `NormalizedBlowupStalksEmbed`: the local rings of a normalized blowup of an integral scheme embed into its function field (named hypothesis).
* `isGoodAt_of_controlsAt`: an ideal that controls some ideal at a point is good there.
* `LinkFrame.stableChartRel_self`: `ρ(t, t; z)` when `t` is good at `z`.
* `LinkFrame.ChartsOverBoxesAtDepth`: clause (R2) for a fixed number `i` of cube variables.
* `LinkFrame.chartsOverBoxesAtDepth_zero`: clause (R2) for `i = 0`.
* `LinkFrame.newFlowAt_of_codim_nonpos`: clause (R3) at a point of codimension `0`.
* `LinkFrame.newFlowAt_of_m_eq_zero`: clause (R3) at every point of the link when `m(A) = 0`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- The local rings of a normalized blowup embed into the function field. If `X` is integral and `f : Y ⟶ X` is the normalized blowup of `X` along `I`, then for every point `y` of `Y` there is an injective ring map from the local ring of `Y` at `y` to the function field of `X` that restricts to the canonical map on the local ring of `X` at `f y`. This holds because `Y` is integral and birational to `X`. Mathlib has no normalization of a scheme, so it is a named hypothesis. -/
def NormalizedBlowupStalksEmbed : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X] (Y : Scheme.{u}) (f : Y ⟶ X) (I : X.IdealSheafData),
    IsNormalizedBlowup f I → ∀ y : Y, ∃ φ : Y.presheaf.stalk y →+* X.functionField,
      Function.Injective φ ∧
        φ.comp (f.stalkMap y).hom = algebraMap (X.presheaf.stalk (f y)) X.functionField

namespace BethPoint

variable {X : Scheme.{u}}

/-- The norm of an ideal at a point of `X^beth` is at most `1`. -/
theorem norm_le_one (w : BethPoint X) (I : Ideal (X.presheaf.stalk w.centre)) : w.norm I ≤ 1 :=
  Real.iSup_le (fun f => w.le_one f) zero_le_one

/-- The norm of an ideal that contains `1` is at least `1`. -/
theorem one_le_norm (w : BethPoint X) {I : Ideal (X.presheaf.stalk w.centre)} (h : 1 ∈ I) :
    1 ≤ w.norm I := by
  have hbdd : BddAbove (Set.range fun f : I => w.seminorm f) := ⟨1, by
    rintro _ ⟨f, rfl⟩
    exact w.le_one f⟩
  calc (1 : ℝ) = w.seminorm ((⟨1, h⟩ : I) : X.presheaf.stalk w.centre) := (map_one w.seminorm).symm
    _ ≤ w.norm I := le_ciSup hbdd (⟨1, h⟩ : I)

end BethPoint

/-- An ideal that controls some ideal at a point is good there (Definition 9.2.3). The Taylor coefficient ideal of the unit ideal has norm at most `1`, and the unit ideal has norm `1`. -/
theorem isGoodAt_of_controlsAt {X : Scheme.{u}} {p : ℕ} {π I J : X.IdealSheafData}
    {w : BethPoint X} (h : ControlsAt p π I J w) : IsGoodAt p π I w := by
  obtain ⟨Y, f, hf, w', hw', C, s, b, hb, τ, hτ, -⟩ := h
  refine ⟨Y, f, hf, w', hw', C, s, b, hb, τ, hτ, (w'.norm_le_one _).trans (w'.one_le_norm ?_)⟩
  rw [pullbackIdealAt, stalkIdeal_top, Ideal.map_top]
  trivial

/-- With no flows, the substitution is the identity. -/
theorem flowSubst_zero {K : Type*} [CommRing K] (θ : Fin 0 → (K →+* PowerSeries K))
    (b : Fin 0 → K) (M : ℕ) (g : K) : flowSubst θ b M g = g := by
  simp [flowSubst, flowCoeff]

namespace LinkFrame

variable {k : Type u} [Field k] {p : ℕ} (A : LinkFrame.{u} k)

/-- The stable chart relation `ρ(t, t; z)` holds when `t` is good at `z` (the remark after Definition 11.1.8): take no flows. -/
theorem stableChartRel_self (hemb : NormalizedBlowupStalksEmbed.{u}) {t : A.X.IdealSheafData}
    {z : A.Link} (h : IsGoodAt p A.boundary t z.toBethPoint) : StableChartRel p A t t z := by
  obtain ⟨Y, f, hf, z', hz', -⟩ := id h
  obtain ⟨φ, hφ, hcomp⟩ := hemb A.X Y f t hf z'.centre
  have hsub : ∀ (g : Y.presheaf.stalk z'.centre) (N : ℕ),
      IsSubstApprox φ (fun l : Fin 0 => A.flow (Fin.elim0 l)) Fin.elim0 g g N :=
    fun g N => by
      unfold IsSubstApprox
      exact ⟨0, fun M _ => ⟨g, (flowSubst_zero _ _ _ _).symm, by
        rw [sub_self]
        exact zero_mem _⟩⟩
  refine ⟨h, Y, f, hf, z', hz', φ, hφ, hcomp, 0, Fin.elim0, Fin.elim0, fun l => l.elim0,
    fun g _ N => ⟨g, hsub g N⟩, fun N => le_antisymm ?_ ?_⟩
  · exact sup_le_sup_right (fun g hg => Ideal.subset_span (by exact ⟨g, hg, hsub g N⟩)) _
  · refine sup_le (Ideal.span_le.2 ?_) le_sup_right
    rintro r ⟨g, hg, M₀, hM⟩
    obtain ⟨r', hr', hm⟩ := hM M₀ le_rfl
    rw [flowSubst_zero] at hr'
    obtain rfl := hφ hr'
    simpa using Ideal.sub_mem _ (Ideal.mem_sup_left hg) (Ideal.mem_sup_right hm)

/-- Clause (R2) of property (R) at `w` (Definition 8.4.1) for a fixed number `i` of cube variables. `ChartsOverBoxesAt p w` is this clause for every `i` (`chartsOverBoxesAt_iff`). -/
def ChartsOverBoxesAtDepth (p : ℕ) (w : A.Link) (i : ℕ) : Prop :=
  ∀ (Q : Set (Fin i → ℝ)) (B : Patching.Box)
    (C : A.CubeFrame (Patching.cubeVars i)) (Ξ : C.frame.X.IdealSheafData)
    (J : A.X.IdealSheafData) (J₀ : C.frame.X.IdealSheafData),
    IsCompact Q → Q.Nonempty → (∀ r ∈ Q, ∀ l, -1 < r l ∧ r l < 0) → C.frame.IsStable Ξ →
    A.IsStable J → (∀ z, stalkIdeal J₀ z = pullbackIdealAt C.proj J z) →
    (∀ z : C.frame.Link, C.IsOver (A.levelFibre w) z → C.cubeCoords i z ∈ Q →
      z ∈ interior {z' : C.frame.Link | ControlsAt p C.frame.boundary Ξ J₀ z'.toBethPoint}) →
    ∃ (U : Finset Patching.Var) (c : Patching.Var → ℝ)
      (C' : A.CubeFrame (Patching.cubeVars i ∪ U)) (q : C'.frame.X ⟶ C.frame.X),
      (∀ u ∈ U, u.IsAux) ∧ (∀ u ∈ U, -u.bound < c u ∧ c u < 0) ∧ C'.Restricts C q ∧
      ∃ Ξ' J' W : C'.frame.X.IdealSheafData, C'.frame.IsStable W ∧
        (∀ z, stalkIdeal Ξ' z = pullbackIdealAt q Ξ z) ∧
        (∀ z, stalkIdeal J' z = pullbackIdealAt C'.proj J z) ∧
        ∀ z : C'.frame.Link, C'.IsOver (A.levelFibre w) z → (∀ u ∈ U, C'.logCoordOf u z = c u) →
          (∀ l < i, C'.logCoordOf (Patching.Var.cube l) z ∈ Set.Icc (B.lo l) (B.hi l)) →
          ControlsAt p C'.frame.boundary W J' z.toBethPoint ∧
            (C'.cubeCoords i z ∈ Q → StableChartRel p C'.frame Ξ' W z)

/-- Clause (R2) is clause (R2) for every number of cube variables. -/
theorem chartsOverBoxesAt_iff {w : A.Link} :
    A.ChartsOverBoxesAt p w ↔ ∀ i, A.ChartsOverBoxesAtDepth p w i :=
  Iff.rfl

/-- Clause (R2) for `i = 0` holds at every point of the link of every frame (Step (5a) after Question 8.4.3). Take no auxiliary variables, the cube frame itself and `W = Ξ`. The hypothesis gives `Ξ ▷_z J` at every point `z` over the level fibre, since `Q` is a nonempty subset of a point. Control includes goodness, and then `ρ(Ξ, Ξ; z)` holds with no flows. -/
theorem chartsOverBoxesAtDepth_zero (hemb : NormalizedBlowupStalksEmbed.{u}) (w : A.Link) :
    A.ChartsOverBoxesAtDepth p w 0 := by
  intro Q B C Ξ J J₀ _ hQ _ hΞst _ hJ₀ hΞ
  have hctrl : ∀ z : C.frame.Link, C.IsOver (A.levelFibre w) z →
      ControlsAt p C.frame.boundary Ξ J₀ z.toBethPoint := fun z hz => by
    obtain ⟨r, hr⟩ := hQ
    have := interior_subset (hΞ z hz (Subsingleton.elim r (C.cubeCoords 0 z) ▸ hr))
    exact this
  refine ⟨∅, fun _ => 0, ?_⟩
  rw [Finset.union_empty]
  refine ⟨C, 𝟙 _, by simp, by simp, ⟨subset_rfl, Category.id_comp _, fun v => by simp⟩, Ξ, J₀, Ξ,
    hΞst, fun z => ?_, hJ₀, fun z hz _ _ => ⟨hctrl z hz, fun _ =>
      C.frame.stableChartRel_self hemb (isGoodAt_of_controlsAt (hctrl z hz))⟩⟩
  simp only [pullbackIdealAt]
  simp
  exact (Ideal.map_id _).symm

/-- Clause (R3) at a point whose centre has codimension `0` (Step 3 after Question 8.4.3): (R3) asks for nothing there. -/
theorem newFlowAt_of_codim_nonpos {w : A.Link} (h : A.codim w.centre ≤ 0) : A.NewFlowAt p w :=
  fun hpos => absurd h (not_le.2 hpos)

/-- The centre of a point of the link lies in the support of the boundary: `|π|_w = e⁻¹ < 1`, while the unit ideal has norm `1`. -/
theorem centre_mem_boundary_support (w : A.Link) : w.centre ∈ A.boundary.support := by
  rw [← stalkIdeal_ne_top_iff]
  intro htop
  have h1 : 1 ≤ w.idealNorm A.boundary := w.one_le_norm (by rw [htop]; trivial)
  rw [w.idealNorm_boundary] at h1
  exact absurd h1 (not_le.2 ((Real.exp_lt_exp.2 (by norm_num)).trans_eq Real.exp_zero))

/-- The codimension at a point of the support of the boundary is at most `m(A)`. -/
theorem codim_le_m {z : A.X} (hz : z ∈ A.boundary.support) : A.codim z ≤ A.m := by
  let := A.algebraFunctionField
  have hbdd : BddAbove ((fun z => (A.codim z).toNat) '' (A.boundary.support : Set A.X)) := by
    refine ⟨(Algebra.trdeg k A.X.functionField).toNat, ?_⟩
    rintro _ ⟨z', -, rfl⟩
    have : A.codim z' ≤ (Algebra.trdeg k A.X.functionField).toNat := by
      simp only [codim]
      omega
    dsimp only
    omega
  have hle : (A.codim z).toNat ≤ A.m := le_csSup hbdd ⟨z, hz, rfl⟩
  omega

/-- Clause (R3) at every point of the link of a frame with `m(A) = 0`: every centre lies in the support of the boundary, where the codimension is at most `m(A) = 0`. -/
theorem newFlowAt_of_m_eq_zero (h : A.m = 0) (w : A.Link) : A.NewFlowAt p w :=
  A.newFlowAt_of_codim_nonpos (by
    have := A.codim_le_m (A.centre_mem_boundary_support w)
    omega)

end LinkFrame

end Singularity
