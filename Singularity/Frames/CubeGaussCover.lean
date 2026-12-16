/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeGaussExtension
import Singularity.Patching.Collar
import Singularity.Statements.PropertyR

/-!
# Finitely many radii, and Gauss extensions at radii in `Q`

This file is item PC.7a.3 of Statement P, a step of the proof of P4 for the patching system `G(A)` (Proposition 11.4.1 of Volume 10 of the handbook). The proof of P4 decides everything at the Gauss extensions `ζ_r` of one point, for log radii `r` in a compact set `Q`. Compactness of `Q` enters through two finiteness statements, proved here in abstract form.

* A finite net. Let `Q ⊆ ℝ^ι` be bounded and let a label take finitely many values on `Q` (in the application, the centre of `ζ_r` on a normalized blowup). For every finite set `E` of integral weights and every `δ > 0` there is a finite set `Γ ⊆ Q` such that every `r ∈ Q` has some `γ ∈ Γ` with the same label and `|⟨e, r - γ⟩| ≤ δ` for `e ∈ E`. In multiplicative terms the ratios `(e^r / e^γ)^e` lie in `[e^(-δ), e^δ]`.
* A uniform radius. Let `P x m` be a property that is monotone in `m < 1`. If every point of a compact set `Q` has a neighbourhood on which `P · m` holds for some `m < 1`, then one `m ∈ (0, 1)` works on all of `Q`.

It also gives the bookkeeping for the Gauss extensions. `gaussExtOf C w ρ hρ` is the Gauss extension `gaussExt` with log radii given on all variables, and `boxRadii i r c` takes `r_l` on the cube variables `l < i` and `c_v` on the others. So the Gauss extension of `w` along the cube variables and the frozen auxiliary variables, with radii `(r, c)`, is `C'.gaussExtOf w (boxRadii i r c) h`. For `r ∈ Q` it is a point of the link over `Fib(w)` with cube coordinates `r`, so the hypothesis of `ChartsOverBoxesAtDepth` applies to it (`gaussExtOf_mem_interior`).

## Main results

* `Singularity.exists_finite_labelNet`: the finite net.
* `Singularity.exists_uniform_radius`: the uniform radius.
* `Singularity.LinkFrame.CubeFrame.gaussExtOf`, `Singularity.LinkFrame.CubeFrame.boxRadii`: the Gauss extension with radii on all variables, and the radii `(r, c)`.
* `Singularity.LinkFrame.CubeFrame.cubeCoords_gaussExtOf`: the cube coordinates of the Gauss extension with radii `boxRadii i r c` are `r`.
* `Singularity.LinkFrame.CubeFrame.gaussExtOf_mem_interior`: the hypothesis of `ChartsOverBoxesAtDepth` at the Gauss extensions with cube radii in `Q`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Topology

universe u

namespace Singularity

/-- `|⟨e, r - γ⟩| ≤ (∑_l |e_l|) d(r, γ)` for the sup distance on `ℝ^ι`. -/
theorem abs_sum_mul_sub_le {ι : Type*} [Fintype ι] (e : ι → ℤ) (r γ : ι → ℝ) :
    |∑ l, (e l : ℝ) * (r l - γ l)| ≤ (∑ l, |(e l : ℝ)|) * dist r γ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [abs_mul, ← Real.dist_eq]
  exact mul_le_mul_of_nonneg_left (dist_le_pi_dist r γ l) (abs_nonneg _)

/-- A finite net of radii in `Q`, cut by a label with finitely many values on `Q` (the last step of the cell decomposition). Every `r ∈ Q` has some `γ ∈ Γ` with the same label and `|⟨e, r - γ⟩| ≤ δ` for each weight `e ∈ E`. -/
theorem exists_finite_labelNet {ι κ : Type*} [Fintype ι] {Q : Set (ι → ℝ)}
    (hQ : Bornology.IsBounded Q) (lab : (ι → ℝ) → κ) (hlab : (lab '' Q).Finite)
    (E : Finset (ι → ℤ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Γ : Finset (ι → ℝ), (Γ : Set (ι → ℝ)) ⊆ Q ∧ ∀ r ∈ Q, ∃ γ ∈ Γ, lab r = lab γ ∧
      ∀ e ∈ E, |∑ l, (e l : ℝ) * (r l - γ l)| ≤ δ := by
  set M : ℝ := 1 + ∑ e ∈ E, ∑ l, |(e l : ℝ)|
  have hM0 : 0 ≤ ∑ e ∈ E, ∑ l, |(e l : ℝ)| :=
    Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  have hM : 0 < M := by positivity
  have hε : 0 < δ / M := div_pos hδ hM
  have htb : TotallyBounded Q :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hQ.closure).totallyBounded.subset
      subset_closure
  have key : ∀ x : κ, ∃ t ⊆ Q ∩ lab ⁻¹' {x}, t.Finite ∧
      Q ∩ lab ⁻¹' {x} ⊆ ⋃ y ∈ t, Metric.ball y (δ / M) := fun x =>
    Metric.finite_approx_of_totallyBounded (htb.subset Set.inter_subset_left) _ hε
  choose t hts htf hcov using key
  have hT : (⋃ x ∈ lab '' Q, t x).Finite := hlab.biUnion fun x _ => htf x
  refine ⟨hT.toFinset, ?_, fun r hr => ?_⟩
  · intro γ hγ
    rw [Set.Finite.coe_toFinset, Set.mem_iUnion₂] at hγ
    obtain ⟨x, -, hx⟩ := hγ
    exact (hts x hx).1
  · obtain ⟨γ, hγ, hd⟩ := Set.mem_iUnion₂.1 (hcov (lab r) ⟨hr, rfl⟩)
    refine ⟨γ, hT.mem_toFinset.2 (Set.mem_iUnion₂.2 ⟨lab r, ⟨r, hr, rfl⟩, hγ⟩),
      ((hts _ hγ).2 : lab γ = lab r).symm, fun e he => ?_⟩
    have hd' : dist r γ ≤ δ / M := (Metric.mem_ball.1 hd).le
    have he' : ∑ l, |(e l : ℝ)| ≤ M := by
      have := Finset.single_le_sum (f := fun e : ι → ℤ => ∑ l, |(e l : ℝ)|)
        (fun e _ => Finset.sum_nonneg fun l _ => abs_nonneg _) he
      linarith
    calc |∑ l, (e l : ℝ) * (r l - γ l)| ≤ (∑ l, |(e l : ℝ)|) * dist r γ := abs_sum_mul_sub_le e r γ
      _ ≤ M * (δ / M) := mul_le_mul he' hd' dist_nonneg hM.le
      _ = δ := by field_simp

/-- A uniform radius (the second step of the cell decomposition). Let `P x m` be monotone in `m < 1`. If every point of the compact set `Q` has a neighbourhood on which `P · m` holds for some `m < 1`, then one `m ∈ (0, 1)` works on all of `Q`. -/
theorem exists_uniform_radius {X : Type*} [TopologicalSpace X] {Q : Set X} (hQ : IsCompact Q)
    (P : X → ℝ → Prop) (hmono : ∀ x m m', P x m → m ≤ m' → m' < 1 → P x m')
    (hloc : ∀ x ∈ Q, ∃ U ∈ 𝓝 x, ∃ m < 1, ∀ y ∈ U ∩ Q, P y m) :
    ∃ m, 0 < m ∧ m < 1 ∧ ∀ x ∈ Q, P x m := by
  choose U hU m hm hP using hloc
  obtain ⟨t, ht⟩ := hQ.elim_nhds_subcover' U hU
  set m₀ : ℝ := t.fold max (1 / 2) fun x => m x.1 x.2
  have h₁ : m₀ < 1 := (Finset.fold_max_lt _).2 ⟨by norm_num, fun x _ => hm x.1 x.2⟩
  refine ⟨m₀, lt_of_lt_of_le (by norm_num) ((Finset.le_fold_max _).2 (Or.inl le_rfl)), h₁,
    fun y hy => ?_⟩
  obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.1 (ht hy)
  exact hmono y _ _ (hP x.1 x.2 y ⟨hyx, hy⟩) ((Finset.le_fold_max _).2 (Or.inr ⟨x, hx, le_rfl⟩)) h₁

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S : Finset Patching.Var}

/-- The log radii `(r, c)`: `r_l` on the cube variable `l < i` and `c_v` on every other variable. -/
noncomputable def boxRadii (i : ℕ) (r : Fin i → ℝ) (c : Patching.Var → ℝ) : Patching.Var → ℝ
  | .cube l => if h : l < i then r ⟨l, h⟩ else c (.cube l)
  | .aux j e => c (.aux j e)

/-- On the cube variable `l < i` the radii `(r, c)` are `r_l`. -/
theorem boxRadii_cube {i : ℕ} (r : Fin i → ℝ) (c : Patching.Var → ℝ) (l : Fin i) :
    boxRadii i r c (.cube l) = r l := by
  simp [boxRadii, l.2]

/-- Off the cube variables the radii `(r, c)` are `c`. -/
theorem boxRadii_of_notMem {i : ℕ} (r : Fin i → ℝ) (c : Patching.Var → ℝ) {v : Patching.Var}
    (hv : v ∉ Patching.cubeVars i) : boxRadii i r c v = c v := by
  cases v with
  | cube l => exact dite_eq_right fun h => hv (Patching.cube_mem_cubeVars.2 h)
  | aux j e => rfl

/-- If `-1 < r_l < 0` and `-N_v < c_v < 0` off the cube variables, then the radii `(r, c)` satisfy the bounds of `gaussExtOf`. -/
theorem boxRadii_bound {i : ℕ} {r : Fin i → ℝ} {c : Patching.Var → ℝ}
    (hr : ∀ l, -1 < r l ∧ r l < 0)
    (hc : ∀ v ∈ S, v ∉ Patching.cubeVars i → -v.bound < c v ∧ c v < 0) :
    ∀ v ∈ S, -v.bound ≤ boxRadii i r c v ∧ boxRadii i r c v < 0 := by
  intro v hv
  by_cases h : v ∈ Patching.cubeVars i
  · cases v with
    | aux j e => simp [Patching.cubeVars] at h
    | cube l =>
      have hl : l < i := Patching.cube_mem_cubeVars.1 h
      simp only [boxRadii, dite_eq_left hl, Patching.Var.bound]
      exact ⟨(hr ⟨l, hl⟩).1.le, (hr ⟨l, hl⟩).2⟩
  · rw [boxRadii_of_notMem r c h]
    exact ⟨(hc v hv h).1.le, (hc v hv h).2⟩

/-- The Gauss extension of `w` to the link of `C` with log radii `ρ_v` for `v ∈ S`: `gaussExt` with the radii given on all variables. -/
noncomputable def gaussExtOf (C : A.CubeFrame S) (w : A.Link) (ρ : Patching.Var → ℝ)
    (hρ : ∀ v ∈ S, -v.bound ≤ ρ v ∧ ρ v < 0) : C.frame.Link :=
  C.gaussExt w (fun v => ρ v) fun v => hρ v v.2

/-- The log coordinate of `gaussExtOf` at a variable of the frame is the given radius. -/
theorem logCoordOf_gaussExtOf (C : A.CubeFrame S) (w : A.Link) (ρ : Patching.Var → ℝ)
    (hρ : ∀ v ∈ S, -v.bound ≤ ρ v ∧ ρ v < 0) {v : Patching.Var} (hv : v ∈ S) :
    C.logCoordOf v (C.gaussExtOf w ρ hρ) = ρ v := by
  rw [logCoordOf, dite_eq_left hv, gaussExtOf, logCoord_gaussExt]

/-- The cube coordinates of the Gauss extension with radii `(r, c)` are `r`. -/
theorem cubeCoords_gaussExtOf {i : ℕ} (C : A.CubeFrame S) (hS : Patching.cubeVars i ⊆ S)
    (w : A.Link) (r : Fin i → ℝ) (c : Patching.Var → ℝ)
    (h : ∀ v ∈ S, -v.bound ≤ boxRadii i r c v ∧ boxRadii i r c v < 0) :
    C.cubeCoords i (C.gaussExtOf w (boxRadii i r c) h) = r := by
  funext l
  rw [cubeCoords, logCoordOf_gaussExtOf C w _ h (hS (Patching.cube_mem_cubeVars.2 l.2)),
    boxRadii_cube]

/-- The Gauss extension lies in the cube link. -/
theorem gaussExtOf_mem_cubeLink (C : A.CubeFrame S) (w : A.Link) (ρ : Patching.Var → ℝ)
    (hρ : ∀ v ∈ S, -v.bound ≤ ρ v ∧ ρ v < 0) : C.gaussExtOf w ρ hρ ∈ C.cubeLink :=
  C.gaussExt_mem_cubeLink w _ _

/-- The Gauss extension lies over `w`, hence over the level fibre `Fib(w)`. -/
theorem gaussExtOf_isOver (C : A.CubeFrame S) (w : A.Link) (ρ : Patching.Var → ℝ)
    (hρ : ∀ v ∈ S, -v.bound ≤ ρ v ∧ ρ v < 0) :
    C.IsOver (A.levelFibre w) (C.gaussExtOf w ρ hρ) :=
  ⟨w, fun _ _ => rfl, C.gaussExt_liesOver w _ _⟩

/-- The "hypotheses" step of the reduction to Gauss extensions: under the hypothesis of `ChartsOverBoxesAtDepth`, the Gauss extension with cube radii `r ∈ Q` lies in the given interior. -/
theorem gaussExtOf_mem_interior {i : ℕ} (C : A.CubeFrame (Patching.cubeVars i)) {w : A.Link}
    {Q : Set (Fin i → ℝ)} {T : Set C.frame.Link}
    (hH : ∀ z ∈ C.cubeLink, C.IsOver (A.levelFibre w) z → C.cubeCoords i z ∈ Q → z ∈ interior T)
    {r : Fin i → ℝ} (hrQ : r ∈ Q) (c : Patching.Var → ℝ)
    (h : ∀ v ∈ Patching.cubeVars i, -v.bound ≤ boxRadii i r c v ∧ boxRadii i r c v < 0) :
    C.gaussExtOf w (boxRadii i r c) h ∈ interior T :=
  hH _ (C.gaussExtOf_mem_cubeLink w _ h) (C.gaussExtOf_isOver w _ h)
    (by rw [C.cubeCoords_gaussExtOf subset_rfl]; exact hrQ)

end LinkFrame.CubeFrame

end Singularity
