/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Patching.Main
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Patching fails without compactness

This file formalizes Example 10.5.1 of Volume 10 of the handbook: the abstract patching theorem fails if the spaces `L_S` are not compact.

A `PatchingSystem` has compact spaces by definition, so the example needs a wider notion. `PatchingData` has the same data and axioms as a patching system except the compactness of the spaces in (D1), and `PatchingData.Hypotheses` repeats P1 to P8 word for word. When the spaces are compact the data form a patching system, `PatchingData.toSystem`, whose hypotheses follow from those of the data, so Corollary 10.2.2 holds for compact data (`PatchingData.exists_visible_univ_of_compactSpace`).

All three examples of Section 10.5 are of one simple kind, `simpleData`: over a base space `B` the space `L_S` is `B × ∏_{v ∈ S} [-N_v, 0]`, the log functions are the nonpositive continuous functions whose values at `z` lie in the `ℚ`-span of `1`, a number `e(z_0)` and the coordinates of `z`, and every model sees every function on its valid locus, a set of the form `{z_0 ∈ V}`. The axioms (V1) to (V5) then hold at once. The book takes the smallest set of log functions that contains the ones it names; the larger set taken here has the same properties, and the checks are the same.

The threshold data `thresholdData X` live over a set `X` of nonnegative reals, with `e(x) = x`. The models are the natural numbers, the model `n` sees every function on the set `{z_0 ≥ 1/(n + 1)}`, and `ρ(t, W; z)` holds when `z` lies in the valid loci of `t` and `W`. These data satisfy P1 to P7 for every such `X`, with `D = 2` in P3, and P8 when `X` has only positive elements. No model is valid everywhere when `X` has elements close to `0`. For `X = (0, 1]` this is Example 10.5.1.

## Main definitions

* `Examples.PatchingData`: the data and axioms of a patching system without compactness.
* `Examples.PatchingData.Hypotheses`: the hypotheses P1 to P8.
* `Examples.PatchingData.toSystem`: the patching system of data with compact spaces.
* `Examples.simpleData`: data whose models see every function on their valid loci.
* `Examples.thresholdData`: the data of Examples 10.5.1 and 10.5.2 over a set of reals.

## Main results

* `Examples.PatchingData.hypotheses_toSystem`: the hypotheses carry over to the patching system.
* `Examples.PatchingData.exists_visible_univ_of_compactSpace`: Corollary 10.2.2 for compact data.
* `Examples.thresholdData_hypotheses_of`: the threshold data satisfy P1 to P7.
* `Examples.thresholdData_hypotheses`: over positive reals they satisfy P1 to P8.
* `Examples.thresholdData_vis_ne_univ`: no model of the threshold data is valid everywhere.
* `Examples.nonCompact`: Example 10.5.1.
-/

universe u v

open Set Submodule

namespace Singularity

namespace Patching

namespace Examples

/-- The data and axioms of a patching system (Definition 10.1.2), with the compactness of the spaces dropped from (D1). The fields are those of `PatchingSystem`. -/
structure PatchingData where
  /-- The space `L_S`. -/
  L : Finset Var → Type u
  [topologicalSpace : ∀ S, TopologicalSpace (L S)]
  [t2Space : ∀ S, T2Space (L S)]
  /-- The projection `p_{ST} : L_T → L_S` for `S ⊆ T`. -/
  proj : ∀ {S T : Finset Var}, S ⊆ T → L T → L S
  continuous_proj : ∀ {S T : Finset Var} (h : S ⊆ T), Continuous (proj h)
  proj_self : ∀ {S : Finset Var} (h : S ⊆ S) (z : L S), proj h z = z
  proj_proj : ∀ {R S T : Finset Var} (h₁ : R ⊆ S) (h₂ : S ⊆ T) (z : L T),
    proj h₁ (proj h₂ z) = proj (h₁.trans h₂) z
  /-- The log functions `Φ_S`. -/
  Φ : ∀ S, Set (L S → ℝ)
  continuous_of_mem : ∀ {S : Finset Var} {f : L S → ℝ}, f ∈ Φ S → Continuous f
  nonpos_of_mem : ∀ {S : Finset Var} {f : L S → ℝ}, f ∈ Φ S → ∀ z, f z ≤ 0
  zero_mem : ∀ S, (fun _ => (0 : ℝ)) ∈ Φ S
  neg_one_mem : ∀ S, (fun _ => (-1 : ℝ)) ∈ Φ S
  add_mem : ∀ {S : Finset Var} {f g : L S → ℝ}, f ∈ Φ S → g ∈ Φ S → (fun z => f z + g z) ∈ Φ S
  max_mem : ∀ {S : Finset Var} {f g : L S → ℝ}, f ∈ Φ S → g ∈ Φ S →
    (fun z => max (f z) (g z)) ∈ Φ S
  smul_mem : ∀ {S : Finset Var} (q : ℚ) {f : L S → ℝ}, 0 < q → f ∈ Φ S →
    (fun z => (q : ℝ) * f z) ∈ Φ S
  comp_mem : ∀ {S T : Finset Var} (h : S ⊆ T) {f : L S → ℝ}, f ∈ Φ S → (fun z => f (proj h z)) ∈ Φ T
  /-- The coordinate `ℓ_v` on `L_S`, a log function for `v ∈ S`. -/
  coord : ∀ S, Var → L S → ℝ
  coord_mem : ∀ {S : Finset Var} {v : Var}, v ∈ S → coord S v ∈ Φ S
  coord_proj : ∀ {S T : Finset Var} (h : S ⊆ T) {v : Var}, v ∈ S →
    ∀ z, coord S v (proj h z) = coord T v z
  /-- The models `M_S`. -/
  M : Finset Var → Type v
  nonempty : ∀ S, Nonempty (M S)
  /-- The restriction `s ↦ s|_T`; no functoriality is assumed. -/
  res : ∀ {S T : Finset Var}, S ⊆ T → M S → M T
  /-- The log function `λ_s` of a model. -/
  logFn : ∀ {S : Finset Var}, M S → L S → ℝ
  logFn_mem : ∀ {S : Finset Var} (s : M S), logFn s ∈ Φ S
  logFn_res : ∀ {S T : Finset Var} (h : S ⊆ T) (s : M S) (z : L T),
    logFn (res h s) z = logFn s (proj h z)
  /-- The visible set `Vis_s(f)`: the points where `s` sees `f`. -/
  Vis : ∀ {S : Finset Var}, M S → (L S → ℝ) → Set (L S)
  /-- The radius relation `ρ(t, W; z)`. -/
  radius : ∀ {S : Finset Var}, M S → M S → L S → Prop
  /-- (V1), first part: a model sees a log function only where it is valid. -/
  vis_subset_val : ∀ {S : Finset Var} (s : M S) {f : L S → ℝ}, f ∈ Φ S → Vis s f ⊆ Vis s (fun _ => 0)
  /-- (V1): on its valid locus a model sees its own log function. -/
  val_subset_logFn : ∀ {S : Finset Var} (s : M S), Vis s (fun _ => 0) ⊆ Vis s (logFn s)
  /-- (V1): on its valid locus a model sees the constant `-1`. -/
  val_subset_neg_one : ∀ {S : Finset Var} (s : M S), Vis s (fun _ => 0) ⊆ Vis s (fun _ => -1)
  /-- (V1): on its valid locus a model sees the coordinates. -/
  val_subset_coord : ∀ {S : Finset Var} (s : M S) {v : Var}, v ∈ S →
    Vis s (fun _ => 0) ⊆ Vis s (coord S v)
  /-- (V2): seeing a sum means seeing both summands. -/
  vis_add : ∀ {S : Finset Var} (s : M S) {f g : L S → ℝ}, f ∈ Φ S → g ∈ Φ S →
    Vis s (fun z => f z + g z) = Vis s f ∩ Vis s g
  /-- (V2): visibility does not change under positive rational multiples. -/
  vis_smul : ∀ {S : Finset Var} (s : M S) (q : ℚ) {f : L S → ℝ}, 0 < q → f ∈ Φ S →
    Vis s (fun z => (q : ℝ) * f z) = Vis s f
  /-- (V2): a model that sees two log functions sees their maximum. -/
  vis_max : ∀ {S : Finset Var} (s : M S) {f g : L S → ℝ}, f ∈ Φ S → g ∈ Φ S →
    Vis s f ∩ Vis s g ⊆ Vis s (fun z => max (f z) (g z))
  /-- (V3): transitivity. -/
  vis_trans : ∀ {S : Finset Var} (s t : M S) {f : L S → ℝ}, f ∈ Φ S →
    Vis t (logFn s) ∩ Vis s f ⊆ Vis t f
  /-- (V4): locality along the level sets of a PL function. -/
  vis_local : ∀ {S : Finset Var} (s : M S) {α β f g : L S → ℝ}, α ∈ Φ S → β ∈ Φ S → f ∈ Φ S →
    g ∈ Φ S → ∀ z, z ∈ Vis s α → z ∈ Vis s β → z ∈ Vis s f →
    (∀ z', α z' - β z' = α z - β z → f z' = g z') → z ∈ Vis s g
  /-- (V5): visibility is inherited by restrictions. -/
  vis_res : ∀ {S T : Finset Var} (h : S ⊆ T) (s : M S) {f : L S → ℝ}, f ∈ Φ S →
    proj h ⁻¹' Vis s f ⊆ Vis (res h s) (fun z => f (proj h z))

namespace PatchingData

attribute [instance] PatchingData.topologicalSpace PatchingData.t2Space

variable (G : PatchingData.{u, v})

/-- The valid locus `Val(s) = Vis_s(0)`. -/
def Val {S : Finset Var} (s : G.M S) : Set (G.L S) :=
  G.Vis s (fun _ => 0)

/-- The matching set `Mt(s, t) = Vis_s(λ_t) ∩ Vis_t(λ_s)`. -/
def Mt {S : Finset Var} (s t : G.M S) : Set (G.L S) :=
  G.Vis s (G.logFn t) ∩ G.Vis t (G.logFn s)

/-- The projection of `L_S` to the base `L_∅`. -/
def base {S : Finset Var} (z : G.L S) : G.L ∅ :=
  G.proj (Finset.empty_subset S) z

/-- A PL function on `L_S` with its presentation `pos - neg`. -/
structure PLFun (S : Finset Var) where
  /-- The positive part of the presentation. -/
  pos : G.L S → ℝ
  /-- The negative part of the presentation. -/
  neg : G.L S → ℝ
  pos_mem : pos ∈ G.Φ S
  neg_mem : neg ∈ G.Φ S

variable {G}

/-- The value of a PL function. -/
def PLFun.eval {S : Finset Var} (ψ : G.PLFun S) (z : G.L S) : ℝ :=
  ψ.pos z - ψ.neg z

variable (G)

/-- The points where `s` sees both parts of the PL function `ψ`. -/
def VisPL {S : Finset Var} (s : G.M S) (ψ : G.PLFun S) : Set (G.L S) :=
  G.Vis s ψ.pos ∩ G.Vis s ψ.neg

/-- The level fibre `Fib(z)`. -/
def levelFibre {S : Finset Var} (z : G.L S) : Set (G.L S) :=
  {z' | ∀ f ∈ G.Φ S, f z' = f z}

/-- A saturated set: compact and a union of level fibres. -/
def IsSaturated {S : Finset Var} (K : Set (G.L S)) : Prop :=
  IsCompact K ∧ ∀ z ∈ K, G.levelFibre z ⊆ K

/-- The vector of the first `i` cube coordinates of a point. -/
def cubeCoords {S : Finset Var} (i : ℕ) (z : G.L S) : Fin i → ℝ :=
  fun l => G.coord S (Var.cube l) z

/-- The hypotheses P1 to P8 of Definition 10.1.9, word for word as in `PatchingSystem.Hypotheses`. -/
structure Hypotheses (D : ℕ) : Prop where
  /-- P1 (gluing). Two models that match on a band of a PL function glue to one model. -/
  gluing : ∀ {S : Finset Var} (C : Set (G.L S)) (ψ : G.PLFun S) (x y : ℝ) (s t : G.M S), x < y →
    C ∩ {z | ψ.eval z ≤ y} ⊆ G.VisPL s ψ → C ∩ {z | x ≤ ψ.eval z} ⊆ G.VisPL t ψ →
    C ∩ {z | x ≤ ψ.eval z ∧ ψ.eval z ≤ y} ⊆ G.Mt s t →
    ∃ r : G.M S, C ∩ {z | ψ.eval z ≤ y} ⊆ G.Mt r s ∧ C ∩ {z | x ≤ ψ.eval z} ⊆ G.Mt r t
  /-- P2 (slice gluing). A model on `L_{S ⊔ {v}}` gives a model on `L_S` along the slices `ℓ_v = ψ`. -/
  sliceGluing : ∀ {S : Finset Var} (v : Var), v ∉ S → ∀ (α β f : G.L S → ℝ), α ∈ G.Φ S →
    β ∈ G.Φ S → f ∈ G.Φ S → ∀ (Ξ : G.M (insert v S)) (s₁ s₂ : G.M S),
    ∃ r : G.M S, ∀ w : G.L S, -v.bound < α w - β w → α w - β w < 0 →
      {u | G.proj (Finset.subset_insert v S) u = w ∧
          G.coord (insert v S) v u = α w - β w} ⊆
        G.Vis Ξ (fun u => α (G.proj (Finset.subset_insert v S) u)) ∩
          G.Vis Ξ (fun u => β (G.proj (Finset.subset_insert v S) u)) ∩
          G.Vis Ξ (fun u => f (G.proj (Finset.subset_insert v S) u)) →
      w ∈ G.Vis r f ∧ ∀ s ∈ ({s₁, s₂} : Set (G.M S)), w ∈ G.Vis s α → w ∈ G.Vis s β →
        {u | G.proj (Finset.subset_insert v S) u = w ∧
            G.coord (insert v S) v u = α w - β w} ⊆
          G.Mt Ξ (G.res (Finset.subset_insert v S) s) →
        w ∈ G.Mt r s
  /-- P3 (rational rank at most `D`). At each point of `L_∅` the values of the PL functions span a `ℚ`-vector space of dimension at most `D`. -/
  rationalRank : ∀ (w : G.L ∅) (n : ℕ) (ψ : Fin n → G.PLFun ∅),
    LinearIndependent ℚ (fun j => (ψ j).eval w) → n ≤ D
  /-- P4 (local box condition). If `Ξ` sees `f` on a neighbourhood of the points over one level fibre with cube coordinates in `Q`, there is a chart over a box near that fibre, after freezing finitely many auxiliary variables. -/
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
  /-- P5 (extension by a variable). A homotopy in a new variable from `t` to `W` where the radius relation holds. -/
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
  /-- P6 (independent thickening). Where `|S| + 1` log functions with independent values are seen, a model can be thickened to see `ψ` on a neighbourhood. -/
  thickening : ∀ {S : Finset Var} (Z : G.M S) (ψ : G.L S → ℝ), ψ ∈ G.Φ S →
    ∀ C : Set (G.L S), C ⊆ G.Vis Z ψ →
    (∀ z ∈ C, ∃ f : Fin (S.card + 1) → (G.L S → ℝ), (∀ j, f j ∈ G.Φ S) ∧
      (∀ j, z ∈ G.Vis Z (f j)) ∧ LinearIndependent ℚ (fun j => f j z)) →
    ∃ Z' : G.M S, C ⊆ interior (G.Vis Z' ψ) ∧ G.Vis Z ψ ⊆ G.Mt Z' Z
  /-- P7 (family principalization, on each `L_{[i]}`). The member `K₀`, `s₀` is the member with index `0` of the book, and the other members are indexed by `Fin n`. -/
  familyPrincipalization : ∀ (i n : ℕ) (K₀ : Set (G.L (cubeVars i)))
    (K : Fin n → Set (G.L (cubeVars i))) (ψ : G.PLFun (cubeVars i)) (a' a : ℝ)
    (f : G.L (cubeVars i) → ℝ) (s₀ : G.M (cubeVars i)) (s : Fin n → G.M (cubeVars i)),
    a' < a → f ∈ G.Φ (cubeVars i) → G.IsSaturated K₀ → (∀ l, G.IsSaturated (K l)) →
    K₀ ⊆ interior (G.VisPL s₀ ψ) → (∀ l, K l ⊆ interior (G.VisPL (s l) ψ)) →
    (∀ l, K l ∩ {z | ψ.eval z ≤ a} ⊆ K₀ ∩ interior (G.Mt (s l) s₀)) →
    ∃ (t₀ : G.M (cubeVars i)) (t : Fin n → G.M (cubeVars i)),
      (K₀ ⊆ interior (G.Vis t₀ f) ∩ interior (G.Vis t₀ (G.logFn s₀)) ∧
        K₀ ∩ interior (G.Vis s₀ f) ⊆ interior (G.Vis s₀ (G.logFn t₀))) ∧
      ∀ l, K l ⊆ interior (G.Vis (t l) f) ∩ interior (G.Vis (t l) (G.logFn (s l))) ∧
        K l ∩ interior (G.Vis (s l) f) ⊆ interior (G.Vis (s l) (G.logFn (t l))) ∧
        K l ∩ {z | ψ.eval z ≤ a'} ⊆ interior (G.Mt (t l) t₀)
  /-- P8 (charts near level fibres). -/
  chartsNearFibres : ∀ (w : G.L ∅) (f : G.L ∅ → ℝ), f ∈ G.Φ ∅ →
    ∃ s : G.M ∅, G.levelFibre w ⊆ interior (G.Vis s f)

variable {G}

/-- Data with compact spaces form a patching system. -/
abbrev toSystem (G : PatchingData.{u, v}) [h : ∀ S, CompactSpace (G.L S)] : PatchingSystem.{u, v} :=
  { G with compactSpace := h }

/-- The hypotheses of compact data carry over to its patching system. -/
theorem hypotheses_toSystem [∀ S, CompactSpace (G.L S)] {D : ℕ} (h : G.Hypotheses D) :
    G.toSystem.Hypotheses D where
  gluing C ψ x y s t hxy h₁ h₂ h₃ :=
    h.gluing C ⟨ψ.pos, ψ.neg, ψ.pos_mem, ψ.neg_mem⟩ x y s t hxy h₁ h₂ h₃
  sliceGluing := h.sliceGluing
  rationalRank w n ψ hψ :=
    h.rationalRank w n (fun j => ⟨(ψ j).pos, (ψ j).neg, (ψ j).pos_mem, (ψ j).neg_mem⟩) hψ
  localBox := h.localBox
  extension := h.extension
  thickening := h.thickening
  familyPrincipalization i n K₀ K ψ a' a f s₀ s ha hf hK₀ hK h₁ h₂ h₃ :=
    h.familyPrincipalization i n K₀ K ⟨ψ.pos, ψ.neg, ψ.pos_mem, ψ.neg_mem⟩ a' a f s₀ s ha hf
      hK₀ hK h₁ h₂ h₃
  chartsNearFibres := h.chartsNearFibres

/-- Corollary 10.2.2 for data with compact spaces: for every log function `λ` on `L_∅` some model sees `λ` at every point. -/
theorem exists_visible_univ_of_compactSpace [∀ S, CompactSpace (G.L S)] {D : ℕ}
    (h : G.Hypotheses D) {lam : G.L ∅ → ℝ} (hlam : lam ∈ G.Φ ∅) :
    ∃ s : G.M ∅, G.Vis s lam = univ :=
  Patching.exists_visible_univ (G := G.toSystem) (hypotheses_toSystem h) hlam

end PatchingData


/-! ### Data whose models see every function on their valid loci -/

section Simple

variable (B : Type)

/-- The space `L_S = B × ∏_{v ∈ S} [-N_v, 0]` over a base space `B`. -/
abbrev ExL (S : Finset Var) : Type :=
  B × ((v : S) → Set.Icc (-(v : Var).bound) 0)

variable {B}

/-- The projection `L_T → L_S` that forgets the coordinates outside `S`. -/
def exProj {S T : Finset Var} (h : S ⊆ T) (z : ExL B T) : ExL B S :=
  (z.1, fun v => z.2 ⟨v.1, h v.2⟩)

/-- The coordinate `ℓ_v`, set to `0` when `v ∉ S`. -/
def exCoord (S : Finset Var) (v : Var) (z : ExL B S) : ℝ :=
  if hv : v ∈ S then (z.2 ⟨v, hv⟩ : ℝ) else 0

theorem exCoord_of_mem {S : Finset Var} {v : Var} (hv : v ∈ S) (z : ExL B S) :
    exCoord S v z = z.2 ⟨v, hv⟩ := by
  simp only [exCoord, hv, ↓reduceDIte]

variable (e : B → ℝ)

/-- The numbers `1`, `e(z_0)` and the coordinates of `z`: the values of the log functions at `z` are rational combinations of them. -/
def exValues {S : Finset Var} (z : ExL B S) : Set ℝ :=
  insert 1 (insert (e z.1) (range fun v => (z.2 v : ℝ)))

variable {e}

theorem one_mem_exValues {S : Finset Var} (z : ExL B S) : (1 : ℝ) ∈ exValues e z :=
  mem_insert _ _

theorem base_mem_exValues {S : Finset Var} (z : ExL B S) : e z.1 ∈ exValues e z :=
  mem_insert_of_mem _ (mem_insert _ _)

theorem exValues_proj {S T : Finset Var} (h : S ⊆ T) (z : ExL B T) :
    exValues e (exProj h z) ⊆ exValues e z := by
  rintro x (rfl | rfl | ⟨v, rfl⟩)
  · exact one_mem_exValues z
  · exact base_mem_exValues z
  · exact mem_insert_of_mem _ (mem_insert_of_mem _ ⟨⟨v.1, h v.2⟩, rfl⟩)

theorem exValues_empty (w : ExL B ∅) : exValues e w ⊆ (({1, e w.1} : Finset ℝ) : Set ℝ) := by
  rintro x (rfl | rfl | ⟨v, -⟩)
  · simp
  · simp
  · exact (Finset.notMem_empty _ v.2).elim

/-- A point of `L_T` over a point `w` of `L_S`, with prescribed coordinates outside `S`. -/
theorem exists_lift {S T : Finset Var} (h : S ⊆ T) (w : ExL B S) (c : Var → ℝ)
    (hc : ∀ v ∈ T, v ∉ S → -v.bound ≤ c v ∧ c v ≤ 0) :
    ∃ u : ExL B T, exProj h u = w ∧ ∀ v (hv : v ∈ T), v ∉ S → (u.2 ⟨v, hv⟩ : ℝ) = c v := by
  refine ⟨(w.1, fun x => if hx : x.1 ∈ S then w.2 ⟨x.1, hx⟩ else ⟨c x.1, hc x.1 x.2 hx⟩), ?_, ?_⟩
  · refine Prod.ext rfl (funext fun x => ?_)
    simp [exProj]
  · intro v hv hvS
    simp [hvS]

/-- The values of the cube coordinates of a lift: `q l` for the cube variable `l < i`. -/
def cubeLift {i : ℕ} (q : Fin i → ℝ) : Var → ℝ
  | Var.cube l => if hl : l < i then q ⟨l, hl⟩ else 0
  | Var.aux _ _ => 0

/-- A point of `L_{[i]}` over a point `w` of `L_∅` with cube coordinates `q`, if `-1 < q l < 0`. -/
theorem exists_lift_cube {i : ℕ} (w : ExL B ∅) (q : Fin i → ℝ) (hq : ∀ l, -1 < q l ∧ q l < 0) :
    ∃ u : ExL B (cubeVars i), exProj (Finset.empty_subset _) u = w ∧
      ∀ l : Fin i, exCoord _ (Var.cube l) u = q l := by
  obtain ⟨u, hu, hcu⟩ := exists_lift (Finset.empty_subset (cubeVars i)) w (cubeLift q) (by
    intro x hx _
    cases x with
    | cube l =>
      have hl : l < i := cube_mem_cubeVars.mp hx
      simp only [cubeLift, hl, ↓reduceDIte, Var.bound]
      exact ⟨(hq _).1.le, (hq _).2.le⟩
    | aux _ _ => exact (aux_not_mem_cubeVars hx).elim)
  refine ⟨u, hu, fun l => ?_⟩
  rw [exCoord_of_mem (cube_mem_cubeVars.mpr l.2), hcu _ _ (Finset.notMem_empty _)]
  simp [cubeLift, l.2]

/-- An auxiliary variable `aux j 1`, of bound `2`, outside a finite set. -/
theorem exists_aux_notMem (S : Finset Var) : ∃ j, Var.aux j 1 ∉ S := by
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset
    (S.preimage (fun j => Var.aux j 1) fun _ _ _ _ h => (Var.aux.inj h).1)
  exact ⟨j, fun h => hj (Finset.mem_preimage.mpr h)⟩

variable [TopologicalSpace B]

theorem continuous_exProj {S T : Finset Var} (h : S ⊆ T) : Continuous (exProj (B := B) h) :=
  continuous_fst.prodMk (continuous_pi fun _ => (continuous_apply _).comp continuous_snd)

variable (e) in
/-- The log functions: nonpositive continuous functions whose value at each point `z` is a rational combination of `1`, `e(z_0)` and the coordinates of `z`. -/
structure IsExLog {S : Finset Var} (f : ExL B S → ℝ) : Prop where
  continuous : Continuous f
  nonpos : ∀ z, f z ≤ 0
  mem_span : ∀ z, f z ∈ span ℚ (exValues e z)

theorem isExLog_zero {S : Finset Var} : IsExLog e (fun _ : ExL B S => (0 : ℝ)) where
  continuous := continuous_const
  nonpos _ := le_rfl
  mem_span _ := zero_mem _

theorem isExLog_neg_one {S : Finset Var} : IsExLog e (fun _ : ExL B S => (-1 : ℝ)) where
  continuous := continuous_const
  nonpos _ := by norm_num
  mem_span z := neg_mem (subset_span (one_mem_exValues z))

theorem isExLog_neg_base (he : Continuous e) (he' : ∀ b, 0 ≤ e b) {S : Finset Var} :
    IsExLog e (fun z : ExL B S => -e z.1) where
  continuous := (he.comp continuous_fst).neg
  nonpos z := neg_nonpos.mpr (he' z.1)
  mem_span z := neg_mem (subset_span (base_mem_exValues z))

theorem isExLog_add {S : Finset Var} {f g : ExL B S → ℝ} (hf : IsExLog e f) (hg : IsExLog e g) :
    IsExLog e (fun z => f z + g z) where
  continuous := hf.continuous.add hg.continuous
  nonpos z := add_nonpos (hf.nonpos z) (hg.nonpos z)
  mem_span z := add_mem (hf.mem_span z) (hg.mem_span z)

theorem isExLog_max {S : Finset Var} {f g : ExL B S → ℝ} (hf : IsExLog e f) (hg : IsExLog e g) :
    IsExLog e (fun z => max (f z) (g z)) where
  continuous := hf.continuous.max hg.continuous
  nonpos z := max_le (hf.nonpos z) (hg.nonpos z)
  mem_span z := by
    show max (f z) (g z) ∈ _
    rcases max_choice (f z) (g z) with h | h
    · rw [h]
      exact hf.mem_span z
    · rw [h]
      exact hg.mem_span z

theorem isExLog_smul {S : Finset Var} {q : ℚ} {f : ExL B S → ℝ} (hq : 0 < q) (hf : IsExLog e f) :
    IsExLog e (fun z => (q : ℝ) * f z) where
  continuous := continuous_const.mul hf.continuous
  nonpos z := mul_nonpos_of_nonneg_of_nonpos (Rat.cast_nonneg.mpr hq.le) (hf.nonpos z)
  mem_span z := by
    show (q : ℝ) * f z ∈ _
    rw [← Rat.smul_def]
    exact Submodule.smul_mem _ q (hf.mem_span z)

theorem isExLog_comp {S T : Finset Var} (h : S ⊆ T) {f : ExL B S → ℝ} (hf : IsExLog e f) :
    IsExLog e (fun z => f (exProj h z)) where
  continuous := hf.continuous.comp (continuous_exProj h)
  nonpos _ := hf.nonpos _
  mem_span z := span_mono (exValues_proj h z) (hf.mem_span _)

theorem isExLog_coord {S : Finset Var} {v : Var} (hv : v ∈ S) :
    IsExLog e (exCoord (B := B) S v) where
  continuous := (continuous_subtype_val.comp ((continuous_apply _).comp continuous_snd)).congr
    fun z => (exCoord_of_mem hv z).symm
  nonpos z := by
    rw [exCoord_of_mem hv]
    exact (z.2 _).2.2
  mem_span z := by
    rw [exCoord_of_mem hv]
    exact subset_span (mem_insert_of_mem _ (mem_insert_of_mem _ ⟨_, rfl⟩))

variable (B e)

/-- Patching data over a base space `B` in which every model sees every function on its valid locus. The models form a type `N`, the valid locus of the model `s` is the set of points `z` with `z_0 ∈ V s`, restriction is the identity, every model has the log function `0`, and `ρ(t, W; z)` is the relation `ρ t W z_0`. -/
abbrev simpleData [T2Space B] (N : Type) [Nonempty N] (V : N → Set B) (ρ : N → N → B → Prop) :
    PatchingData.{0, 0} where
  L := ExL B
  topologicalSpace _ := inferInstance
  t2Space _ := inferInstance
  proj := exProj
  continuous_proj h := continuous_exProj h
  proj_self _ _ := rfl
  proj_proj _ _ _ := rfl
  Φ _ := {f | IsExLog e f}
  continuous_of_mem hf := IsExLog.continuous hf
  nonpos_of_mem hf := IsExLog.nonpos hf
  zero_mem _ := isExLog_zero
  neg_one_mem _ := isExLog_neg_one
  add_mem hf hg := isExLog_add hf hg
  max_mem hf hg := isExLog_max hf hg
  smul_mem _ _ hq hf := isExLog_smul hq hf
  comp_mem h _ hf := isExLog_comp h hf
  coord := exCoord
  coord_mem hv := isExLog_coord hv
  coord_proj h v hv z := by
    simp only [exCoord, hv, h hv, ↓reduceDIte]
    rfl
  M _ := N
  nonempty _ := inferInstance
  res _ s := s
  logFn _ _ := 0
  logFn_mem _ := isExLog_zero
  logFn_res _ _ _ := rfl
  Vis s _ := {z | z.1 ∈ V s}
  radius t W z := ρ t W z.1
  vis_subset_val _ _ _ := subset_rfl
  val_subset_logFn _ := subset_rfl
  val_subset_neg_one _ := subset_rfl
  val_subset_coord _ _ _ := subset_rfl
  vis_add _ _ _ _ _ := (inter_self _).symm
  vis_smul _ _ _ _ _ := rfl
  vis_max _ _ _ _ _ := inter_subset_left
  vis_trans _ _ _ _ := inter_subset_left
  vis_local := by
    intro S s α β f g _ _ _ _ z h _ _ _
    exact h
  vis_res _ _ _ _ := fun _ hz => hz

variable {B e}

/-- P3 for the simple data: at a point `w` of `L_∅` the values of the PL functions lie in the `ℚ`-span of `1` and `e(w_0)`. -/
theorem simpleData_rationalRank [T2Space B] {N : Type} [Nonempty N] {V : N → Set B} {ρ : N → N → B → Prop}
    (w : ExL B ∅) {n : ℕ} (ψ : Fin n → (simpleData B e N V ρ).PLFun ∅)
    (hψ : LinearIndependent ℚ fun j => (ψ j).eval w) : n ≤ ({1, e w.1} : Finset ℝ).card := by
  let F : Finset ℝ := {1, e w.1}
  have hsub : ∀ j, (ψ j).eval w ∈ span ℚ (F : Set ℝ) := fun j =>
    sub_mem (span_mono (exValues_empty w) (IsExLog.mem_span (ψ j).pos_mem w))
      (span_mono (exValues_empty w) (IsExLog.mem_span (ψ j).neg_mem w))
  let g : Fin n → span ℚ (F : Set ℝ) := fun j => ⟨_, hsub j⟩
  have hg : LinearIndependent ℚ g := LinearIndependent.of_comp (span ℚ (F : Set ℝ)).subtype hψ
  have hn := hg.fintype_card_le_finrank
  rw [Fintype.card_fin] at hn
  exact hn.trans (finrank_span_finset_le_card F)

end Simple

/-! ### The threshold data -/

section Threshold

/-- The threshold `1/(n + 1)` of the model `n`. -/
noncomputable def thr (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1)

theorem thr_pos (n : ℕ) : 0 < thr n := by
  unfold thr
  positivity

theorem thr_anti {m n : ℕ} (h : m ≤ n) : thr n ≤ thr m := by
  unfold thr
  apply one_div_le_one_div_of_le (by positivity)
  have : (m : ℝ) ≤ n := by exact_mod_cast h
  linarith

theorem thr_succ_lt (n : ℕ) : thr (n + 1) < thr n := by
  unfold thr
  apply one_div_lt_one_div_of_lt (by positivity)
  push_cast
  linarith

variable (X : Set ℝ)

/-- The valid locus `{z_0 ≥ 1/(n + 1)}` of the model `n`. -/
def thrVis (S : Finset Var) (n : ℕ) : Set (ExL X S) :=
  {z | thr n ≤ (z.1 : ℝ)}

variable {X}

theorem thrVis_mono {S : Finset Var} {m n : ℕ} (h : m ≤ n) : thrVis X S m ⊆ thrVis X S n :=
  fun _ hz => (thr_anti h).trans hz

theorem thrVis_subset_interior {S : Finset Var} (n : ℕ) :
    thrVis X S n ⊆ interior (thrVis X S (n + 1)) := by
  intro z hz
  have ho : IsOpen {z : ExL X S | thr (n + 1) < (z.1 : ℝ)} :=
    isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)
  have hsub : {z : ExL X S | thr (n + 1) < (z.1 : ℝ)} ⊆ thrVis X S (n + 1) :=
    fun z' (hz' : thr (n + 1) < (z'.1 : ℝ)) => show thr (n + 1) ≤ (z'.1 : ℝ) from hz'.le
  exact interior_maximal hsub ho ((thr_succ_lt n).trans_le hz)

variable (X)

/-- The threshold data over a set `X` of reals (Examples 10.5.1 and 10.5.2). The base is `X` with `e(x) = x`, the models are the natural numbers, the model `n` (the model `n + 1` of the book) sees every function on the set `{z_0 ≥ 1/(n + 1)}`, and `ρ(t, W; z)` holds when `z` lies in the valid loci of `t` and `W`. -/
abbrev thresholdData : PatchingData.{0, 0} :=
  simpleData X (fun x => (x : ℝ)) ℕ (fun n => {x | thr n ≤ (x : ℝ)})
    (fun t W x => thr t ≤ (x : ℝ) ∧ thr W ≤ (x : ℝ))

variable {X}

/-- Over a set of nonnegative reals, points in one level fibre have the same first coordinate, because `z ↦ -z_0` is a log function. -/
theorem fst_eq_of_mem_levelFibre (hX : ∀ x ∈ X, 0 ≤ x) {S : Finset Var} {z w : ExL X S}
    (h : z ∈ (thresholdData X).levelFibre w) : (z.1 : ℝ) = w.1 :=
  neg_inj.mp (h (fun z : ExL X S => -(z.1 : ℝ))
    (isExLog_neg_base continuous_subtype_val fun x => hX x.1 x.2))

/-- The threshold data satisfy P1 to P7, with `D = 2` in P3, over every set of nonnegative reals. With P8 they satisfy all the hypotheses. -/
theorem thresholdData_hypotheses_of (hX : ∀ x ∈ X, 0 ≤ x)
    (h8 : ∀ (w : (thresholdData X).L ∅) (f : (thresholdData X).L ∅ → ℝ),
      f ∈ (thresholdData X).Φ ∅ → ∃ s : (thresholdData X).M ∅,
        (thresholdData X).levelFibre w ⊆ interior ((thresholdData X).Vis s f)) :
    (thresholdData X).Hypotheses 2 where
  gluing := by
    intro S C ψ x y s t _ h₁ h₂ _
    refine ⟨max s t, fun z hz => ?_, fun z hz => ?_⟩
    · exact ⟨thrVis_mono (le_max_left s t) (h₁ hz).1, (h₁ hz).1⟩
    · exact ⟨thrVis_mono (le_max_right s t) (h₂ hz).1, (h₂ hz).1⟩
  sliceGluing := by
    intro S v hv α β f _ _ _ Ξ s₁ s₂
    refine ⟨Ξ, fun w h₁ h₂ hfib => ?_⟩
    obtain ⟨u, hu, hcu⟩ := exists_lift (Finset.subset_insert v S) w (fun _ => α w - β w) (by
      intro x hx hxS
      obtain rfl : x = v := by simpa [hxS] using hx
      exact ⟨h₁.le, h₂.le⟩)
    have hΞ : u ∈ thrVis X _ Ξ := (hfib ⟨hu, by
      show exCoord _ v u = _
      rw [exCoord_of_mem (Finset.mem_insert_self v S)]
      exact hcu v _ hv⟩).1.1
    subst hu
    exact ⟨hΞ, fun s _ hsα _ _ => ⟨hΞ, hsα⟩⟩
  rationalRank w n ψ hψ := (simpleData_rationalRank w ψ hψ).trans Finset.card_le_two
  localBox := by
    intro i w Ξ f _ Q B _ hQne hQ1 hN
    obtain ⟨q, hq⟩ := hQne
    obtain ⟨u, hu, hcu⟩ := exists_lift_cube w q (hQ1 q hq)
    have hcube : (thresholdData X).cubeCoords i u = q := funext hcu
    have hbase : (thresholdData X).base u ∈ (thresholdData X).levelFibre w := by
      rw [← hu]
      exact fun _ _ => rfl
    have hΞ : thr Ξ ≤ (w.1 : ℝ) := by
      have h := interior_subset (hN u hbase (hcube ▸ hq))
      rw [← hu]
      exact h
    refine ⟨∅, fun _ => 0, Ξ, fun _ h => (Finset.notMem_empty _ h).elim,
      fun _ h => (Finset.notMem_empty _ h).elim, fun z hz _ _ => ?_⟩
    have hzΞ : z ∈ thrVis X _ Ξ := by
      show thr Ξ ≤ (z.1 : ℝ)
      rw [show (z.1 : ℝ) = w.1 from fst_eq_of_mem_levelFibre hX hz]
      exact hΞ
    exact ⟨hzΞ, fun _ => ⟨hzΞ, hzΞ⟩⟩
  extension := by
    intro S t W K₀ _ hρ
    obtain ⟨j, hjS⟩ := exists_aux_notMem S
    refine ⟨Var.aux j 1, hjS, -7 / 4, -5 / 4, max t W, by norm_num [Var.bound], by norm_num,
      by norm_num, fun u => ⟨fun hu _ => ?_, fun hu _ => ?_, fun hu _ _ => ?_⟩⟩
    · exact thrVis_mono (le_max_left t W) (hρ _ hu).1
    · exact ⟨thrVis_mono (le_max_left t W) hu, hu⟩
    · exact ⟨thrVis_mono (le_max_right t W) (hρ _ hu).2, (hρ _ hu).2⟩
  thickening := by
    intro S Z ψ _ C hC _
    exact ⟨Z + 1, fun z hz => thrVis_subset_interior Z (hC hz),
      fun z hz => ⟨thrVis_mono (Nat.le_succ Z) hz, hz⟩⟩
  familyPrincipalization := by
    intro i n K₀ K ψ a' a f s₀ s ha _ _ _ hK₀ hK h₃
    have h0 : ∀ z ∈ K₀, z ∈ thrVis X (cubeVars i) s₀ := fun z hz => (interior_subset (hK₀ hz)).1
    have hl : ∀ l, ∀ z ∈ K l, z ∈ thrVis X (cubeVars i) (s l) :=
      fun l z hz => (interior_subset (hK l hz)).1
    refine ⟨s₀ + 1, fun l => s l + 1,
      ⟨fun z hz => ⟨thrVis_subset_interior s₀ (h0 z hz), thrVis_subset_interior s₀ (h0 z hz)⟩,
        inter_subset_right⟩,
      fun l => ⟨fun z hz => ⟨thrVis_subset_interior (s l) (hl l z hz),
        thrVis_subset_interior (s l) (hl l z hz)⟩, inter_subset_right, fun z hz => ?_⟩⟩
    have hz0 : z ∈ K₀ := (h₃ l ⟨hz.1, le_trans hz.2 ha.le⟩).1
    show z ∈ interior (thrVis X (cubeVars i) (s l + 1) ∩ thrVis X (cubeVars i) (s₀ + 1))
    rw [interior_inter]
    exact ⟨thrVis_subset_interior (s l) (hl l z hz.1), thrVis_subset_interior s₀ (h0 z hz0)⟩
  chartsNearFibres := h8

/-- P8 for the threshold data over a set of positive reals. -/
theorem thresholdData_chartsNearFibres (hX : ∀ x ∈ X, 0 < x) (w : (thresholdData X).L ∅)
    (f : (thresholdData X).L ∅ → ℝ) (_ : f ∈ (thresholdData X).Φ ∅) :
    ∃ s : (thresholdData X).M ∅, (thresholdData X).levelFibre w ⊆
      interior ((thresholdData X).Vis s f) := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hX _ w.1.2)
  refine ⟨n + 1, fun z hz => thrVis_subset_interior n ?_⟩
  show thr n ≤ (z.1 : ℝ)
  rw [fst_eq_of_mem_levelFibre (fun x hx => (hX x hx).le) hz]
  exact hn.le

/-- Over a set of positive reals the threshold data satisfy P1 to P8, with `D = 2` in P3. -/
theorem thresholdData_hypotheses (hX : ∀ x ∈ X, 0 < x) : (thresholdData X).Hypotheses 2 :=
  thresholdData_hypotheses_of (fun x hx => (hX x hx).le) (thresholdData_chartsNearFibres hX)

/-- If `X` has elements below every positive number, no model of the threshold data sees a function at every point of `L_∅`. -/
theorem thresholdData_vis_ne_univ (hX : ∀ ε > 0, ∃ x ∈ X, x < ε) (s : (thresholdData X).M ∅)
    (f : (thresholdData X).L ∅ → ℝ) : (thresholdData X).Vis s f ≠ univ := by
  intro h
  obtain ⟨x, hx, hxs⟩ := hX (thr s) (thr_pos s)
  have hmem : ((⟨x, hx⟩, fun v => (Finset.notMem_empty _ v.2).elim) : ExL X ∅) ∈
      (thresholdData X).Vis s f := h ▸ mem_univ _
  exact absurd (show thr s ≤ x from hmem) (not_le.mpr hxs)

end Threshold

/-- Example 10.5.1: compactness is needed. Over `X = (0, 1]` the threshold data satisfy P1 to P8, with `D = 2` in P3, but no model sees the log function `0`, and so no log function, at every point of `L_∅`. -/
theorem nonCompact : ∃ G : PatchingData.{0, 0}, G.Hypotheses 2 ∧
    ∃ lam ∈ G.Φ ∅, ∀ s : G.M ∅, G.Vis s lam ≠ univ := by
  refine ⟨thresholdData (Ioc 0 1), thresholdData_hypotheses fun x hx => hx.1, fun _ => 0,
    isExLog_zero, fun s => thresholdData_vis_ne_univ (fun ε hε => ?_) s _⟩
  exact ⟨min (ε / 2) 1, ⟨lt_min (by positivity) one_pos, min_le_right _ _⟩,
    (min_le_left _ _).trans_lt (by linarith)⟩

end Examples

end Patching

end Singularity
