/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff

/-!
# Patching systems and the abstract patching theorem

This file states Chapter 10 of Volume 10 of the handbook: the axioms of a patching system (Definitions 10.1.1 and 10.1.2), the derived notions that the hypotheses use (matching sets, PL functions, level fibres, saturated sets, independent levels and boxes, Definitions 10.1.4, 10.1.7 and 10.1.8), the eight hypotheses P1 to P8 (Definition 10.1.9), and the abstract patching theorem (Theorem 10.2.1) as a proposition. The file contains no algebraic geometry.

## Main definitions

* `Patching.Var`: the variables, cube variables `Var.cube n` with bound 1 and auxiliary variables `Var.aux j e` with bound `e + 1`.
* `Patching.PatchingSystem`: compact Hausdorff spaces `L S` over finite sets `S` of variables, projections, log functions, models with restrictions, visible sets and the radius relation, with the visibility axioms (V1) to (V5).
* `PatchingSystem.Mt`, `PatchingSystem.PLFun`, `PatchingSystem.levelFibre`, `PatchingSystem.IsSaturated`, `PatchingSystem.HasIndepLevels`, `Patching.Box`, `PatchingSystem.boxSet`, `PatchingSystem.boxBoundary`.
* `PatchingSystem.Hypotheses G D`: the hypotheses P1 to P8, with `D` the bound of P3.
* `Patching.AbstractPatchingTheorem`: Theorem 10.2.1.

## The choices

The spaces and the models are type families `L` and `M` indexed by `Finset Var`. A log function is a real function on `L S` in the set `Φ S`; the visible set `Vis s f` is defined for every function `f`, and the axioms only speak about `f ∈ Φ S`. Since `Vis s f` is indexed by the function and not by a presentation, the remark after Definition 10.1.7 (visibility depends only on the function) holds by construction.

A PL function is a pair of log functions, its presentation, and a model sees it at a point when it sees both parts (Definition 10.1.4).

The restriction of models `res` comes with no functoriality, as in (D3). The projections are functorial, as in (D1).

In P7 the family members are indexed by `Fin n`, and the member with index `0` of the book is the separate pair `K₀`, `s₀`. In P3 the dimension of the span of the values of the PL functions at a point is bounded by asking that every family of PL functions with linearly independent values at the point has at most `D` members.
-/

universe u v

namespace Singularity

namespace Patching

/-- The variables of a patching system (Definition 10.1.1): cube variables `cube n` and auxiliary variables `aux j e`. -/
inductive Var
  | cube (n : ℕ)
  | aux (j e : ℕ)
  deriving DecidableEq

namespace Var

/-- The bound `N_v` of a variable: `1` for a cube variable and `e + 1` for the auxiliary variable `aux j e`. -/
def bound : Var → ℝ
  | cube _ => 1
  | aux _ e => (e : ℝ) + 1

/-- The variable is auxiliary. -/
def IsAux : Var → Prop
  | cube _ => False
  | aux _ _ => True

end Var

/-- The set `[i] = {0, ..., i - 1}` of the first `i` cube variables. -/
def cubeVars (i : ℕ) : Finset Var :=
  (Finset.range i).map ⟨Var.cube, fun _ _ h => Var.cube.inj h⟩

/-- A patching system (Definition 10.1.2). For each finite set `S` of variables there is a compact Hausdorff space `L S` (D1), a set `Φ S` of nonpositive continuous functions on it, the log functions (D2), a nonempty type `M S` of models with restrictions, log functions `logFn` and visible sets `Vis` (D3), and the radius relation (D4). The fields named after (V1) to (V5) are the visibility axioms. -/
structure PatchingSystem where
  /-- The space `L_S`. -/
  L : Finset Var → Type u
  [topologicalSpace : ∀ S, TopologicalSpace (L S)]
  [compactSpace : ∀ S, CompactSpace (L S)]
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

namespace PatchingSystem

attribute [instance] PatchingSystem.topologicalSpace PatchingSystem.compactSpace
  PatchingSystem.t2Space

variable (G : PatchingSystem.{u, v})

/-- The valid locus `Val(s) = Vis_s(0)`. -/
def Val {S : Finset Var} (s : G.M S) : Set (G.L S) :=
  G.Vis s (fun _ => 0)

/-- The matching set `Mt(s, t) = Vis_s(λ_t) ∩ Vis_t(λ_s)` (Lemma 10.1.3). -/
def Mt {S : Finset Var} (s t : G.M S) : Set (G.L S) :=
  G.Vis s (G.logFn t) ∩ G.Vis t (G.logFn s)

/-- The projection of `L_S` to the base `L_∅`. -/
def base {S : Finset Var} (z : G.L S) : G.L ∅ :=
  G.proj (Finset.empty_subset S) z

/-- A PL function on `L_S` with its presentation `pos - neg` as a difference of log functions (Definition 10.1.4). -/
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

/-- The points where `s` sees the PL function `ψ`: it sees both parts of the presentation. -/
def VisPL {S : Finset Var} (s : G.M S) (ψ : G.PLFun S) : Set (G.L S) :=
  G.Vis s ψ.pos ∩ G.Vis s ψ.neg

/-- The level fibre `Fib(z)`: the points where every log function takes its value at `z` (Definition 10.1.7). -/
def levelFibre {S : Finset Var} (z : G.L S) : Set (G.L S) :=
  {z' | ∀ f ∈ G.Φ S, f z' = f z}

/-- A saturated set: compact and a union of level fibres (Definition 10.1.7). -/
def IsSaturated {S : Finset Var} (K : Set (G.L S)) : Prop :=
  IsCompact K ∧ ∀ z ∈ K, G.levelFibre z ⊆ K

/-- `K` has `k` independent levels: there are PL functions `φ_1, ..., φ_k` with constant values `c_1, ..., c_k` on `K` such that `1, c_1, ..., c_k` are linearly independent over `ℚ` (Definition 10.1.8). -/
def HasIndepLevels (K : Set (G.L ∅)) (k : ℕ) : Prop :=
  ∃ (φ : Fin k → G.PLFun ∅) (c : Fin k → ℝ), (∀ l, ∀ z ∈ K, (φ l).eval z = c l) ∧
    LinearIndependent ℚ (Fin.cons (1 : ℝ) c : Fin (k + 1) → ℝ)

end PatchingSystem

/-- A box: closed intervals `[lo l, hi l]` with `-1 < lo l < hi l < 0` for each `l` (Definition 10.1.8). -/
structure Box where
  /-- The lower ends. -/
  lo : ℕ → ℝ
  /-- The upper ends. -/
  hi : ℕ → ℝ
  neg_one_lt_lo : ∀ l, -1 < lo l
  lo_lt_hi : ∀ l, lo l < hi l
  hi_lt_zero : ∀ l, hi l < 0

namespace PatchingSystem

variable (G : PatchingSystem.{u, v})

/-- The box set `Box_i(K, B)`: the points of `L_{[i]}` over `K` whose cube coordinates `ℓ_l`, `l < i`, lie in the intervals of `B`. -/
def boxSet (i : ℕ) (K : Set (G.L ∅)) (B : Box) : Set (G.L (cubeVars i)) :=
  {z | G.base z ∈ K ∧ ∀ l < i, G.coord _ (Var.cube l) z ∈ Set.Icc (B.lo l) (B.hi l)}

/-- The boundary `∂Box_i(K, B)`: the points of the box set with some cube coordinate at an end of its interval. -/
def boxBoundary (i : ℕ) (K : Set (G.L ∅)) (B : Box) : Set (G.L (cubeVars i)) :=
  {z | z ∈ G.boxSet i K B ∧ ∃ l < i, G.coord _ (Var.cube l) z = B.lo l ∨
    G.coord _ (Var.cube l) z = B.hi l}

/-- The vector of the first `i` cube coordinates of a point. -/
def cubeCoords {S : Finset Var} (i : ℕ) (z : G.L S) : Fin i → ℝ :=
  fun l => G.coord S (Var.cube l) z

/-- The hypotheses P1 to P8 of Definition 10.1.9, with `D` the bound of P3. In P1 to P6 the visible sets are the sets `Vis` themselves; in P7 and P8 they are their interiors. -/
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

end PatchingSystem

open PatchingSystem in
/-- The abstract patching theorem (Theorem 10.2.1). Let `G` be a patching system that satisfies P1 to P8. Let `λ, α, β` be log functions on `L_∅`, `x' < x`, and `s₀` a model that sees `λ`, `α` and `β` on a neighbourhood of each point of `{α - β ≤ x}`. Then some model `s` sees `λ` at every point, and matches `s₀` on a neighbourhood of each point of `{α - β ≤ x'}`. -/
def AbstractPatchingTheorem : Prop :=
  ∀ (G : PatchingSystem.{u, v}) (D : ℕ), G.Hypotheses D →
  ∀ (lam α β : G.L ∅ → ℝ), lam ∈ G.Φ ∅ → α ∈ G.Φ ∅ → β ∈ G.Φ ∅ →
  ∀ (x' x : ℝ), x' < x → ∀ s₀ : G.M ∅,
    {z | α z - β z ≤ x} ⊆ interior (G.Vis s₀ lam) ∩ interior (G.Vis s₀ α) ∩
      interior (G.Vis s₀ β) →
    ∃ s : G.M ∅, G.Vis s lam = Set.univ ∧ {z | α z - β z ≤ x'} ⊆ interior (G.Mt s s₀)

end Patching

end Singularity
