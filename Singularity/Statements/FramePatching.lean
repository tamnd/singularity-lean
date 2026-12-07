/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.Patching
import Singularity.Statements.PropertyR

/-!
# The patching system of a link frame

This file states what Lean knows of the patching system `G(A)` of a link frame `A` (Definition 11.3.1): its base level `L_∅`, the log functions and models on it, and the reading of (R2) as P4. It also states P4 and P8 at one point of `L_∅`, and (V5), P1, P2, P5, P6 and P7 as named propositions, so that Statement P can name each input.

## Main definitions

* `Patching.PatchingSystem.BaseChange G`: (V5) of Definition 10.1.2.
* `Patching.PatchingSystem.Gluing G`, `SliceGluing G`, `Extension G`, `Thickening G`, `FamilyPrincipalization G`: P1, P2, P5, P6 and P7 of Definition 10.1.9, as named propositions.
* `Patching.PatchingSystem.LocalBoxAt G w`: P4 of Definition 10.1.9 at the point `w` of `L_∅`.
* `Patching.PatchingSystem.ChartsNearFibreAt G w`: P8 of Definition 10.1.9 at the point `w` of `L_∅`.
* `LinkFrame.FrameSystem p A`: a patching system that is the patching system of `A` on `L_∅`.

## The choices

Definition 11.3.1 builds `G(A)` from the cube frames `A_S`: `L_S` is the link set of `A_S`, the log functions on `L_S` are the functions `q log |J|` with `q > 0` rational and `J` a stable ideal of `A_S`, the models are the stable ideals of `A_S`, `λ_I = log |I|`, `Vis_I(q log |J|)` is the set of points `w` with `I ▷_w J`, and the radius relation is the stable chart relation. Lean does not build `G(A)` yet. The cube frames enter it through the boundary of `A_S`, and the book now takes `π ∏_{v ∈ S} t_v` with control at the rescaled point, while `LinkFrame.CubeFrame` takes the pullback of `π`.

So `FrameSystem p A` is any patching system that agrees with Definition 11.3.1 on `L_∅`, where `A_∅ = A`. It records a homeomorphism of `L_∅` with the link `L(A)`, a stable ideal for each model of `M_∅` with every stable ideal reached, the log functions `q log |J|`, the log function `log |I|` of a model and the visible sets `I ▷ J`. On the levels `L_S` with `S` not empty it records one thing: P4 at a point is (R2) at that point read through Definition 11.3.1 (Proposition 11.4.1). The book reads the hypothesis of (R2), that `Ξ` controls `J` near `z`, as `z ∈ Vis°_Ξ(λ)` with `λ = log |J|`, the conclusion `W ▷_z J` as `z ∈ Vis_W(λ)`, and the radius relation as the stable chart relation; the field `localBoxAt` states the outcome of this reading.
-/

open Topology

universe u v

namespace Singularity

namespace Patching

namespace PatchingSystem

variable (G : PatchingSystem.{u, v})

/-- (V5) of Definition 10.1.2 (base change): visibility is inherited by restrictions. Every patching system satisfies it, since it is the field `vis_res`. -/
def BaseChange : Prop :=
  ∀ {S T : Finset Var} (h : S ⊆ T) (s : G.M S) {f : G.L S → ℝ}, f ∈ G.Φ S →
    G.proj h ⁻¹' G.Vis s f ⊆ G.Vis (G.res h s) (fun z => f (G.proj h z))

/-- P1 (gluing) of Definition 10.1.9: two models that match on a band of a PL function glue to one model. It is the hypothesis `gluing` of `Hypotheses`. -/
def Gluing : Prop :=
  ∀ {S : Finset Var} (C : Set (G.L S)) (ψ : G.PLFun S) (x y : ℝ) (s t : G.M S), x < y →
    C ∩ {z | ψ.eval z ≤ y} ⊆ G.VisPL s ψ → C ∩ {z | x ≤ ψ.eval z} ⊆ G.VisPL t ψ →
    C ∩ {z | x ≤ ψ.eval z ∧ ψ.eval z ≤ y} ⊆ G.Mt s t →
    ∃ r : G.M S, C ∩ {z | ψ.eval z ≤ y} ⊆ G.Mt r s ∧ C ∩ {z | x ≤ ψ.eval z} ⊆ G.Mt r t

/-- P2 (slice gluing) of Definition 10.1.9: a model on `L_{S ⊔ {v}}` gives a model on `L_S` along the slices `ℓ_v = ψ`. It is the hypothesis `sliceGluing` of `Hypotheses`. -/
def SliceGluing : Prop :=
  ∀ {S : Finset Var} (v : Var), v ∉ S → ∀ (α β f : G.L S → ℝ), α ∈ G.Φ S →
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

/-- P5 (extension by a variable) of Definition 10.1.9. It is the hypothesis `extension` of `Hypotheses`. -/
def Extension : Prop :=
  ∀ {S : Finset Var} (t W : G.M S) (K₀ : Set (G.L S)), K₀ ⊆ G.Val t →
    (∀ z ∈ K₀, G.radius t W z) →
    ∃ (v : Var) (_ : v ∉ S) (l₀ l₁ : ℝ) (X : G.M (insert v S)),
      -v.bound < l₀ ∧ l₀ < l₁ ∧ l₁ < -1 ∧ ∀ u : G.L (insert v S),
        (G.proj (Finset.subset_insert v S) u ∈ K₀ → l₀ ≤ G.coord _ v u →
          u ∈ G.Vis X (fun u => G.logFn t (G.proj (Finset.subset_insert v S) u))) ∧
        (G.proj (Finset.subset_insert v S) u ∈ G.Val t → -1 ≤ G.coord _ v u →
          u ∈ G.Mt X (G.res (Finset.subset_insert v S) t)) ∧
        (G.proj (Finset.subset_insert v S) u ∈ K₀ → l₀ ≤ G.coord _ v u → G.coord _ v u ≤ l₁ →
          u ∈ G.Mt X (G.res (Finset.subset_insert v S) W))

/-- P6 (independent thickening) of Definition 10.1.9. It is the hypothesis `thickening` of `Hypotheses`. -/
def Thickening : Prop :=
  ∀ {S : Finset Var} (Z : G.M S) (ψ : G.L S → ℝ), ψ ∈ G.Φ S →
    ∀ C : Set (G.L S), C ⊆ G.Vis Z ψ →
    (∀ z ∈ C, ∃ f : Fin (S.card + 1) → (G.L S → ℝ), (∀ j, f j ∈ G.Φ S) ∧
      (∀ j, z ∈ G.Vis Z (f j)) ∧ LinearIndependent ℚ (fun j => f j z)) →
    ∃ Z' : G.M S, C ⊆ interior (G.Vis Z' ψ) ∧ G.Vis Z ψ ⊆ G.Mt Z' Z

/-- P7 (family principalization) of Definition 10.1.9, on each level `L_{[i]}`. It is the hypothesis `familyPrincipalization` of `Hypotheses`. -/
def FamilyPrincipalization : Prop :=
  ∀ (i n : ℕ) (K₀ : Set (G.L (cubeVars i)))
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

/-- P4 (local box condition) of Definition 10.1.9 at the point `w` of `L_∅`. The hypothesis `localBox` of `Hypotheses` is this condition at every point. -/
def LocalBoxAt (w : G.L ∅) : Prop :=
  ∀ (i : ℕ) (Ξ : G.M (cubeVars i)) (f : G.L ∅ → ℝ), f ∈ G.Φ ∅ →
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

/-- P8 (charts near level fibres) of Definition 10.1.9 at the point `w` of `L_∅`: for every log function `f` on `L_∅` some model sees `f` on a neighbourhood of the level fibre of `w`. -/
def ChartsNearFibreAt (w : G.L ∅) : Prop :=
  ∀ f ∈ G.Φ ∅, ∃ s : G.M ∅, G.levelFibre w ⊆ interior (G.Vis s f)

end PatchingSystem

end Patching

namespace LinkFrame

variable {k : Type u} [Field k]

/-- A patching system that is the patching system of the link frame `A` on `L_∅` (Definition 11.3.1), for the characteristic `p` of control.

* `link`: `L_∅` is the link `L(A)`.
* `ideal`: each model of `M_∅` is a stable ideal of `A`, and every stable ideal is a model.
* `mem_Φ_iff`: the log functions on `L_∅` are the functions `q log |J|` with `q > 0` rational and `J` stable.
* `logFn_eq`: the log function of a model `I` is `log |I|`.
* `vis_eq`: a model `I` sees `log |J|` at `w` if and only if `I ▷_w J`.
* `localBoxAt`: (R2) at a point of the link gives P4 at that point. -/
structure FrameSystem (p : ℕ) (A : LinkFrame.{u} k) where
  /-- The patching system. -/
  sys : Patching.PatchingSystem.{u, u}
  /-- The identification of `L_∅` with the link of `A`. -/
  link : sys.L ∅ ≃ₜ A.Link
  /-- The stable ideal of a model of `M_∅`. -/
  ideal : sys.M ∅ → A.X.IdealSheafData
  isStable_ideal : ∀ s, A.IsStable (ideal s)
  exists_ideal : ∀ I, A.IsStable I → ∃ s, ideal s = I
  mem_Φ_iff : ∀ f : sys.L ∅ → ℝ, f ∈ sys.Φ ∅ ↔ ∃ (q : ℚ) (J : A.X.IdealSheafData), 0 < q ∧
    A.IsStable J ∧ f = fun z => (q : ℝ) * Real.log ((link z).idealNorm J)
  logFn_eq : ∀ s z, sys.logFn s z = Real.log ((link z).idealNorm (ideal s))
  vis_eq : ∀ s J, A.IsStable J → sys.Vis s (fun z => Real.log ((link z).idealNorm J)) =
    {z | ControlsAt p A.boundary (ideal s) J (link z).toBethPoint}
  localBoxAt : ∀ w : A.Link, A.ChartsOverBoxesAt p w → sys.LocalBoxAt (link.symm w)

end LinkFrame

end Singularity
