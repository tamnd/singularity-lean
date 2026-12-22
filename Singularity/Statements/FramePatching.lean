/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.Patching
import Singularity.Statements.PropertyR

/-!
# The patching system of a link frame

This file states the patching system `G(A)` of a link frame `A` (Definition 11.3.1) up to isomorphism: its levels `L_S`, the log functions, models, visible sets and radius relation on them, and the reading of (R2) as P4. It also states P4 and P8 at one point of `L_∅`, P1, P2, P5, P6 and P7 as named propositions, so that Statement P can name each input, and the base change of control between cube frames from which `G(A)` has (V5).

## Main definitions

* `Patching.PatchingSystem.Gluing G`, `SliceGluing G`, `Extension G`, `Thickening G`, `FamilyPrincipalization G`: P1, P2, P5, P6 and P7 of Definition 10.1.9, as named propositions.
* `Patching.PatchingSystem.LocalBoxAt G w`: P4 of Definition 10.1.9 at the point `w` of `L_∅`.
* `Patching.PatchingSystem.ChartsNearFibreAt G w`: P8 of Definition 10.1.9 at the point `w` of `L_∅`.
* `LinkFrame.CubeControlBaseChange p A`: control on a cube frame is preserved by base change to a larger cube frame, from which `G(A)` has (V5).
* `LinkFrame.FrameSystem p A`: a patching system that is the patching system of `A`, level by level.

## The choices

Definition 11.3.1 builds `G(A)` from the cube frames `A_S`: `L_S` is the link set of `A_S`, the log functions on `L_S` are the functions `q log |J|` with `q > 0` rational and `J` a stable ideal of `A_S`, the models are the stable ideals of `A_S`, `λ_I = log |I|`, `Vis_I(q log |J|)` is the set of points `w` with `I ▷_w J`, and the radius relation is the stable chart relation (Definition 11.1.8), the Taylor radius relation between the normalized blowups of `Ξ` and `W` (`LinkFrame.CubeFrame.StableChartRel`). On `L_S` control is measured against `π_S = π ∏_{v ∈ S} t_v` at the rescaled point (`LinkFrame.CubeFrame.ControlsAt`). The book defines `Vis` through the Gauss point; Proposition 11.3.2(1) shows that `z ∈ Vis_I(q log |J|)` if and only if `I ▷_z J`, and this file states `Vis` in that form.

So `FrameSystem p A` is a patching system that is isomorphic to `G(A)` at every level. For each `S` it records a cube frame `A_S` with the maps `X_T ⟶ X_S`, a homeomorphism of `L_S` with the cube of `A_S` under which `p_{ST}` is the restriction of points and `ℓ_v` is `log |t_v|`, a stable ideal of `A_S` for each model of `M_S` with every stable ideal reached and `s|_T = s 𝒪_{X_T}`, the log functions `q log |J|`, the log function `log |I|` of a model, the visible sets `I ▷ J` and the stable chart relation. So no clause of Statement P can be met by a system that differs from `G(A)` off `L_∅`. The level `L_∅` is also identified with the link `L(A)` of `A` itself, with the same data, since Statement P and its consumers are written on `L(A)`; `A_∅` is isomorphic to `A`, and the point of the cube of `A_∅` at `z ∈ L_∅` lies over the point of `L(A)` at `z`. With these identifications P4 at a point follows from (R2) at that point (Proposition 11.4.1, `LinkFrame.FrameSystem.localBoxAt_of_hasPropertyRAt`).
-/

open Topology

universe u v

namespace Singularity

namespace Patching

namespace PatchingSystem

variable (G : PatchingSystem.{u, v})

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

variable {k : Type u} [Field k] {md : DomMode}

/-- The base change of control between cube frames, from which the patching system `G(A)` has (V5) of Definition 10.1.2, part of Statement P(a) (Section 11.2 of Volume 10 of the handbook), which the book leaves open: the paragraph after Proposition 11.3.2 explains what it asks for, the base change of log regularity and a comparison of Taylor coefficient ideals that fails in the naive form when the residue field extension is inseparable. A `FrameSystem` has (V5) as its field `vis_res`, so Statement P does not state this. Control is preserved by the base change `X_T = X_S × 𝔸^(T ∖ S)`. Let `C` and `C'` be cube frames of `A` for `S ⊆ T`, with `q : X_T ⟶ X_S` a map of cube frames, `I` and `J` stable ideals of `A_S`, and `I'` and `J'` ideal sheaves on `X_T` with the stalks of `I 𝒪_{X_T}` and `J 𝒪_{X_T}`. If `u ∈ L_T` lies over the point `w` of the link of `A_S` and `I ▷_w J` on the cube `A_S`, then `I' ▷_u J'` on the cube `A_T`. -/
def CubeControlBaseChange (p : ℕ) (A : LinkFrame.{u} k md) : Prop :=
  ∀ {S T : Finset Patching.Var} (C : A.CubeFrame S) (C' : A.CubeFrame T)
    (q : C'.frame.X ⟶ C.frame.X), C'.Restricts C q →
    ∀ (I J : C.frame.X.IdealSheafData), C.frame.IsStable I → C.frame.IsStable J →
    ∀ (I' J' : C'.frame.X.IdealSheafData), (∀ z, stalkIdeal I' z = pullbackIdealAt q I z) →
      (∀ z, stalkIdeal J' z = pullbackIdealAt q J z) →
    ∀ (u : C'.frame.Link) (w : C.frame.Link), u ∈ C'.cubeLink →
      u.toBethPoint.LiesOver q w.toBethPoint → C.ControlsAt p I J w → C'.ControlsAt p I' J' u

/-- A patching system that is the patching system of the link frame `A` (Definition 11.3.1) up to isomorphism, for the characteristic `p` of control.

* `link`: `L_∅` is the link `L(A)`.
* `ideal`: each model of `M_∅` is a stable ideal of `A`, and every stable ideal is a model.
* `mem_Φ_iff`: the log functions on `L_∅` are the functions `q log |J|` with `q > 0` rational and `J` stable.
* `logFn_eq`: the log function of a model `I` is `log |I|`.
* `vis_eq`: a model `I` sees `log |J|` at `w` if and only if `I ▷_w J`.
* `cube`, `cubeMap`: the cube frames `A_S` and the maps `X_T ⟶ X_S`.
* `cubeLink`: `L_S` is the cube of `A_S`, `p_{ST}` restricts points along `X_T ⟶ X_S`, and `ℓ_v = log |t_v|`.
* `link_proj`: the point of the cube of `A_∅` at `z ∈ L_∅` lies over the point `z` of the link of `A`.
* `cubeIdeal`: each model of `M_S` is a stable ideal of `A_S`, every stable ideal is a model, and `s|_T = s 𝒪_{X_T}`.
* `mem_Φ_iff_cube`, `logFn_eq_cube`, `vis_eq_cube`: the log functions, the log function of a model and the visible sets on `L_S`, as on `L_∅`.
* `radius_iff`: the radius relation is the stable chart relation. -/
structure FrameSystem (p : ℕ) (A : LinkFrame.{u} k md) where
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
  /-- The cube frame `A_S`. -/
  cube : ∀ S, A.CubeFrame S
  /-- The map `X_T ⟶ X_S` for `S ⊆ T`. -/
  cubeMap : ∀ {S T : Finset Patching.Var}, S ⊆ T → ((cube T).frame.X ⟶ (cube S).frame.X)
  restricts_cubeMap : ∀ {S T : Finset Patching.Var} (h : S ⊆ T),
    (cube T).Restricts (cube S) (cubeMap h)
  /-- The identification of `L_S` with the cube of `A_S`. -/
  cubeLink : ∀ S, sys.L S ≃ₜ (cube S).cubeLink
  cubeLink_proj : ∀ {S T : Finset Patching.Var} (h : S ⊆ T) (z : sys.L T),
    (cubeLink T z).1.toBethPoint.LiesOver (cubeMap h) (cubeLink S (sys.proj h z)).1.toBethPoint
  link_proj : ∀ z : sys.L ∅,
    (cubeLink ∅ z).1.toBethPoint.LiesOver (cube ∅).proj (link z).toBethPoint
  coord_eq : ∀ {S : Finset Patching.Var} {v : Patching.Var} (hv : v ∈ S) (z : sys.L S),
    sys.coord S v z = (cube S).logCoord ⟨v, hv⟩ (cubeLink S z).1
  /-- The stable ideal of `A_S` of a model of `M_S`. -/
  cubeIdeal : ∀ {S : Finset Patching.Var}, sys.M S → (cube S).frame.X.IdealSheafData
  isStable_cubeIdeal : ∀ {S : Finset Patching.Var} (s : sys.M S), (cube S).frame.IsStable (cubeIdeal s)
  exists_cubeIdeal : ∀ {S : Finset Patching.Var} (I : (cube S).frame.X.IdealSheafData),
    (cube S).frame.IsStable I → ∃ s : sys.M S, cubeIdeal s = I
  stalkIdeal_cubeIdeal_res : ∀ {S T : Finset Patching.Var} (h : S ⊆ T) (s : sys.M S) z,
    stalkIdeal (cubeIdeal (sys.res h s)) z = pullbackIdealAt (cubeMap h) (cubeIdeal s) z
  mem_Φ_iff_cube : ∀ {S : Finset Patching.Var} (f : sys.L S → ℝ), f ∈ sys.Φ S ↔
    ∃ (q : ℚ) (J : (cube S).frame.X.IdealSheafData), 0 < q ∧ (cube S).frame.IsStable J ∧
      f = fun z => (q : ℝ) * Real.log ((cubeLink S z).1.idealNorm J)
  logFn_eq_cube : ∀ {S : Finset Patching.Var} (s : sys.M S) z,
    sys.logFn s z = Real.log ((cubeLink S z).1.idealNorm (cubeIdeal s))
  vis_eq_cube : ∀ {S : Finset Patching.Var} (s : sys.M S) J, (cube S).frame.IsStable J →
    sys.Vis s (fun z => Real.log ((cubeLink S z).1.idealNorm J)) =
      {z | (cube S).ControlsAt p (cubeIdeal s) J (cubeLink S z).1}
  radius_iff : ∀ {S : Finset Patching.Var} (s t : sys.M S) z,
    sys.radius s t z ↔ (cube S).StableChartRel p (cubeIdeal s) (cubeIdeal t) (cubeLink S z).1

end LinkFrame

end Singularity
