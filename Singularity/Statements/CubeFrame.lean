/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Singularity.Statements.Frame
import Singularity.Statements.Patching

/-!
# Cube frames, control on a cube and the stable chart relation

This file states the cube frames of a link frame (Definition 11.1.7), control on a cube frame (Section 11.3) and the stable chart relation `ρ` (Definition 11.1.8). They are the vocabulary of clause (R2) of property (R) at a point and of the patching system of a frame.

## Main definitions

* `LinkFrame.CubeFrame A S`: a cube frame `A_S` of the link frame `A` for a finite set `S` of patching variables.
* `LinkFrame.CubeFrame.coordNorm`, `LinkFrame.CubeFrame.logCoord`, `LinkFrame.CubeFrame.cubeLink`: the absolute value `|t_v|_z`, the function `ℓ_v = log |t_v|`, and the link set `L_S` of points with `|t_v|_z ≥ e^(-N_v)` for all `v ∈ S`.
* `LinkFrame.CubeFrame.Restricts C' C q`: the cube frame `C'` for `S' ⊇ S` maps to the cube frame `C` for `S` by `q`, over `X` and compatibly with the coordinates.
* `BethPoint.rpow w s`: the point `|·|_w^s` of `X^beth` for `0 < s ≤ 1`.
* `LinkFrame.CubeFrame.cubeBoundary`, `LinkFrame.CubeFrame.shift`, `LinkFrame.CubeFrame.rescale`: the boundary `π_S = π ∏_{v ∈ S} t_v`, the number `c(z) = -∑_{v ∈ S} log |t_v|_z` and the rescaled point `ẑ` with `|f|_ẑ = |f|_z^(1/(1 + c(z)))`.
* `LinkFrame.CubeFrame.ControlsAt p C I J z`, `LinkFrame.CubeFrame.IsGoodAt p C I z`: `I ▷_z J` and `I` good at `z` on the cube frame, that is `I ▷_ẑ J` for the pair `(X_S, π_S)`.
* `flowCoeff θ e g`: the coefficient of `T_1^(e_1) ⋯ T_q^(e_q)` in `θ_q (⋯ θ_1 (g))`.
* `flowSubst θ b M g`: the partial sum of the substitution `T_l ↦ b_l` in that composite, over exponents less than `M`.
* `LinkFrame.CubeFrame.StableChartRel p C Ξ W z`: the relation `ρ(Ξ, W; z)`.

## The choices

A cube frame is a link frame `A'` together with a projection `pr : X' ⟶ X` and coordinates `t_v ∈ Γ(X', ⊤)` for `v ∈ S` such that `(pr, t) : X' ⟶ 𝔸(S; X)` is an isomorphism, so `X' = X × 𝔸^S`. The boundary of `A'` is the pullback of the boundary of `A`, stated on stalks. The map `ι : K → K'` of function fields is part of the data, with the property that it extends the maps of stalks along `pr`; this determines it. The torus of `A'` is `T × 𝔾_m^S`: the character lattice of `A'` is identified with `ℤ^r × ℤ^S`, the image of `K_ℓ` lies in the weight `(ℓ, 0)`, and `t_v` has the weight `e_v`. The chain of `A'` is the chain of `A`, with each flow extended to `K' = K(t)` by fixing the `t_v`, followed by the translations `t_v ↦ t_v + T`, one for each `v ∈ S` in an order that is part of the data, with radius `e^(-N_v)`, where `N_v` is the bound of the variable `v` (Definition 10.1.1). Since `K'` is the fraction field of `K[t]`, these conditions determine the flows of `A'`. The structure does not claim that a cube frame exists: it lists the conditions that the book's `A_S` satisfies, and any two cube frames of `A` for `S` are isomorphic.

The book takes `ℓ_v = log |(t_v) + π^(N_v)|`, which agrees with `log |t_v|` on `L_S`, since `|π| = e^(-1)` there. This file uses `ℓ_v(z) = log |t_v|_z`. Every use of `ℓ_v` in clause (R2) asks for a value in an interval `(-N_v, 0)` or `[d⁻, d⁺] ⊆ (-1, 0)`, and the convention `log 0 = 0` of Mathlib puts the points with `t_v = 0` outside all of them.

Control on a cube frame is measured against the boundary `π_S = π ∏_{v ∈ S} t_v` and not against the boundary `π 𝒪_{X_S}` of `A_S`. With `π 𝒪_{X_S}` the coordinates `t_v` are not boundary sections, and axiom (V1) of the patching system fails: for the trivial frame of `(𝔸¹, (x))` and `S = {v}` the unit ideal is good at the monomial point with `|x| = e^(-1)` and `|t_v| = e^(-1/2)`, but it does not control `(t_v) + (x)` there (the non-example at the start of Section 11.3). The point `ẑ` is `z` raised to the power `1/(1 + c(z))`, so that `|π_S|_ẑ = e^(-1)`; it is a point of `X_S^beth` because `t ↦ t^s` is subadditive and multiplicative for `0 < s ≤ 1`. Since `|t_v|_z ≤ 1`, `c(z) ≥ 0` at every point of the link, and `ẑ` is defined everywhere; the book uses it on `L_S`. For `S = ∅`, `π_∅ = π` and `ẑ = z`.

The book defines `ρ(Ξ, W; z)` for stable ideals `Ξ` and `W` of `A_S` and `z ∈ L_S`, with `R` the local ring of `X_S` at the centre of `z`: `Ξ` is good at `z`, and there are flows `φ_1, …, φ_q` of the chain with radii `Λ_(l)` and elements `b_l ∈ m_R R̂` with `|b_l|_z < Λ_(l)` such that the composite `Φ` maps `R` into `R⟦ε_1, …, ε_q⟧` and `W R̂ = σ(Ξ) R̂` for the substitution `σ(f) = Φ(f)|_{ε_l = b_l}`. This file states it as follows.

1. `R` lies in the function field `K_S` by the canonical map, which is injective because `X_S` is integral. The composite `Φ` has the coefficients `flowCoeff θ e g ∈ K_S`, and `Φ(R) ⊆ R⟦ε⟧` says that these coefficients lie in `R` for `g ∈ R`. The substitution of `g` is the limit of the partial sums `flowSubst θ b M g = ∑_{e < M} flowCoeff θ e g ∏ b_l^(e_l)`.
2. The limit is taken in `R̂` without naming `R̂`: an element `r ∈ R` approximates the substitution of `g` modulo `m^N` if, for all large `M`, the partial sum is the image of an element of `R` congruent to `r` modulo `m^N`.
3. The equality of ideals in `R̂` is stated modulo every power `m^N`: `W_y + m^N` is the ideal generated by `m^N` and the approximations modulo `m^N` of the substitutions of the germs of `Ξ`. For ideals of the noetherian local ring `R`, agreement modulo every `m^N` is agreement in `R̂`.
4. The `b_l` are elements of `m_R`, not of `m_R R̂`. This is a restriction of the book's statement.

Goodness of `Ξ` at `z` is read on the cube, as `LinkFrame.CubeFrame.IsGoodAt`.
-/
open AlgebraicGeometry CategoryTheory IsLocalRing PowerSeries

universe u

namespace Singularity

namespace BethPoint

variable {X : Scheme.{u}}

/-- The point `w^s` of `X^beth` for `0 < s ≤ 1`: the same centre, with the seminorm `f ↦ |f|_w^s`. It is multiplicative, it is subadditive because `t ↦ t^s` is, and it is at most `1`, and smaller than `1` on the maximal ideal. -/
noncomputable def rpow (w : BethPoint X) (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) : BethPoint X where
  centre := w.centre
  seminorm :=
    { toFun := fun f => w.seminorm f ^ s
      map_zero' := by simp [Real.zero_rpow hs.ne']
      add_le' := fun f g =>
        (Real.rpow_le_rpow (apply_nonneg _ _) (map_add_le_add w.seminorm f g) hs.le).trans
          (Real.rpow_add_le_add_rpow (apply_nonneg _ _) (apply_nonneg _ _) hs.le hs1)
      neg' := fun f => by simp
      map_one' := by simp
      map_mul' := fun f g => by
        simp only [map_mul]
        exact Real.mul_rpow (apply_nonneg _ _) (apply_nonneg _ _) }
  le_one f := Real.rpow_le_one (apply_nonneg _ _) (w.le_one f) hs.le
  lt_one f hf := Real.rpow_lt_one (apply_nonneg _ _) (w.lt_one f hf) hs

end BethPoint

namespace LinkFrame

variable {k : Type u} [Field k]

/-- A cube frame `A_S` of the link frame `A` for the finite set `S` of patching variables (Definition 11.1.7).

* The variety is `X × 𝔸^S`: the projection `pr` and the coordinates `t_v` give an isomorphism with `𝔸(S; X)` over `X`.
* The boundary is the pullback `π 𝒪` of the boundary of `A`.
* The torus is `T × 𝔾_m^S`, with `K_ℓ` in the weight `(ℓ, 0)` and `t_v` of weight `e_v`.
* The chain is the chain `c` of `A`, extended by fixing the `t_v`, followed by the translations `t_v ↦ t_v + T` of radius `e^(-N_v)`. -/
structure CubeFrame (A : LinkFrame.{u} k) (S : Finset Patching.Var) where
  /-- The link frame `A_S`. -/
  frame : LinkFrame.{u} k
  /-- The projection `X × 𝔸^S ⟶ X`. -/
  proj : frame.X ⟶ A.X
  /-- The coordinates `t_v`. -/
  coord : S → Γ(frame.X, ⊤)
  isIso_homOfVector : IsIso (AffineSpace.homOfVector proj fun v : ULift.{u} S => coord v.down)
  proj_toBase : proj ≫ A.toBase = frame.toBase
  stalkIdeal_boundary : ∀ z : frame.X, stalkIdeal frame.boundary z = pullbackIdealAt proj A.boundary z
  /-- The map `K → K'` of function fields. -/
  ι : A.X.functionField →+* frame.X.functionField
  ι_comp_algebraMap : ∀ z : frame.X,
    ι.comp (algebraMap (A.X.presheaf.stalk (proj z)) A.X.functionField) =
      (algebraMap (frame.X.presheaf.stalk z) frame.X.functionField).comp (proj.stalkMap z).hom
  /-- The identification of the characters of `T × 𝔾_m^S` with `ℤ^r × ℤ^S`. -/
  weightEquiv : (Fin frame.rank → ℤ) ≃+ (Fin A.rank → ℤ) × (S → ℤ)
  map_mem_weight : ∀ ℓ g, g ∈ A.weight ℓ → ι g ∈ frame.weight (weightEquiv.symm (ℓ, 0))
  coord_mem_weight : ∀ v : S, (frame.X.presheaf.germ ⊤ (genericPoint frame.X) trivial (coord v) :
    frame.X.functionField) ∈ frame.weight (weightEquiv.symm (0, Pi.single v 1))
  chainLength_eq : frame.chainLength = A.chainLength + S.card
  /-- The order of the translations in the chain. -/
  order : S ≃ Fin S.card
  flow_map : ∀ i g, frame.flow (Fin.cast chainLength_eq.symm (Fin.castAdd S.card i)) (ι g) =
    PowerSeries.map ι (A.flow i g)
  flow_coord : ∀ i (v : S), frame.flow (Fin.cast chainLength_eq.symm (Fin.castAdd S.card i))
    (frame.X.presheaf.germ ⊤ (genericPoint frame.X) trivial (coord v)) =
      C (frame.X.presheaf.germ ⊤ (genericPoint frame.X) trivial (coord v) : frame.X.functionField)
  radius_eq : ∀ i, frame.radius (Fin.cast chainLength_eq.symm (Fin.castAdd S.card i)) = A.radius i
  translation_map : ∀ (v : S) g,
    frame.flow (Fin.cast chainLength_eq.symm (Fin.natAdd A.chainLength (order v))) (ι g) = C (ι g)
  translation_coord : ∀ v u : S,
    frame.flow (Fin.cast chainLength_eq.symm (Fin.natAdd A.chainLength (order v)))
      (frame.X.presheaf.germ ⊤ (genericPoint frame.X) trivial (coord u)) =
        C (frame.X.presheaf.germ ⊤ (genericPoint frame.X) trivial (coord u) :
          frame.X.functionField) + if u = v then PowerSeries.X else 0
  translation_radius : ∀ v : S,
    frame.radius (Fin.cast chainLength_eq.symm (Fin.natAdd A.chainLength (order v))) =
      Real.exp (-(v : Patching.Var).bound)

namespace CubeFrame

variable {A : LinkFrame.{u} k} {S : Finset Patching.Var}

/-- The absolute value `|t_v|_z` of the coordinate `t_v` at a point `z` of the link of `A_S`. -/
noncomputable def coordNorm (C : A.CubeFrame S) (v : S) (z : C.frame.Link) : ℝ :=
  z.seminorm (C.frame.X.presheaf.germ ⊤ z.centre trivial (C.coord v))

/-- The function `ℓ_v(z) = log |t_v|_z` on the link of `A_S` (Definition 11.1.7). -/
noncomputable def logCoord (C : A.CubeFrame S) (v : S) (z : C.frame.Link) : ℝ :=
  Real.log (C.coordNorm v z)

/-- The link set `L_S` of `A_S`: the points `z` with `|t_v|_z ≥ e^(-N_v)` for every `v ∈ S` (Definition 11.1.7). -/
def cubeLink (C : A.CubeFrame S) : Set C.frame.Link :=
  {z | ∀ v : S, Real.exp (-(v : Patching.Var).bound) ≤ C.coordNorm v z}

/-- The cube frame `C'` for `S'` maps to the cube frame `C` for `S ⊆ S'` by `q`: `q` commutes with the projections to `X` and pulls back each coordinate `t_v`, `v ∈ S`, of `C` to the coordinate `t_v` of `C'`. -/
def Restricts {S' : Finset Patching.Var} (C' : A.CubeFrame S') (C : A.CubeFrame S)
    (q : C'.frame.X ⟶ C.frame.X) : Prop :=
  ∃ h : S ⊆ S', q ≫ C.proj = C'.proj ∧ ∀ v : S, q.appTop (C.coord v) = C'.coord ⟨v, h v.2⟩

/-- The boundary `π_S = π ∏_{v ∈ S} t_v` of `X_S` against which control on the cube frame is measured (Section 11.3). -/
noncomputable def cubeBoundary (C : A.CubeFrame S) : C.frame.X.IdealSheafData :=
  C.frame.boundary * Scheme.IdealSheafData.ofIdealTop (Ideal.span {∏ v, C.coord v})

/-- The number `c(z) = -∑_{v ∈ S} log |t_v|_z` at a point `z` of the link of `A_S` (Section 11.3). -/
noncomputable def shift (C : A.CubeFrame S) (z : C.frame.Link) : ℝ :=
  -∑ v, C.logCoord v z

/-- `c(z) ≥ 0`, since `|t_v|_z ≤ 1`. -/
theorem shift_nonneg (C : A.CubeFrame S) (z : C.frame.Link) : 0 ≤ C.shift z :=
  neg_nonneg.2 (Finset.sum_nonpos fun _ _ => Real.log_nonpos (apply_nonneg _ _) (z.le_one _))

/-- The rescaled point `ẑ` of `X_S^beth`, with `|f|_ẑ = |f|_z^(1/(1 + c(z)))` (Section 11.3). -/
noncomputable def rescale (C : A.CubeFrame S) (z : C.frame.Link) : BethPoint C.frame.X :=
  z.toBethPoint.rpow (1 / (1 + C.shift z)) (by have := C.shift_nonneg z; positivity)
    ((div_le_one (by linarith [C.shift_nonneg z])).2 (by linarith [C.shift_nonneg z]))

/-- `I ▷_z J` on the cube frame `A_S` (the convention of Section 11.3): `I ▷_ẑ J` for the pair `(X_S, π_S)`, in the sense of Definition 9.2.3. -/
def ControlsAt (p : ℕ) (C : A.CubeFrame S) (I J : C.frame.X.IdealSheafData) (z : C.frame.Link) :
    Prop :=
  Singularity.ControlsAt p C.cubeBoundary I J (C.rescale z)

/-- `I` is good at `z` on the cube frame `A_S` (the convention of Section 11.3): `I ▷_z 𝒪`. -/
def IsGoodAt (p : ℕ) (C : A.CubeFrame S) (I : C.frame.X.IdealSheafData) (z : C.frame.Link) : Prop :=
  C.ControlsAt p I ⊤ z

end CubeFrame

end LinkFrame

section Substitution

variable {K : Type*} [CommRing K]

/-- The coefficient of `T_1^(e_1) ⋯ T_q^(e_q)` in the composite `θ_q (⋯ θ_1 (g))` of the maps `θ_l : K → K⟦T_l⟧`, where `θ_1` is applied first. -/
noncomputable def flowCoeff {q : ℕ} (θ : Fin q → (K →+* K⟦X⟧)) (e : Fin q → ℕ) (g : K) : K :=
  (List.finRange q).foldl (fun F l => fun g => coeff (e l) (θ l (F g))) id g

/-- The partial sum `∑_{e < M} flowCoeff θ e g ∏ b_l^(e_l)` of the substitution `T_l ↦ b_l` in the composite of the `θ_l`. -/
noncomputable def flowSubst {q : ℕ} (θ : Fin q → (K →+* K⟦X⟧)) (b : Fin q → K) (M : ℕ) (g : K) : K :=
  ∑ e : Fin q → Fin M, flowCoeff θ (fun l => e l) g * ∏ l, b l ^ (e l : ℕ)

/-- The element `r` of the local ring `R ⊆ K` approximates modulo `m^N` the substitution `T_l ↦ b_l` of `g` in the composite of the `θ_l`: for all large `M` the partial sum `flowSubst θ b M g` is the image of an element of `R` congruent to `r` modulo `m^N`. -/
def IsSubstApprox {R : Type*} [CommRing R] [IsLocalRing R] (φ : R →+* K) {q : ℕ}
    (θ : Fin q → (K →+* K⟦X⟧)) (b : Fin q → R) (g r : R) (N : ℕ) : Prop :=
  ∃ M₀, ∀ M, M₀ ≤ M → ∃ r' : R, φ r' = flowSubst θ (φ ∘ b) M (φ g) ∧ r' - r ∈ maximalIdeal R ^ N

end Substitution

namespace LinkFrame

variable {k : Type u} [Field k]

namespace CubeFrame

variable {A : LinkFrame.{u} k} {S : Finset Patching.Var}

/-- The stable chart relation `ρ(Ξ, W; z)` for ideal sheaves `Ξ` and `W` on `X_S` and a point `z` of the link of the cube frame `A_S` (Definition 11.1.8). Let `R` be the local ring of `X_S` at the centre of `z`. The ideal `Ξ` is good at `z` on the cube, and there are flows `θ_{i_1}, …, θ_{i_q}` of the chain of `A_S` and elements `b_l` of the maximal ideal of `R` with `|b_l|_z < Λ_{i_l}` such that the composite of the flows maps `R` into `R⟦ε_1, …, ε_q⟧` and `W R̂` is the ideal generated by the substitutions `ε_l ↦ b_l` of the germs of `Ξ`. The substitution is taken in the completion of `R` and compared modulo every power of the maximal ideal (see the module docstring). -/
def StableChartRel (p : ℕ) (C : A.CubeFrame S) (Ξ W : C.frame.X.IdealSheafData)
    (z : C.frame.Link) : Prop :=
  C.IsGoodAt p Ξ z ∧
    ∃ (q : ℕ) (i : Fin q → Fin C.frame.chainLength) (b : Fin q → C.frame.X.presheaf.stalk z.centre),
      (∀ l, b l ∈ maximalIdeal _) ∧ (∀ l, z.seminorm (b l) < C.frame.radius (i l)) ∧
      (∀ (g : C.frame.X.presheaf.stalk z.centre) e, flowCoeff (fun l => C.frame.flow (i l)) e
          (algebraMap _ C.frame.X.functionField g) ∈
        (algebraMap (C.frame.X.presheaf.stalk z.centre) C.frame.X.functionField).range) ∧
      ∀ N, stalkIdeal W z.centre ⊔ maximalIdeal _ ^ N =
        Ideal.span {r | ∃ g ∈ stalkIdeal Ξ z.centre, IsSubstApprox
          (algebraMap _ C.frame.X.functionField) (fun l => C.frame.flow (i l)) b g r N} ⊔
          maximalIdeal _ ^ N

end CubeFrame

end LinkFrame

end Singularity
