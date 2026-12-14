/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ChainConditionsRound
import Singularity.Frames.CodimWitnessMap
import Singularity.Frames.FlowDivisibility
import Singularity.Flows.Proof.Action.TaylorArc

/-!
# Ball tubes over a link frame

This file is part of item PC.9, step 3, of the route for Statement P on issue #1432. A ball tube `C` over the frame `A` (`Singularity.LinkFrame.BallTube`) is a frame over `A` with new coordinates `t_0, ..., t_q` of new torus characters, whose chain is the chain of `A`, then the translations `t_w ↦ t_w + T` of the cube, then a ball of amount `T = t_(iT)` along a `p`-basis `x` of the function field of `A`. The ball moves `x_j` by `x_j ↦ x_j + T X` or by `x_j ↦ x_j (1 + T X)` (`Singularity.LinkFrame.pBasisBall`).

## Main results

* `Singularity.LinkFrame.BallTube.torus_comp`: the torus expansion of `C` on the function field of `A` is that of `A`, with the variables renamed.
* `Singularity.LinkFrame.BallTube.ball_comp`: on the function field of `A`, the ball of `C` is the ball of amount `1` of `A`, rescaled by `T`.
-/

open AlgebraicGeometry

universe u

namespace Singularity

namespace LinkFrame

section PBasisBall

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] {σ : Type*} [Fintype σ]
  [DecidableEq σ] {x : σ → K} (hx : IsRingPBasis p x)

/-- The ball flow of amount `T` along the member `x_j` of the `p`-basis `x`: the log translation `x_j ↦ x_j (1 + T X)` if `b` holds, and the translation `x_j ↦ x_j + T X` otherwise. -/
noncomputable def pBasisBall (T : K) (b : Bool) (j : σ) : K →+* PowerSeries K :=
  if b then logFlow hx T j else translationFlow hx T j

theorem constantCoeff_pBasisBall (T : K) (b : Bool) (j : σ) (f : K) :
    PowerSeries.constantCoeff (pBasisBall hx T b j f) = f := by
  cases b
  · exact constantCoeff_translationFlow hx T j f
  · exact constantCoeff_logFlow hx T j f

theorem pBasisBall_coord_self (T : K) (b : Bool) (j : σ) :
    pBasisBall hx T b j (x j) = if b then PowerSeries.C (x j) * (1 + PowerSeries.C T * PowerSeries.X)
      else PowerSeries.C (x j) + PowerSeries.C T * PowerSeries.X := by
  cases b
  · exact translationFlow_coord_self hx T j
  · exact logFlow_coord_self hx T j

theorem pBasisBall_coord_of_ne (T : K) (b : Bool) {i j : σ} (hij : i ≠ j) :
    pBasisBall hx T b j (x i) = PowerSeries.C (x i) := by
  cases b
  · exact translationFlow_coord_of_ne hx T hij
  · exact logFlow_coord_of_ne hx T hij

/-- A check of the definition: the ball for `b = false` is the translation. -/
example (T : K) (j : σ) : pBasisBall hx T false j = translationFlow hx T j := rfl

end PBasisBall

/-- `rescale a (C c) = C c`. -/
private theorem rescale_C {R : Type*} [CommRing R] (a c : R) :
    PowerSeries.rescale a (PowerSeries.C c) = PowerSeries.C c := by
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  split_ifs with h <;> simp [h]

namespace BallTube

variable {a q r c : ℕ} (hlen : c = a + (q + 1) + r)

/-- The index of the flow `i` of the old chain in the chain `old ++ cube ++ ball`. -/
def oldIdx (i : Fin a) : Fin c := Fin.cast hlen.symm (Fin.castAdd r (Fin.castAdd (q + 1) i))

/-- The index of the translation of the cube coordinate `t_w` in the chain `old ++ cube ++ ball`. -/
def cubeIdx (w : Fin (q + 1)) : Fin c := Fin.cast hlen.symm (Fin.castAdd r (Fin.natAdd a w))

/-- The index of the ball flow along `x_j` in the chain `old ++ cube ++ ball`. -/
def ballIdx (j : Fin r) : Fin c := Fin.cast hlen.symm (Fin.natAdd (a + (q + 1)) j)

/-- A check of the definitions: with one old flow and one cube translation, the second ball flow has index `3`. -/
example : (ballIdx (a := 1) (q := 0) (r := 2) (c := 4) rfl 1 : ℕ) = 3 := rfl

/-- **The log form of `locA` from the old form.** If every germ at `b` is a sum `∑_c g_c^p y^c` over the exponents `c < p`, then it is a sum `∑_e g_e^p y^(e.1) μ_e` with Laurent monomials `μ_e` in the log coordinates, taking `e = (c, 0)` and `μ_e = 1`. -/
theorem logLocA_of_locA {X : Scheme.{u}} [IsIntegral X] {p n : ℕ} {x : Fin n → X.functionField}
    (isLog : Fin n → Bool) {b : X}
    (h : ∃ y : Fin n → X.presheaf.stalk b, (∀ j, algebraMap _ _ (y j) = x j) ∧
      ∀ f, ∃ g : (Fin n → Fin p) → X.presheaf.stalk b,
        f = ∑ c, g c ^ p * taylorMonomial y (fun l => (c l : ℕ))) :
    ∃ y : Fin n → X.presheaf.stalk b, (∀ j, algebraMap _ _ (y j) = x j) ∧
      ∀ f, ∃ (s : Finset ((Fin n → Fin p) × (Fin n → ℤ)))
        (g μ : (Fin n → Fin p) × (Fin n → ℤ) → X.presheaf.stalk b),
        (∀ e ∈ s, (∀ j, isLog j = false → e.2 j = 0) ∧ algebraMap _ _ (μ e) = ∏ j, x j ^ e.2 j) ∧
          f = ∑ e ∈ s, g e ^ p * taylorMonomial y (fun l => (e.1 l : ℕ)) * μ e := by
  obtain ⟨y, hy, hloc⟩ := h
  refine ⟨y, hy, fun f => ?_⟩
  obtain ⟨g, hg⟩ := hloc f
  refine ⟨Finset.univ ×ˢ {0}, fun e => g e.1, fun _ => 1, fun e he => ?_, ?_⟩
  · have h2 : e.2 = 0 := Finset.mem_singleton.1 (Finset.mem_product.1 he).2
    exact ⟨fun j _ => by rw [h2, Pi.zero_apply], by simp [h2]⟩
  · rw [Finset.sum_product]
    simpa only [Finset.sum_singleton, mul_one] using hg

end BallTube

variable {k : Type u} [Field k]

open BallTube in
/-- A ball tube `C` over the frame `A`: a map `C → A` with a map `ι` of function fields extending it, new coordinates `t_0, ..., t_q` regular boundary monomials of new torus characters (`eT`), the torus of `A` along `eA`, and the chain of `C` the chain of `A`, the translations `t_w ↦ t_w + T` of the cube, and the ball of amount `T = t_(iT)` along the `p`-basis `xA` of the function field of `A`, extended to the `p`-basis `(t, ι xA)` of the function field of `C`. The boundary of `C` is the pullback of that of `A`. -/
structure BallTube (A C : LinkFrame.{u} k) (p : ℕ) [Fact p.Prime] [CharP A.X.functionField p]
    [CharP C.X.functionField p] where
  base : C.X ⟶ A.X
  ι : A.X.functionField →+* C.X.functionField
  hι : ∀ z, ι.comp (algebraMap (A.X.presheaf.stalk (base z)) _) =
    (algebraMap (C.X.presheaf.stalk z) _).comp (base.stalkMap z).hom
  q : ℕ
  t : Fin (q + 1) → C.X.functionField
  iT : Fin (q + 1)
  t_regular : ∀ z w, C.IsRegularRatAt z (t w)
  t_monomial : ∀ z (g : C.X.presheaf.stalk z) w, algebraMap _ _ g = t w → C.IsBoundaryMonomialAt z g
  eA : Fin A.rank ↪ Fin C.rank
  eT : Fin (q + 1) ↪ Fin C.rank
  hdisj : Disjoint (Set.range eA) (Set.range eT)
  weight_old : ∀ ℓ f, f ∈ A.weight ℓ → ι f ∈ C.weight (Function.extend eA ℓ 0)
  weight_t : ∀ w, t w ∈ C.weight (Pi.single (eT w) 1)
  r : ℕ
  hlen : C.chainLength = A.chainLength + (q + 1) + r
  flow_old : ∀ i g, C.flow (oldIdx hlen i) (ι g) = PowerSeries.map ι (A.flow i g)
  flow_old_t : ∀ i w, C.flow (oldIdx hlen i) (t w) = PowerSeries.C (t w)
  radius_old : ∀ i, C.radius (oldIdx hlen i) = A.radius i
  cube_old : ∀ w g, C.flow (cubeIdx hlen w) (ι g) = PowerSeries.C (ι g)
  cube_t : ∀ w w', w ≠ w' → C.flow (cubeIdx hlen w) (t w') = PowerSeries.C (t w')
  cube_self : ∀ w, C.flow (cubeIdx hlen w) (t w) = PowerSeries.C (t w) + PowerSeries.X
  cube_level : ∀ w, 1 ≤ C.level (cubeIdx hlen w)
  xA : Fin r → A.X.functionField
  hxA : IsRingPBasis p xA
  hxC : IsRingPBasis p (Sum.elim t (ι ∘ xA))
  isLog : Fin r → Bool
  locA : ∀ z, ∃ y : Fin r → A.X.presheaf.stalk (base z), (∀ j, algebraMap _ _ (y j) = xA j) ∧
    ∀ f, ∃ (s : Finset ((Fin r → Fin p) × (Fin r → ℤ)))
      (g μ : (Fin r → Fin p) × (Fin r → ℤ) → A.X.presheaf.stalk (base z)),
      (∀ e ∈ s, (∀ j, isLog j = false → e.2 j = 0) ∧ algebraMap _ _ (μ e) = ∏ j, xA j ^ e.2 j) ∧
        f = ∑ e ∈ s, g e ^ p * taylorMonomial y (fun l => (e.1 l : ℕ)) * μ e
  ball : ∀ j, C.flow (ballIdx hlen j) = pBasisBall hxC (t iT) (isLog j) (Sum.inr j)
  ball_log : ∀ j, isLog j → ∀ z (y : A.X.presheaf.stalk (base z)), algebraMap _ _ y = xA j →
    A.IsBoundaryMonomialAt (base z) y
  ball_boundary : ∀ z j (a : A.X.presheaf.stalk (base z)),
    stalkIdeal A.boundary (base z) = Ideal.span {a} →
      CoeffsIn (Ideal.span {a}) (pBasisBall hxA 1 (isLog j) j (algebraMap _ _ a))
  radius_ball : ∀ j, C.radius (ballIdx hlen j) = 1
  boundary : ∀ z, stalkIdeal C.boundary z = (stalkIdeal A.boundary (base z)).map (base.stalkMap z).hom
  monomial : ∀ z n, A.IsBoundaryMonomialAt (base z) n → C.IsBoundaryMonomialAt z ((base.stalkMap z).hom n)
  trdeg : (@Algebra.trdeg k C.X.functionField _ _ C.algebraFunctionField).toNat =
    (@Algebra.trdeg k A.X.functionField _ _ A.algebraFunctionField).toNat + (q + 1)

namespace BallTube

variable {A C : LinkFrame.{u} k} {p : ℕ} [Fact p.Prime] [CharP A.X.functionField p]
  [CharP C.X.functionField p] (Tb : A.BallTube C p)

/-- The ball of amount `1` of `A` along `x_j`. -/
noncomputable def baseBall (j : Fin Tb.r) : A.X.functionField →+* PowerSeries A.X.functionField :=
  pBasisBall Tb.hxA 1 (Tb.isLog j) j

/-- A germ at `z` of the coordinate `t_w`. -/
noncomputable def tGerm (z : C.X) (w : Fin (Tb.q + 1)) : C.X.presheaf.stalk z :=
  (Tb.t_regular z w).choose

/-- A germ at `z` of the amount `T = t_(iT)` of the ball. -/
noncomputable def TGerm (z : C.X) : C.X.presheaf.stalk z := Tb.tGerm z Tb.iT

theorem algebraMap_tGerm (z : C.X) (w : Fin (Tb.q + 1)) :
    algebraMap _ C.X.functionField (Tb.tGerm z w) = Tb.t w :=
  (Tb.t_regular z w).choose_spec

/-- A check of the definitions: the germ `TGerm` is a germ of the amount `T`. -/
example (z : C.X) : algebraMap _ C.X.functionField (Tb.TGerm z) = Tb.t Tb.iT :=
  Tb.algebraMap_tGerm z Tb.iT

/-- A check of the definitions: the base ball has constant term the identity. -/
example (j : Fin Tb.r) (f : A.X.functionField) :
    PowerSeries.constantCoeff (Tb.baseBall j f) = f :=
  constantCoeff_pBasisBall _ _ _ _ f

/-- **TOR on the old field**: the torus expansion of `ι(f)` is that of `f`, renamed along `eA`. -/
theorem torus_comp {τA : A.X.functionField →+* MvPowerSeries (Fin A.rank) A.X.functionField}
    {τC : C.X.functionField →+* MvPowerSeries (Fin C.rank) C.X.functionField}
    (hτA : A.IsTorusExpansion τA) (hτC : C.IsTorusExpansion τC) (f : A.X.functionField) :
    τC (Tb.ι f) = MvPowerSeries.rename Tb.eA (MvPowerSeries.map Tb.ι (τA f)) :=
  torus_rename_of_weight Tb.ι Tb.eA Tb.weight_old hτA hτC f

/-- **The ball on the old field** is the ball of amount `1` of `A`, rescaled by `T`. -/
theorem ball_comp (j : Fin Tb.r) :
    (C.flow (ballIdx Tb.hlen j)).comp Tb.ι =
      (PowerSeries.rescale (Tb.t Tb.iT)).comp ((PowerSeries.map Tb.ι).comp (Tb.baseBall j)) := by
  refine Tb.hxA.ringHom_powerSeries_ext (fun g => ?_) fun i => ?_
  · rw [RingHom.comp_apply, Tb.ball, constantCoeff_pBasisBall, RingHom.comp_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero, one_mul,
      RingHom.comp_apply, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      baseBall, constantCoeff_pBasisBall]
  · rw [RingHom.comp_apply, Tb.ball, RingHom.comp_apply, RingHom.comp_apply, baseBall]
    show pBasisBall Tb.hxC _ _ _ (Sum.elim Tb.t (Tb.ι ∘ Tb.xA) (Sum.inr i)) = _
    by_cases hij : i = j
    · subst j
      rw [pBasisBall_coord_self Tb.hxC, pBasisBall_coord_self Tb.hxA]
      cases Tb.isLog i <;> simp [rescale_C, PowerSeries.rescale_X]
    · rw [pBasisBall_coord_of_ne Tb.hxC _ _ (i := Sum.inr i) (j := Sum.inr j)
          fun h => hij (Sum.inr_injective h), pBasisBall_coord_of_ne Tb.hxA _ _ hij]
      simp [rescale_C]

end BallTube

end LinkFrame

end Singularity
