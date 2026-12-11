/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.Configuration
import Singularity.Charts.Proof.CorankZeroStable
import Singularity.Charts.Proof.RescaledIntegral
import Singularity.Charts.Proof.Visibility
import Singularity.Charts.ModelLarge
import Singularity.Charts.ToricRefinement
import Singularity.Valuation.HahnAlgClosed.Basic

/-!
# The corank zero case

The proof of Statement C (Volume 10, Chapter 21) runs by strong induction on the corank of a configuration (`Charts.ConclusionsUpToCorank`). This file proves its base, corank `0` (item SC8d of the plan of #1435), for configurations whose allowed automorphisms are the isometric automorphisms fixing the ground field (`Charts.groundFixingFlows`) and whose formal flows have polynomial models (hypothesis (H5''), item SC7b). Two steps of Section 21.3 enter as the named hypotheses `Charts.RescaledBaseCase` and `Charts.CorankZeroTight`. The first is proved for every ground field in `Singularity.Charts.Proof.RescaledBaseCase` (`Charts.rescaledBaseCase`), the second in `Singularity.Charts.Proof.CorankZeroTight` (`Charts.corankZeroTight`), and `Charts.polynomialConclusionsUpToCorank_zero` there is the corank `0` case with no remaining hypothesis.

**Polynomial models.** The base fails for arbitrary formal flows (#1435, comment 7602671171). On `K = k(x, y)` with `|x| < 1` and `y` a transcendental constant, the formal flow `f ↦ f(x, y + Σ_i x^(-⌊p^i/(p+1)⌋) X^(p^i))`, with law `s + t` and a cap strictly between `|x|^(1/(p+1))` and `1`, has radius `|x|^(1/(p+1))`, is not tight there, and its configuration has no conclusion. A coordinate translation has polynomial images on the chart coordinates, which this flow does not. So the base is stated for configurations with polynomial models (`Charts.FormalFlow.HasPolynomialModel`, `Charts.Configuration.HasPolynomialModels`): `K = k(t, θ)` with `θ` a unit-derivative root of a monic polynomial over `k[t]`, separable over `k(t)`, and each `α(t_i)` a polynomial in `X` over the local ring of `k[t, θ]`. The conclusion is `Charts.PolynomialConclusionsUpToCorank`, the restriction of `Charts.ConclusionsUpToCorank` to such configurations.

**The construction.** Let `X` be a configuration with `cork(K(a)) = 0`. Take one Gauss variable `u_l` over `K(a)` for each formal flow `α_l`, of radius `c_l = r(α_l)`. Then clause (3)(a) holds: `c_b < γ s` whenever `α_l` is not norm-nonincreasing at `s`, since then `r(α_l) < s` and `γ > 1`. The chart is the one of `Charts.corankZero_model_etale` over `L = K(u)`. Its model is replaced by `k[θ, ξ]`, where `ξ` are the coordinates and `θ` is the primitive element of the étale extension, which has the same local ring (`Charts.IsMonomialChart.withModel`). The flows are extensions of the `g_t` fixing `u` (`Charts.IsGenericFlow.exists_extend_fixing_model`), together with torus flows for the `u_l` (`Charts.exists_isTorusFlow_model`). The base hypothesis gives a first toric refinement, at which the rescaled coefficients of the coordinates and of the new monomials are integral. A second toric refinement makes the chart stable under all the flows (item SC8a, `Charts.IsMonomialChart.exists_isToricRefinement_isStableAt`). Clause (3)(b) at this chart follows by Hensel lifting (item SC8b, `Charts.IsToricRefinement.rescaled_integral_of_adjoin_roots`). Clause (3)(c) follows from tightness (item SC8c, `Charts.visible_of_isTightAt`).

**The two hypotheses.** Both are stated for configurations with polynomial models. `Charts.CorankZeroTight` is the claim of Section 21.3, Part 2 that, in corank `0`, a formal flow whose radius is below its cap is tight at its radius (item SC5b). `Charts.RescaledBaseCase` is the base integrality: at a chart of the shape above, some toric refinement makes the rescaled coefficients `u_l^e coeff_e(α'_l(ξ_i))` and `u_l^e coeff_e(α'_l(z'_j)) / z'_j` integral, where `α'_l` is the extension of `α_l` fixing `u` (item SC4). SC8b reduces the integrality of every element of the local ring to these finitely many generators, so this is all that is left of clause (3)(b).

## Main definitions and results

* `Charts.IsAffineModelIn.of_localRing_eq`, `Charts.IsMonomialChart.withModel`: a chart keeps its properties when its model is replaced by an affine model with the same local ring.
* `Charts.FormalFlow.IsPolynomialModel`, `Charts.FormalFlow.HasPolynomialModel`, `Charts.Configuration.HasPolynomialModels`: hypothesis (H5''), polynomial models of the formal flows.
* `Charts.PolynomialConclusionsUpToCorank`, `Charts.ConclusionsUpToCorank.polynomial`: conclusions up to a corank for configurations with polynomial models.
* `Charts.CorankZeroTight`: tightness of the formal flows in corank `0` (proved as `Charts.corankZeroTight`).
* `Charts.RescaledBaseCase`: integrality of the rescaled coefficients of the chart generators in corank `0` (proved as `Charts.rescaledBaseCase`).
* `Charts.conclusionsUpToCorank_zero`: under these two hypotheses, every configuration of corank `0` with ground-fixing flows and polynomial models has a conclusion.

## The choices

The plan states the theorem for all configurations; by the example above it must be restricted, and (H5'') is a separate hypothesis rather than a field of `Charts.Configuration.IsConfiguration`, so that items SC7, SC9 and SC10a are unchanged. The plan states the theorem for a general class `G`. It is stated here for `G = groundFixingFlows k`: item SC8a needs the flows to fix the ground field, and item SC21 uses only this class. The model of the chart of `Charts.corankZero_model_etale` is replaced by `k[θ, ξ]`, because item SC8b asks for a model generated over `k` by coordinates and unit-derivative roots. `Charts.RescaledBaseCase` allows a toric refinement and asks only for the generators, which is weaker than integrality at the chart of `Charts.corankZero_model_etale` itself.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

noncomputable section

variable {k : Type u} [Field k]

section Model

variable {κ : Type u} [Field κ] [Algebra k κ]

/-- A finitely generated `k`-subalgebra `A` with the same local ring as an affine model `B` of `L` is an affine model of `L`. -/
theorem IsAffineModelIn.of_localRing_eq {L : IntermediateField k (HahnSeries ℝ κ)}
    {A B : Subalgebra k (HahnSeries ℝ κ)} (hB : IsAffineModelIn L B) (hA : A.FG)
    (hR : localRing A = localRing B) : IsAffineModelIn L A := by
  have hAR : ∀ a ∈ A, a ∈ localRing B := fun a ha => hR ▸ mem_localRing_of_mem ha
  refine ⟨hA, fun a ha => hB.localRing_subset (hAR a ha), fun f hf => ?_,
    fun a ha => absVal_le_one_of_mem_localRing hB.2.2.2 (hAR a ha)⟩
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hB.2.2.1 f hf
  obtain ⟨a₁, ha₁, s₁, hs₁, hs₁1, rfl⟩ : a ∈ localRing A := hR ▸ mem_localRing_of_mem ha
  obtain ⟨b₁, hb₁, s₂, hs₂, hs₂1, rfl⟩ : b ∈ localRing A := hR ▸ mem_localRing_of_mem hb
  have hs₁0 : s₁ ≠ 0 := fun h => by simp [h] at hs₁1
  have hb₁0 : b₁ ≠ 0 := (div_ne_zero_iff.1 hb0).1
  exact ⟨a₁ * s₂, A.mul_mem ha₁ hs₂, s₁ * b₁, A.mul_mem hs₁ hb₁, mul_ne_zero hs₁0 hb₁0,
    div_div_div_eq _ _ _ _⟩

/-- Replacing the model of a monomial chart by another affine model with the same local ring gives a monomial chart. -/
theorem IsMonomialChart.withModel {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
    (hC : IsMonomialChart L C) {A : Subalgebra k (HahnSeries ℝ κ)} (hA : IsAffineModelIn L A)
    (hR : localRing A = C.ring) : IsMonomialChart L { C with model := A } := by
  have e : ({ C with model := A } : Chart k κ).ring = C.ring := hR
  exact
    { model := hA
      z_mem := by rw [e]; exact hC.z_mem
      y_mem := by rw [e]; exact hC.y_mem
      w_mem := by rw [e]; exact hC.w_mem
      z_ne_zero := hC.z_ne_zero
      absVal_z_lt_one := hC.absVal_z_lt_one
      absVal_y_lt_one := hC.absVal_y_lt_one
      maximalIdeal := by rw [e]; exact hC.maximalIdeal
      residue_algebraicIndependent := hC.residue_algebraicIndependent
      residue_isSeparable := by rw [e]; exact hC.residue_isSeparable
      card_eq_trdeg := hC.card_eq_trdeg
      order_linearIndependent := hC.order_linearIndependent
      r_eq := hC.r_eq
      s_eq := hC.s_eq }

end Model

/-! ### Polynomial models -/

/-- **Polynomial model** (hypothesis (H5''), item SC7b). `(t, θ, P)`, with `t_1, …, t_D, θ ∈ Ω` and `P ∈ k[T_1, …, T_D][Y]`, is a polynomial model of the formal flow `α` of `L` if
* `P` is monic, `L = k(t, θ)`, and every element of `L` is separable over `k(t)`;
* `|t_i| ≤ 1`, `|θ| ≤ 1`, `P(t, θ) = 0` and `|∂_Y P(t, θ)| = 1`;
* each `α(t_i)` is a polynomial in `X` whose coefficients lie in the local ring of `k[t, θ]` at its centre. -/
def FormalFlow.IsPolynomialModel {κ : Type u} [Field κ] [Algebra k κ]
    {L : IntermediateField k (HahnSeries ℝ κ)} (F : FormalFlow L) {D : ℕ}
    (t : Fin D → HahnSeries ℝ κ) (θ : HahnSeries ℝ κ) (P : Polynomial (MvPolynomial (Fin D) k)) :
    Prop :=
  P.Monic ∧ L = IntermediateField.adjoin k (insert θ (Set.range t)) ∧
    (∀ f ∈ L, IsSeparable (IntermediateField.adjoin k (Set.range t)) f) ∧
    (∀ i, absVal (t i) ≤ 1) ∧ absVal θ ≤ 1 ∧
    P.eval₂ (MvPolynomial.aeval t).toRingHom θ = 0 ∧
    absVal (P.derivative.eval₂ (MvPolynomial.aeval t).toRingHom θ) = 1 ∧
    ∀ i, (∀ e, seriesCoeff L F.toAlgHom e (t i) ∈
        localRing (Algebra.adjoin k (insert θ (Set.range t)))) ∧
      ∃ N, ∀ e, N < e → seriesCoeff L F.toAlgHom e (t i) = 0

/-- A formal flow `α` of `L` has a polynomial model (hypothesis (H5''), item SC7b) if some `(t, θ, P)` is a polynomial model of it (`Charts.FormalFlow.IsPolynomialModel`). The coordinate translations of data of Statement C have one (`Charts.Datum.hasPolynomialModels_toConfiguration`). -/
def FormalFlow.HasPolynomialModel {κ : Type u} [Field κ] [Algebra k κ]
    {L : IntermediateField k (HahnSeries ℝ κ)} (F : FormalFlow L) : Prop :=
  ∃ (D : ℕ) (t : Fin D → HahnSeries ℝ κ) (θ : HahnSeries ℝ κ)
    (P : Polynomial (MvPolynomial (Fin D) k)), F.IsPolynomialModel t θ P

/-- A formal flow has a polynomial model exactly when some `(t, θ, P)` is a polynomial model of it. -/
theorem FormalFlow.hasPolynomialModel_iff {κ : Type u} [Field κ] [Algebra k κ]
    {L : IntermediateField k (HahnSeries ℝ κ)} (F : FormalFlow L) :
    F.HasPolynomialModel ↔ ∃ D t θ P, F.IsPolynomialModel (D := D) t θ P :=
  Iff.rfl

/-- Every formal flow of the configuration `X` has a polynomial model (hypothesis (H5'')). -/
def Configuration.HasPolynomialModels {κ : Type u} [Field κ] [Algebra k κ]
    (X : Configuration k κ) : Prop :=
  ∀ l, (X.α l).HasPolynomialModel

variable (k) in
/-- Every configuration of corank at most `c` with polynomial models (hypothesis (H5''), `Charts.Configuration.HasPolynomialModels`) has a conclusion. This is `Charts.ConclusionsUpToCorank` restricted to configurations with polynomial models. -/
def PolynomialConclusionsUpToCorank (n : ℕ)
    (G : ∀ (κ : Type u) [Field κ] [Algebra k κ], (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop)
    (c : ℕ) : Prop :=
  ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] [Algebra k κ],
    Cardinal.aleph0 < Algebra.trdeg k κ → Cardinal.mk k < Algebra.trdeg k κ →
      ∀ X : Configuration k κ, X.IsConfiguration (G κ) n → X.HasPolynomialModels → X.corank ≤ c →
        ∃ S : X.Conclusion, S.IsConclusion (G κ)

/-- `Charts.ConclusionsUpToCorank` implies its restriction to configurations with polynomial models. -/
theorem ConclusionsUpToCorank.polynomial {n : ℕ}
    {G : ∀ (κ : Type u) [Field κ] [Algebra k κ], (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    {c : ℕ} (h : ConclusionsUpToCorank k n G c) : PolynomialConclusionsUpToCorank k n G c :=
  fun κ _ _ _ h₀ h₁ X hX _ hc => h κ h₀ h₁ X hX hc

variable (k) in
/-- **Tightness in corank `0`** (Section 21.3, Part 2 of Volume 10, proved as `Charts.corankZeroTight`). For every configuration of corank `0` whose formal flows have polynomial models, each formal flow `α_l` either has radius equal to its cap, or is tight at its radius. -/
def CorankZeroTight (n : ℕ)
    (G : ∀ (κ : Type u) [Field κ] [Algebra k κ], (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop) :
    Prop :=
  ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] [Algebra k κ],
    Cardinal.aleph0 < Algebra.trdeg k κ → Cardinal.mk k < Algebra.trdeg k κ →
      ∀ X : Configuration k κ, X.IsConfiguration (G κ) n → X.HasPolynomialModels →
        X.corank = 0 →
        ∀ l, (X.α l).radius = (X.α l).cap ∨
          IsTightAt X.field (X.α l).toAlgHom (X.α l).radius

variable (k) in
/-- **The base integrality in corank `0`** (Section 21.3, Part 2 of Volume 10, proved as `Charts.rescaledBaseCase`). Let `X` be a configuration of corank `0` whose formal flows have polynomial models, `u` a Gauss tuple over `K(a)` with radii the radii of the formal flows, and `α'_l` the extension of `α_l` to `K(u)` fixing `u`. Let `C` be a monomial chart of `K(u)` with `c = 0`, monomial denominators over `A[u]`, adapted to `Ψ` and to `u`, whose model is `k[θ, ξ]` for coordinates `ξ` and an element `θ` that is a root, of unit derivative, of a polynomial with coefficients in `k[ξ]`. These are the properties of the chart of `Charts.corankZero_model_etale`. Then some toric refinement `C'` of `C`, with new monomials `z'_j`, has `u_l^e coeff_e(α'_l(ξ_i)) ∈ O_{C'}` and `u_l^e coeff_e(α'_l(z'_j)) / z'_j ∈ O_{C'}` for all `l`, `e`, `i` and `j`. By item SC8b this gives clause (3)(b) at every further toric refinement. -/
def RescaledBaseCase (n : ℕ)
    (G : ∀ (κ : Type u) [Field κ] [Algebra k κ], (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop) :
    Prop :=
  ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] [Algebra k κ],
    Cardinal.aleph0 < Algebra.trdeg k κ → Cardinal.mk k < Algebra.trdeg k κ →
      ∀ X : Configuration k κ, ∀ hX : X.IsConfiguration (G κ) n, X.HasPolynomialModels →
        X.corank = 0 →
        ∀ (u : Fin X.m → HahnSeries ℝ κ)
          (hu : IsGaussTuple (adjoinTuple X.field X.a) u fun l => (X.α l).radius)
          (C : Chart k κ) (θ : HahnSeries ℝ κ),
          IsMonomialChart (adjoinTuple X.field u) C → C.c = 0 →
          HasMonomialDenominators C
            (Algebra.adjoin k ((X.A : Set (HahnSeries ℝ κ)) ∪ Set.range u)) →
          (∀ ψ ∈ X.Ψ, IsAdapted C ψ) → (∀ l, IsAdapted C (u l)) →
          C.model = Algebra.adjoin k (insert θ (Set.range C.coord)) →
          (∃ P : Polynomial (HahnSeries ℝ κ),
            (∀ i, P.coeff i ∈ Algebra.adjoin k (Set.range C.coord)) ∧ P.eval θ = 0 ∧
              absVal (P.derivative.eval θ) = 1) →
          ∃ (z' : Fin C.r → HahnSeries ℝ κ) (w' : Fin C.s → HahnSeries ℝ κ)
            (M : Matrix (Fin C.r) (Fin C.r) ℕ),
            IsToricRefinement (adjoinTuple X.field u) C z' w' M ∧ ∀ l e,
              (∀ i, u l ^ e * seriesCoeff (adjoinTuple X.field u)
                ((X.α l).extendTuple ((hu.mono (le_adjoinTuple X.field X.a)).algebraicIndependent
                  hX.radius_pos)).toAlgHom e (C.coord i) ∈ (C.refine z' w').ring) ∧
              ∀ j, u l ^ e * seriesCoeff (adjoinTuple X.field u)
                ((X.α l).extendTuple ((hu.mono (le_adjoinTuple X.field X.a)).algebraicIndependent
                  hX.radius_pos)).toAlgHom e (z' j) / z' j ∈ (C.refine z' w').ring

/-- **The corank `0` case** (item SC8d; Section 21.3 of Volume 10). Over a perfect field `k` of characteristic `p`, given the base integrality `Charts.RescaledBaseCase` and tightness in corank `0` `Charts.CorankZeroTight`, every configuration of corank `0` whose allowed automorphisms are the isometric automorphisms fixing `k` and whose formal flows have polynomial models has a conclusion. -/
theorem conclusionsUpToCorank_zero {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p] {n : ℕ}
    (hbase : RescaledBaseCase k n (groundFixingFlows k))
    (htight : CorankZeroTight k n (groundFixingFlows k)) :
    PolynomialConclusionsUpToCorank k n (groundFixingFlows k) 0 := by
  intro κ _ _ _ h0 h1 X hX hpm hX0
  have : PerfectField k := PerfectRing.toPerfectField k p
  have hcork : X.corank = 0 := Nat.le_zero.1 hX0
  have hK0 : Monomialization.corank X.field = 0 := hX.corank_eq ▸ hcork
  have hGiso : ∀ g, groundFixingFlows k κ g → IsIsometric g := fun g hg => hg.1
  have hGtr : ∀ g τ, groundFixingFlows k κ g → IsIsometric τ → FixesGround k τ →
      groundFixingFlows k κ (τ.trans g) := fun g τ hg hτ hτk => groundFixingFlows_trans hg hτ hτk
  have hF : Algebra.trdeg k X.field ≤ Cardinal.aleph0 := (trdeg_lt_aleph0_of_fg hX.fg_field).le
  -- The new variables: one Gauss variable per formal flow, of radius the radius of the flow.
  set c : Fin X.m → ℝ≥0 := fun l => (X.α l).radius with hc_def
  have hc : ∀ l, 0 < c l := hX.radius_pos
  obtain ⟨u, hu⟩ : ∃ u : Fin X.m → HahnSeries ℝ κ, IsGaussTuple (adjoinTuple X.field X.a) u c :=
    let ⟨_, h⟩ := exists_isGaussTuple h0 h1 (trdeg_adjoinTuple_le_aleph0 hF X.a) c hc
    ⟨_, h⟩
  have huK : IsGaussTuple X.field u c := hu.mono (le_adjoinTuple X.field X.a)
  have hind : AlgebraicIndependent X.field u := huK.algebraicIndependent hc
  set L := adjoinTuple X.field u with hL_def
  -- `a` stays a Gauss tuple of radius `1` over `K(u)`.
  have haL : IsGaussTuple L X.a fun _ => 1 := by
    have h := (hX.gauss.sumElim hu).comp Sum.swap_leftInverse.injective
    rw [Sum.elim_swap, Sum.elim_swap] at h
    exact h.of_sumElim
  -- The chart of `corankZero_model_etale`, with the model `k[θ, ξ]`.
  obtain ⟨C, hC, hCA, hCΨ, hCu, hC0, -, -, θ, hθ, -, hcoeff, hder, hR⟩ :=
    corankZero_model_etale hX.fg_field hK0 huK hc (fun l => (X.α l).radius_lt_one.le) hX.model
      X.Ψ fun ψ hψ => ⟨le_adjoinTuple X.field u (hX.Ψ_mem ψ hψ).1, (hX.Ψ_mem ψ hψ).2⟩
  set M₀ := Algebra.adjoin k (insert θ (Set.range C.coord)) with hM₀
  set C₀ : Chart k κ := { C with model := M₀ } with hC₀_def
  have e₀ : C₀.ring = C.ring := hR.symm
  have hM₀fg : M₀.FG := Subalgebra.fg_def.2 ⟨_, (Set.finite_range _).insert θ, rfl⟩
  have hC₀ : IsMonomialChart L C₀ :=
    hC.withModel (hC.model.of_localRing_eq hM₀fg hR.symm) hR.symm
  have hM₀1 : ∀ a ∈ M₀, absVal a ≤ 1 := hC₀.model.2.2.2
  have hden₀ : HasMonomialDenominators C₀
      (Algebra.adjoin k ((X.A : Set (HahnSeries ℝ κ)) ∪ Set.range u)) := by
    unfold HasMonomialDenominators IsMonomial
    rw [e₀]
    exact hCA
  have hadapt₀ : ∀ f, IsAdapted C f → IsAdapted C₀ f := fun f hf => by
    unfold IsAdapted IsMonomial at hf ⊢
    rw [e₀]
    exact hf
  -- The polynomial `P`: the minimal polynomial of `θ` over `k(ξ)`.
  set P := (minpoly (IntermediateField.adjoin k (Set.range C.coord)) θ).map
    (algebraMap (IntermediateField.adjoin k (Set.range C.coord)) (HahnSeries ℝ κ)) with hP_def
  have hPc : ∀ i, P.coeff i ∈ Algebra.adjoin k (Set.range C.coord) := fun i => by
    rw [hP_def, Polynomial.coeff_map]
    exact hcoeff i
  have hPθ : P.eval θ = 0 := by
    rw [hP_def, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  have hP' : absVal (P.derivative.eval θ) = 1 := by
    rw [hP_def, Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hder
  -- The base integrality gives a first toric refinement `C₁`.
  obtain ⟨z', w', M, hT, hbint⟩ := hbase κ h0 h1 X hX hpm hcork u hu C₀ θ hC₀ hC0 hden₀
    (fun ψ hψ => hadapt₀ ψ (hCΨ ψ hψ)) (fun l => hadapt₀ _ (hCu l)) rfl ⟨P, hPc, hPθ, hP'⟩
  set C₁ := C₀.refine z' w' with hC₁_def
  have hC₁ : IsMonomialChart L C₁ := hT.isMonomialChart hC₀
  -- The flows: extensions of the `g_t` fixing `u`, and torus flows for the `u_l`.
  choose g' hg' hg'eq hg'fix using fun t =>
    (hX.flow t).exists_extend_fixing_model (p := p) h0 h1 hF hGiso hGtr hX.gauss hc hu
  choose θb hθb hθtorus _ using fun b =>
    exists_isTorusFlow_model (p := p) (G := groundFixingFlows k κ) h0 h1 hF hGiso hGtr
      groundFixingFlows_refl hX.gauss hc hu b ⟨0, hX.N_pos⟩
  let gg : Fin X.q ⊕ Fin X.m → HahnSeries ℝ κ ≃+* HahnSeries ℝ κ := Sum.elim g' θb
  have hgg : ∀ t, IsGenericFlow (groundFixingFlows k κ) L X.a (gg t) := fun t => by
    cases t with
    | inl t => exact hg' t
    | inr b => exact hθb b
  -- Stability: a second toric refinement `C₂`, by SC8a.
  obtain ⟨z'', w'', M', hT', hst⟩ := hC₁.exists_isToricRefinement_isStableAt hC0 haL gg
    (fun t => (hgg t).1.1) (fun t => (hgg t).1.2) (fun t => (hgg t).2.1) (fun t => (hgg t).2.2)
  set C₂ := C₁.refine z'' w'' with hC₂_def
  have hC₂ : IsMonomialChart L C₂ := hT'.isMonomialChart hC₁
  -- Clause (3b) at `C₂`, by SC8b.
  set α' : Fin X.m → L →ₐ[k] PowerSeries L := fun l => ((X.α l).extendTuple hind).toAlgHom
    with hα'_def
  have hα0 : ∀ l f, PowerSeries.constantCoeff ((α' l).toRingHom f) = f := fun l =>
    ((X.α l).extendTuple hind).constantCoeff_eq
  have hk : ∀ l (c : k), (α' l).toRingHom (algebraMap k L c) =
      PowerSeries.C (algebraMap k L c) := fun l c => by
    change (α' l) (algebraMap k L c) = _
    rw [AlgHom.commutes, PowerSeries.algebraMap_apply]
  have hz'0 : ∀ j, z' j ≠ 0 := hT.ne_zero hC₀.z_ne_zero
  have hS : Algebra.adjoin k ((Set.range C₀.coord ∪ Set.range z') ∪ {θ}) = C₁.model := by
    apply le_antisymm
    · refine Algebra.adjoin_le ?_
      rintro x ((⟨i, rfl⟩ | ⟨j, rfl⟩) | rfl)
      · exact Algebra.subset_adjoin
          (Or.inl (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))
      · exact Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)
      · exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Set.mem_insert _ _)))
    · show Algebra.adjoin k ((M₀ : Set (HahnSeries ℝ κ)) ∪ Set.range z') ≤ _
      refine Algebra.adjoin_le ?_
      rintro x (hx | ⟨j, rfl⟩)
      · refine Algebra.adjoin_le ?_ (show x ∈ M₀ from hx)
        rintro y (rfl | ⟨i, rfl⟩)
        · exact Algebra.subset_adjoin (Or.inr rfl)
        · exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, rfl⟩))
      · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩))
  have hunit : IsUnitIn C₁.ring (P.derivative.eval θ) := by
    have hmem : P.derivative.eval θ ∈ M₀ :=
      eval_mem_of_coeff_mem M₀ (fun i => by
          rw [Polynomial.coeff_derivative]
          exact M₀.mul_mem (Algebra.adjoin_mono (Set.subset_insert _ _) (hPc _))
            (M₀.add_mem (M₀.natCast_mem _) M₀.one_mem))
        (Algebra.subset_adjoin (Set.mem_insert _ _))
    obtain ⟨h1, h2, h3⟩ := (isUnitIn_localRing_iff hM₀1).2 ⟨mem_localRing_of_mem hmem, hP'⟩
    exact ⟨C₀.ring_subset_refine z' w' h1, h2, C₀.ring_subset_refine z' w' h3⟩
  have hint : ∀ l, (∀ f ∈ C₂.ring, ∀ e,
      u l ^ e * seriesCoeff L (α' l).toRingHom e f ∈ C₂.ring) ∧
      ∀ j e, u l ^ e * seriesCoeff L (α' l).toRingHom e (z'' j) / z'' j ∈ C₂.ring := fun l =>
    hT'.rescaled_integral_of_adjoin_roots (L := L) (v := ⟨u l, mem_adjoinTuple X.field u l⟩)
      (hα0 l) (hk l) hC₁.model.2.1 hS
      (by
        rintro x (⟨i, rfl⟩ | ⟨j, rfl⟩) e
        · exact ((hbint l e).1 i)
        · have hzj : z' j ∈ C₁.ring := hC₁.z_mem j
          have h := C₁.ring.mul_mem hzj ((hbint l e).2 j)
          rwa [mul_div_cancel₀ _ (hz'0 j)] at h)
      (by
        rintro _ rfl
        exact ⟨P, fun i => Algebra.adjoin_mono Set.subset_union_left (hPc i), hPθ, hunit⟩)
      (w := z') hT.mem hz'0 (fun j e => (hbint l e).2 j)
      (fun i => by
        classical
        refine ⟨1, isUnitIn_one, fun j : Fin C₀.r => if j = i then (1 : ℤ) else 0, ?_⟩
        show z' i = _
        rw [one_mul]
        refine Eq.symm ((Fintype.prod_eq_single i fun j hj => ?_).trans ?_)
        · beta_reduce
          split_ifs with h
          exacts [absurd h hj, zpow_zero _]
        · beta_reduce
          split_ifs with h
          exacts [zpow_one _, absurd rfl h])
  -- Henselization.
  have hKh : ∀ f ∈ X.field, f ∈ henselization (adjoinTuple X.field X.a) := fun f hf => by
    have h := le_henselizationField _ (le_adjoinTuple X.field X.a hf)
    rwa [← SetLike.mem_coe, coe_henselizationField] at h
  refine ⟨⟨X.m, u, c, id, C₂, g', θb, fun l => (α' l).toRingHom⟩, ?_⟩
  exact
    { radius_pos := hc
      radius_lt_one := fun l => (X.α l).radius_lt_one
      gauss := hu
      chart := hC₂
      denominators := hT'.hasMonomialDenominators_of hC₁
        (hT.hasMonomialDenominators_of hC₀ (A := (Algebra.adjoin k
          ((X.A : Set (HahnSeries ℝ κ)) ∪ Set.range u)).toSubring) hden₀)
      adapted_Ψ := fun ψ hψ => hT'.isAdapted hC₁ (hT.isAdapted hC₀ (hadapt₀ ψ (hCΨ ψ hψ)))
      adapted_u := fun l => hT'.isAdapted hC₁ (hT.isAdapted hC₀ (hadapt₀ _ (hCu l)))
      flow := hg'
      flow_eq := fun t f hf => hg'eq t f (hKh f hf)
      flow_fix := hg'fix
      flow_stable := fun t => hst (Sum.inl t)
      torus := hθb
      torus_isTorusFlow := hθtorus
      torus_stable := fun b => hst (Sum.inr b)
      extension := fun l f hf e => (X.α l).seriesCoeff_extendTuple hind hf e
      extension_fix := fun l b => (X.α l).extendTuple_fix hind b
      cap := fun l => (X.α l).radius_le_cap
      radius := fun l s _ hns =>
        lt_of_lt_of_le ((X.α l).radius_lt_of_not_isNormNonincreasingAt hns)
          (le_mul_of_one_le_left zero_le hX.one_lt_γ.le)
      integral := fun l => (hint l).1
      integral_z := fun l => (hint l).2
      visible := fun l hlt =>
        visible_of_isTightAt huK hc ((X.α l).constantCoeff_eq)
          (fun f hf e => (X.α l).seriesCoeff_extendTuple hind hf e)
          (fun b => (X.α l).extendTuple_fix hind b) hC₂ hC0 l
          ((htight κ h0 h1 X hX hpm hcork l).resolve_left hlt.ne) }

end

end Singularity.Charts
