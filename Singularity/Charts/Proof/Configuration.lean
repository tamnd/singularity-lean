/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.CorankZero
import Singularity.Charts.Proof.FormalFlowExtension

/-!
# Configurations

The proof of Statement C (Volume 10, Chapter 21) runs by strong induction on the corank. A datum of Statement C (Definition 21.1.2) does not survive the induction step. After its translations `α_l` are pushed along new Gauss variables, they are no longer coordinate translations of regular local charts: they become rescaled maps `f ↦ α_l(f)(u X)`. Section 21.3, Part 2 notes that these maps keep the properties the proof uses. They are formal flows (`Charts.FormalFlow`), so the induction runs over data whose translations are formal flows. This file calls such data configurations.

**Configurations.** A configuration (`Charts.Configuration`) has the shape of a datum of Statement C (`Charts.Datum`). In place of the charts `σ_l`, the directions, the translations `α_l` and the caps, it has formal flows `α_l` of `K = K₀(T)`, and each formal flow carries its own cap. Its hypotheses (`Charts.Configuration.IsConfiguration`) are (H1) to (H4) and (H6) of Statement C. Hypothesis (H5), that each `α_l` is a coordinate translation with a cap in `(0, 1)`, becomes the structure of a formal flow, together with (H5'): each `α_l` has positive radius.

**Why (H5') is needed.** A configuration with a formal flow of radius `0` has no conclusion: clause (3)(a) asks `c_b < γ s` at every `s > 0` at which `α_l` is not norm-nonincreasing, which is every `s > 0`, so `c_b = 0`. Formal flows of radius `0` exist. Let `x, y` be algebraically independent over `k` with `|x| < 1`, and let `φ = Σ_i x^(-p^(2i)) X^(p^i)`, an additive series with coefficients in `k(x)`. On `k(x, y)` the map `f ↦ f(x, y + φ(X))` is a formal flow with law `s + t`, since it fixes the coefficients of `φ` and `φ(X + Y) = φ(X) + φ(Y)`. The coefficient `x^(-p^(2i))` of `X^(p^i)` in the image of `y` asks `|x|^(-p^(2i)) ρ^(p^i) ≤ |y|` for every `i`, so the radius is `0`. (Translating `x` itself by `φ` would not be a formal flow, since the coefficients of `φ` would move.) For a coordinate translation, positivity is Question 21.3.1, and Statement C implies it (Corollary 21.1.5, `Charts.translationsHavePositiveRadius_of_stableChartWith`). So the reduction takes it as the hypothesis `Charts.TranslationsHavePositiveRadius`, and loses nothing.

**Conclusions.** A conclusion of a configuration (`Charts.Configuration.Conclusion`, `Charts.Configuration.Conclusion.IsConclusion`) is a solution in the sense of Definition 21.1.2. The cap of `α_l` is the cap of the formal flow, and the radius condition (3)(a) is read off the formal flow. The extension `α'_l` to `K(u)` is part of the data, as in `Charts.Datum.Solution`. By item SC4 it is the extension `Charts.FormalFlow.extendTuple` (`Charts.Configuration.Conclusion.IsConclusion.α'_eq`).

**The reduction.** Over an F-finite field a coordinate translation with a cap in `(0, 1)` is a formal flow (`Charts.IsCoordinateTranslation.toFormalFlow`). So a datum gives a configuration with the same field, flows, constant, model and finite set (`Charts.Datum.toConfiguration`). A conclusion of that configuration is a solution of the datum, field for field (`Charts.Configuration.Conclusion.IsConclusion.toSolution`). Hence, if the translations of data have positive radius and every configuration has a conclusion, Statement C holds (`Charts.stableChartWith_of_configurationsHaveConclusions`), and the same holds for its perfect form (`Charts.stableChartPerfectInDim_of_configurationsHaveConclusions`).

**The corank.** The corank of a configuration is `cork(K(a))` (`Charts.Configuration.corank`). It equals `cork(K)`, by Lemma 20.2.9(a) (`Charts.Configuration.IsConfiguration.corank_eq`). The induction on the corank is `Charts.configurationsHaveConclusions_of_step`. Its base is the statement for corank `0` (item SC8d), and its step goes from corank at most `c` to corank at most `c + 1` (item SC9).

## Main definitions and results

* `Charts.Configuration`, `Charts.Configuration.IsConfiguration`: configurations and their hypotheses.
* `Charts.Configuration.Conclusion`, `Charts.Configuration.Conclusion.IsConclusion`: their conclusions.
* `Charts.Configuration.corank`, `Charts.Configuration.IsConfiguration.corank_eq`: the corank.
* `Charts.ConfigurationsHaveConclusions`, `Charts.ConclusionsUpToCorank`: every configuration has a conclusion, and the same up to a corank.
* `Charts.Datum.toConfiguration`, `Charts.Datum.isConfiguration_toConfiguration`: a datum as a configuration.
* `Charts.Configuration.Conclusion.IsConclusion.toSolution`: a conclusion gives a solution.
* `Charts.TranslationsHavePositiveRadius`, `Charts.translationsHavePositiveRadius_of_stableChartWith`: positive radii of the translations of data, which Statement C implies.
* `Charts.stableChartWith_of_configurationsHaveConclusions`, `Charts.stableChartPerfectInDim_of_configurationsHaveConclusions`: the reduction of Statement C to configurations.
* `Charts.configurationsHaveConclusions_of_step`: the strong induction on the corank.

## The choices

The plan of #1435 describes the translations of a configuration as formal flows that share a Hensel presentation. This file does not ask for the Hensel presentation. The exact form of the induction hypothesis is fixed by item SC9, together with the step, and a presentation can be added there as an extra hypothesis. The class `G` of allowed automorphisms is a parameter, as in `Charts.StableChartWith`, so the reduction serves both the F-finite form and the perfect form.
-/

open NNReal

universe u

namespace Singularity.Charts

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

variable (k κ) in
/-- A configuration: a datum of Statement C (Definition 21.1.2) whose translations are formal flows of `K = K₀(T)`. It has the field `K₀`, the elements `T_1, …, T_j`, the generic parameters `a ∈ Ω^N`, the flows `g_1, …, g_q`, the formal flows `α_1, …, α_m` (each with its cap), the constant `γ`, the affine model `A` and the finite set `Ψ`. -/
structure Configuration where
  /-- The field `K₀`. -/
  K₀ : IntermediateField k (HahnSeries ℝ κ)
  /-- The number of elements `T_i`. -/
  j : ℕ
  /-- The elements `T_1, …, T_j`, with `K = K₀(T)`. -/
  T : Fin j → HahnSeries ℝ κ
  /-- The length of the tuple `a`. -/
  N : ℕ
  /-- The tuple `a` of generic parameters. -/
  a : Fin N → HahnSeries ℝ κ
  /-- The number of flows. -/
  q : ℕ
  /-- The generic flows `g_1, …, g_q`. -/
  g : Fin q → HahnSeries ℝ κ ≃+* HahnSeries ℝ κ
  /-- The number of formal flows. -/
  m : ℕ
  /-- The formal flows `α_1, …, α_m` of `K`. -/
  α : Fin m → FormalFlow (adjoinTuple K₀ T)
  /-- The constant `γ > 1`. -/
  γ : ℝ≥0
  /-- The affine model `A` of `K`. -/
  A : Subalgebra k (HahnSeries ℝ κ)
  /-- The finite set `Ψ ⊆ K^×`. -/
  Ψ : Finset (HahnSeries ℝ κ)

namespace Configuration

/-- The field `K = K₀(T)` of a configuration. -/
def field (X : Configuration k κ) : IntermediateField k (HahnSeries ℝ κ) :=
  adjoinTuple X.K₀ X.T

/-- The corank of a configuration: `cork(K(a))`, the quantity on which the induction runs. -/
def corank (X : Configuration k κ) : ℕ :=
  Monomialization.corank (adjoinTuple X.field X.a)

/-- The hypotheses of a configuration in transcendence degree `n`, for the class `G` of allowed automorphisms of `Ω`: (H1) to (H4) and (H6) of Statement C. Hypothesis (H5) is replaced by the structure of a formal flow.

* (H1) `K₀` is finitely generated over `k`, `trdeg_k K₀ ≤ n`, and `K₀` has LM at all embeddings.
* (H2) `T` is algebraically independent over `K₀`, and `K = K₀(T)` is full.
* (H3) `N ≥ 1` and `a` is a Gauss tuple of radius `1` over `K`.
* (H4) each `g_t` is a generic flow over `(K, a)` with a group law, and for each `i ≤ j` some `g_t` is a torus flow for `T_i` over `K₀`.
* (H5') each formal flow `α_l` has positive radius and a law constant in `k`.
* (H6) `γ > 1`, `A` is an affine model of `K`, and `Ψ` is a finite set of non-zero elements of `K`. -/
structure IsConfiguration (G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop) (n : ℕ)
    (X : Configuration k κ) : Prop where
  fg : X.K₀.FG
  trdeg_le : Algebra.trdeg k X.K₀ ≤ n
  lm : HasLMAtAllEmbeddings X.K₀
  algebraicIndependent : AlgebraicIndependent X.K₀ X.T
  full : IsFull X.field
  N_pos : 0 < X.N
  gauss : IsGaussTuple X.field X.a fun _ => 1
  flow : ∀ t, IsGenericFlow G X.field X.a (X.g t)
  groupLaw : ∀ t, HasGroupLaw X.field X.a (X.g t)
  torus : ∀ i, ∃ t, IsTorusFlow X.K₀ X.T i X.a (X.g t)
  radius_pos : ∀ l, 0 < (X.α l).radius
  lawConst_mem : ∀ l, ∃ x : k, (X.α l).lawConst = algebraMap k _ x
  one_lt_γ : 1 < X.γ
  model : IsAffineModelIn X.field X.A
  Ψ_mem : ∀ ψ ∈ X.Ψ, ψ ∈ X.field ∧ ψ ≠ 0

/-- The field `K` of a configuration is finitely generated over `k`. -/
theorem IsConfiguration.fg_field {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {n : ℕ}
    {X : Configuration k κ} (hX : X.IsConfiguration G n) : X.field.FG :=
  fg_adjoinTuple hX.fg X.T

/-- The corank of a configuration is `cork(K)`: adjoining the Gauss tuple `a` of radius `1` does not change the corank (Lemma 20.2.9(a)). -/
theorem IsConfiguration.corank_eq {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {n : ℕ}
    {X : Configuration k κ} (hX : X.IsConfiguration G n) :
    X.corank = Monomialization.corank X.field :=
  corank_adjoinTuple hX.fg_field hX.gauss fun _ => one_pos

/-- A candidate conclusion of a configuration: new variables `u_1, …, u_d` with radii `c`, a map `ℓ` from formal flows to new variables, a chart `C`, flows `g'_t` and `θ_b`, and for each formal flow `α_l` a ring map `α'_l : K(u) → K(u)⟦X⟧`. These are the data of a solution of Statement C (`Charts.Datum.Solution`). -/
structure Conclusion (X : Configuration k κ) where
  /-- The number of new variables. -/
  d : ℕ
  /-- The new variables `u_1, …, u_d`. -/
  u : Fin d → HahnSeries ℝ κ
  /-- The radii `c_1, …, c_d` of the new variables. -/
  c : Fin d → ℝ≥0
  /-- The new variable `u_{ℓ(l)}` that rescales the formal flow `α_l`. -/
  ℓ : Fin X.m → Fin d
  /-- The chart `C` of `K(u)`. -/
  C : Chart k κ
  /-- The flows `g'_t`, which extend the `g_t`. -/
  g' : Fin X.q → HahnSeries ℝ κ ≃+* HahnSeries ℝ κ
  /-- The torus flows `θ_b` of the new variables. -/
  θ : Fin d → HahnSeries ℝ κ ≃+* HahnSeries ℝ κ
  /-- The extensions `α'_l` of the formal flows to `K(u)`. -/
  α' : Fin X.m → adjoinTuple X.field u →+* PowerSeries (adjoinTuple X.field u)

/-- The field `K(u)` of a candidate conclusion. -/
def Conclusion.field {X : Configuration k κ} (S : X.Conclusion) :
    IntermediateField k (HahnSeries ℝ κ) :=
  adjoinTuple X.field S.u

/-- The conclusions (1) to (3) of Statement C for a candidate conclusion of a configuration, for the class `G` of allowed automorphisms of `Ω`. They are the conditions of `Charts.Datum.Solution.IsSolution`. The cap of `α_l` is the cap of the formal flow, and (3)(a) is read off the formal flow. -/
structure Conclusion.IsConclusion (G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop)
    {X : Configuration k κ} (S : X.Conclusion) : Prop where
  radius_pos : ∀ b, 0 < S.c b
  radius_lt_one : ∀ b, S.c b < 1
  gauss : IsGaussTuple (adjoinTuple X.field X.a) S.u S.c
  chart : IsMonomialChart S.field S.C
  denominators : HasMonomialDenominators S.C
    (Algebra.adjoin k ((X.A : Set (HahnSeries ℝ κ)) ∪ Set.range S.u))
  adapted_Ψ : ∀ ψ ∈ X.Ψ, IsAdapted S.C ψ
  adapted_u : ∀ b, IsAdapted S.C (S.u b)
  flow : ∀ t, IsGenericFlow G S.field X.a (S.g' t)
  flow_eq : ∀ t, ∀ f ∈ X.field, S.g' t f = X.g t f
  flow_fix : ∀ t b, S.g' t (S.u b) = S.u b
  flow_stable : ∀ t, IsStableAt S.C X.a (S.g' t)
  torus : ∀ b, IsGenericFlow G S.field X.a (S.θ b)
  torus_isTorusFlow : ∀ b, IsTorusFlow X.field S.u b X.a (S.θ b)
  torus_stable : ∀ b, IsStableAt S.C X.a (S.θ b)
  extension : ∀ l, ∀ f ∈ X.field, ∀ e,
    seriesCoeff S.field (S.α' l) e f = seriesCoeff X.field (X.α l).toAlgHom e f
  extension_fix : ∀ l b,
    S.α' l (ofAmbient S.field (S.u b)) = PowerSeries.C (ofAmbient S.field (S.u b))
  cap : ∀ l, S.c (S.ℓ l) ≤ (X.α l).cap
  radius : ∀ l (s : ℝ≥0), 0 < s → ¬ IsNormNonincreasingAt X.field (X.α l).toAlgHom s →
    S.c (S.ℓ l) < X.γ * s
  integral : ∀ l, ∀ f ∈ S.C.ring, ∀ e,
    S.u (S.ℓ l) ^ e * seriesCoeff S.field (S.α' l) e f ∈ S.C.ring
  integral_z : ∀ l i e,
    S.u (S.ℓ l) ^ e * seriesCoeff S.field (S.α' l) e (S.C.z i) / S.C.z i ∈ S.C.ring
  visible : ∀ l, S.c (S.ℓ l) < (X.α l).cap → ∃ e, 1 ≤ e ∧
    ((∃ f ∈ S.C.ring, absVal (S.u (S.ℓ l) ^ e * seriesCoeff S.field (S.α' l) e f) = 1) ∨
      ∃ i, absVal (S.u (S.ℓ l) ^ e * seriesCoeff S.field (S.α' l) e (S.C.z i) / S.C.z i) = 1)

/-- The new variables of a conclusion are algebraically independent over `K`. -/
theorem Conclusion.IsConclusion.algebraicIndependent {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    {X : Configuration k κ} {S : X.Conclusion} (hS : S.IsConclusion G) :
    AlgebraicIndependent X.field S.u :=
  (hS.gauss.mono (le_adjoinTuple X.field X.a)).algebraicIndependent hS.radius_pos

/-- The extensions of a conclusion are the extensions of item SC4: `α'_l` is `Charts.FormalFlow.extendTuple` of `α_l` along `u`. -/
theorem Conclusion.IsConclusion.α'_eq {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    {X : Configuration k κ} {S : X.Conclusion} (hS : S.IsConclusion G) (l : Fin X.m) :
    S.α' l = ((X.α l).extendTuple hS.algebraicIndependent).toAlgHom.toRingHom :=
  (X.α l).eq_extendTuple hS.algebraicIndependent (hS.extension l) (hS.extension_fix l)

end Configuration

variable (k) in
/-- Every configuration has a conclusion: for every algebraically closed `κ ⊇ k` of transcendence degree over `k` larger than `ℵ₀` and than the cardinality of `k`, every configuration in transcendence degree `n` in `HahnSeries ℝ κ`, for the class `G`, has a conclusion. -/
def ConfigurationsHaveConclusions (n : ℕ)
    (G : ∀ (κ : Type u) [Field κ] [Algebra k κ], (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop) :
    Prop :=
  ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] [Algebra k κ],
    Cardinal.aleph0 < Algebra.trdeg k κ → Cardinal.mk k < Algebra.trdeg k κ →
      ∀ X : Configuration k κ, X.IsConfiguration (G κ) n →
        ∃ S : X.Conclusion, S.IsConclusion (G κ)

variable (k) in
/-- Every configuration of corank at most `c` has a conclusion. -/
def ConclusionsUpToCorank (n : ℕ)
    (G : ∀ (κ : Type u) [Field κ] [Algebra k κ], (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop)
    (c : ℕ) : Prop :=
  ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] [Algebra k κ],
    Cardinal.aleph0 < Algebra.trdeg k κ → Cardinal.mk k < Algebra.trdeg k κ →
      ∀ X : Configuration k κ, X.IsConfiguration (G κ) n → X.corank ≤ c →
        ∃ S : X.Conclusion, S.IsConclusion (G κ)

/-- If every configuration of every corank has a conclusion, then every configuration has one. -/
theorem configurationsHaveConclusions_of_forall_corank {n : ℕ}
    {G : ∀ (κ : Type u) [Field κ] [Algebra k κ], (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    (h : ∀ c, ConclusionsUpToCorank k n G c) : ConfigurationsHaveConclusions k n G :=
  fun κ _ _ _ h₀ hk X hX => h X.corank κ h₀ hk X hX le_rfl

/-- **The induction on the corank.** If configurations of corank `0` have conclusions, and conclusions up to corank `c` give conclusions up to corank `c + 1`, then every configuration has a conclusion. -/
theorem configurationsHaveConclusions_of_step {n : ℕ}
    {G : ∀ (κ : Type u) [Field κ] [Algebra k κ], (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    (h₀ : ConclusionsUpToCorank k n G 0)
    (hstep : ∀ c, ConclusionsUpToCorank k n G c → ConclusionsUpToCorank k n G (c + 1)) :
    ConfigurationsHaveConclusions k n G := by
  refine configurationsHaveConclusions_of_forall_corank fun c => ?_
  induction c with
  | zero => exact h₀
  | succ c ih => exact hstep c ih

/-! ### A datum as a configuration -/

namespace Datum

variable {p : ℕ} [Fact p.Prime] [CharP k p]

/-- The configuration of a datum of Statement C over an F-finite field: each coordinate translation `α_l`, with its cap, as a formal flow (`Charts.IsCoordinateTranslation.toFormalFlow`). The other data are those of the datum. -/
def toConfiguration (hk : IsFFiniteField k p) {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    {n : ℕ} (D : Datum k κ) (hD : D.IsDatum G n) : Configuration k κ where
  K₀ := D.K₀
  j := D.j
  T := D.T
  N := D.N
  a := D.a
  q := D.q
  g := D.g
  m := D.m
  α l := (hD.translation l).toFormalFlow hk (hD.chart l) (D.cap l) (hD.cap_pos l)
    (hD.cap_lt_one l)
  γ := D.γ
  A := D.A
  Ψ := D.Ψ

variable (hk : IsFFiniteField k p) {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {n : ℕ}
  {D : Datum k κ} (hD : D.IsDatum G n)

/-- The configuration of a datum has the field of the datum. -/
theorem field_toConfiguration : (D.toConfiguration hk hD).field = D.field :=
  rfl

/-- The formal flows of the configuration of a datum are its translations. -/
theorem α_toConfiguration (l : Fin D.m) :
    ((D.toConfiguration hk hD).α l).toAlgHom = D.α l :=
  rfl

/-- The caps of the formal flows of the configuration of a datum are the caps of the datum. -/
theorem cap_toConfiguration (l : Fin D.m) : ((D.toConfiguration hk hD).α l).cap = D.cap l :=
  rfl

/-- The configuration of a datum satisfies the hypotheses of a configuration, when the translations of the datum have positive radius. -/
theorem isConfiguration_toConfiguration
    (hpos : ∀ l, ∃ s : ℝ≥0, 0 < s ∧ IsNormNonincreasingAt D.field (D.α l) s) :
    (D.toConfiguration hk hD).IsConfiguration G n where
  fg := hD.fg
  trdeg_le := hD.trdeg_le
  lm := hD.lm
  algebraicIndependent := hD.algebraicIndependent
  full := hD.full
  N_pos := hD.N_pos
  gauss := hD.gauss
  flow := hD.flow
  groupLaw := hD.groupLaw
  torus := hD.torus
  radius_pos l := by
    obtain ⟨s, hs, hnn⟩ := hpos l
    exact lt_of_lt_of_le (lt_min (hD.cap_pos l) hs)
      (((D.toConfiguration hk hD).α l).min_cap_le_radius hnn)
  lawConst_mem l := Chart.exists_lawConst_eq_algebraMap (L := D.field) (D.dir l)
  one_lt_γ := hD.one_lt_γ
  model := hD.model
  Ψ_mem := hD.Ψ_mem

end Datum

namespace Configuration.Conclusion

variable {p : ℕ} [Fact p.Prime] [CharP k p] {hk : IsFFiniteField k p}
  {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {n : ℕ} {D : Datum k κ} {hD : D.IsDatum G n}

/-- A candidate conclusion of the configuration of a datum, as a candidate solution of the datum. -/
def toSolution (S : (D.toConfiguration hk hD).Conclusion) : D.Solution where
  d := S.d
  u := S.u
  c := S.c
  ℓ := S.ℓ
  C := S.C
  g' := S.g'
  θ := S.θ
  α' := S.α'

/-- A conclusion of the configuration of a datum is a solution of the datum. -/
theorem IsConclusion.toSolution {S : (D.toConfiguration hk hD).Conclusion}
    (hS : S.IsConclusion G) : S.toSolution.IsSolution G where
  radius_pos := hS.radius_pos
  radius_lt_one := hS.radius_lt_one
  gauss := hS.gauss
  chart := hS.chart
  denominators := hS.denominators
  adapted_Ψ := hS.adapted_Ψ
  adapted_u := hS.adapted_u
  flow := hS.flow
  flow_eq := hS.flow_eq
  flow_fix := hS.flow_fix
  flow_stable := hS.flow_stable
  torus := hS.torus
  torus_isTorusFlow := hS.torus_isTorusFlow
  torus_stable := hS.torus_stable
  extension := hS.extension
  extension_fix := hS.extension_fix
  cap := hS.cap
  radius := hS.radius
  integral := hS.integral
  integral_z := hS.integral_z
  visible := hS.visible

end Configuration.Conclusion

/-! ### The reduction of Statement C to configurations -/

variable (k) in
/-- The translations of data of Statement C have positive radius: each `α_l` is norm-nonincreasing at some `s > 0`. This is Question 21.3.1 for the fields of Statement C. -/
def TranslationsHavePositiveRadius (n : ℕ)
    (G : ∀ (κ : Type u) [Field κ] [Algebra k κ], (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop) :
    Prop :=
  ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] [Algebra k κ],
    Cardinal.aleph0 < Algebra.trdeg k κ → Cardinal.mk k < Algebra.trdeg k κ →
      ∀ D : Datum k κ, D.IsDatum (G κ) n →
        ∀ l, ∃ s : ℝ≥0, 0 < s ∧ IsNormNonincreasingAt D.field (D.α l) s

/-- Statement C gives positive radii to the translations of its data (Corollary 21.1.5): the radius `c > 0` of the variable of `α_l` in a solution has `c < γ s` at every `s > 0` at which `α_l` is not norm-nonincreasing, and `s = c / γ` is not such a point. -/
theorem translationsHavePositiveRadius_of_stableChartWith {n : ℕ}
    {G : ∀ (κ : Type u) [Field κ] [Algebra k κ], (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    (h : StableChartWith k n G) : TranslationsHavePositiveRadius k n G := by
  intro κ _ _ _ h₀ hcard D hD l
  obtain ⟨S, hS⟩ := h κ h₀ hcard D hD
  by_contra H
  push Not at H
  have hγ : 0 < D.γ := zero_lt_one.trans hD.one_lt_γ
  have hc := hS.radius_pos (S.ℓ l)
  have hs : 0 < S.c (S.ℓ l) / D.γ := div_pos hc hγ
  have hlt := hS.radius l _ hs (H _ hs)
  rw [mul_div_cancel₀ _ hγ.ne'] at hlt
  exact lt_irrefl _ hlt

/-- **The reduction.** Over an F-finite field `k`, if the translations of data have positive radius and every configuration has a conclusion, then Statement C holds over `k` for the class `G`: a datum is a configuration (`Charts.Datum.toConfiguration`), and a conclusion of it is a solution (`Charts.Configuration.Conclusion.IsConclusion.toSolution`). Both hypotheses are necessary: the first by `Charts.translationsHavePositiveRadius_of_stableChartWith`. -/
theorem stableChartWith_of_configurationsHaveConclusions {p : ℕ} [Fact p.Prime] [CharP k p]
    (hk : IsFFiniteField k p) {n : ℕ}
    {G : ∀ (κ : Type u) [Field κ] [Algebra k κ], (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    (hpos : TranslationsHavePositiveRadius k n G) (h : ConfigurationsHaveConclusions k n G) :
    StableChartWith k n G := by
  intro κ _ _ _ h₀ hcard D hD
  obtain ⟨S, hS⟩ := h κ h₀ hcard (D.toConfiguration hk hD)
    (Datum.isConfiguration_toConfiguration hk hD (hpos κ h₀ hcard D hD))
  exact ⟨S.toSolution, hS.toSolution⟩

/-- The reduction for the perfect form: if over every perfect field of characteristic `p` the translations of data have positive radius and every configuration in transcendence degree `n`, with generic flows that fix `k`, has a conclusion, then `StableChartPerfectInDim p n` holds. -/
theorem stableChartPerfectInDim_of_configurationsHaveConclusions {p n : ℕ} [Fact p.Prime]
    (hpos : ∀ (k : Type u) [Field k] [CharP k p] [PerfectRing k p],
      TranslationsHavePositiveRadius k n (groundFixingFlows k))
    (h : ∀ (k : Type u) [Field k] [CharP k p] [PerfectRing k p],
      ConfigurationsHaveConclusions k n (groundFixingFlows k)) :
    StableChartPerfectInDim.{u} p n := by
  intro k _ _ _
  exact stableChartWith_of_configurationsHaveConclusions (isFFiniteField_of_perfectRing k p)
    (hpos k) (h k)

/-- The reduction for the F-finite form: if over every F-finite field of characteristic `p` the translations of data have positive radius and every configuration in transcendence degree `n`, with generic flows near the identity on `k`, has a conclusion, then `StableChartFFiniteInDim p n` holds. -/
theorem stableChartFFiniteInDim_of_configurationsHaveConclusions {p n : ℕ} [Fact p.Prime]
    (hpos : ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p →
      TranslationsHavePositiveRadius k n (nearIdentityFlows k))
    (h : ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p →
      ConfigurationsHaveConclusions k n (nearIdentityFlows k)) :
    StableChartFFiniteInDim.{u} p n := by
  intro k _ _ hk
  exact stableChartWith_of_configurationsHaveConclusions hk (hpos k hk) (h k hk)

end

end Singularity.Charts
