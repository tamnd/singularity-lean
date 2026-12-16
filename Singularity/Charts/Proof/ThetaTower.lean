/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ThetaStart
import Singularity.Charts.Proof.StableTorus
import Singularity.Charts.Proof.DeltaHensel

/-!
# Henselian formulas and the chart tower of route Θ

This file states Θ3 of route Θ for Statement C♭ with no translations (item Θ0-ii of Statement C, part b). From start data and a normal action `Θ` on the points of `L`, Θ3 gives exact Henselian formulas of `Θ` on finitely many patches, and then a chart tower: an evaluation of the Henselian chart ring at parameters of norm up to some `ρ > 1`. The push of Θ4 uses the tower beyond the unit polydisc.

Patch `j` is a ring hom `gen j` from `H(C, a)` to the patch ring of a polynomial `δ_j` over `H(C', a)` at a Gauss tuple `τ` standing for `ν₀ s`, where the chart `C'` dominates the chart `C` of `L`. Patch `0` is the inclusion. A patch is good at `(π, s)` when `δ_j` has absolute value `1` at `τ ↦ π(ν₀) s`. There a specialization exists, and over an isometric `π` it is `Θ` at `s` up to `ϑ`.

## Main definitions

* `Charts.HenselianFormθ`: exact Henselian formulas of `Θ` on patches, with the good sets `goodθ`.
* `Charts.HenselianFormθ₁`: the formulas on the tuple `(a, α)` with `ν₀ = 1` and `r₀ = 1`, together with condition X1 on the letters.
* `Charts.ExactFormulasStep`: H3, the formulas `HenselianFormθ₁` from start data and a normal action.
* `Charts.DominatingChartExtension`: the formulas with normalizer `ν` and `r₀ < 1` for every `ν ∈ L` with `ρ₀ < |ν| < 1`.
* `Charts.ChartTowerθ`: the chart tower, and `ChartTowerθ.shrink` to a smaller radius.
* `Charts.ChartTowerStep`: Θ3, a chart tower whose radius keeps the start flow inside its disc of convergence (deprecated, superseded by `Bridge.NormalTowerStep`).

## The choices

* Specializations are local contractions, not ball points: the specialization at `τ ↦ π(ν₀) s` moves `τ`, of absolute value `r₀`, by `r₀`. Each patch has its own patch ring, so that it can invert `δ_j` without inverting `τ`.
* Condition X1 is in the weak form `HenselianFormθ₁.dominates`: for every letter `g` and every chart `C''` that dominates the chart of the formulas, some chart `C_g` dominates `C''`, receives `g(H(C'', a))`, and holds the units `g(z''_i) / z''_i`.
* The block constants `α` join `a` in the formulas, so every patch fixes them, and they are Gauss over `L(a)`.
* E0 holds exactly for the formulas (`HenselianFormθ.gen_zero`) and up to nearness for the tower over isometric points (`ChartTowerθ.eval_zero`). E1 is asked for every extension `π₂` (`ChartTowerθ.eval_add`), in the Close form on the chart of `L`: a bound below `1` on its ring and a bound `ϑ' |n_l|` on its coordinates, with one scale `ϑ'` for the whole tower, below the fourth power of a log Jacobian bound (`ChartTowerθ.scale`).
* `ChartTowerθ.eval_spec` asks for a good patch and its specialization only on the closed unit polydisc, over local contractions with `|π(ν₀)| ≤ |ν₀|`. Beyond the unit polydisc the evaluation is not a specialization of a patch of `H`. A patch with `r₀ < 1` has `|δ_j(0)| = 1`, so it has no pole on the whole disc of radius `ρ`. So the continuation to `1 < |s| ≤ ρ` comes from other patch rings, and the tower only keeps its values there, with `ballPoint`, `eval_add` and `closure`.
* Every `θ < 1`, and so the constant `ϑ`, is below some relative move of the action at the inclusion on the unit polydisc, by `IsNormalActionθ.exists_forall_lt_move` and `IsNormalActionθ.exists_lt_move`. So the largest relative move `ρ_disp` is `1`, and a relative bound `ρ_disp ρ^p < 1` is not available. The tower is an existential of Θ3, and `ChartTowerθ.shrink` lowers it to any `ρ' ∈ (1, ρ]`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-- At one parameter of the unit polydisc, every `θ < 1` is below the relative move of some value under the action at the inclusion. -/
theorem IsNormalActionθ.exists_forall_lt_move {p : ℕ} {L : IntermediateField k Ω} {N : ℕ}
    {a : Fin N → Ω} {e D : ℕ} {ϑ : ℝ≥0} {Θ Θi : (L →+* Ω) → (Fin e → Ω) → (L →+* Ω)} {w : L}
    {letters : Set (Ω ≃+* Ω)} (h : IsNormalActionθ p L a e D ϑ Θ Θi w letters) :
    ∃ s : Fin e → Ω, (∀ i, absVal (s i) ≤ 1) ∧ ∀ θ : ℝ≥0, θ < 1 →
      ∃ f : L, θ * absVal (f : Ω) < absVal (Θ L.val.toRingHom s f - (f : Ω)) := by
  obtain ⟨s, hs, hn⟩ := h.nontrivial
  refine ⟨s, hs, fun θ hθ => ?_⟩
  have := hn θ hθ
  simp only [PointNear, not_forall, not_le] at this
  exact this

/-- The constant `ϑ` of a normal action is below some move of the action at the inclusion on the unit polydisc. -/
theorem IsNormalActionθ.exists_lt_move {p : ℕ} {L : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}
    {e D : ℕ} {ϑ : ℝ≥0} {Θ Θi : (L →+* Ω) → (Fin e → Ω) → (L →+* Ω)} {w : L}
    {letters : Set (Ω ≃+* Ω)} (h : IsNormalActionθ p L a e D ϑ Θ Θi w letters) :
    ∃ s : Fin e → Ω, (∀ i, absVal (s i) ≤ 1) ∧
      ∃ f : L, ϑ * absVal (f : Ω) < absVal (Θ L.val.toRingHom s f - (f : Ω)) := by
  obtain ⟨s, hs, hn⟩ := h.exists_forall_lt_move
  exact ⟨s, hs, hn ϑ h.ϑ_lt_one⟩

/-- Patch `j` is good at `(π, s)`: patch `0` only at `s = 0`, and `δ_j` has absolute value `1` at `τ ↦ π(ν₀) s`. -/
def goodθ {S : Subring Ω} {e m' : ℕ} (δ : Fin m' → MvPolynomial (Fin e) S) {ν₀ : Ω}
    (hν₀ : ν₀ ∈ S) (j : Fin m') (π : S →+* Ω) (s : Fin e → Ω) : Prop :=
  ((j : ℕ) = 0 → s = 0) ∧ absVal (MvPolynomial.eval₂ π (fun i => π ⟨ν₀, hν₀⟩ * s i) (δ j)) = 1

/-- Exact Henselian formulas of `Θ` on finitely many patches. The variable is `τ`, standing for `ν₀ s`, Gauss of radius `r₀` over `L(a)`. Patch `j` is a ring hom from `H(C, a)` to the patch ring of `δ_j` over `H(C', a)`, where `C'` dominates the chart `C` of `L`. Patch `0` is the inclusion. Every patch fixes `a`, moves each element by less than `1` and multiplies each coordinate by a unit of residue `1`. Over local contractions the good sets cover the closed unit polydisc and carry specializations; over isometric points a good patch is `Θ` up to `ϑ`. -/
structure HenselianFormθ (L : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) {e : ℕ}
    (ϑ : ℝ≥0) (Θ : (L →+* Ω) → (Fin e → Ω) → (L →+* Ω)) where
  /-- The chart of `L`. -/
  C : Chart k κ
  C' : Chart k κ
  ν₀ : Ω
  r₀ : ℝ≥0
  /-- The variables of the formulas, standing for `ν₀ s`. -/
  τ : Fin e → Ω
  m' : ℕ
  m'_pos : 0 < m'
  /-- The denominator of each patch. -/
  δ : Fin m' → MvPolynomial (Fin e) (chartHenselSubring C' a)
  gen : ∀ j, chartHenselSubring C a →+* patchRing (chartHenselSubring C' a) τ (δ j)
  chart : IsMonomialChart L C
  chart' : IsMonomialChart L C'
  le : chartHenselSubring C a ≤ chartHenselSubring C' a
  ν₀_mem : ν₀ ∈ chartHenselSubring C' a
  ν₀_monomial : IsMonomial C' ν₀
  ν₀_ne : ν₀ ≠ 0
  ν₀_le : absVal ν₀ ≤ 1
  r₀_pos : 0 < r₀
  r₀_le_one : r₀ ≤ 1
  /-- `τ` is a Gauss tuple of radius `r₀` over `L(a)`. -/
  gauss : IsGaussTuple (adjoinTuple L a) τ fun _ => r₀
  a_le : ∀ i, absVal (a i) ≤ 1
  δ_zero : δ ⟨0, m'_pos⟩ = 1
  δ_abs : ∀ j, absVal (MvPolynomial.eval₂ (chartHenselSubring C' a).subtype τ (δ j)) = 1
  /-- **E0, exact.** Patch `0` is the inclusion. -/
  gen_zero : ∀ f : chartHenselSubring C a, (gen ⟨0, m'_pos⟩ f : Ω) = f
  gen_a : ∀ j i (h : a i ∈ chartHenselSubring C a), (gen j ⟨a i, h⟩ : Ω) = a i
  gen_near : ∀ j (f : chartHenselSubring C a), absVal ((gen j f : Ω) - (f : Ω)) < 1
  gen_unit : ∀ j i (h : C.z i ∈ chartHenselSubring C a),
    (gen j ⟨C.z i, h⟩ : Ω) / C.z i ∈ patchRing (chartHenselSubring C' a) τ (δ j) ∧
      absVal ((gen j ⟨C.z i, h⟩ : Ω) / C.z i - 1) < 1
  /-- **Covering.** Over a local contraction `π` with `|π(ν₀)| ≤ r₀`, every `|s| ≤ 1` has a good patch. -/
  cover : ∀ π : chartHenselSubring C' a →+* Ω, IsLocalContraction π →
    absVal (π ⟨ν₀, ν₀_mem⟩) ≤ r₀ →
    ∀ s : Fin e → Ω, (∀ i, absVal (s i) ≤ 1) → ∃ j, goodθ δ ν₀_mem j π s
  /-- On a good patch, the specialization over a local contraction `π` at `τ ↦ π(ν₀) s` exists. -/
  good_spec : ∀ j (π : chartHenselSubring C' a →+* Ω), IsLocalContraction π →
    ∀ s : Fin e → Ω, (∀ i, absVal (π ⟨ν₀, ν₀_mem⟩ * s i) ≤ r₀) → goodθ δ ν₀_mem j π s →
      ∃ σ : patchRing (chartHenselSubring C' a) τ (δ j) →+* Ω, IsLocalContraction σ ∧
        (∀ f : chartHenselSubring C' a, σ ⟨f, patchRing.left_le f.2⟩ = π f) ∧
        ∀ i, σ ⟨τ i, patchRing.τ_mem i⟩ = π ⟨ν₀, ν₀_mem⟩ * s i
  /-- **The scale.** Over an isometric `π` of `H(C', a)`, which need not fix `a`, and a `k`-linear point `P` of `L` that agrees with `π` on `L ∩ H(C, a)`, a good patch at `s` is `Θ P s` up to `ϑ`. The point `P` is `k`-linear because the action fixes `k`: over a `P` that moves `k`, such as a coefficientwise Frobenius when `k ≠ F_p`, no good patch is near `Θ P s`. -/
  spec : ∀ j (π : chartHenselSubring C' a →+* Ω),
    (∀ f : chartHenselSubring C' a, absVal (π f) = absVal (f : Ω)) →
    ∀ P : L →+* Ω, (∀ (f : chartHenselSubring C a) (hf : (f : Ω) ∈ L), P ⟨f, hf⟩ = π ⟨f, le f.2⟩) →
    (∀ c : k, P (algebraMap k L c) = algebraMap k Ω c) →
    ∀ s : Fin e → Ω, (∀ i, absVal (s i) ≤ 1) → goodθ δ ν₀_mem j π s →
    ∀ σ : patchRing (chartHenselSubring C' a) τ (δ j) →+* Ω, IsLocalContraction σ →
      (∀ f : chartHenselSubring C' a, σ ⟨f, patchRing.left_le f.2⟩ = π f) →
      (∀ i, σ ⟨τ i, patchRing.τ_mem i⟩ = π ⟨ν₀, ν₀_mem⟩ * s i) →
      ∀ (f : chartHenselSubring C a) (hf : (f : Ω) ∈ L),
        absVal (σ (gen j f) - Θ P s ⟨f, hf⟩) ≤ ϑ * absVal (f : Ω)

/-- Patch `j` of `H` is good at `(π, s)`. -/
abbrev HenselianFormθ.good {L : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {e : ℕ}
    {ϑ : ℝ≥0} {Θ : (L →+* Ω) → (Fin e → Ω) → (L →+* Ω)} (H : HenselianFormθ L a ϑ Θ)
    (j : Fin H.m') (π : chartHenselSubring H.C' a →+* Ω) (s : Fin e → Ω) : Prop :=
  goodθ H.δ H.ν₀_mem j π s

/-- **H₁**, the formulas on `(a, α)` with `ν₀ = 1` and `r₀ = 1`, the output of H3. The block constants `α` are Gauss of radius `1` over `L(a)`. Condition X1 (`dominates`) is in the weak form, on `a`: for every letter `g` and every monomial chart `C''` of `L` that dominates the chart of the formulas, some chart `C_g` dominates `C''`, contains `g(H(C'', a))`, and holds `g(z''_i) / z''_i`, of absolute value `1`. -/
structure HenselianFormθ₁ (L : IntermediateField k Ω) {N M : ℕ} (a : Fin N → Ω) (α : Fin M → Ω)
    {e : ℕ} (ϑ : ℝ≥0) (Θ : (L →+* Ω) → (Fin e → Ω) → (L →+* Ω)) (letters : Set (Ω ≃+* Ω)) where
  /-- The formulas. -/
  H : HenselianFormθ L (Fin.append a α) ϑ Θ
  ν₀_eq : H.ν₀ = 1
  r₀_eq : H.r₀ = 1
  α_gauss : IsGaussTuple (adjoinTuple L a) α fun _ => 1
  /-- **X1**, weak form. -/
  dominates : ∀ g ∈ letters, ∀ C'' : Chart k κ, IsMonomialChart L C'' →
    chartHenselSubring H.C a ≤ chartHenselSubring C'' a → ∃ Cg : Chart k κ,
      chartHenselSubring C'' a ≤ chartHenselSubring Cg a ∧
      (∀ f ∈ chartHenselSubring C'' a, g f ∈ chartHenselSubring Cg a) ∧
      ∀ i, g (C''.z i) / C''.z i ∈ chartHenselSubring Cg a ∧ absVal (g (C''.z i) / C''.z i) = 1

variable (k) in
/-- **H3.** Start data and a normal action give exact formulas `H₁` on `(a, α)` for some block constants `α`, with condition X1 for the letters `Set.range g₁`. The hypothesis `hG` says that the flows of `G` are isometric. -/
def ExactFormulasStep (p n : ℕ) (G : ∀ (κ : Type u) [Field κ] [Algebra k κ],
    (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop) : Prop :=
  ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] [Algebra k κ],
    Cardinal.aleph0 < Algebra.trdeg k κ → Cardinal.mk k < Algebra.trdeg k κ →
    (∀ g, G κ g → IsIsometric g) →
      ∀ (D : Datum k κ) (hN : 0 < D.N) (u : Fin 3 → HahnSeries ℝ κ) (q₁ : ℕ)
        (g₁ : Fin q₁ → HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) (C : Chart k κ) (F : FormalFlow D.field)
        (φ : HahnSeries ℝ κ → (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ)) (κ₀ : IntermediateField k κ),
        IsStartData (G κ) n D hN u g₁ C F φ κ₀ →
        ∀ (e Dg : ℕ) (ϑ : ℝ≥0) (Θ Θi : ((D.withStart u g₁).field →+* HahnSeries ℝ κ) →
            (Fin e → HahnSeries ℝ κ) → ((D.withStart u g₁).field →+* HahnSeries ℝ κ))
          (w : (D.withStart u g₁).field),
          IsNormalActionθ p (D.withStart u g₁).field D.a e Dg ϑ Θ Θi w (Set.range g₁) →
          ∃ (M : ℕ) (α : Fin M → HahnSeries ℝ κ),
            Nonempty (HenselianFormθ₁ (D.withStart u g₁).field D.a α ϑ Θ (Set.range g₁))

variable (k) in
/-- **The dominating chart extension.** From `H₁` there is `ρ₀ < 1` such that every `ν ∈ L` with `ρ₀ < |ν| < 1` is the normalizer of exact formulas on `(a, α)` with `r₀ < 1`, on the same chart of `L` and with as many patches. The caller finds `ν` in the window of the start data. -/
def DominatingChartExtension : Prop :=
  ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] [Algebra k κ],
    ∀ (L : IntermediateField k (HahnSeries ℝ κ)) {N M : ℕ} (a : Fin N → HahnSeries ℝ κ)
      (α : Fin M → HahnSeries ℝ κ) {e : ℕ} (ϑ : ℝ≥0)
      (Θ : (L →+* HahnSeries ℝ κ) → (Fin e → HahnSeries ℝ κ) → (L →+* HahnSeries ℝ κ))
      (letters : Set (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ)),
      L.FG → HasLMAtAllEmbeddings L → IsGaussTuple L a (fun _ => 1) →
      ∀ H₁ : HenselianFormθ₁ L a α ϑ Θ letters,
        ∃ ρ₀ : ℝ≥0, ρ₀ < 1 ∧ ∀ ν ∈ L, ρ₀ < absVal ν → absVal ν < 1 →
          ∃ H : HenselianFormθ L (Fin.append a α) ϑ Θ,
            H.C = H₁.H.C ∧ H.ν₀ = ν ∧ H.r₀ < 1 ∧ H.m' = H₁.H.m'

/-- **The chart tower.** An evaluation of `H(C, a)` over each local contraction `π` of `H(C', a)` and each parameter `|s| ≤ ρ`, with `1 < ρ`. On the closed unit polydisc, when `|π(ν₀)| ≤ |ν₀|`, `eval π s` is `σ ∘ gen j` for a good patch `j`, with `σ` the specialization over `π` at `τ ↦ π(ν₀) s`. For `1 < |s| ≤ ρ` it is the continuation of the formulas, which the push uses. Over ball points the evaluation is a ball point, and E1 holds in the Close form at the scale `ϑ'`. -/
structure ChartTowerθ (L : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) {e : ℕ}
    (ϑ : ℝ≥0) (Θ : (L →+* Ω) → (Fin e → Ω) → (L →+* Ω)) where
  /-- The formulas. -/
  H : HenselianFormθ L a ϑ Θ
  ρ : ℝ≥0
  /-- The tower constant: the scale of the Close form of E1. -/
  ϑ' : ℝ≥0
  /-- The evaluation over a local contraction of `H(C', a)` at a parameter. -/
  eval : (chartHenselSubring H.C' a →+* Ω) → (Fin e → Ω) → (chartHenselSubring H.C a →+* Ω)
  one_lt_ρ : 1 < ρ
  ϑ'_lt_one : ϑ' < 1
  ϑ_le : ϑ ≤ ϑ'
  /-- `ϑ'` is below the fourth power of a log Jacobian bound of the chart of `L`. -/
  scale : IsCloseScale L H.C ϑ'
  /-- On the unit polydisc, the evaluation is the specialization of a good patch. -/
  eval_spec : ∀ π, IsLocalContraction π → absVal (π ⟨H.ν₀, H.ν₀_mem⟩) ≤ absVal H.ν₀ →
    ∀ s, (∀ i, absVal (s i) ≤ 1) →
      ∃ (j : Fin H.m') (σ : patchRing (chartHenselSubring H.C' a) H.τ (H.δ j) →+* Ω),
        H.good j π s ∧ IsLocalContraction σ ∧
        (∀ f : chartHenselSubring H.C' a, σ ⟨f, patchRing.left_le f.2⟩ = π f) ∧
        (∀ i, σ ⟨H.τ i, patchRing.τ_mem i⟩ = π ⟨H.ν₀, H.ν₀_mem⟩ * s i) ∧
        eval π s = σ.comp (H.gen j)
  /-- Over a ball point the evaluation is a ball point of `H(C, a)`. -/
  ballPoint : ∀ π, IsBallPoint k (chartHenselSubring H.C' a) H.C'.z 0 π →
    ∀ s, (∀ i, absVal (s i) ≤ ρ) → IsBallPoint k (chartHenselSubring H.C a) H.C.z 0 (eval π s)
  /-- The evaluation sends `a` where `π` does. -/
  eval_a : ∀ π, IsLocalContraction π → ∀ s, (∀ i, absVal (s i) ≤ ρ) →
    ∀ i (h : a i ∈ chartHenselSubring H.C a), eval π s ⟨a i, h⟩ = π ⟨a i, H.le h⟩
  /-- **E0, near.** At `s = 0` the evaluation over an isometric `π` is near `π`, with a constant below `1` for each `π`. -/
  eval_zero : ∀ π : chartHenselSubring H.C' a →+* Ω, (∀ f, absVal (π f) = absVal (f : Ω)) →
    ∃ θ : ℝ≥0, θ < 1 ∧ ∀ f : chartHenselSubring H.C a,
      absVal (eval π 0 f - π ⟨f, H.le f.2⟩) ≤ θ * absVal (f : Ω)
  /-- **E1**, in the Close form on the chart of `L` at the scale `ϑ'`, for every extension `π₂` of `eval π s` to `H(C', a)`. The multiplier `π₂(ν₀) / π(ν₀)` is a `1`-unit. -/
  eval_add : ∀ π, IsBallPoint k (chartHenselSubring H.C' a) H.C'.z 0 π →
    (∀ i (h : a i ∈ chartHenselSubring H.C' a), π ⟨a i, h⟩ = a i) →
    ∀ s s', (∀ i, absVal (s i) ≤ ρ) → (∀ i, absVal (s' i) ≤ ρ) →
    ∀ π₂ : chartHenselSubring H.C' a →+* Ω,
      IsBallPoint k (chartHenselSubring H.C' a) H.C'.z 0 π₂ →
      (∀ i (h : a i ∈ chartHenselSubring H.C' a), π₂ ⟨a i, h⟩ = a i) →
      (∀ f : chartHenselSubring H.C a, π₂ ⟨f, H.le f.2⟩ = eval π s f) →
      IsCloseOn ((↑) : chartHenselSubring H.C a → Ω) H.C ϑ'
        (eval π (s + (π₂ ⟨H.ν₀, H.ν₀_mem⟩ / π ⟨H.ν₀, H.ν₀_mem⟩) • s')) (eval π₂ s')
  /-- Over the inclusion, the values at `s` lie in the closure of `L(a)(s)`. -/
  closure : ∀ s f, ∀ ε : ℝ≥0, 0 < ε → ∃ x ∈ adjoinTuple (adjoinTuple L a) s,
    absVal (eval (chartHenselSubring H.C' a).subtype s f - x) < ε

/-- The chart tower `T` at a smaller radius `ρ' ∈ (1, T.ρ]`. -/
def ChartTowerθ.shrink {L : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {e : ℕ} {ϑ : ℝ≥0}
    {Θ : (L →+* Ω) → (Fin e → Ω) → (L →+* Ω)} (T : ChartTowerθ L a ϑ Θ) (ρ' : ℝ≥0)
    (h₁ : 1 < ρ') (h : ρ' ≤ T.ρ) : ChartTowerθ L a ϑ Θ where
  H := T.H
  ρ := ρ'
  ϑ' := T.ϑ'
  eval := T.eval
  one_lt_ρ := h₁
  ϑ'_lt_one := T.ϑ'_lt_one
  ϑ_le := T.ϑ_le
  scale := T.scale
  eval_spec := T.eval_spec
  ballPoint π hπ s hs := T.ballPoint π hπ s fun i => (hs i).trans h
  eval_a π hπ s hs := T.eval_a π hπ s fun i => (hs i).trans h
  eval_zero := T.eval_zero
  eval_add π hπ ha s s' hs hs' := T.eval_add π hπ ha s s' (fun i => (hs i).trans h)
    fun i => (hs' i).trans h
  closure := T.closure

variable (k) in
/-- **Θ3.** Start data and a normal action give, for some block constants `α`, a chart tower on `(a, α)` whose radius keeps the start flow inside its disc of convergence, `T.ρ * r(F) < 1`. The hypothesis `hG` says that the flows of `G` are isometric; it holds for `groundFixingFlows k`. Superseded by `NormalTowerStep`, which also exports the tower record and the exact agreement of the tower with its action lifts. -/
@[deprecated "use Singularity.Charts.Bridge.NormalTowerStep" (since := "2026-12-14")]
def ChartTowerStep (p n : ℕ) (G : ∀ (κ : Type u) [Field κ] [Algebra k κ],
    (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop) : Prop :=
  ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] [Algebra k κ],
    Cardinal.aleph0 < Algebra.trdeg k κ → Cardinal.mk k < Algebra.trdeg k κ →
    (∀ g, G κ g → IsIsometric g) →
      ∀ (D : Datum k κ) (hN : 0 < D.N) (u : Fin 3 → HahnSeries ℝ κ) (q₁ : ℕ)
        (g₁ : Fin q₁ → HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) (C : Chart k κ) (F : FormalFlow D.field)
        (φ : HahnSeries ℝ κ → (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ)) (κ₀ : IntermediateField k κ),
        IsStartData (G κ) n D hN u g₁ C F φ κ₀ →
        ∀ (e Dg : ℕ) (ϑ : ℝ≥0) (Θ Θi : ((D.withStart u g₁).field →+* HahnSeries ℝ κ) →
            (Fin e → HahnSeries ℝ κ) → ((D.withStart u g₁).field →+* HahnSeries ℝ κ))
          (w : (D.withStart u g₁).field),
          IsNormalActionθ p (D.withStart u g₁).field D.a e Dg ϑ Θ Θi w (Set.range g₁) →
          ∃ (M : ℕ) (α : Fin M → HahnSeries ℝ κ)
            (T : ChartTowerθ (D.withStart u g₁).field (Fin.append D.a α) ϑ Θ),
            T.ρ * F.radius < 1

end Singularity.Charts
