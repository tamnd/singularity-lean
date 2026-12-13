/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ThetaStart
import Singularity.Charts.Proof.StableTorus
import Singularity.Charts.Proof.BallPoint

/-!
# Henselian formulas and the chart tower of route Θ

This file states Θ3 of route Θ for Statement C♭ with no translations (item Θ0-ii of Statement C, part b). From start data and a normal action `Θ` on the points of `L`, Θ3 gives exact Henselian formulas of `Θ` and then a chart tower: an evaluation of the henselian chart ring at parameters of norm up to some `ρ > 1` (L2). The push of Θ4 uses the tower beyond the unit polydisc.

The formulas live on finitely many patches. Each patch `gen j` is an exact ring hom from `H(C, a)` to `H(C', (a, τ))`, where the chart `C'` dominates the chart `C` of `L` and `τ` is a Gauss tuple standing for `ν₀ s`. A patch that is good at `(π, s)` specializes, at `τ ↦ π(ν₀) s`, to a ball point that is `Θ` at `s` up to `ϑ`, and the good sets cover the closed unit polydisc.

## Main definitions

* `Charts.HenselianFormθ`: exact Henselian formulas of `Θ` on patches.
* `Charts.HenselianFormθ₁`: the formulas with `ν₀ = 1` and `r₀ = 1`, together with condition X1 on the letters.
* `Charts.ExactFormulasStep`: H3, the formulas `HenselianFormθ₁` from start data and a normal action.
* `Charts.DominatingChartExtension`: the formulas with normalizer `ν` and `r₀ < 1` for every `ν ∈ L` with `ρ₀ < |ν| < 1`.
* `Charts.ChartTowerθ`: the chart tower.
* `Charts.ChartTowerStep`: Θ3, a chart tower whose radius keeps the start flow inside its disc of convergence.

## The choices

* Condition X1 is in the weak form `HenselianFormθ₁.dominates`: for every letter `g` and every chart `C''` that dominates the chart of the formulas, some chart `C_g` dominates `C''`, receives `g(H(C'', a))`, and holds the units `g(z''_i) / z''_i`. The strong form, every letter stable at the chart of the formulas, is not asked.
* The chart `C'` of the formulas may differ from the chart `C` of `L`, as the deepest chart of the patches.
* E0 holds exactly (`HenselianFormθ.gen_zero`, `ChartTowerθ.eval_zero`). E1 is asked for every extension `π₂` (`ChartTowerθ.eval_add`), with one constant `ϑ' < 1`. E2, the inverse, is a lemma of the files that prove Θ3, not a field.
* The tuple `a` is any finite tuple, so it may carry extra block constants.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-- Exact Henselian formulas of `Θ` on finitely many patches. The variable is `X = ν₀ s`. The formulas live on a chart `C'` that dominates the chart `C` of `L`, and each patch `gen j` is an exact ring hom from `H(C, a)` to `H(C', (a, τ))`. The predicate `good j π s` says that patch `j` is good at `(π, s)`: there its specialization at `τ ↦ π(ν₀) s` is a ball point, and it is `Θ` at `s` up to `ϑ`. The good sets cover the closed unit polydisc, and patch `0` is the identity at `s = 0`. -/
structure HenselianFormθ (L : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) {e : ℕ}
    (ϑ : ℝ≥0) (Θ : (L →+* Ω) → (Fin e → Ω) → (L →+* Ω)) where
  /-- The chart of `L`. -/
  C : Chart k κ
  /-- The chart of the formulas. -/
  C' : Chart k κ
  /-- The normalizer. -/
  ν₀ : Ω
  /-- The radius of `τ`. -/
  r₀ : ℝ≥0
  /-- The variables of the formulas, standing for `ν₀ s`. -/
  τ : Fin e → Ω
  /-- The number of patches. -/
  m' : ℕ
  /-- The patches. -/
  gen : Fin m' → (chartHenselSubring C a →+* chartHenselSubring C' (Fin.append a τ))
  /-- Patch `j` is good at `(π, s)`. -/
  good : Fin m' → (chartHenselSubring C' a →+* Ω) → (Fin e → Ω) → Prop
  chart : IsMonomialChart L C
  chart' : IsMonomialChart L C'
  /-- `C'` dominates `C`. -/
  le : chartHenselSubring C a ≤ chartHenselSubring C' a
  le_τ : chartHenselSubring C' a ≤ chartHenselSubring C' (Fin.append a τ)
  ν₀_mem : ν₀ ∈ chartHenselSubring C' a
  ν₀_adapted : IsAdapted C' ν₀
  ν₀_ne : ν₀ ≠ 0
  ν₀_le : absVal ν₀ ≤ 1
  r₀_pos : 0 < r₀
  r₀_le_one : r₀ ≤ 1
  /-- `τ` is a Gauss tuple of radius `r₀` over `L(a)`. -/
  gauss : IsGaussTuple (adjoinTuple L a) τ fun _ => r₀
  τ_mem : ∀ i, τ i ∈ chartHenselSubring C' (Fin.append a τ)
  m'_pos : 0 < m'
  /-- Every patch fixes `a`. -/
  gen_a : ∀ j i (h : a i ∈ chartHenselSubring C a), (gen j ⟨a i, h⟩ : Ω) = a i
  /-- Every patch multiplies each coordinate by a unit of residue `1`. -/
  gen_unit : ∀ j i (h : C.z i ∈ chartHenselSubring C a),
    (gen j ⟨C.z i, h⟩ : Ω) / C.z i ∈ chartHenselSubring C' (Fin.append a τ) ∧
      absVal ((gen j ⟨C.z i, h⟩ : Ω) / C.z i - 1) < 1
  /-- **Covering.** Over every ball point `π` of `H(C', a)` fixing `a`, every `|s| ≤ 1` has a good patch. -/
  cover : ∀ π : chartHenselSubring C' a →+* Ω,
    IsBallPoint k (chartHenselSubring C' a) C'.z 0 π →
    (∀ i (h : a i ∈ chartHenselSubring C' a), π ⟨a i, h⟩ = a i) →
    ∀ s : Fin e → Ω, (∀ i, absVal (s i) ≤ 1) → ∃ j, good j π s
  /-- On a good patch the specialization at `τ ↦ π(ν₀) s` exists, and `gen j` followed by it is a ball point of `H(C, a)`. -/
  good_spec : ∀ j (π : chartHenselSubring C' a →+* Ω),
    IsBallPoint k (chartHenselSubring C' a) C'.z 0 π →
    (∀ i (h : a i ∈ chartHenselSubring C' a), π ⟨a i, h⟩ = a i) →
    ∀ s, good j π s →
      ∃ σ : chartHenselSubring C' (Fin.append a τ) →+* Ω,
        IsBallPoint k (chartHenselSubring C' (Fin.append a τ)) C'.z 0 σ ∧
        (∀ f : chartHenselSubring C' a, σ ⟨f, le_τ f.2⟩ = π f) ∧
        (∀ i, σ ⟨τ i, τ_mem i⟩ = π ⟨ν₀, ν₀_mem⟩ * s i) ∧
        IsBallPoint k (chartHenselSubring C a) C.z 0 (σ.comp (gen j))
  /-- **E0, exact.** Patch `0` is good at `s = 0`, and there `gen 0` followed by the specialization is `π` itself. -/
  gen_zero : ∀ π : chartHenselSubring C' a →+* Ω,
    IsBallPoint k (chartHenselSubring C' a) C'.z 0 π →
    (∀ i (h : a i ∈ chartHenselSubring C' a), π ⟨a i, h⟩ = a i) →
    good ⟨0, m'_pos⟩ π 0 ∧
      ∀ σ : chartHenselSubring C' (Fin.append a τ) →+* Ω,
        (∀ f : chartHenselSubring C' a, σ ⟨f, le_τ f.2⟩ = π f) → (∀ i, σ ⟨τ i, τ_mem i⟩ = 0) →
          σ.comp (gen ⟨0, m'_pos⟩) = π.comp (Subring.inclusion le)
  /-- **The scale.** Over a ball point `π` of `H(C', a)` fixing `a`, and a point `P` of `L` that agrees with `π` on `L ∩ H(C, a)`, a good patch at `s` turns into `Θ` at `s`, up to `ϑ`. -/
  spec : ∀ j (π : chartHenselSubring C' a →+* Ω),
    IsBallPoint k (chartHenselSubring C' a) C'.z 0 π →
    (∀ i (h : a i ∈ chartHenselSubring C' a), π ⟨a i, h⟩ = a i) →
    ∀ P : L →+* Ω, (∀ (f : chartHenselSubring C a) (hf : (f : Ω) ∈ L), P ⟨f, hf⟩ = π ⟨f, le f.2⟩) →
    ∀ s : Fin e → Ω, (∀ i, absVal (s i) ≤ 1) → good j π s →
    ∀ σ : chartHenselSubring C' (Fin.append a τ) →+* Ω,
      IsBallPoint k (chartHenselSubring C' (Fin.append a τ)) C'.z 0 σ →
      (∀ f : chartHenselSubring C' a, σ ⟨f, le_τ f.2⟩ = π f) →
      (∀ i, σ ⟨τ i, τ_mem i⟩ = π ⟨ν₀, ν₀_mem⟩ * s i) →
      ∀ (f : chartHenselSubring C a) (hf : (f : Ω) ∈ L),
        absVal (σ (gen j f) - Θ P s ⟨f, hf⟩) ≤ ϑ * absVal (f : Ω)

/-- **H₁**, the formulas with `ν₀ = 1` and `r₀ = 1`, the output of H3. Condition X1 (`dominates`) is in the weak form: for every letter `g` and every monomial chart `C''` of `L` that dominates the chart of the formulas, some chart `C_g` dominates `C''`, contains `g(H(C'', a))`, and holds `g(z''_i) / z''_i`, of absolute value `1`, for every coordinate `z''_i` of `C''`. The strong form, `IsStableAt H.C a g` for every letter, implies it and is not asked. -/
structure HenselianFormθ₁ (L : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) {e : ℕ}
    (ϑ : ℝ≥0) (Θ : (L →+* Ω) → (Fin e → Ω) → (L →+* Ω)) (letters : Set (Ω ≃+* Ω)) where
  /-- The formulas. -/
  H : HenselianFormθ L a ϑ Θ
  ν₀_eq : H.ν₀ = 1
  r₀_eq : H.r₀ = 1
  /-- **X1**, weak form. -/
  dominates : ∀ g ∈ letters, ∀ C'' : Chart k κ, IsMonomialChart L C'' →
    chartHenselSubring H.C a ≤ chartHenselSubring C'' a → ∃ Cg : Chart k κ,
      chartHenselSubring C'' a ≤ chartHenselSubring Cg a ∧
      (∀ f ∈ chartHenselSubring C'' a, g f ∈ chartHenselSubring Cg a) ∧
      ∀ i, g (C''.z i) / C''.z i ∈ chartHenselSubring Cg a ∧ absVal (g (C''.z i) / C''.z i) = 1

variable (k) in
/-- **H3.** Start data and a normal action give exact formulas `H₁`, with condition X1 for the letters `Set.range g₁`. The hypothesis `hG` says that the flows of `G` are isometric. -/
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
          Nonempty (HenselianFormθ₁ (D.withStart u g₁).field D.a ϑ Θ (Set.range g₁))

variable (k) in
/-- **The dominating chart extension** (the radius bound (L2), per patch). From `H₁` there is `ρ₀ < 1` such that every `ν ∈ L` with `ρ₀ < |ν| < 1` is the normalizer of exact formulas with `r₀ < 1`, on the same chart of `L` and with as many patches. The caller finds `ν` in the window of the start data. -/
def DominatingChartExtension : Prop :=
  ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] [Algebra k κ],
    ∀ (L : IntermediateField k (HahnSeries ℝ κ)) {N : ℕ} (a : Fin N → HahnSeries ℝ κ) {e : ℕ}
      (ϑ : ℝ≥0) (Θ : (L →+* HahnSeries ℝ κ) → (Fin e → HahnSeries ℝ κ) → (L →+* HahnSeries ℝ κ))
      (letters : Set (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ)),
      L.FG → HasLMAtAllEmbeddings L → IsGaussTuple L a (fun _ => 1) →
      ∀ H₁ : HenselianFormθ₁ L a ϑ Θ letters,
        ∃ ρ₀ : ℝ≥0, ρ₀ < 1 ∧ ∀ ν ∈ L, ρ₀ < absVal ν → absVal ν < 1 →
          ∃ H : HenselianFormθ L a ϑ Θ, H.C = H₁.H.C ∧ H.ν₀ = ν ∧ H.r₀ < 1 ∧ H.m' = H₁.H.m'

/-- **The chart tower.** For every ball point `π` of `H(C', a)` fixing `a` and every `|s| ≤ ρ`, where `1 < ρ` and `ρ |ν₀| < 1`, `eval π s` is `σ ∘ gen j` for a patch `j`, with `σ` the specialization over `π` at `τ ↦ π(ν₀) s`. For `|s| ≤ 1` the patch is good, so `eval π s` is `Θ` at `s` up to `ϑ`. For `1 < |s| ≤ ρ` it is the continuation by the formulas, which the push uses. -/
structure ChartTowerθ (L : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) {e : ℕ}
    (ϑ : ℝ≥0) (Θ : (L →+* Ω) → (Fin e → Ω) → (L →+* Ω)) where
  /-- The formulas. -/
  H : HenselianFormθ L a ϑ Θ
  /-- The radius of the tower. -/
  ρ : ℝ≥0
  /-- The tower constant, for E1 and the ball correspondence. -/
  ϑ' : ℝ≥0
  /-- The evaluation over a ball point of `H(C', a)` at a parameter. -/
  eval : (chartHenselSubring H.C' a →+* Ω) → (Fin e → Ω) → (chartHenselSubring H.C a →+* Ω)
  one_lt_ρ : 1 < ρ
  ρ_mul_ν₀ : ρ * absVal H.ν₀ < 1
  r₀_lt_one : H.r₀ < 1
  ϑ'_lt_one : ϑ' < 1
  ϑ_le : ϑ ≤ ϑ'
  /-- The evaluation is a specialization of a patch, good on the unit polydisc. -/
  eval_spec : ∀ π, IsBallPoint k (chartHenselSubring H.C' a) H.C'.z 0 π →
    (∀ i (h : a i ∈ chartHenselSubring H.C' a), π ⟨a i, h⟩ = a i) →
    ∀ s, (∀ i, absVal (s i) ≤ ρ) →
      ∃ (j : Fin H.m') (σ : chartHenselSubring H.C' (Fin.append a H.τ) →+* Ω),
        ((∀ i, absVal (s i) ≤ 1) → H.good j π s) ∧
        IsBallPoint k (chartHenselSubring H.C' (Fin.append a H.τ)) H.C'.z 0 σ ∧
        (∀ f : chartHenselSubring H.C' a, σ ⟨f, H.le_τ f.2⟩ = π f) ∧
        (∀ i, σ ⟨H.τ i, H.τ_mem i⟩ = π ⟨H.ν₀, H.ν₀_mem⟩ * s i) ∧
        eval π s = σ.comp (H.gen j)
  /-- The evaluation is a ball point of `H(C, a)`. -/
  ballPoint : ∀ π, IsBallPoint k (chartHenselSubring H.C' a) H.C'.z 0 π →
    (∀ i (h : a i ∈ chartHenselSubring H.C' a), π ⟨a i, h⟩ = a i) →
    ∀ s, (∀ i, absVal (s i) ≤ ρ) → IsBallPoint k (chartHenselSubring H.C a) H.C.z 0 (eval π s)
  /-- The evaluation fixes `a`. -/
  eval_a : ∀ π, IsBallPoint k (chartHenselSubring H.C' a) H.C'.z 0 π →
    (∀ i (h : a i ∈ chartHenselSubring H.C' a), π ⟨a i, h⟩ = a i) →
    ∀ s, (∀ i, absVal (s i) ≤ ρ) →
      ∀ i (h : a i ∈ chartHenselSubring H.C a), eval π s ⟨a i, h⟩ = a i
  /-- **E0, exact.** At `s = 0` the evaluation is `π`. -/
  eval_zero : ∀ π, IsBallPoint k (chartHenselSubring H.C' a) H.C'.z 0 π →
    (∀ i (h : a i ∈ chartHenselSubring H.C' a), π ⟨a i, h⟩ = a i) →
    eval π 0 = π.comp (Subring.inclusion H.le)
  /-- **E1**, for every extension `π₂` of `eval π s` to `H(C', a)`. The multiplier `π₂(ν₀) / π(ν₀)` is a `1`-unit. -/
  eval_add : ∀ π, IsBallPoint k (chartHenselSubring H.C' a) H.C'.z 0 π →
    (∀ i (h : a i ∈ chartHenselSubring H.C' a), π ⟨a i, h⟩ = a i) →
    ∀ s s', (∀ i, absVal (s i) ≤ ρ) → (∀ i, absVal (s' i) ≤ ρ) →
    ∀ π₂ : chartHenselSubring H.C' a →+* Ω,
      IsBallPoint k (chartHenselSubring H.C' a) H.C'.z 0 π₂ →
      (∀ i (h : a i ∈ chartHenselSubring H.C' a), π₂ ⟨a i, h⟩ = a i) →
      (∀ f : chartHenselSubring H.C a, π₂ ⟨f, H.le f.2⟩ = eval π s f) →
      ∀ f : chartHenselSubring H.C a,
        absVal (eval π₂ s' f - eval π (s + (π₂ ⟨H.ν₀, H.ν₀_mem⟩ / π ⟨H.ν₀, H.ν₀_mem⟩) • s') f) ≤
          ϑ' * absVal (f : Ω)
  /-- Over the inclusion, the values at `s` lie in the closure of `L(a)(s)`. -/
  closure : ∀ s f, ∀ ε : ℝ≥0, 0 < ε → ∃ x ∈ adjoinTuple (adjoinTuple L a) s,
    absVal (eval (chartHenselSubring H.C' a).subtype s f - x) < ε

variable (k) in
/-- **Θ3.** Start data and a normal action give a chart tower whose radius keeps the start flow inside its disc of convergence, `T.ρ * r(F) < 1`. The hypothesis `hG` says that the flows of `G` are isometric; it holds for `groundFixingFlows k`. -/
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
          ∃ T : ChartTowerθ (D.withStart u g₁).field D.a ϑ Θ, T.ρ * F.radius < 1

end Singularity.Charts
