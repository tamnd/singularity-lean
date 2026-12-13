/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ThetaTower

/-!
# The outer tower of route Θ

This file states H2′ of route Θ for Statement C♭ (item Θ3). The formulas `H₁` of H3 have
normalizer `ν₀ = 1` and radius `r₀ = 1`, and they may have poles on the unit circle. They carry the
chart tower on the closed unit polydisc. The open annulus `1 < max_i |s_i| ≤ ρ` is carried by an
outer tower: patch rings at the outer tuple `(τ, ν / τ_i)`, with `τ` Gauss of radius `ρ |ν|` and
standing for `ν s`. There `ν / τ_i` goes to `1 / s_i`, of absolute value below `1`, so a pole
factor `1 - c / s_i` of `H₁` becomes the unit `1 - (ν / τ_i) c`.

A single patch ring at radius `r₀ < 1` cannot do this. If `|δ(τ)| = 1` and `τ` is Gauss of radius
`r₀ < 1`, then `|δ(0)| = 1`, so the patch has no pole on the whole disc of radius `ρ`. This is
why the outer tower has its own tuple.

## Main definitions

* `Charts.outerTuple`, `Charts.outerPoint`: the outer tuple of coordinate `i` and its value at
  `(π(ν), s)`.
* `Charts.goodOut`: an outer patch is good at `(π, s)`.
* `Charts.HenselianFormθ.IsEvalAt`: a value of the formulas at `(π, s)`, from a good patch.
* `Charts.IsTowerEvalAux`: a value of the split tower at `(π, s)`, inner or outer.
* `Charts.OuterTowerθ`: the outer tower of formulas `H`.
* `Charts.HenselianFormθ.IsAxisTranslation`, `Charts.OuterTowerθ.IsAxisTranslation`: along an axis,
  the patches translate one coordinate of a chart `C₀` and fix the others.
* `Charts.OuterExtension`: H2′, an outer tower of `H₁` for every normalizer in a window.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-- The outer tuple of coordinate `i`: `τ` followed by `ν / τ_i`. -/
noncomputable def outerTuple {e : ℕ} (τ : Fin e → Ω) (ν : Ω) (i : Fin e) : Fin (e + 1) → Ω :=
  Fin.snoc (α := fun _ => Ω) τ (ν / τ i)

/-- The outer point of `(π(ν), s)` for coordinate `i`: `τ ↦ π(ν) s` and `ν / τ_i ↦ 1 / s_i`. -/
noncomputable def outerPoint {e : ℕ} (πν : Ω) (s : Fin e → Ω) (i : Fin e) : Fin (e + 1) → Ω :=
  Fin.snoc (α := fun _ => Ω) (fun l => πν * s l) (s i)⁻¹

/-- Outer patch `j`, on coordinate `c j`, is good at `(π, s)`: `s_{c j}` is a largest coordinate,
`|s_{c j}| > 1`, and `δ_j` has absolute value `1` at the outer point. -/
def goodOut {S : Subring Ω} {e m : ℕ} (δ : Fin m → MvPolynomial (Fin (e + 1)) S)
    (c : Fin m → Fin e) {ν : Ω} (hν : ν ∈ S) (j : Fin m) (π : S →+* Ω) (s : Fin e → Ω) : Prop :=
  1 < absVal (s (c j)) ∧ (∀ l, absVal (s l) ≤ absVal (s (c j))) ∧
    absVal (MvPolynomial.eval₂ π (outerPoint (π ⟨ν, hν⟩) s (c j)) (δ j)) = 1

/-- `g` is a value of the formulas `H` at `(π, s)`: the specialization of a good patch. -/
def HenselianFormθ.IsEvalAt {L : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {e : ℕ}
    {ϑ : ℝ≥0} {Θ : (L →+* Ω) → (Fin e → Ω) → (L →+* Ω)} (H : HenselianFormθ L a ϑ Θ)
    (π : chartHenselSubring H.C' a →+* Ω) (s : Fin e → Ω)
    (g : chartHenselSubring H.C a →+* Ω) : Prop :=
  ∃ (j : Fin H.m') (σ : patchRing (chartHenselSubring H.C' a) H.τ (H.δ j) →+* Ω),
    H.good j π s ∧ IsLocalContraction σ ∧
    (∀ f : chartHenselSubring H.C' a, σ ⟨f, patchRing.left_le f.2⟩ = π f) ∧
    (∀ i, σ ⟨H.τ i, patchRing.τ_mem i⟩ = π ⟨H.ν₀, H.ν₀_mem⟩ * s i) ∧ g = σ.comp (H.gen j)

/-- `g` is a value of the split tower at `(π, s)`, for `π` on `H(C'', a)`. On the closed unit
polydisc it is a value of `H`. Beyond it, it is the specialization of a good outer patch. -/
def IsTowerEvalAux {L : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {e : ℕ} {ϑ : ℝ≥0}
    {Θ : (L →+* Ω) → (Fin e → Ω) → (L →+* Ω)} (H : HenselianFormθ L a ϑ Θ) (C'' : Chart k κ)
    (le'' : chartHenselSubring H.C' a ≤ chartHenselSubring C'' a) (ν : Ω)
    (ν_mem : ν ∈ chartHenselSubring C'' a) (τ : Fin e → Ω) {m : ℕ} (coord : Fin m → Fin e)
    (δ : Fin m → MvPolynomial (Fin (e + 1)) (chartHenselSubring C'' a))
    (gen : ∀ j, chartHenselSubring H.C a →+*
      patchRing (chartHenselSubring C'' a) (outerTuple τ ν (coord j)) (δ j))
    (π : chartHenselSubring C'' a →+* Ω) (s : Fin e → Ω)
    (g : chartHenselSubring H.C a →+* Ω) : Prop :=
  ((∀ i, absVal (s i) ≤ 1) ∧ H.IsEvalAt (π.comp (Subring.inclusion le'')) s g) ∨
    ((∃ i, 1 < absVal (s i)) ∧
      ∃ (j : Fin m) (σ : patchRing (chartHenselSubring C'' a) (outerTuple τ ν (coord j)) (δ j) →+* Ω),
        goodOut δ coord ν_mem j π s ∧ IsLocalContraction σ ∧
        (∀ f : chartHenselSubring C'' a, σ ⟨f, patchRing.left_le f.2⟩ = π f) ∧
        (∀ l, σ ⟨outerTuple τ ν (coord j) l, patchRing.τ_mem l⟩ =
          outerPoint (π ⟨ν, ν_mem⟩) s (coord j) l) ∧
        g = σ.comp (gen j))

/-- **The outer tower of `H`**, the output of H2′. It has a chart `C''` above `H.C'` and an adapted
`ν` with `ρ |ν| < 1`, and `τ` is Gauss of radius `ρ |ν|` and stands for `ν s`. Outer patch `j` sits on
coordinate `coord j`, on the patch ring of `δ_j` at `outerTuple τ ν (coord j)`. The good sets cover
`1 < max |s_i| ≤ ρ` over local contractions with `|π(ν)| ≤ |ν|`, and good patches specialize. Over
ball points the outer values are ball points. E1 holds against `H` across the seam `|s| = 1`. Over
the inclusion, the outer values lie in the closure of `L(a)(s)` and are one Laurent series at Gauss
tuples of radius in `(1, ρ]`. -/
structure OuterTowerθ {L : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {e : ℕ} {ϑ : ℝ≥0}
    {Θ : (L →+* Ω) → (Fin e → Ω) → (L →+* Ω)} (H : HenselianFormθ L a ϑ Θ) where
  /-- The chart of the outer patches. -/
  C'' : Chart k κ
  chart'' : IsMonomialChart L C''
  le'' : chartHenselSubring H.C' a ≤ chartHenselSubring C'' a
  /-- The normalizer: `τ` stands for `ν s`. -/
  ν : Ω
  ν_mem : ν ∈ chartHenselSubring C'' a
  ν_adapted : IsAdapted C'' ν
  ν_ne : ν ≠ 0
  ν_lt_one : absVal ν < 1
  ρ : ℝ≥0
  one_lt_ρ : 1 < ρ
  ρ_mul_ν : ρ * absVal ν < 1
  /-- The tower constant, for E1 across the seam. -/
  ϑ' : ℝ≥0
  ϑ'_lt_one : ϑ' < 1
  ϑ_le : ϑ ≤ ϑ'
  τ : Fin e → Ω
  /-- `τ` is a Gauss tuple of radius `ρ |ν|` over `L(a)`. -/
  gauss : IsGaussTuple (adjoinTuple L a) τ fun _ => ρ * absVal ν
  m : ℕ
  /-- The coordinate of each outer patch, the one that is largest on its good set. -/
  coord : Fin m → Fin e
  /-- The denominator of each outer patch. -/
  δ : Fin m → MvPolynomial (Fin (e + 1)) (chartHenselSubring C'' a)
  gen : ∀ j, chartHenselSubring H.C a →+*
    patchRing (chartHenselSubring C'' a) (outerTuple τ ν (coord j)) (δ j)
  δ_abs : ∀ j, absVal (MvPolynomial.eval₂ (chartHenselSubring C'' a).subtype
    (outerTuple τ ν (coord j)) (δ j)) = 1
  gen_a : ∀ j i (h : a i ∈ chartHenselSubring H.C a), (gen j ⟨a i, h⟩ : Ω) = a i
  gen_near : ∀ j (f : chartHenselSubring H.C a), absVal ((gen j f : Ω) - (f : Ω)) < 1
  gen_unit : ∀ j i (h : H.C.z i ∈ chartHenselSubring H.C a),
    (gen j ⟨H.C.z i, h⟩ : Ω) / H.C.z i ∈
        patchRing (chartHenselSubring C'' a) (outerTuple τ ν (coord j)) (δ j) ∧
      absVal ((gen j ⟨H.C.z i, h⟩ : Ω) / H.C.z i - 1) < 1
  /-- **Outer covering.** Over a local contraction `π` with `|π(ν)| ≤ |ν|`, every `s` with
  `1 < max |s_i| ≤ ρ` has a good outer patch. -/
  cover : ∀ π : chartHenselSubring C'' a →+* Ω, IsLocalContraction π →
    absVal (π ⟨ν, ν_mem⟩) ≤ absVal ν → ∀ s : Fin e → Ω, (∀ i, absVal (s i) ≤ ρ) →
      (∃ i, 1 < absVal (s i)) → ∃ j, goodOut δ coord ν_mem j π s
  /-- On a good outer patch, the specialization over `π` at the outer point exists. -/
  good_spec : ∀ j (π : chartHenselSubring C'' a →+* Ω), IsLocalContraction π →
    absVal (π ⟨ν, ν_mem⟩) ≤ absVal ν → ∀ s : Fin e → Ω, (∀ i, absVal (s i) ≤ ρ) →
      goodOut δ coord ν_mem j π s →
      ∃ σ : patchRing (chartHenselSubring C'' a) (outerTuple τ ν (coord j)) (δ j) →+* Ω,
        IsLocalContraction σ ∧
        (∀ f : chartHenselSubring C'' a, σ ⟨f, patchRing.left_le f.2⟩ = π f) ∧
        ∀ l, σ ⟨outerTuple τ ν (coord j) l, patchRing.τ_mem l⟩ =
          outerPoint (π ⟨ν, ν_mem⟩) s (coord j) l
  /-- Over a ball point, every outer value is a ball point of `H(C, a)`. -/
  ballPoint : ∀ π : chartHenselSubring C'' a →+* Ω,
    IsBallPoint k (chartHenselSubring C'' a) C''.z 0 π → ∀ s : Fin e → Ω,
      (∀ i, absVal (s i) ≤ ρ) → (∃ i, 1 < absVal (s i)) → ∀ g : chartHenselSubring H.C a →+* Ω,
      IsTowerEvalAux H C'' le'' ν ν_mem τ coord δ gen π s g →
      IsBallPoint k (chartHenselSubring H.C a) H.C.z 0 g
  /-- **E1 across the seam.** For ball points `π, π₂` of `H(C'', a)` that fix `a`, with `π₂`
  extending the tower value at `(π, s)`, the tower value at `(π₂, s')` is `ϑ'`-near the tower value
  at `(π, s + s')`, when one of `s`, `s'`, `s + s'` is outside the closed unit polydisc. -/
  add : ∀ π π₂ : chartHenselSubring C'' a →+* Ω,
    IsBallPoint k (chartHenselSubring C'' a) C''.z 0 π →
    IsBallPoint k (chartHenselSubring C'' a) C''.z 0 π₂ →
    (∀ i (h : a i ∈ chartHenselSubring C'' a), π ⟨a i, h⟩ = a i) →
    (∀ i (h : a i ∈ chartHenselSubring C'' a), π₂ ⟨a i, h⟩ = a i) →
    ∀ s s' : Fin e → Ω, (∀ i, absVal (s i) ≤ ρ) → (∀ i, absVal (s' i) ≤ ρ) →
    (∀ i, absVal (s i + s' i) ≤ ρ) →
    ((∃ i, 1 < absVal (s i)) ∨ (∃ i, 1 < absVal (s' i)) ∨ (∃ i, 1 < absVal (s i + s' i))) →
    ∀ g g₂ g₃ : chartHenselSubring H.C a →+* Ω,
      IsTowerEvalAux H C'' le'' ν ν_mem τ coord δ gen π s g →
      (∀ f : chartHenselSubring H.C a, π₂ ⟨f, le'' (H.le f.2)⟩ = g f) →
      IsTowerEvalAux H C'' le'' ν ν_mem τ coord δ gen π₂ s' g₂ →
      IsTowerEvalAux H C'' le'' ν ν_mem τ coord δ gen π (s + s') g₃ →
      ∀ f : chartHenselSubring H.C a, absVal (g₂ f - g₃ f) ≤ ϑ' * absVal (f : Ω)
  /-- Over the inclusion, the outer values at `s` lie in the closure of `L(a)(s)`. -/
  closure : ∀ s : Fin e → Ω, (∀ i, absVal (s i) ≤ ρ) → (∃ i, 1 < absVal (s i)) →
    ∀ g : chartHenselSubring H.C a →+* Ω,
      IsTowerEvalAux H C'' le'' ν ν_mem τ coord δ gen (chartHenselSubring C'' a).subtype s g →
      ∀ f, ∀ ε : ℝ≥0, 0 < ε → ∃ x ∈ adjoinTuple (adjoinTuple L a) s, absVal (g f - x) < ε
  /-- **Laurent.** Over the inclusion, at Gauss tuples of common radius `t ∈ (1, ρ]` over `L(a)`, and
  at every `s` with `|s_{i₀}| = t` and `|s_j| ≤ t` (the region of the outer patch `i₀`, axis points
  included), the outer values of `f` are the sum of one Laurent series, with coefficients bounded by
  `|f|` that are limits of elements of `L(a)`. -/
  laurent : ∀ f : chartHenselSubring H.C a, ∃ b : (Fin e → ℤ) → Ω,
    (∀ n, absVal (b n) ≤ absVal (f : Ω)) ∧
    (∀ n, ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ adjoinTuple L a, absVal (b n - y) < ε) ∧
    (∀ t : ℝ≥0, 1 < t → t ≤ ρ → ∀ s : Fin e → Ω, IsGaussTuple (adjoinTuple L a) s (fun _ => t) →
    ∀ g : chartHenselSubring H.C a →+* Ω,
      IsTowerEvalAux H C'' le'' ν ν_mem τ coord δ gen (chartHenselSubring C'' a).subtype s g →
      ∀ ε : ℝ≥0, 0 < ε → ∃ M : Finset (Fin e → ℤ), ∀ M' : Finset (Fin e → ℤ), M ⊆ M' →
        absVal (g f - ∑ n ∈ M', b n * ∏ i, s i ^ n i) < ε) ∧
    ∀ t : ℝ≥0, 1 < t → t ≤ ρ → ∀ (i₀ : Fin e) (s : Fin e → Ω), absVal (s i₀) = t →
    (∀ j, absVal (s j) ≤ t) → ∀ g : chartHenselSubring H.C a →+* Ω,
      IsTowerEvalAux H C'' le'' ν ν_mem τ coord δ gen (chartHenselSubring C'' a).subtype s g →
      ∀ ε : ℝ≥0, 0 < ε → ∃ M : Finset (Fin e → ℤ), ∀ M' : Finset (Fin e → ℤ), M ⊆ M' →
        absVal (g f - ∑ n ∈ M', b n * ∏ i, s i ^ n i) < ε

/-- **The formulas translate coordinate `l` of `C₀` on the axis `i₀`.** Every patch fixes `k`, and
at every specialization over the inclusion that sends `τ_i` to `0` for `i ≠ i₀` it fixes the other
coordinates of `C₀` and moves `y_l` to `y_l + β σ(τ_{i₀})`. For `H₁`, with `τ` standing for `s`,
`β = N_l b` is the start flow at `σ b` along the axis. -/
def HenselianFormθ.IsAxisTranslation {L : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {e : ℕ}
    {ϑ : ℝ≥0} {Θ : (L →+* Ω) → (Fin e → Ω) → (L →+* Ω)} (H : HenselianFormθ L a ϑ Θ) (i₀ : Fin e)
    (C₀ : Chart k κ) (l : C₀.Idx) (β : Ω) : Prop :=
  ∀ j, (∀ (c : k) (h : algebraMap k Ω c ∈ chartHenselSubring H.C a),
    (H.gen j ⟨algebraMap k Ω c, h⟩ : Ω) = algebraMap k Ω c) ∧
  ∀ σ : patchRing (chartHenselSubring H.C' a) H.τ (H.δ j) →+* Ω,
    (∀ f : chartHenselSubring H.C' a, σ ⟨f, patchRing.left_le f.2⟩ = (f : Ω)) →
    (∀ i, i ≠ i₀ → σ ⟨H.τ i, patchRing.τ_mem i⟩ = 0) →
    (∀ m, m ≠ l → ∀ h : C₀.coord m ∈ chartHenselSubring H.C a,
      σ (H.gen j ⟨C₀.coord m, h⟩) = C₀.coord m) ∧
    ∀ h : C₀.coord l ∈ chartHenselSubring H.C a,
      σ (H.gen j ⟨C₀.coord l, h⟩) = C₀.coord l + β * σ ⟨H.τ i₀, patchRing.τ_mem i₀⟩

/-- **Outer patch `j` translates coordinate `l` of `C₀` on its axis.** `gen j` fixes `k`
(`gen_coeff`). At every specialization `σ` of the patch ring over the inclusion that sends `τ_i` to
`0` for `i ≠ coord j`, that is at the axis points of coordinate `coord j`, `gen j` fixes the other
coordinates of `C₀` (`gen_fix`) and moves `y_l` to `y_l + β σ(τ_{coord j})`. On the polynomials in
the coordinates of `C₀` the patch is then the translation of `y_l` there. With `β = N_l b / ν` this
is the start flow at `σ b`, which the witness of the push needs. -/
def OuterTowerθ.IsAxisTranslation {L : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {e : ℕ}
    {ϑ : ℝ≥0} {Θ : (L →+* Ω) → (Fin e → Ω) → (L →+* Ω)} {H : HenselianFormθ L a ϑ Θ}
    (O : OuterTowerθ H) (j : Fin O.m) (C₀ : Chart k κ) (l : C₀.Idx) (β : Ω) : Prop :=
  (∀ (c : k) (h : algebraMap k Ω c ∈ chartHenselSubring H.C a),
    (O.gen j ⟨algebraMap k Ω c, h⟩ : Ω) = algebraMap k Ω c) ∧
  ∀ σ : patchRing (chartHenselSubring O.C'' a) (outerTuple O.τ O.ν (O.coord j)) (O.δ j) →+* Ω,
    (∀ f : chartHenselSubring O.C'' a, σ ⟨f, patchRing.left_le f.2⟩ = (f : Ω)) →
    (∀ i, i ≠ O.coord j → σ ⟨outerTuple O.τ O.ν (O.coord j) i.castSucc, patchRing.τ_mem _⟩ = 0) →
    (∀ m, m ≠ l → ∀ h : C₀.coord m ∈ chartHenselSubring H.C a,
      σ (O.gen j ⟨C₀.coord m, h⟩) = C₀.coord m) ∧
    ∀ h : C₀.coord l ∈ chartHenselSubring H.C a,
      σ (O.gen j ⟨C₀.coord l, h⟩) = C₀.coord l +
        β * σ ⟨outerTuple O.τ O.ν (O.coord j) (O.coord j).castSucc, patchRing.τ_mem _⟩

variable (k) in
/-- **H2′.** From the formulas `H₁` there is `ρ₀ < 1` such that every `ν ∈ L` with
`ρ₀ < |ν| < 1` is the normalizer of an outer tower of `H₁`, and for each `b ∈ L` with `|b| ≤ |ν|`
the tower can be taken with `b / ν` in its outer base. The consumer picks `ν` above `max(ρ₀, r(F))`
and `b = u₀`, so that the start letter fits the outer patches. When the formulas translate a
coordinate of a chart `C₀` inside `H(C, a)` along an axis, the outer patches on that axis continue
the translation, with `τ` now standing for `ν s`. -/
def OuterExtension : Prop :=
  ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] [Algebra k κ],
    ∀ (L : IntermediateField k (HahnSeries ℝ κ)) {N M : ℕ} (a : Fin N → HahnSeries ℝ κ)
      (α : Fin M → HahnSeries ℝ κ) {e : ℕ} (ϑ : ℝ≥0)
      (Θ : (L →+* HahnSeries ℝ κ) → (Fin e → HahnSeries ℝ κ) → (L →+* HahnSeries ℝ κ))
      (letters : Set (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ)),
      L.FG → HasLMAtAllEmbeddings L → IsGaussTuple L a (fun _ => 1) →
      ∀ H₁ : HenselianFormθ₁ L a α ϑ Θ letters,
        ∃ ρ₀ : ℝ≥0, ρ₀ < 1 ∧ ∀ ν ∈ L, ρ₀ < absVal ν → absVal ν < 1 →
          ∀ b ∈ L, absVal b ≤ absVal ν →
          ∀ (C₀ : Chart k κ) (l : C₀.Idx) (i₀ : Fin e) (β₀ : HahnSeries ℝ κ),
            (∀ m, C₀.coord m ∈ chartHenselSubring H₁.H.C (Fin.append a α)) →
            H₁.H.IsAxisTranslation i₀ C₀ l (β₀ * b) →
            ∃ O : OuterTowerθ H₁.H, O.ν = ν ∧ b / ν ∈ chartHenselSubring O.C'' (Fin.append a α) ∧
              ∀ j, O.coord j = i₀ → O.IsAxisTranslation j C₀ l (β₀ * b / ν)

end Singularity.Charts
