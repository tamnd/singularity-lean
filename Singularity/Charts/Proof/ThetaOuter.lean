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
outer tower: patch rings at the outer tuple `(τ₁, ν / τ₁_i, τ₁ / τ₁_i)`, with `τ₁` Gauss of radius
`|ν|` and standing for `ν s` at the seam `|s| = 1`. There `ν / τ₁_i` goes to `1 / s_i`, of absolute
value at most `1`, so a pole factor `1 - c / s_i` of `H₁` becomes the unit `1 - (ν / τ₁_i) c`, and
the ratios `τ₁ / τ₁_i` go to `u = s / s_i`. A second tuple `τ`, Gauss of radius `ρ |ν|`, is the
outer edge `|s| = ρ`. The denominators are units at both edges.

With two or more coordinates, a value of `H₁` need not be one Laurent series in `s` on the
annulus: `1 / (1 + s₁ - s₂)` is not, since its pole meets every torus `|s₁| = |s₂| = t`. On the
region of the patch of coordinate `i` it is one Laurent series in `s_i` whose coefficients are
functions of the ratios `u`, and this is the form of the Laurent clause. With one coordinate the
ratio is the constant `1`.

A single patch ring at radius `r₀ < 1` cannot do this. If `|δ(τ)| = 1` and `τ` is Gauss of radius
`r₀ < 1`, then `|δ(0)| = 1`, so the patch has no pole on the whole disc of radius `ρ`. This is
why the outer tower has its own tuple.

## Main definitions

* `Charts.outerTuple`, `Charts.outerPoint`: the outer tuple of coordinate `i` and its value at
  `(π(ν), s)`, in ratio form.
* `Charts.goodOut`: an outer patch is good at `(π, s)`.
* `Charts.HenselianFormθ.IsEvalAt`: a value of the formulas at `(π, s)`, from a good patch.
* `Charts.IsTowerEvalAux`: a value of the split tower at `(π, s)`, inner or outer.
* `Charts.OuterTowerθ`: the outer tower of formulas `H`.
* `Charts.OuterExtension`: H2′, an outer tower of `H₁` for every normalizer in a window.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-- The outer tuple of coordinate `i`, in ratio form: `τ`, then `ν / τ_i`, then the ratios
`τ_l / τ_i`. -/
noncomputable def outerTuple {e : ℕ} (τ : Fin e → Ω) (ν : Ω) (i : Fin e) : Fin (e + 1 + e) → Ω :=
  Fin.append (Fin.snoc (α := fun _ => Ω) τ (ν / τ i)) fun l => τ l / τ i

/-- The outer point of `(π(ν), s)` for coordinate `i`: `τ ↦ π(ν) s`, `ν / τ_i ↦ 1 / s_i` and
`τ_l / τ_i ↦ s_l / s_i`. -/
noncomputable def outerPoint {e : ℕ} (πν : Ω) (s : Fin e → Ω) (i : Fin e) : Fin (e + 1 + e) → Ω :=
  Fin.append (Fin.snoc (α := fun _ => Ω) (fun l => πν * s l) (s i)⁻¹) fun l => s l / s i

@[simp] theorem outerTuple_castAdd_castSucc {e : ℕ} (τ : Fin e → Ω) (ν : Ω) (i l : Fin e) :
    outerTuple τ ν i (Fin.castAdd e (Fin.castSucc l)) = τ l := by
  simp [outerTuple]

@[simp] theorem outerTuple_castAdd_last {e : ℕ} (τ : Fin e → Ω) (ν : Ω) (i : Fin e) :
    outerTuple τ ν i (Fin.castAdd e (Fin.last e)) = ν / τ i := by
  simp [outerTuple]

@[simp] theorem outerTuple_natAdd {e : ℕ} (τ : Fin e → Ω) (ν : Ω) (i l : Fin e) :
    outerTuple τ ν i (Fin.natAdd (e + 1) l) = τ l / τ i := by
  simp [outerTuple]

@[simp] theorem outerPoint_castAdd_castSucc {e : ℕ} (πν : Ω) (s : Fin e → Ω) (i l : Fin e) :
    outerPoint πν s i (Fin.castAdd e (Fin.castSucc l)) = πν * s l := by
  simp [outerPoint]

@[simp] theorem outerPoint_castAdd_last {e : ℕ} (πν : Ω) (s : Fin e → Ω) (i : Fin e) :
    outerPoint πν s i (Fin.castAdd e (Fin.last e)) = (s i)⁻¹ := by
  simp [outerPoint]

@[simp] theorem outerPoint_natAdd {e : ℕ} (πν : Ω) (s : Fin e → Ω) (i l : Fin e) :
    outerPoint πν s i (Fin.natAdd (e + 1) l) = s l / s i := by
  simp [outerPoint]

/-- Outer patch `j`, on coordinate `c j`, is good at `(π, s)`: `s_{c j}` is a largest coordinate,
`|s_{c j}| > 1`, and `δ_j` has absolute value `1` at the outer point. -/
def goodOut {S : Subring Ω} {e m : ℕ} (δ : Fin m → MvPolynomial (Fin (e + 1 + e)) S)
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
    (δ : Fin m → MvPolynomial (Fin (e + 1 + e)) (chartHenselSubring C'' a))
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
`ν` with `ρ |ν| < 1`. The tuples `τ₁` and `τ` are Gauss of radius `|ν|` and `ρ |ν|`, and stand for `ν s`
at the inner edge `|s| = 1` and the outer edge `|s| = ρ`. Outer patch `j` sits on coordinate
`coord j`, on the patch ring of `δ_j` at `outerTuple τ₁ ν (coord j)`, and `δ_j` is a unit at both
edges. The good sets cover
`1 < max |s_i| ≤ ρ` over local contractions with `|π(ν)| ≤ |ν|`, and good patches specialize. Over
ball points the outer values are ball points. E1 holds against `H` across the seam `|s| = 1`. Over
the inclusion, the outer values lie in the closure of `L(a)(s)`, and on the region of each outer
patch of coordinate `i` they are one Laurent series in `s_i` with coefficients that are functions of
the ratios `s / s_i`. -/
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
  /-- The outer-edge tuple. -/
  τ : Fin e → Ω
  /-- `τ` is a Gauss tuple of radius `ρ |ν|` over `L(a)`. -/
  gauss : IsGaussTuple (adjoinTuple L a) τ fun _ => ρ * absVal ν
  /-- The inner-edge tuple, which carries the patch rings. -/
  τ₁ : Fin e → Ω
  /-- `τ₁` is a Gauss tuple of radius `|ν|` over `L(a)`. -/
  gauss₁ : IsGaussTuple (adjoinTuple L a) τ₁ fun _ => absVal ν
  m : ℕ
  /-- The coordinate of each outer patch, the one that is largest on its good set. -/
  coord : Fin m → Fin e
  /-- The denominator of each outer patch. -/
  δ : Fin m → MvPolynomial (Fin (e + 1 + e)) (chartHenselSubring C'' a)
  gen : ∀ j, chartHenselSubring H.C a →+*
    patchRing (chartHenselSubring C'' a) (outerTuple τ₁ ν (coord j)) (δ j)
  /-- `δ_j` is a unit at the outer edge. -/
  δ_abs : ∀ j, absVal (MvPolynomial.eval₂ (chartHenselSubring C'' a).subtype
    (outerTuple τ ν (coord j)) (δ j)) = 1
  /-- `δ_j` is a unit at the inner edge. -/
  δ_abs₁ : ∀ j, absVal (MvPolynomial.eval₂ (chartHenselSubring C'' a).subtype
    (outerTuple τ₁ ν (coord j)) (δ j)) = 1
  gen_a : ∀ j i (h : a i ∈ chartHenselSubring H.C a), (gen j ⟨a i, h⟩ : Ω) = a i
  gen_near : ∀ j (f : chartHenselSubring H.C a), absVal ((gen j f : Ω) - (f : Ω)) < 1
  gen_unit : ∀ j i (h : H.C.z i ∈ chartHenselSubring H.C a),
    (gen j ⟨H.C.z i, h⟩ : Ω) / H.C.z i ∈
        patchRing (chartHenselSubring C'' a) (outerTuple τ₁ ν (coord j)) (δ j) ∧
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
      ∃ σ : patchRing (chartHenselSubring C'' a) (outerTuple τ₁ ν (coord j)) (δ j) →+* Ω,
        IsLocalContraction σ ∧
        (∀ f : chartHenselSubring C'' a, σ ⟨f, patchRing.left_le f.2⟩ = π f) ∧
        ∀ l, σ ⟨outerTuple τ₁ ν (coord j) l, patchRing.τ_mem l⟩ =
          outerPoint (π ⟨ν, ν_mem⟩) s (coord j) l
  /-- Over a ball point, every outer value is a ball point of `H(C, a)`. -/
  ballPoint : ∀ π : chartHenselSubring C'' a →+* Ω,
    IsBallPoint k (chartHenselSubring C'' a) C''.z 0 π → ∀ s : Fin e → Ω,
      (∀ i, absVal (s i) ≤ ρ) → (∃ i, 1 < absVal (s i)) → ∀ g : chartHenselSubring H.C a →+* Ω,
      IsTowerEvalAux H C'' le'' ν ν_mem τ₁ coord δ gen π s g →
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
      IsTowerEvalAux H C'' le'' ν ν_mem τ₁ coord δ gen π s g →
      (∀ f : chartHenselSubring H.C a, π₂ ⟨f, le'' (H.le f.2)⟩ = g f) →
      IsTowerEvalAux H C'' le'' ν ν_mem τ₁ coord δ gen π₂ s' g₂ →
      IsTowerEvalAux H C'' le'' ν ν_mem τ₁ coord δ gen π (s + s') g₃ →
      ∀ f : chartHenselSubring H.C a, absVal (g₂ f - g₃ f) ≤ ϑ' * absVal (f : Ω)
  /-- Over the inclusion, the outer values at `s` lie in the closure of `L(a)(s)`. -/
  closure : ∀ s : Fin e → Ω, (∀ i, absVal (s i) ≤ ρ) → (∃ i, 1 < absVal (s i)) →
    ∀ g : chartHenselSubring H.C a →+* Ω,
      IsTowerEvalAux H C'' le'' ν ν_mem τ₁ coord δ gen (chartHenselSubring C'' a).subtype s g →
      ∀ f, ∀ ε : ℝ≥0, 0 < ε → ∃ x ∈ adjoinTuple (adjoinTuple L a) s, absVal (g f - x) < ε
  /-- **Laurent, one index per patch.** Over the inclusion, on the region of outer patch `j` of
  coordinate `i = coord j` (a good point with `|s_i| ≤ ρ`), the outer value of `f` is the sum of
  `β_k(s / s_i) s_i^k` over `k ∈ ℤ`. The coefficients are at most `|f|` and at most their value at
  the ratios of any Gauss tuple of radius in `(1, ρ]` over `L(a)`, and `β_k(u)` is a limit of
  elements of `L(a)(u)`. -/
  laurent : ∀ (j : Fin m) (f : chartHenselSubring H.C a), ∃ β : ℤ → (Fin e → Ω) → Ω,
    (∀ k u, absVal (β k u) ≤ absVal (f : Ω)) ∧
    (∀ s : Fin e → Ω, absVal (s (coord j)) ≤ ρ →
      goodOut δ coord ν_mem j (chartHenselSubring C'' a).subtype s →
      ∀ g : chartHenselSubring H.C a →+* Ω,
      IsTowerEvalAux H C'' le'' ν ν_mem τ₁ coord δ gen (chartHenselSubring C'' a).subtype s g →
      ∀ ε : ℝ≥0, 0 < ε → ∃ M : Finset ℤ, ∀ M' : Finset ℤ, M ⊆ M' →
        absVal (g f - ∑ k ∈ M', β k (fun l => s l / s (coord j)) * s (coord j) ^ k) < ε) ∧
    (∀ t : ℝ≥0, 1 < t → t ≤ ρ → ∀ s₀ : Fin e → Ω,
      IsGaussTuple (adjoinTuple L a) s₀ (fun _ => t) →
      ∀ k u, absVal (β k u) ≤ absVal (β k (fun l => s₀ l / s₀ (coord j)))) ∧
    ∀ k u, ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ adjoinTuple (adjoinTuple L a) u, absVal (β k u - y) < ε

variable (k) in
/-- **H2′.** From the formulas `H₁` there is `ρ₀ < 1` such that every `ν ∈ L` with
`ρ₀ < |ν| < 1` is the normalizer of an outer tower of `H₁`, and for each `b ∈ L` with `|b| ≤ |ν|`
the tower can be taken with `b / ν` in its outer base. The consumer picks `ν` above `max(ρ₀, r(F))`
and `b = u₀`, so that the start letter fits the outer patches. -/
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
            ∃ O : OuterTowerθ H₁.H, O.ν = ν ∧ b / ν ∈ chartHenselSubring O.C'' (Fin.append a α)

end Singularity.Charts
