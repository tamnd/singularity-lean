/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.HahnModel
import Singularity.Charts.Large
import Singularity.Valuation.Uniformization.Cores

/-!
# Extension and correction

Step 1 of the proof of Theorem 5.2.5(b) in Volume 10 of the handbook, which Proposition 20.2.4(a) uses for embeddings that need not fix `k`. Let `F` be a subfield of the model `Ω = κ((t^ℝ))` with `κ` algebraically closed, and `σ : F → Ω` an isometric embedding. Since `Ω` is algebraically closed, `σ` extends to a field embedding `σ'` of the algebraic closure `F₁` of `F` in `Ω`. The absolute values `a ↦ |a|` and `a ↦ |σ'(a)|` on the normal extension `F₁ / F` agree on `F`, so by the conjugation theorem they differ by an automorphism `τ` of `F₁` over `F`, and `σ' ∘ τ⁻¹` is an isometric extension of `σ`. The book calls this extension and correction.

## Main definitions

* `Charts.ConjugationTheorem`: the conjugation theorem, Appendix A.4.8 [EP, Theorem 3.2.15], a named input.

## Main results

* `Charts.eq_of_isEquiv_of_isAlgebraic`: two real valuations of an algebraic extension `L / K` with the same valuation ring that agree on `K` are equal.
* `Charts.exists_ringHom_valuation_eq`: extension and correction for an abstract normal extension.
* `Charts.exists_isIsometricEmbedding_algebraicClosure`: extension and correction in the model.

## The choices

The book compares the two absolute values through their valuations and reads the conjugation theorem as an equality of absolute values. The theorem gives only equal valuation rings, so the equality of the absolute values is proved here: when the absolute value of `F` is not trivial, every element of `F₁` is compared with the powers of one element of `F` of absolute value greater than `1`, and when it is trivial, both absolute values are trivial on the algebraic extension `F₁`.

The embedding `σ` is a ring map, not a `k`-algebra map, as in `Charts.IsIsometricEmbedding`, and nothing in the proof uses `k`. The algebraic closure of `F` in `Ω` is `(algebraicClosure F Ω).restrictScalars k`.
-/

open NNReal

universe u

namespace Singularity

namespace Charts

/-- **The conjugation theorem**, Appendix A.4.8 of Volume 10 of the handbook [EP, Theorem 3.2.15]. Let `L / K` be a normal algebraic extension. Any two valuation rings `W₁` and `W₂` of `L` with the same restriction to `K` are conjugate: there is `g ∈ Aut(L / K)` with `W₂ = g⁻¹(W₁)`, that is, `w₂ = w₁ ∘ g` for the valuations. It is not in Mathlib, and the book cites it without proof. This is a definition of a proposition. -/
def ConjugationTheorem : Prop :=
  ∀ (K L : Type u) [Field K] [Field L] [Algebra K L] [Normal K L] (W₁ W₂ : ValuationSubring L),
    W₁.comap (algebraMap K L) = W₂.comap (algebraMap K L) →
      ∃ g : L ≃ₐ[K] L, W₂ = W₁.comap (g : L →+* L)

section Abstract

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Two equivalent real valuations `u₁`, `u₂` of `L` that agree at an element `c` with `u₁(c) > 1` satisfy `u₁ ≤ u₂`. If `u₂(x) < u₁(x)`, a power `x^n` is separated from `u₂(x^n)` by a power `c^j`, and then `x^n / c^j` lies in one valuation ring and not in the other. -/
theorem le_of_isEquiv_of_one_lt {u₁ u₂ : Valuation L ℝ≥0} (h : u₁.IsEquiv u₂) {c : L}
    (hc : 1 < u₁ c) (hc₂ : u₂ c = u₁ c) (x : L) : u₁ x ≤ u₂ x := by
  by_contra hlt
  rw [not_le] at hlt
  have hx : u₁ x ≠ 0 := (zero_le.trans_lt hlt).ne'
  have hx₂ : u₂ x ≠ 0 := by
    intro h0
    rw [Valuation.zero_iff] at h0
    simp [h0] at hlt
  have hc0 : u₁ c ≠ 0 := (zero_lt_one.trans hc).ne'
  have hq : 1 < u₁ x / u₂ x := (one_lt_div (pos_iff_ne_zero.2 hx₂)).2 hlt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (u₁ c) hq
  obtain ⟨j, hj₁, hj₂⟩ := NNReal.exists_mem_Ioc_zpow (pow_ne_zero n hx) hc
  have hsplit : u₁ x ^ n = u₂ x ^ n * (u₁ x / u₂ x) ^ n := by
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hx₂)]
  have hlt' : u₂ x ^ n * (u₁ x / u₂ x) ^ n < u₁ c ^ j * (u₁ x / u₂ x) ^ n :=
    calc u₂ x ^ n * (u₁ x / u₂ x) ^ n = u₁ x ^ n := hsplit.symm
      _ ≤ u₁ c ^ (j + 1) := hj₂
      _ = u₁ c ^ j * u₁ c := zpow_add_one₀ hc0 j
      _ < u₁ c ^ j * (u₁ x / u₂ x) ^ n :=
        mul_lt_mul_of_pos_left hn (zpow_pos (pos_iff_ne_zero.2 hc0) j)
  have key : u₂ (x ^ n) ≤ u₂ (c ^ j) := by
    rw [map_pow, map_zpow₀, hc₂]
    exact (lt_of_mul_lt_mul_right hlt' zero_le).le
  have h₁ := (h (x ^ n) (c ^ j)).2 key
  rw [map_pow, map_zpow₀] at h₁
  exact absurd h₁ (not_le.2 hj₁)

/-- Two real valuations `u₁`, `u₂` of an algebraic extension `L / K` that have the same valuation ring and agree on `K` are equal. This turns the conjugation theorem, which compares valuation rings, into an equality of absolute values. -/
theorem eq_of_isEquiv_of_isAlgebraic [Algebra.IsAlgebraic K L] {u₁ u₂ : Valuation L ℝ≥0}
    (h : u₁.IsEquiv u₂) (hK : ∀ c : K, u₁ (algebraMap K L c) = u₂ (algebraMap K L c)) :
    u₁ = u₂ := by
  by_cases htriv : ∀ c : K, u₁ (algebraMap K L c) ≤ 1
  · have one : ∀ u : Valuation L ℝ≥0, (∀ c : K, u (algebraMap K L c) ≤ 1) →
        ∀ x : L, x ≠ 0 → u x = 1 := by
      intro u hu x hx
      have h1 := valuation_eq_one_of_isAlgebraic u.valuationSubring hu
        (Algebra.IsAlgebraic.isAlgebraic x) hx
      have e := Valuation.isEquiv_valuation_valuationSubring (v := u)
      refine le_antisymm ?_ ?_
      · simpa using (e x 1).2 (by rw [map_one, h1])
      · simpa using (e 1 x).2 (by rw [map_one, h1])
    refine Valuation.ext fun x => ?_
    by_cases hx : x = 0
    · simp [hx]
    · rw [one u₁ htriv x hx, one u₂ (fun c => hK c ▸ htriv c) x hx]
  · simp only [not_forall, not_le] at htriv
    obtain ⟨c, hc⟩ := htriv
    exact Valuation.ext fun x => le_antisymm (le_of_isEquiv_of_one_lt h hc (hK c).symm x)
      (le_of_isEquiv_of_one_lt h.symm (hK c ▸ hc) (hK c) x)

/-- **Extension and correction** (Volume 10, Theorem 5.2.5(b), Step 1), for an abstract normal extension `L / K`. Let `M` be algebraically closed with a real valuation `v`, `w` a real valuation of `L` and `σ : K → M` a ring map with `v(σ c) = w(c)` for `c ∈ K`. Under the conjugation theorem, `σ` extends to a ring map `τ : L → M` with `v(τ x) = w(x)` for all `x ∈ L`. -/
theorem exists_ringHom_valuation_eq (hC : ConjugationTheorem.{u}) {K L M : Type u} [Field K]
    [Field L] [Field M] [Algebra K L] [Normal K L] [IsAlgClosed M] (σ : K →+* M)
    (v : Valuation M ℝ≥0) (w : Valuation L ℝ≥0)
    (hσ : ∀ c : K, v (σ c) = w (algebraMap K L c)) :
    ∃ τ : L →+* M, τ.comp (algebraMap K L) = σ ∧ ∀ x, v (τ x) = w x := by
  let := σ.toAlgebra
  let φ : L →ₐ[K] M := IsAlgClosed.lift
  have hφ : ∀ c : K, φ (algebraMap K L c) = σ c := fun c => φ.commutes c
  let w' : Valuation L ℝ≥0 := v.comap (φ : L →+* M)
  have hw' : ∀ x, w' x = v (φ x) := fun _ => rfl
  obtain ⟨g, hg⟩ := hC K L w.valuationSubring w'.valuationSubring (by
    ext c
    simp only [ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff, hw', hφ, hσ])
  have heq : w' = w.comap (g : L →+* L) := by
    refine eq_of_isEquiv_of_isAlgebraic (K := K)
      ((Valuation.isEquiv_iff_valuationSubring _ _).2 ?_) fun c => ?_
    · rw [hg]
      ext x
      simp [ValuationSubring.mem_comap, Valuation.comap_apply]
    · simp [hw', hφ, hσ, Valuation.comap_apply]
  refine ⟨(φ : L →+* M).comp (g.symm : L →+* L), ?_, fun x => ?_⟩
  · ext c
    simp [hφ]
  · have h1 := congrArg (fun u : Valuation L ℝ≥0 => u (g.symm x)) heq
    simpa [hw', Valuation.comap_apply] using h1

end Abstract

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- A subfield `F` of `Ω` lies in its algebraic closure in `Ω`. -/
theorem le_algebraicClosure_restrictScalars (F : IntermediateField k (HahnSeries ℝ κ)) :
    F ≤ (algebraicClosure F (HahnSeries ℝ κ)).restrictScalars k := fun x hx =>
  (algebraicClosure F (HahnSeries ℝ κ)).algebraMap_mem (⟨x, hx⟩ : F)

/-- **Extension and correction** (Volume 10, Theorem 5.2.5(b), Step 1, and Proposition 20.2.4(a)). Let `κ` be algebraically closed, `F` a subfield of the model `Ω = κ((t^ℝ))` and `σ : F → Ω` an isometric embedding, which need not fix `k`. Under the conjugation theorem, `σ` extends to an isometric embedding of the algebraic closure of `F` in `Ω`. -/
theorem exists_isIsometricEmbedding_algebraicClosure [IsAlgClosed κ]
    (hC : ConjugationTheorem.{u}) {F : IntermediateField k (HahnSeries ℝ κ)}
    (σ : F →+* HahnSeries ℝ κ) (hσ : IsIsometricEmbedding σ) :
    ∃ σ₁ : (algebraicClosure F (HahnSeries ℝ κ)).restrictScalars k →+* HahnSeries ℝ κ,
      IsIsometricEmbedding σ₁ ∧
        ∀ f : F, σ₁ ⟨f, le_algebraicClosure_restrictScalars F f.2⟩ = σ f := by
  have : IsAlgClosed (HahnSeries ℝ κ) := isAlgClosed_model.1
  set E := algebraicClosure F (HahnSeries ℝ κ)
  obtain ⟨τ, hτ, hτv⟩ := exists_ringHom_valuation_eq hC σ (absVal (κ := κ))
    ((absVal (κ := κ)).comap (E.val : E →+* HahnSeries ℝ κ)) fun c => hσ c
  let e : E.restrictScalars k →+* E :=
    { toFun := fun x => ⟨x.1, x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact ⟨τ.comp e, fun x => hτv (e x), fun f => congrArg (fun φ : F →+* HahnSeries ℝ κ => φ f) hτ⟩

end Charts

end Singularity
