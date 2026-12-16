/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.GaussTuple
import Singularity.Charts.Proof.ThetaTower
import Singularity.Charts.Proof.AxisLetter

/-!
# Letters that commute with the action up to the axis

The first pieces of the commutation of the letters with the action of route Θ (item B1 of
issue #1435). A letter `g` that moves every element of a finite set by at most `θm` times its
absolute value, with `θm < 1`, moves the tuple `a` to a tuple `a'` that is `θm`-near `a`. This
file gives the two facts about such strict perturbations that the commutation uses, and the
statement of the commutation itself.

* A strict perturbation of a Gauss tuple is a Gauss tuple with the same radii: if
  `|c₀ i - a i| ≤ θm |a i|` with `θm < 1` and `a` is a Gauss tuple of radii `c` over `F`, so is
  `c₀`. Each monomial moves by at most `θm c^d`, so the value of a polynomial moves by at most
  `θm` times its Gauss norm, which is less than the Gauss norm unless both are `0`.
* A strict perturbation keeps a patch good: if the point `π'` of the patch ring is `θ`-near the
  point `π`, the parameter `s'` is `θ`-near `s` and `|s| ≤ 1`, then `goodθ δ ν₀ j π s` gives
  `goodθ δ ν₀ j π' s'`. The value of the denominator at the parameter moves by at most `θ < 1`,
  so it stays a unit.

## Main statements

* `Charts.absVal_prod_sub_prod_le`: a product of strictly perturbed factors moves by at most `θ`
  times the product of the absolute values.
* `Charts.isGaussTuple_of_strict_perturbation`: a strict perturbation of a Gauss tuple is a
  Gauss tuple with the same radii.
* `Charts.absVal_eval₂_sub_eval₂_le`: on the closed unit polydisc, a `θ`-perturbation of the point
  and of the coefficient map moves the value of a polynomial by at most `θ`.
* `Charts.goodθ_of_near`: a strict perturbation of the point and the parameter keeps a patch good.
* `Charts.exists_absVal_sub_le_of_isUnifGradedTrivialAt_finset`: a letter that is uniformly
  graded trivial at every element of a finite set moves all of them by at most one `θm < 1`.
* `Charts.IsAxisCommuting`: the commutation of the letters with the action, up to the larger of
  the tower constant and the perturbation constant.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal MvPolynomial

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-- An element `θ`-near an element of absolute value at most `1`, with `θ ≤ 1`, has absolute value
at most `1`. -/
theorem absVal_le_one_of_absVal_sub_le {x x' : HahnSeries ℝ κ} {θ : ℝ≥0} (hθ : θ ≤ 1)
    (hx : absVal x ≤ 1) (h : absVal (x' - x) ≤ θ) : absVal x' ≤ 1 := by
  have := Valuation.map_add absVal (x' - x) x
  rw [sub_add_cancel] at this
  exact this.trans (max_le (h.trans hθ) hx)

/-- An element relatively `θ`-near `x`, with `θ ≤ 1`, has absolute value at most `|x|`. -/
theorem absVal_le_of_absVal_sub_le_mul {x x' : HahnSeries ℝ κ} {θ : ℝ≥0} (hθ : θ ≤ 1)
    (h : absVal (x' - x) ≤ θ * absVal x) : absVal x' ≤ absVal x := by
  have := Valuation.map_add absVal (x' - x) x
  rw [sub_add_cancel] at this
  exact this.trans (max_le (h.trans (mul_le_of_le_one_left zero_le hθ)) le_rfl)

/-- **Products of strict perturbations.** If each factor `f' b` is relatively `θ`-near `f b`, with
`θ ≤ 1`, the product of the `f'` is within `θ ∏ |f b|` of the product of the `f`. -/
theorem absVal_prod_sub_prod_le {β : Type*} (s : Finset β) {f f' : β → HahnSeries ℝ κ}
    {θ : ℝ≥0} (hθ : θ ≤ 1) (h : ∀ b ∈ s, absVal (f' b - f b) ≤ θ * absVal (f b)) :
    absVal (∏ b ∈ s, f' b - ∏ b ∈ s, f b) ≤ θ * ∏ b ∈ s, absVal (f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.prod_insert hb, Finset.prod_insert hb]
    have hb' := h b (Finset.mem_insert_self b s)
    have hs := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    have hle := absVal_le_of_absVal_sub_le_mul hθ hb'
    have heq : f' b * ∏ x ∈ s, f' x - f b * ∏ x ∈ s, f x =
        f' b * (∏ x ∈ s, f' x - ∏ x ∈ s, f x) + (f' b - f b) * ∏ x ∈ s, f x := by ring
    rw [heq]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      calc absVal (f' b) * absVal (∏ x ∈ s, f' x - ∏ x ∈ s, f x)
          ≤ absVal (f b) * (θ * ∏ x ∈ s, absVal (f x)) := mul_le_mul' hle hs
        _ = θ * (absVal (f b) * ∏ x ∈ s, absVal (f x)) := by ring
    · rw [map_mul, map_prod]
      calc absVal (f' b - f b) * ∏ x ∈ s, absVal (f x)
          ≤ θ * absVal (f b) * ∏ x ∈ s, absVal (f x) := by gcongr
        _ = θ * (absVal (f b) * ∏ x ∈ s, absVal (f x)) := by ring

/-- Powers of a strict perturbation: `|x'^n - x^n| ≤ θ |x|^n` when `|x' - x| ≤ θ |x|`. -/
theorem absVal_pow_sub_pow_le_mul {x x' : HahnSeries ℝ κ} {θ : ℝ≥0} (hθ : θ ≤ 1)
    (h : absVal (x' - x) ≤ θ * absVal x) (n : ℕ) :
    absVal (x' ^ n - x ^ n) ≤ θ * absVal x ^ n := by
  have := absVal_prod_sub_prod_le (Finset.range n) (f := fun _ => x) (f' := fun _ => x') hθ
    fun _ _ => h
  simpa [Finset.prod_const, Finset.card_range] using this

/-- **A strict perturbation of a Gauss tuple is a Gauss tuple.** If `a` is a Gauss tuple of radii
`c` over `F` and `|c₀ i - a i| ≤ θm |a i|` with `θm < 1`, then `c₀` is a Gauss tuple of radii `c`
over `F`. -/
theorem isGaussTuple_of_strict_perturbation {ι : Type*} {F : IntermediateField k Ω}
    {a c₀ : ι → Ω} {c : ι → ℝ≥0} {θm : ℝ≥0} (ha : IsGaussTuple F a c)
    (hc₀ : ∀ i, absVal (c₀ i - a i) ≤ θm * absVal (a i)) (hθ : θm < 1) :
    IsGaussTuple F c₀ c := by
  classical
  intro P
  set G := P.support.sup fun d => absVal (P.coeff d : Ω) * d.prod fun i e => c i ^ e with hGdef
  have hG : absVal (aeval a P) = G := ha P
  have hdiff : absVal (aeval c₀ P - aeval a P) ≤ θm * G := by
    rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, ← Finset.sum_sub_distrib]
    refine Valuation.map_sum_le _ fun d hd => ?_
    rw [← mul_sub, map_mul]
    have hm : absVal (∏ i ∈ d.support, c₀ i ^ d i - ∏ i ∈ d.support, a i ^ d i) ≤
        θm * d.prod fun i e => c i ^ e := by
      refine (absVal_prod_sub_prod_le _ hθ.le fun i _ => by
        rw [map_pow]
        exact absVal_pow_sub_pow_le_mul hθ.le (hc₀ i) _).trans (le_of_eq ?_)
      simp only [map_pow, ha.absVal_eq]
      rfl
    have hle : absVal (P.coeff d : Ω) * (d.prod fun i e => c i ^ e) ≤ G :=
      Finset.le_sup (f := fun d => absVal (P.coeff d : Ω) * d.prod fun i e => c i ^ e) hd
    calc absVal (algebraMap F Ω (P.coeff d)) *
          absVal (∏ i ∈ d.support, c₀ i ^ d i - ∏ i ∈ d.support, a i ^ d i)
        ≤ absVal (P.coeff d : Ω) * (θm * d.prod fun i e => c i ^ e) := by
          rw [IntermediateField.algebraMap_apply]
          gcongr
      _ = θm * (absVal (P.coeff d : Ω) * d.prod fun i e => c i ^ e) := by ring
      _ ≤ θm * G := by gcongr
  have hsplit : aeval c₀ P = (aeval c₀ P - aeval a P) + aeval a P := by ring
  rcases eq_or_ne G 0 with hG0 | hG0
  · refine le_antisymm ?_ (hG0 ▸ zero_le)
    rw [hsplit]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ hG.le)
    rw [hG0, mul_zero] at hdiff
    exact hdiff.trans (hG0 ▸ le_rfl)
  · have hlt : absVal (aeval c₀ P - aeval a P) < absVal (aeval a P) := by
      rw [hG]
      exact hdiff.trans_lt (mul_lt_of_lt_one_left (pos_iff_ne_zero.2 hG0) hθ)
    rw [hsplit, Valuation.map_add_eq_of_lt_right _ hlt, hG]

/-- **Values on the closed unit polydisc.** If the coefficient map `π` takes values of absolute
value at most `1`, `π'` is within `θ` of `π`, the point `x` lies in the closed unit polydisc and `x'`
is within `θ` of `x`, with `θ ≤ 1`, then `P(x')` over `π'` is within `θ` of `P(x)` over `π`, and both
have absolute value at most `1`. -/
theorem absVal_eval₂_sub_eval₂_le {R σ : Type*} [CommSemiring R] {π π' : R →+* Ω}
    {x x' : σ → Ω} {θ : ℝ≥0} (hθ : θ ≤ 1) (hπ1 : ∀ r, absVal (π r) ≤ 1)
    (hπ : ∀ r, absVal (π' r - π r) ≤ θ) (hx1 : ∀ i, absVal (x i) ≤ 1)
    (hx : ∀ i, absVal (x' i - x i) ≤ θ) (P : MvPolynomial σ R) :
    absVal (eval₂ π' x' P - eval₂ π x P) ≤ θ ∧ absVal (eval₂ π x P) ≤ 1 ∧
      absVal (eval₂ π' x' P) ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    simp only [eval₂_C]
    exact ⟨hπ r, hπ1 r, absVal_le_one_of_absVal_sub_le hθ (hπ1 r) (hπ r)⟩
  | add p q hp hq =>
    simp only [eval₂_add]
    refine ⟨?_, (Valuation.map_add _ _ _).trans (max_le hp.2.1 hq.2.1),
      (Valuation.map_add _ _ _).trans (max_le hp.2.2 hq.2.2)⟩
    rw [add_sub_add_comm]
    exact (Valuation.map_add _ _ _).trans (max_le hp.1 hq.1)
  | mul_X p i hp =>
    simp only [eval₂_mul, eval₂_X]
    refine ⟨?_, ?_, ?_⟩
    · have heq : eval₂ π' x' p * x' i - eval₂ π x p * x i =
          eval₂ π' x' p * (x' i - x i) + (eval₂ π' x' p - eval₂ π x p) * x i := by ring
      rw [heq]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
      · calc absVal (eval₂ π' x' p) * absVal (x' i - x i) ≤ 1 * θ := mul_le_mul' hp.2.2 (hx i)
          _ = θ := one_mul θ
      · calc absVal (eval₂ π' x' p - eval₂ π x p) * absVal (x i) ≤ θ * 1 :=
            mul_le_mul' hp.1 (hx1 i)
          _ = θ := mul_one θ
    · rw [map_mul]
      exact mul_le_one' hp.2.1 (hx1 i)
    · rw [map_mul]
      exact mul_le_one' hp.2.2 (absVal_le_one_of_absVal_sub_le hθ (hx1 i) (hx i))

/-- **A strict perturbation keeps a patch good.** Let the patch ring `S` lie in the closed unit
ball, `π` a point of `S` with values in the closed unit ball, `π'` a point with
`|π' x - π x| ≤ θ |x|`, and `s'` a parameter with `|s' i - s i| ≤ θ |s i|`, where `|s| ≤ 1` and
`θ < 1`. If the patch `j` is good at `π` and `s`, it is good at `π'` and `s'`. -/
theorem goodθ_of_near {S : Subring Ω} {e m' : ℕ} {δ : Fin m' → MvPolynomial (Fin e) S} {ν₀ : Ω}
    {hν₀ : ν₀ ∈ S} {j : Fin m'} {π π' : S →+* Ω} {s s' : Fin e → Ω} {θ : ℝ≥0} (hθ : θ < 1)
    (hS : ∀ x : S, absVal (x : Ω) ≤ 1) (hπ1 : ∀ x, absVal (π x) ≤ 1)
    (hπ : ∀ x, absVal (π' x - π x) ≤ θ * absVal (x : Ω)) (hs : ∀ i, absVal (s i) ≤ 1)
    (hs' : ∀ i, absVal (s' i - s i) ≤ θ * absVal (s i)) (h : goodθ δ hν₀ j π s) :
    goodθ δ hν₀ j π' s' := by
  obtain ⟨h0, h1⟩ := h
  have hπθ : ∀ x, absVal (π' x - π x) ≤ θ := fun x =>
    (hπ x).trans (mul_le_of_le_one_right zero_le (hS x))
  have hs'1 : ∀ i, absVal (s' i) ≤ 1 := fun i =>
    (absVal_le_of_absVal_sub_le_mul hθ.le (hs' i)).trans (hs i)
  refine ⟨fun hj => ?_, ?_⟩
  · funext i
    have hi := hs' i
    rw [h0 hj, Pi.zero_apply, sub_zero, map_zero, mul_zero] at hi
    exact (Valuation.zero_iff absVal).1 (le_antisymm hi zero_le)
  · have hx1 : ∀ i, absVal (π ⟨ν₀, hν₀⟩ * s i) ≤ 1 := fun i => by
      rw [map_mul]
      exact mul_le_one' (hπ1 _) (hs i)
    have hx : ∀ i, absVal (π' ⟨ν₀, hν₀⟩ * s' i - π ⟨ν₀, hν₀⟩ * s i) ≤ θ := fun i => by
      have heq : π' ⟨ν₀, hν₀⟩ * s' i - π ⟨ν₀, hν₀⟩ * s i =
          (π' ⟨ν₀, hν₀⟩ - π ⟨ν₀, hν₀⟩) * s' i + π ⟨ν₀, hν₀⟩ * (s' i - s i) := by ring
      rw [heq]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
      · exact (mul_le_mul' (hπθ _) (hs'1 i)).trans (mul_one θ).le
      · calc absVal (π ⟨ν₀, hν₀⟩) * absVal (s' i - s i) ≤ 1 * (θ * absVal (s i)) :=
            mul_le_mul' (hπ1 _) (hs' i)
          _ ≤ θ := by
            rw [one_mul]
            exact mul_le_of_le_one_right zero_le (hs i)
    obtain ⟨hd, -, -⟩ := absVal_eval₂_sub_eval₂_le hθ.le hπ1 hπθ hx1 hx (δ j)
    have hlt : absVal (eval₂ π' (fun i => π' ⟨ν₀, hν₀⟩ * s' i) (δ j) -
        eval₂ π (fun i => π ⟨ν₀, hν₀⟩ * s i) (δ j)) <
        absVal (eval₂ π (fun i => π ⟨ν₀, hν₀⟩ * s i) (δ j)) := by
      rw [h1]
      exact hd.trans_lt hθ
    have hsplit : eval₂ π' (fun i => π' ⟨ν₀, hν₀⟩ * s' i) (δ j) =
        (eval₂ π' (fun i => π' ⟨ν₀, hν₀⟩ * s' i) (δ j) -
          eval₂ π (fun i => π ⟨ν₀, hν₀⟩ * s i) (δ j)) +
        eval₂ π (fun i => π ⟨ν₀, hν₀⟩ * s i) (δ j) := by ring
    rw [hsplit, Valuation.map_add_eq_of_lt_right _ hlt, h1]

/-- **One perturbation constant for a finite set.** A letter `g` that is uniformly graded trivial
over `(L, a)` at every element of a finite set `S` moves all of them by at most `θm` times their
absolute value, for one `θm < 1`. This feeds the perturbation hypothesis of `IsAxisCommuting`. -/
theorem exists_absVal_sub_le_of_isUnifGradedTrivialAt_finset {L : IntermediateField k Ω} {N : ℕ}
    {a : Fin N → Ω} {g : Ω ≃+* Ω} {S : Finset Ω} (h : ∀ f ∈ S, IsUnifGradedTrivialAt L a g f) :
    ∃ θm : ℝ≥0, θm < 1 ∧ ∀ f ∈ S, absVal (g f - f) ≤ θm * absVal f := by
  obtain ⟨θm, hθm, hS⟩ := exists_isUnifGradedTrivialAt_finset h
  exact ⟨θm, hθm, fun f hf => hS f hf id g a (moves_refl L a g)⟩

/-- **The letters commute with the action up to the axis.** For every letter `g`, every `θm < 1`
and every tuple `a'` relatively `θm`-near `a`, if `g` moves the henselization of `L(a)` by at most
`θm`, then for every `a`-compatible point `Q` and every `|s| ≤ 1`, moving `Q` and `Θ Q s` by `g`
to `Q₁` and `Q₂` gives points `Θ Q₁ s` and `Q₂` that are near, with a constant below `1` for
each pair. -/
def IsAxisCommuting (L : IntermediateField k Ω) {N e : ℕ} (a : Fin N → Ω)
    (Θ : (L →+* Ω) → (Fin e → Ω) → (L →+* Ω)) (letters : Set (Ω ≃+* Ω)) : Prop :=
  ∀ g ∈ letters, ∀ (θm : ℝ≥0) (a' : Fin N → Ω), θm < 1 →
    (∀ i, absVal (a' i - a i) ≤ θm * absVal (a i)) →
    (∀ y ∈ henselization (adjoinTuple L a), absVal (g y - y) ≤ θm * absVal y) →
    ∀ Q Q₁ Q₂ : L →+* Ω, IsACompatible L a Q → ∀ s : Fin e → Ω, (∀ i, absVal (s i) ≤ 1) →
      Moves L a g (pointFun L Q) a' (pointFun L Q₁) →
      Moves L a g (pointFun L (Θ Q s)) a' (pointFun L Q₂) →
      ∃ θ : ℝ≥0, θ < 1 ∧ PointNear L θ (Θ Q₁ s) Q₂

end Singularity.Charts
