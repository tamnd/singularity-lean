/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Reduced
import Singularity.Charts.Proof.Bridges
import Singularity.Monomialization.Basic.Setting

/-!
# The boundary law of Lemma AB, and moves along an automorphism orbit

This file proves the core P0 of Lemma AB of the proof of Statement C (issue #1435), and the part of P1′ that concerns automorphism orbits. Both are statements about moves (Definition 20.2.7) and need no separation hypothesis.

**P0: the group law holds exactly at the boundary, modulo the base.** Two embeddings that are near on `L` have the same graded class at every element: the same order and the same leading coefficient (`Charts.AreNear.order_eq_and_leadingCoeff_eq`). If two ring maps are near on `L` and one of them is isometric on `L`, their difference at an element `x ∈ L` at positive distance `ρ` from a subfield `F ≤ L` agrees with their difference at some `b ∈ F` up to an error smaller than `ρ` (`Charts.AreNear.exists_absVal_sub_sub_lt_distance`). The reason is that `ρ` is an infimum, so some `b ∈ F` has `|x - b| < ρ / ϑ`, where `ϑ < 1` is the nearness ratio. For a flow with a group law, the two step move `Q₂` and the composed move `Q₃` are near on `L`, so their difference has this property at every axis and for every base `F ≤ L` (`Charts.HasGroupLaw.exists_boundary_eq`). The base is quantified, so any subfield of `L`, for instance the largest stable subfield, can be put in later.

**P1′ on orbits.** A word of moves (`Charts.IsWordMove`) starts from the inclusion of `L` and moves it letter by letter. An isometric automorphism `σ` carries a move to a move (`Charts.Moves.map`). So if `σ` fixes `L` and the image of the final embedding, the parameters moved by `σ` give a word with the same final embedding on `L` (`Charts.IsWordMove.exists_of_isIsometric`). Two isometric ring maps that agree on `F` agree on its henselization (`Charts.eqOn_henselization`), and two ring maps that agree on a set agree at every element with a `p^e`-th power in that set (`Charts.eq_of_pow_mem`). Together these extend the agreement from `F` to the perfect hull of `F^h`.

## Main results

* `Charts.AreNear.order_eq_and_leadingCoeff_eq`: near embeddings have the same order and leading coefficient at each element.
* `Charts.AreNear.exists_absVal_sub_sub_lt_distance`: the boundary class of two near ring maps at `x`, modulo the base `F`.
* `Charts.HasGroupLaw.exists_boundary_eq`: the exact boundary law of a group law, modulo the base.
* `Charts.IsWordMove`, `Charts.Moves.map`, `Charts.IsWordMove.exists_of_isIsometric`: words of moves and their transport along an isometric automorphism.
* `Charts.eqOn_henselization`, `Charts.eq_of_pow_mem`: agreement passes to the henselization and to `p^e`-th roots.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

open scoped Classical in
/-- The absolute value of a non-zero element `f` of `Ω` is `exp(-ord f)`. -/
private theorem absVal_eq_exp_neg_order {f : HahnSeries ℝ κ} (hf : f ≠ 0) :
    absVal f = (Real.exp (-f.order)).toNNReal := by
  show (if f = 0 then 0 else (Real.exp (-f.order)).toNNReal) = _
  simp only [hf, ↓reduceIte]

/-- An element `d ≠ 0` of smaller absolute value than `q` has larger order. -/
private theorem order_lt_order_of_absVal_lt {d q : HahnSeries ℝ κ} (hd : d ≠ 0)
    (h : absVal d < absVal q) : q.order < d.order := by
  have hq : q ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero] at h
    exact (not_lt.2 zero_le) h
  rw [absVal_eq_exp_neg_order hd, absVal_eq_exp_neg_order hq,
    Real.toNNReal_lt_toNNReal_iff (Real.exp_pos _), Real.exp_lt_exp] at h
  linarith

/-- **P0a.** Two maps that are near on `L` have the same graded class at each `f ∈ L` with `Q(f) ≠ 0`: `Q'(f)` has the order and the leading coefficient of `Q(f)`. Indeed `|Q'(f) - Q(f)| ≤ ϑ |Q(f)| < |Q(f)|`, so the difference has larger order. -/
theorem AreNear.order_eq_and_leadingCoeff_eq {L : IntermediateField k (HahnSeries ℝ κ)}
    {Q Q' : HahnSeries ℝ κ → HahnSeries ℝ κ} (h : AreNear L Q Q') {f : HahnSeries ℝ κ}
    (hf : f ∈ L) (h0 : Q f ≠ 0) :
    (Q' f).order = (Q f).order ∧ (Q' f).leadingCoeff = (Q f).leadingCoeff := by
  obtain ⟨ϑ, hϑ, hle⟩ := h
  have hlt : absVal (Q' f - Q f) < absVal (Q f) :=
    (hle f hf).trans_lt
      (mul_lt_of_lt_one_left (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 h0)) hϑ)
  have hcoeff : ∀ γ ≤ (Q f).order, (Q' f).coeff γ = (Q f).coeff γ := by
    intro γ hγ
    have hd : (Q' f - Q f).coeff γ = 0 := by
      by_cases hd : Q' f - Q f = 0
      · rw [hd]
        rfl
      · exact HahnSeries.coeff_eq_zero_of_lt_order
          (hγ.trans_lt (order_lt_order_of_absVal_lt hd hlt))
    rwa [HahnSeries.coeff_sub, sub_eq_zero] at hd
  have hne : (Q' f).coeff (Q f).order ≠ 0 := by
    rw [hcoeff _ le_rfl]
    exact mt HahnSeries.coeff_order_eq_zero.1 h0
  have hQ' : Q' f ≠ 0 := by
    rintro h'
    rw [h'] at hne
    exact hne rfl
  have hord : (Q' f).order = (Q f).order := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hne) (not_lt.1 fun hlt' => ?_)
    have h1 := mt HahnSeries.coeff_order_eq_zero.1 hQ'
    rw [hcoeff _ hlt'.le, HahnSeries.coeff_eq_zero_of_lt_order hlt'] at h1
    exact h1 rfl
  refine ⟨hord, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hord, hcoeff _ le_rfl]

/-- **P0b.** Let `φ` and `φ'` be ring maps that are near on `L`, with `φ` isometric on `L`, and let `x ∈ L` be at positive distance `ρ` from a subfield `F ≤ L`. Then some `b ∈ F` has `|(φ'(x) - φ(x)) - (φ'(b) - φ(b))| < ρ`: the boundary class of `φ' - φ` at `x` is determined modulo the motion of `F`. If the ratio is `ϑ = 0`, take `b = 0`. Otherwise `ρ < ρ / ϑ` and some `b ∈ F` has `|x - b| < ρ / ϑ`, and the left side is `|φ'(x - b) - φ(x - b)| ≤ ϑ |x - b|`. -/
theorem AreNear.exists_absVal_sub_sub_lt_distance {L F : IntermediateField k (HahnSeries ℝ κ)}
    (hFL : F ≤ L) {φ φ' : HahnSeries ℝ κ →+* HahnSeries ℝ κ} (h : AreNear L φ φ')
    (hφ : ∀ f ∈ L, absVal (φ f) = absVal f) {x : HahnSeries ℝ κ} (hx : x ∈ L)
    (hρ : 0 < Monomialization.distance F x) :
    ∃ b ∈ F, absVal ((φ' x - φ x) - (φ' b - φ b)) < Monomialization.distance F x := by
  obtain ⟨ϑ, hϑ, hle⟩ := h
  have key : ∀ b ∈ F, absVal ((φ' x - φ x) - (φ' b - φ b)) ≤ ϑ * absVal (x - b) := by
    intro b hb
    have hxb : x - b ∈ L := L.sub_mem hx (hFL hb)
    have h1 := hle _ hxb
    rw [hφ _ hxb, map_sub φ' x b, map_sub φ x b] at h1
    rw [show (φ' x - φ x) - (φ' b - φ b) = φ' x - φ' b - (φ x - φ b) by ring]
    exact h1
  rcases eq_or_ne ϑ 0 with rfl | hϑ0
  · refine ⟨0, F.zero_mem, ?_⟩
    calc _ ≤ 0 * absVal (x - 0) := key 0 F.zero_mem
      _ = 0 := zero_mul _
      _ < _ := hρ
  · have hlt : (⨅ c : F, absVal (x - (c : HahnSeries ℝ κ))) <
        Monomialization.distance F x / ϑ := by
      show Monomialization.distance F x < Monomialization.distance F x / ϑ
      rw [lt_div_iff₀ (pos_iff_ne_zero.2 hϑ0)]
      exact mul_lt_of_lt_one_right hρ hϑ
    obtain ⟨c, hc⟩ := exists_lt_of_ciInf_lt hlt
    refine ⟨c, c.2, (key c c.2).trans_lt ?_⟩
    calc ϑ * absVal (x - (c : HahnSeries ℝ κ)) < ϑ * (Monomialization.distance F x / ϑ) :=
          mul_lt_mul_of_pos_left hc (pos_iff_ne_zero.2 hϑ0)
      _ = Monomialization.distance F x := by field_simp

/-- **P0c, the exact boundary law of a group law.** Let `g` be isometric on `L` with a group law over `(L, a)`. For every Gauss pair `(a', a'')`, the two step move `Q₂` and the composed move `Q₃` have the same boundary class at every `x ∈ L` at positive distance from a subfield `F ≤ L`, modulo the motion of `F`. On `L` the moves agree with the ring maps `j₂ ∘ g` and `j₃ ∘ g`, the second is isometric on `L`, and the two are near, so P0b applies. -/
theorem HasGroupLaw.exists_boundary_eq {L : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ}
    {a : Fin N → HahnSeries ℝ κ} {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}
    (hg : ∀ f ∈ L, absVal (g f) = absVal f) (hgl : HasGroupLaw L a g) :
    ∃ c : Fin N → HahnSeries ℝ κ, (∀ i, c i ∈ L) ∧ (∀ i, absVal (c i) ≤ 1) ∧
      ∀ a' a'' : Fin N → HahnSeries ℝ κ, IsGaussTuple L (Sum.elim a' a'') (fun _ => 1) →
        ∀ Q₁ Q₂ Q₃ : HahnSeries ℝ κ → HahnSeries ℝ κ, Moves L a g id a' Q₁ →
          Moves L a g Q₁ a'' Q₂ → Moves L a g id (fun i => a' i + a'' i + c i * a' i * a'' i) Q₃ →
            ∀ F : IntermediateField k (HahnSeries ℝ κ), F ≤ L → ∀ x ∈ L,
              0 < Monomialization.distance F x →
                ∃ b ∈ F, absVal ((Q₂ x - Q₃ x) - (Q₂ b - Q₃ b)) <
                  Monomialization.distance F x := by
  obtain ⟨c, hcL, hc1, hgl⟩ := hgl
  refine ⟨c, hcL, hc1, fun a' a'' hG Q₁ Q₂ Q₃ h₁ h₂ h₃ F hFL x hx hρ => ?_⟩
  obtain ⟨ϑ, hϑ, hle⟩ := hgl a' a'' hG Q₁ Q₂ Q₃ h₁ h₂ h₃
  obtain ⟨j₂, -, -, -, hQ₂⟩ := h₂
  obtain ⟨j₃, hj₃, -, -, hQ₃⟩ := h₃
  have hn : AreNear L (j₃.toRingHom.comp g.toRingHom) (j₂.toRingHom.comp g.toRingHom) := by
    refine ⟨ϑ, hϑ, fun f hf => ?_⟩
    have h1 := hle f hf
    rw [hQ₂ f hf, hQ₃ f hf] at h1
    exact h1
  have hφ : ∀ f ∈ L, absVal ((j₃.toRingHom.comp g.toRingHom) f) = absVal f := by
    intro f hf
    show absVal (j₃ (g f)) = absVal f
    rw [hj₃, hg f hf]
  obtain ⟨b, hb, hlt⟩ := hn.exists_absVal_sub_sub_lt_distance hFL hφ hx hρ
  refine ⟨b, hb, ?_⟩
  rw [hQ₂ x hx, hQ₃ x hx, hQ₂ b (hFL hb), hQ₃ b (hFL hb)]
  exact hlt

/-- A word of moves over `(L, a)` (Definition 20.2.7, iterated): `Q 0` is the inclusion of `L`, and the letter `i` moves `Q i` by the parameters `α i` under the flow `g i` to `Q (i + 1)`. -/
def IsWordMove (L : IntermediateField k (HahnSeries ℝ κ)) {N : ℕ} (a : Fin N → HahnSeries ℝ κ)
    {m : ℕ} (g : Fin m → HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) (α : Fin m → Fin N → HahnSeries ℝ κ)
    (Q : Fin (m + 1) → HahnSeries ℝ κ → HahnSeries ℝ κ) : Prop :=
  (∀ f ∈ L, Q 0 f = f) ∧ ∀ i : Fin m, Moves L a (g i) (Q i.castSucc) (α i) (Q i.succ)

/-- Transport of a move along an isometric automorphism `σ`: if `g` moves `Q` by `a'` to `Q'`, then `g` moves `σ ∘ Q` by `σ ∘ a'` to `σ ∘ Q'`, with `σ ∘ j` in place of `j`. -/
theorem Moves.map {L : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ}
    {a a' : Fin N → HahnSeries ℝ κ} {g σ : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}
    {Q Q' : HahnSeries ℝ κ → HahnSeries ℝ κ} (hσ : IsIsometric σ) (h : Moves L a g Q a' Q') :
    Moves L a g (σ ∘ Q) (σ ∘ a') (σ ∘ Q') := by
  obtain ⟨j, hj, hjQ, hja, hQ'⟩ := h
  refine ⟨j.trans σ, fun f => ?_, fun f hf => ?_, fun i => ?_, fun f hf => ?_⟩
  · rw [RingEquiv.trans_apply, hσ, hj]
  · simp only [RingEquiv.trans_apply, Function.comp_apply, hjQ f hf]
  · simp only [RingEquiv.trans_apply, Function.comp_apply, hja i]
  · simp only [RingEquiv.trans_apply, Function.comp_apply, hQ' f hf]

/-- **P1′ on orbits.** Let `Q` be a word of moves with parameters `α`, and let `σ` be an isometric automorphism that fixes `L` and the image of the final embedding on `L`. Then the parameters `σ ∘ α` give a word of moves with the same final embedding on `L`, namely `σ ∘ Q`. -/
theorem IsWordMove.exists_of_isIsometric {L : IntermediateField k (HahnSeries ℝ κ)} {N m : ℕ}
    {a : Fin N → HahnSeries ℝ κ} {g : Fin m → HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}
    {α : Fin m → Fin N → HahnSeries ℝ κ} {Q : Fin (m + 1) → HahnSeries ℝ κ → HahnSeries ℝ κ}
    (h : IsWordMove L a g α Q) {σ : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hσ : IsIsometric σ)
    (hL : ∀ f ∈ L, σ f = f) (hfin : ∀ f ∈ L, σ (Q (Fin.last m) f) = Q (Fin.last m) f) :
    ∃ Q' : Fin (m + 1) → HahnSeries ℝ κ → HahnSeries ℝ κ,
      IsWordMove L a g (fun i => σ ∘ α i) Q' ∧ ∀ f ∈ L, Q' (Fin.last m) f = Q (Fin.last m) f := by
  refine ⟨fun i => σ ∘ Q i, ⟨fun f hf => ?_, fun i => (h.2 i).map hσ⟩, hfin⟩
  simp only [Function.comp_apply, h.1 f hf, hL f hf]

/-- Two isometric ring maps of `Ω` that agree on a subfield `F` agree on its henselization `F^h`. For `f ∈ F^h` and `c ∈ F`, `|φ(f) - ψ(f)| = |φ(f - c) - ψ(f - c)| ≤ |f - c|`, and `|f - c|` can be made arbitrarily small. Separability is not used. -/
theorem eqOn_henselization {F : IntermediateField k (HahnSeries ℝ κ)}
    {φ ψ : HahnSeries ℝ κ →+* HahnSeries ℝ κ} (hφ : ∀ f, absVal (φ f) = absVal f)
    (hψ : ∀ f, absVal (ψ f) = absVal f) (h : ∀ f ∈ F, φ f = ψ f) :
    ∀ f ∈ henselization F, φ f = ψ f := by
  intro f hf
  by_contra hne
  have hpos : 0 < absVal (φ f - ψ f) :=
    pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (sub_ne_zero.2 hne))
  obtain ⟨c, hc, hlt⟩ := hf.2 _ hpos
  have hle : absVal (φ f - ψ f) ≤ absVal (f - c) := by
    rw [show φ f - ψ f = φ (f - c) - ψ (f - c) by rw [map_sub, map_sub, h c hc]; ring]
    exact (Valuation.map_sub _ _ _).trans (max_le (hφ _).le (hψ _).le)
  exact (not_lt.2 hle) hlt

/-- Two ring maps of `Ω` that agree on a set `S` agree at every `x` with `x ^ p ^ e ∈ S`, where `p` is the exponential characteristic of `Ω`: the Frobenius map of the field `Ω` is injective. -/
theorem eq_of_pow_mem {p : ℕ} [ExpChar (HahnSeries ℝ κ) p] {S : Set (HahnSeries ℝ κ)}
    {φ ψ : HahnSeries ℝ κ →+* HahnSeries ℝ κ} (h : ∀ f ∈ S, φ f = ψ f) {x : HahnSeries ℝ κ}
    {e : ℕ} (hx : x ^ p ^ e ∈ S) : φ x = ψ x := by
  apply iterateFrobenius_inj (HahnSeries ℝ κ) p e
  rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow, ← map_pow, h _ hx]

end Singularity.Charts
