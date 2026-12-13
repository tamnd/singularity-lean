/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.TightFlatExtend
import Singularity.Charts.ModelLarge
import Singularity.Charts.GenericFlow

/-!
# Tight `C♭`: the flows of the pinned datum

Let `D` be a marked datum of `C♭` and `z` a Gauss tuple over `K(a)` of the floors of the marked translations. This file gives the pinned datum `D⁺` of `Charts.Datum.pinExtend` its flows other than the realizations of the pinned translations: each flow `g_t` of `D` extended to `K(z)` so that it fixes `z`, and for each `z_i` a torus flow over `K`. All of them are generic flows with a group law over `(K(z), a)`, and they hold a torus flow for each entry of `(T, z)` over `K₀` (`Charts.Datum.exists_pinFlows`). With these flows `D⁺` is a datum of `C♭` and a pin shape of `D` (`Charts.Datum.exists_isFlatDatum_pinExtend`).

## The proof

The extensions and the torus flows are Lemma 21.1.7(c) (`Charts.IsGenericFlow.exists_extend_fixing_model`, `Charts.exists_isTorusFlow_model`). A torus flow for `z_i` over `K` has the group law over `K(z)` (Lemma 20.2.8(a), `Charts.IsTorusFlow.hasGroupLaw`). An old torus flow for `T_i` over `K₀` stays one for `T_i` in `(T, z)`, since its extension fixes `z`.

The group law of an extended flow `g'` over `K(z)` comes from that of `g` over `K` (`Charts.HasGroupLaw.adjoinTuple_of_eqOn`). Take moves `Q₁`, `Q₂`, `Q₃` over `K(z)`, with automorphisms `j₁`, `j₂`, `j₃`. As `g' = g` on `K`, they are moves of `g` over `K` with the same `j`, so `Q₂` and `Q₃` are near on `K`. Each `j` fixes `z`: `j₁` and `j₃` are the identity on `K(z)`, and `j₂ = Q₁` on `K(z)`, where `Q₁(z_i) = j₁(g'(z_i)) = j₁(z_i) = z_i`. So `Q₂ = j₂ ∘ g'` and `Q₃ = j₃ ∘ g'` are isometric automorphisms of `Ω` that fix `z` and are near on `K`. Such a pair is near on `K(z)` (`Charts.IsGaussTuple.absVal_sub_le_of_mem_adjoinTuple`): at `f = ∑_d c_d z^d` the difference is `∑_d (Q₂(c_d) - Q₃(c_d)) z^d`, of absolute value at most `ϑ max_d |c_d| |z|^d = ϑ |f|` by the Gauss property, and at a quotient `f = P(z) / R(z)` the cross terms give `ϑ |P(z)| |R(z)| / |R(z)|^2`.

## Main results

* `Charts.IsGaussTuple.absVal_sub_aeval_le`, `Charts.IsGaussTuple.absVal_sub_le_of_mem_adjoinTuple`: two isometric automorphisms that fix a Gauss tuple `z` over `L` and are near on `L` are near on `L(z)`.
* `Charts.HasGroupLaw.adjoinTuple_of_eqOn`: a group law over `(L, a)` passes to an isometric automorphism that agrees with the flow on `L` and fixes `z`, over `(L(z), a)`.
* `Charts.Datum.exists_pinFlows`: the flows of `D⁺` other than the realizations of the pinned translations.
* `Charts.Datum.exists_isFlatDatum_pinExtend`: with them, `D⁺` is a datum of `C♭` and a pin shape of `D`.
-/

open NNReal Cardinal

universe u

namespace Singularity

namespace Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section Near

variable {L : IntermediateField k (HahnSeries ℝ κ)} {ι : Type*} {z : ι → HahnSeries ℝ κ}
  {ρ : ι → ℝ≥0} {φ ψ : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} {ϑ : ℝ≥0}

/-- Two automorphisms of `Ω` that fix a Gauss tuple `z` over `L` and are `ϑ`-near on `L` are `ϑ`-near at every `P(z)` with `P` a polynomial over `L`. -/
theorem IsGaussTuple.absVal_sub_aeval_le (hz : IsGaussTuple L z ρ) (hφz : ∀ i, φ (z i) = z i)
    (hψz : ∀ i, ψ (z i) = z i) (hnear : ∀ f ∈ L, absVal (φ f - ψ f) ≤ ϑ * absVal f)
    (P : MvPolynomial ι L) :
    absVal (φ (MvPolynomial.aeval z P) - ψ (MvPolynomial.aeval z P)) ≤
      ϑ * absVal (MvPolynomial.aeval z P) := by
  classical
  have hmap : ∀ σ : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, (∀ i, σ (z i) = z i) →
      σ (MvPolynomial.aeval z P) = ∑ d ∈ P.support,
        σ (algebraMap L (HahnSeries ℝ κ) (P.coeff d)) * ∏ i ∈ d.support, z i ^ d i := by
    intro σ hσ
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [map_mul, map_prod, map_pow, hσ]
  rw [hmap φ hφz, hmap ψ hψz, ← Finset.sum_sub_distrib, show absVal (MvPolynomial.aeval z P) =
    gaussNorm P ρ from hz P]
  refine Valuation.map_sum_le _ fun d _ => ?_
  rw [← sub_mul, map_mul, map_prod]
  calc absVal (φ (algebraMap L _ (P.coeff d)) - ψ (algebraMap L _ (P.coeff d))) *
        ∏ i ∈ d.support, absVal (z i ^ d i)
      ≤ ϑ * absVal (algebraMap L (HahnSeries ℝ κ) (P.coeff d)) *
          ∏ i ∈ d.support, absVal (z i ^ d i) :=
        mul_le_mul_of_nonneg_right (hnear _ (P.coeff d).2) zero_le
    _ = ϑ * (absVal (P.coeff d : HahnSeries ℝ κ) * d.prod fun i e => ρ i ^ e) := by
        rw [mul_assoc]
        simp only [map_pow, hz.absVal_eq]
        rfl
    _ ≤ ϑ * gaussNorm P ρ := mul_le_mul_of_nonneg_left (coeff_mul_le_gaussNorm P ρ d) zero_le

/-- **Nearness extends along a Gauss tuple.** Two isometric automorphisms of `Ω` that fix a Gauss tuple `z` over `L` and are `ϑ`-near on `L` are `ϑ`-near on `L(z)`. -/
theorem IsGaussTuple.absVal_sub_le_of_mem_adjoinTuple (hz : IsGaussTuple L z ρ)
    (hφ : IsIsometric φ) (hψ : IsIsometric ψ) (hφz : ∀ i, φ (z i) = z i)
    (hψz : ∀ i, ψ (z i) = z i) (hnear : ∀ f ∈ L, absVal (φ f - ψ f) ≤ ϑ * absVal f)
    {f : HahnSeries ℝ κ} (hf : f ∈ adjoinTuple L z) : absVal (φ f - ψ f) ≤ ϑ * absVal f := by
  obtain ⟨P, Q, hQ, rfl⟩ := exists_eq_div_of_mem_adjoinTuple hf
  set x := MvPolynomial.aeval z P
  set y := MvPolynomial.aeval z Q
  have hx := hz.absVal_sub_aeval_le hφz hψz hnear P
  have hy := hz.absVal_sub_aeval_le hφz hψz hnear Q
  have hy0 : absVal y ≠ 0 := (Valuation.ne_zero_iff _).2 hQ
  have hnum : absVal (φ x * ψ y - φ y * ψ x) ≤ ϑ * absVal x * absVal y := by
    have he : φ x * ψ y - φ y * ψ x = (φ x - ψ x) * ψ y + ψ x * (ψ y - φ y) := by ring
    rw [he]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, hψ y]
      exact mul_le_mul_of_nonneg_right hx zero_le
    · rw [map_mul, hψ x, Valuation.map_sub_swap]
      calc absVal x * absVal (φ y - ψ y) ≤ absVal x * (ϑ * absVal y) :=
            mul_le_mul_of_nonneg_left hy zero_le
        _ = ϑ * absVal x * absVal y := by ring
  rw [map_div₀, map_div₀, div_sub_div _ _ ((map_ne_zero φ).2 hQ) ((map_ne_zero ψ).2 hQ),
    map_div₀, map_mul, hφ y, hψ y, map_div₀, div_le_iff₀ (pos_iff_ne_zero.2 (mul_ne_zero hy0 hy0))]
  refine hnum.trans (le_of_eq ?_)
  field_simp

end Near

section GroupLaw

variable {L : IntermediateField k (HahnSeries ℝ κ)} {ι : Type*} {z : ι → HahnSeries ℝ κ}
  {ρ : ι → ℝ≥0}

/-- **The group law passes to `L(z)`.** Let `g` have the group law over `(L, a)`, `z` be a Gauss tuple over `L`, and `g'` an isometric automorphism of `Ω` that agrees with `g` on `L` and fixes `z`. Then `g'` has the group law over `(L(z), a)`, with the same constants. -/
theorem HasGroupLaw.adjoinTuple_of_eqOn {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
    {g g' : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hgl : HasGroupLaw L a g)
    (hz : IsGaussTuple L z ρ) (hg' : IsIsometric g') (hgg' : ∀ f ∈ L, g' f = g f)
    (hg'z : ∀ i, g' (z i) = z i) : HasGroupLaw (adjoinTuple L z) a g' := by
  obtain ⟨c, hc, hc1, hlaw⟩ := hgl
  have hle := le_adjoinTuple L z
  refine ⟨c, fun i => hle (hc i), hc1, fun a' a'' hpair Q₁ Q₂ Q₃ h₁ h₂ h₃ => ?_⟩
  obtain ⟨j₁, hj₁, hj₁L, hj₁a, hQ₁⟩ := h₁
  obtain ⟨j₂, hj₂, hj₂L, hj₂a, hQ₂⟩ := h₂
  obtain ⟨j₃, hj₃, hj₃L, hj₃a, hQ₃⟩ := h₃
  -- The moves over `L(z)` are moves of `g` over `L`, with the same automorphisms.
  obtain ⟨ϑ, hϑ, hnear⟩ := hlaw a' a'' (hpair.mono hle) Q₁ Q₂ Q₃
    ⟨j₁, hj₁, fun f hf => hj₁L f (hle hf), hj₁a, fun f hf => by
      rw [hQ₁ f (hle hf), hgg' f hf]⟩
    ⟨j₂, hj₂, fun f hf => hj₂L f (hle hf), hj₂a, fun f hf => by
      rw [hQ₂ f (hle hf), hgg' f hf]⟩
    ⟨j₃, hj₃, fun f hf => hj₃L f (hle hf), hj₃a, fun f hf => by
      rw [hQ₃ f (hle hf), hgg' f hf]⟩
  -- Each automorphism of a move fixes `z`: `j₁` and `j₃` are the identity on `L(z)`, and
  -- `j₂ = Q₁` on `L(z)`, where `Q₁(z_i) = j₁(g'(z_i)) = j₁(z_i) = z_i`.
  have hz₁ : ∀ i, j₁ (z i) = z i := fun i => hj₁L _ (mem_adjoinTuple L z i)
  have hQ₁z : ∀ i, Q₁ (z i) = z i := fun i => by
    rw [hQ₁ _ (mem_adjoinTuple L z i), hg'z, hz₁]
  have hz₂ : ∀ i, j₂ (z i) = z i := fun i => (hj₂L _ (mem_adjoinTuple L z i)).trans (hQ₁z i)
  have hz₃ : ∀ i, j₃ (z i) = z i := fun i => hj₃L _ (mem_adjoinTuple L z i)
  -- So `Q₂ = j₂ ∘ g'` and `Q₃ = j₃ ∘ g'` fix `z`, are isometric, and are near on `L`.
  have hiso : ∀ j : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, IsIsometric j →
      IsIsometric (g'.trans j) := fun j hj f => by
    rw [RingEquiv.trans_apply, hj, hg']
  have hfix : ∀ j : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, (∀ i, j (z i) = z i) →
      ∀ i, (g'.trans j) (z i) = z i := fun j hj i => by
    rw [RingEquiv.trans_apply, hg'z, hj]
  have hnearL : ∀ f ∈ L, absVal ((g'.trans j₂) f - (g'.trans j₃) f) ≤ ϑ * absVal f :=
    fun f hf => by
      have h := hnear f hf
      rwa [hQ₂ f (hle hf), hQ₃ f (hle hf), hj₃, hg'] at h
  refine ⟨ϑ, hϑ, fun f hf => ?_⟩
  have h := hz.absVal_sub_le_of_mem_adjoinTuple (hiso j₂ hj₂) (hiso j₃ hj₃) (hfix j₂ hz₂)
    (hfix j₃ hz₃) hnearL hf
  rw [RingEquiv.trans_apply, RingEquiv.trans_apply] at h
  rwa [hQ₂ f hf, hQ₃ f hf, hj₃, hg']

end GroupLaw

namespace Datum

variable {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {n : ℕ} {D : Datum k κ}
  {M : D.Marking} {z : Fin M.Λ.card → HahnSeries ℝ κ}

/-- **The flows of `D⁺`.** Let `k` have characteristic `p` and `κ ⊇ k` be algebraically closed with transcendence degree over `k` larger than `ℵ₀` and than `#k`, and let the class `G` hold the identity, consist of isometric automorphisms and be closed under composition on the right with isometric automorphisms that fix `k`. Let `D` be a marked datum of `C♭` and `z` a Gauss tuple over `K(a)` of the floors of the marked translations. Then there are flows `g'` on `Fin (q + #Λ)`: generic flows with a group law over `(K(z), a)`, holding a torus flow for each entry of `(T, z)` over `K₀`, where `g'_{castAdd t}` agrees with `g_t` on `K` and fixes `z`, and `g'_{natAdd i}` is a torus flow for `z_i` over `K`. -/
theorem exists_pinFlows {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ)
    (hGiso : ∀ g, G g → IsIsometric g)
    (hG : ∀ g τ, G g → IsIsometric τ → FixesGround k τ → G (τ.trans g))
    (hG1 : G (RingEquiv.refl _)) (hD : D.IsMarkedFlatDatum G n M)
    (hz : IsGaussTuple (adjoinTuple D.field D.a) z fun i => M.ρ (M.pin i)) :
    ∃ g' : Fin (D.q + M.Λ.card) → HahnSeries ℝ κ ≃+* HahnSeries ℝ κ,
      (∀ t, IsGenericFlow G (adjoinTuple D.field z) D.a (g' t)) ∧
      (∀ t, HasGroupLaw (adjoinTuple D.field z) D.a (g' t)) ∧
      (∀ i, ∃ t, IsTorusFlow D.K₀ (Fin.append D.T z) i D.a (g' t)) ∧
      (∀ t, ∀ f ∈ D.field, g' (Fin.castAdd _ t) f = D.g t f) ∧
      (∀ t i, g' (Fin.castAdd _ t) (z i) = z i) ∧
      (∀ i, ∀ f ∈ D.field, g' (Fin.natAdd _ i) f = f) ∧
      (∀ i, ∃ i', g' (Fin.natAdd _ i) (z i) = z i * (1 + D.a i')) ∧
      ∀ i i', i' ≠ i → g' (Fin.natAdd _ i) (z i') = z i' := by
  have hF := hD.flat
  have hK₀ : Algebra.trdeg k D.K₀ ≤ ℵ₀ := hF.trdeg_le.trans Cardinal.natCast_lt_aleph0.le
  have hK : Algebra.trdeg k D.field ≤ ℵ₀ := trdeg_adjoinTuple_le_aleph0 hK₀ D.T
  have hρ : ∀ i, 0 < M.ρ (M.pin i) := fun i => hD.floor_pos _ (M.pin_mem i)
  have hE : ∀ f ∈ D.field, f ∈ henselization (adjoinTuple D.field D.a) := fun f hf => by
    rw [← coe_henselizationField]
    exact le_henselizationField _ (le_adjoinTuple _ _ hf)
  have hK₀K : ∀ f ∈ D.K₀, f ∈ D.field := fun f hf => le_adjoinTuple D.K₀ D.T hf
  have hTK : ∀ i, D.T i ∈ D.field := mem_adjoinTuple D.K₀ D.T
  choose ge hge hgeE hgez using fun t =>
    (hF.flow t).exists_extend_fixing_model (p := p) h0 h1 hK hGiso hG hF.gauss hρ hz
  choose θ hθ hθtor _ using fun i =>
    exists_isTorusFlow_model (p := p) h0 h1 hK hGiso hG hG1 hF.gauss hρ hz i ⟨0, hF.N_pos⟩
  refine ⟨Fin.append ge θ, fun t => ?_, fun t => ?_, fun i => ?_, fun t f hf => ?_,
    fun t i => ?_, fun i f hf => ?_, fun i => ?_, fun i i' hi => ?_⟩
  · induction t using Fin.addCases with
    | left t => rw [Fin.append_left]; exact hge t
    | right i => rw [Fin.append_right]; exact hθ i
  · induction t using Fin.addCases with
    | left t =>
      rw [Fin.append_left]
      exact (hF.groupLaw t).adjoinTuple_of_eqOn (hz.mono (le_adjoinTuple _ _))
        (hGiso _ (hge t).1) (fun f hf => hgeE t f (hE f hf)) (hgez t)
    | right i => rw [Fin.append_right]; exact IsTorusFlow.hasGroupLaw (hθtor i)
  · induction i using Fin.addCases with
    | left i =>
      obtain ⟨t, ht⟩ := hF.torus i
      obtain ⟨l, hl⟩ := ht.2.1
      refine ⟨Fin.castAdd _ t, ?_, ⟨l, ?_⟩, fun i' hi' => ?_⟩
      · intro f hf
        rw [Fin.append_left, hgeE t f (hE f (hK₀K f hf))]
        exact ht.1 f hf
      · rw [Fin.append_left, Fin.append_left, hgeE t _ (hE _ (hTK i))]
        exact hl
      · rw [Fin.append_left]
        induction i' using Fin.addCases with
        | left i' =>
          rw [Fin.append_left, hgeE t _ (hE _ (hTK i'))]
          exact ht.2.2 i' fun h => hi' (by rw [h])
        | right l' => rw [Fin.append_right]; exact hgez t l'
    | right i =>
      obtain ⟨l, hl⟩ := (hθtor i).2.1
      refine ⟨Fin.natAdd _ i, ?_, ⟨l, ?_⟩, fun i' hi' => ?_⟩
      · intro f hf
        rw [Fin.append_right]
        exact (hθtor i).1 f (hK₀K f hf)
      · rw [Fin.append_right, Fin.append_right]
        exact hl
      · rw [Fin.append_right]
        induction i' using Fin.addCases with
        | left i' => rw [Fin.append_left]; exact (hθtor i).1 _ (hTK i')
        | right l' =>
          rw [Fin.append_right]
          exact (hθtor i).2.2 l' fun h => hi' (by rw [h])
  · rw [Fin.append_left]
    exact hgeE t f (hE f hf)
  · rw [Fin.append_left]
    exact hgez t i
  · rw [Fin.append_right]
    exact (hθtor i).1 f hf
  · rw [Fin.append_right]
    exact (hθtor i).2.1
  · rw [Fin.append_right]
    exact (hθtor i).2.2 i' hi

/-- **`D⁺` with its flows.** Under the hypotheses of `Charts.Datum.exists_pinFlows`, if `K(z)` is full, then with the flows of `Charts.Datum.exists_pinFlows`, the model `A[z]` and the set `Ψ⁺`, the pinned datum is a datum of `C♭` and a pin shape of `D`. -/
theorem exists_isFlatDatum_pinExtend {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ)
    (hGiso : ∀ g, G g → IsIsometric g)
    (hG : ∀ g τ, G g → IsIsometric τ → FixesGround k τ → G (τ.trans g))
    (hG1 : G (RingEquiv.refl _)) (hD : D.IsMarkedFlatDatum G n M)
    (hz : IsGaussTuple (adjoinTuple D.field D.a) z fun i => M.ρ (M.pin i))
    (hfull : IsFull (adjoinTuple D.field z)) :
    ∃ g' : Fin (D.q + M.Λ.card) → HahnSeries ℝ κ ≃+* HahnSeries ℝ κ,
      (D.pinExtend M z _ g' (Algebra.adjoin k ((D.A : Set (HahnSeries ℝ κ)) ∪ Set.range z))
        (pinΨ D M z)).IsFlatDatum G n ∧
      IsPinShape D M z (D.pinExtend M z _ g' (Algebra.adjoin k ((D.A : Set (HahnSeries ℝ κ)) ∪
        Set.range z)) (pinΨ D M z)) (Fin.castAdd _) (Fin.natAdd _)
        fun _ hl => M.unpinIndex hl := by
  obtain ⟨g', hflow, hlaw, htor, hext, hextz, htorK, htorz, htor'⟩ :=
    exists_pinFlows (p := p) h0 h1 hGiso hG hG1 hD hz
  exact ⟨g', isFlatDatum_pinExtend hD hz hfull hflow hlaw htor,
    isPinShape_pinExtend hD hz hext hextz htorK htorz htor'⟩

end Datum

end Charts

end Singularity
