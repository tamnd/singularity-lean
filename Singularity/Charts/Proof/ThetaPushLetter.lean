/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ThetaPushHensel
import Singularity.Charts.GaussEmbedding
import Singularity.Charts.GaussFlow
import Singularity.Charts.LargeExtension
import Singularity.Charts.Rescaled

/-!
# One compatible letter for each letter of the datum

Let `Q` be the push point and `τ_t = Q ∘ g_t ∘ Q⁻¹` the isometric conjugate of a letter on the image
`Q(K(a))`. Since `τ_t` takes its values in the henselization of `Q(K(a))`, over which `u` is still a
Gauss element of radius `r`, the tuple `u` satisfies the hypothesis of the extension along Gauss
tuples for `τ_t`. So `τ_t` extends to `Q(K(a))(u)` with `u ↦ u`, and then to an isometric automorphism
`g` of `Ω`, because `Q(K(a))(u)` has countable transcendence degree. This `g` is a compatible letter.

A compatible letter over a torus letter of `D` is a torus letter of the later datum.

## Main results

* `Charts.ThetaPush.isGauss_u_over_conjugate`: `|P^τ(u)| = ‖P‖_r` over `Q(K(a))`.
* `Charts.ThetaPush.exists_isCompatibleLetter`: each letter has a compatible letter.
* `Charts.ThetaPush.IsCompatibleLetter.isTorusFlow`: compatible letters keep torus letters.
-/

open NNReal Cardinal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

namespace ThetaPush

variable {D : Datum k κ} {e : ℕ} {ϑ : ℝ≥0}
  {Θ : (D.field →+* HahnSeries ℝ κ) → (Fin e → HahnSeries ℝ κ) → (D.field →+* HahnSeries ℝ κ)}
  {T : ChartTowerθ D.field D.a ϑ Θ} (P : ThetaPush D T)

/-- `Q(K(a)) ≤ Q(K)(a′)`: the later tuple `a′ = (a, c)` starts with `a`. -/
theorem imageAdjoin_le_later (hP : P.IsPushCore) :
    P.imageAdjoin hP ≤ adjoinTuple (IntermediateField.adjoin k (P.Qf '' D.field)) P.later.a := by
  rw [P.imageAdjoin_eq hP]
  refine IntermediateField.adjoin.mono _ _ _ (Set.union_subset_union_right _ ?_)
  rintro _ ⟨i, rfl⟩
  exact ⟨Fin.castAdd e i, Fin.append_left _ _ _⟩

/-- **`u` stays Gauss over the conjugate.** If `τ` is an isometric embedding of `Q(K(a))` with
`τ(Q x) = Q(g_t x)`, then `|P^τ(u)| = ‖P‖_r` for every polynomial `P` over `Q(K(a))`: `τ` lands in
the henselization of `Q(K(a))`, over which `u` is Gauss of radius `r`. -/
theorem isGauss_u_over_conjugate (hP : P.IsPushCore) {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    {n : ℕ} (hD : D.IsFlatDatum G n) {C₁ : Chart k κ} (hC₁ : IsMonomialChart D.field C₁)
    (hE : T.LettersEnter C₁) (t : Fin D.q) {τ : P.imageAdjoin hP →+* HahnSeries ℝ κ}
    (hτ : IsIsometricEmbedding τ)
    (hτQ : ∀ x : adjoinTuple D.field D.a, τ ⟨P.Qf x, P.mem_imageAdjoin hP x⟩ = P.Qf (D.g t x)) :
    ∀ Pol : MvPolynomial (Fin 1) (P.imageAdjoin hP),
      absVal (MvPolynomial.eval₂ τ ![P.u] Pol) = gaussNorm Pol ![P.r] := by
  classical
  have hH : IsGaussTuple (henselizationField (P.imageAdjoin hP)) ![P.u] ![P.r] :=
    (hP.gauss_u.mono (P.imageAdjoin_le_later hP)).of_limit fun _ hf => (mem_henselizationField.1 hf).2
  have hmaps : ∀ y, τ y ∈ henselizationField (P.imageAdjoin hP) := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hy
    have hx : (⟨P.pushAdjoin hP x, hy⟩ : P.imageAdjoin hP) = ⟨P.Qf x, P.mem_imageAdjoin hP x⟩ :=
      Subtype.ext (P.pushAdjoin_apply hP x)
    rw [hx, hτQ x, ← SetLike.mem_coe, coe_henselizationField]
    exact P.push_letter_mem_henselization hP hD hC₁ hE t x x.2
  set φ := τ.codRestrict (henselizationField (P.imageAdjoin hP)) hmaps
  intro Pol
  have h := hH (Pol.map φ)
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map] at h
  have hφ : (algebraMap (henselizationField (P.imageAdjoin hP)) (HahnSeries ℝ κ)).comp φ = τ :=
    RingHom.ext fun _ => rfl
  rw [hφ] at h
  rw [h, MvPolynomial.support_map_of_injective _ φ.injective]
  unfold gaussNorm
  refine Finset.sup_congr rfl fun d _ => ?_
  rw [MvPolynomial.coeff_map]
  exact congrArg (· * _) (hτ _)

/-- A compatible letter fixes `k` when the letter `g_t` does, since `Q` fixes `k`. -/
theorem IsCompatibleLetter.fixesGround (hP : P.IsPushCore) {t : Fin D.q}
    {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hg : P.IsCompatibleLetter t g)
    (ht : FixesGround k (D.g t)) : FixesGround k g := fun c => by
  rw [← P.Qf_algebraMap hP c, hg.2.2 _ (D.field.algebraMap_mem c), ht c]

/-- **One compatible letter per letter.** Extend the conjugate `τ_t` to `Q(K(a))(u)` by `u ↦ u`,
then to an isometric automorphism of `Ω`; the transcendence degree of `Q(K(a))(u)` over `k` is
countable since that of `K₀` is finite. -/
theorem exists_isCompatibleLetter {p : ℕ} [Fact p.Prime] [CharP κ p] [IsAlgClosed κ]
    (hP : P.IsPushCore) {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {n : ℕ}
    (hD : D.IsFlatDatum G n) (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ)
    {C₁ : Chart k κ} (hC₁ : IsMonomialChart D.field C₁) (hE : T.LettersEnter C₁)
    (hIso : P.IsIsometricOnChartAdjoin C₁) (t : Fin D.q) :
    ∃ g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, P.IsCompatibleLetter t g := by
  obtain ⟨τ, hτ, hτQ⟩ := P.exists_isometric_conjugate hP hD hC₁ hIso t
  obtain ⟨τ', hτ', hτ'F, hτ'u⟩ := exists_isIsometricEmbedding_adjoinTuple
    (hP.gauss_u.mono (P.imageAdjoin_le_later hP)) (Fin.forall_fin_one.2 hP.r_pos)
    (P.isGauss_u_over_conjugate hP hD hC₁ hE t hτ hτQ)
  have hK : Algebra.trdeg k D.field ≤ ℵ₀ :=
    trdeg_adjoinTuple_le_aleph0 (hD.trdeg_le.trans natCast_lt_aleph0.le) D.T
  have hF : Algebra.trdeg k (P.imageAdjoin hP) ≤ ℵ₀ :=
    (trdeg_fieldRange (P.pushAdjoin hP)).trans_le (trdeg_adjoinTuple_le_aleph0 hK D.a)
  obtain ⟨g, hg, hgτ⟩ := exists_isIsometric_of_trdeg_le (p := p) h0 h1
    (trdeg_adjoinTuple_le_aleph0 hF ![P.u]) hτ'
  refine ⟨g, hg, ?_, fun f hf => ?_⟩
  · simpa using (hgτ _).trans (hτ'u 0)
  · exact (hgτ _).trans ((hτ'F ⟨P.Qf f, P.mem_imageAdjoin hP ⟨f, le_adjoinTuple D.field D.a hf⟩⟩).trans
      (hτQ ⟨f, le_adjoinTuple D.field D.a hf⟩))

/-- The compatible letter can be chosen to fix `k` when the letters of the datum fix `k`. -/
theorem exists_isCompatibleLetter_fixesGround {p : ℕ} [Fact p.Prime] [CharP κ p] [IsAlgClosed κ]
    (hP : P.IsPushCore) {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    (hG : ∀ g, G g → FixesGround k g) {n : ℕ} (hD : D.IsFlatDatum G n)
    (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ) {C₁ : Chart k κ}
    (hC₁ : IsMonomialChart D.field C₁) (hE : T.LettersEnter C₁)
    (hIso : P.IsIsometricOnChartAdjoin C₁) (t : Fin D.q) :
    ∃ g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, P.IsCompatibleLetter t g ∧ FixesGround k g := by
  obtain ⟨g, hg⟩ := P.exists_isCompatibleLetter (p := p) hP hD h0 h1 hC₁ hE hIso t
  exact ⟨g, hg, hg.fixesGround P hP (hG _ (hD.flow t).1)⟩

/-- **A compatible letter over a torus letter is a torus letter of the later datum.** If `g_t` is
a torus letter for `T_i` over `K₀` and `g` is a compatible letter fixing `k`, then `g` is a torus
letter for `Q(T_i)` over `K₀′ = k(Q(K₀))` with the tuple `(a, c)`. -/
theorem IsCompatibleLetter.isTorusFlow (hP : P.IsPushCore) {t : Fin D.q}
    {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hg : P.IsCompatibleLetter t g) (hk : FixesGround k g)
    {i : Fin D.j} (htor : IsTorusFlow D.K₀ D.T i D.a (D.g t)) :
    IsTorusFlow P.later.K₀ P.later.T (Fin.castSucc i) P.later.a g := by
  have hTK : ∀ j, D.T j ∈ D.field := mem_adjoinTuple D.K₀ D.T
  have hsnoc : ∀ j, P.later.T (Fin.castSucc j) = P.Qf (D.T j) := fun j => by simp [later]
  refine ⟨fun f hf => ?_, ?_, fun i' hi' => ?_⟩
  · change f ∈ IntermediateField.adjoin k (P.Qf '' D.K₀) at hf
    induction hf using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨f₀, hf₀, rfl⟩ := hx
      rw [hg.2.2 f₀ (le_adjoinTuple D.K₀ D.T hf₀), htor.1 f₀ hf₀]
    | algebraMap c => exact hk c
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
    | inv x _ hx => rw [map_inv₀, hx]
  · obtain ⟨l, hl⟩ := htor.2.1
    refine ⟨Fin.castAdd e l, ?_⟩
    have hT : D.T i ∈ adjoinTuple D.field D.a := le_adjoinTuple _ _ (hTK i)
    have ha : D.a l ∈ adjoinTuple D.field D.a := mem_adjoinTuple _ _ l
    have hm := map_mul (P.pushAdjoin hP) ⟨D.T i, hT⟩ (1 + ⟨D.a l, ha⟩)
    rw [map_add, map_one, P.pushAdjoin_apply hP, P.pushAdjoin_apply hP, P.pushAdjoin_apply hP] at hm
    dsimp only at hm
    rw [hP.Q_a] at hm
    rw [hsnoc, show P.later.a (Fin.castAdd e l) = D.a l from Fin.append_left _ _ _,
      hg.2.2 _ (hTK i), hl]
    exact hm
  · induction i' using Fin.lastCases with
    | last =>
      rw [show P.later.T (Fin.last D.j) = P.u by simp [later]]
      exact hg.2.1
    | cast j =>
      have hj : j ≠ i := fun h => hi' (h ▸ rfl)
      rw [hsnoc, hg.2.2 _ (hTK j), htor.2.2 j hj]

end ThetaPush

end Singularity.Charts
