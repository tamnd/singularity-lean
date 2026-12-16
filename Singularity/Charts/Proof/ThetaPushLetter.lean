/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ThetaPushHensel
import Singularity.Charts.Proof.PairSymmetry
import Singularity.Charts.GaussEmbedding
import Singularity.Charts.GaussFlow
import Singularity.Charts.LargeExtension
import Singularity.Charts.Rescaled

/-!
# One compatible letter for each letter of the datum

Let `Q` be the push point and `τ_t = Q ∘ g_t ∘ Q⁻¹` the isometric conjugate of a letter on the image
`Q(K(a))`. Since `g_t` maps `K(a)` into `Hens(K(a))`, which is algebraic over `K(a)`, `τ_t` takes
its values in the algebraic hull of `Q(K(a))`, over which `u` is still a Gauss element of radius
`r`. The tuple `u` therefore satisfies the hypothesis of the extension along Gauss tuples for `τ_t`,
so `τ_t` extends to `Q(K(a))(u)` with `u ↦ u`, and then to an isometric automorphism `g` of `Ω`,
because `Q(K(a))(u)` has countable transcendence degree. This `g` is a compatible letter.

A compatible letter over a torus letter of `D` is a torus letter of the later datum.

## Main results

* `Charts.ThetaPush.Qf_mem_algHull_imageAdjoin`: `Q` maps `Hens(K(a))` into `Q(K(a))^alg`.
* `Charts.ThetaPush.isGauss_u_over_conjugate`: `|P^τ(u)| = ‖P‖_r` over `Q(K(a))`.
* `Charts.ThetaPush.exists_isCompatibleLetter`: each letter has a compatible letter.
* `Charts.ThetaPush.IsCompatibleLetter.isTorusFlow`: compatible letters keep torus letters.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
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

/-- **`Q` maps `Hens(K(a))` into the algebraic hull of `Q(K(a))`.** An element of `Hens(K(a))` is
separable, hence integral, over `K(a)`, and `Q` carries a monic polynomial that kills it to a monic
polynomial over `Q(K(a))`. -/
theorem Qf_mem_algHull_imageAdjoin (hP : P.IsPushCore) {h : HahnSeries ℝ κ} (hh : h ∈ hensRing D) :
    P.Qf h ∈ algHull (P.imageAdjoin hP) := by
  have hle : hensRing D ≤ (henselizationField (adjoinTuple D.field D.a)).toSubring :=
    Subring.closure_le.2 fun x hx => by rwa [← coe_henselizationField] at hx
  obtain ⟨p, hpm, hp⟩ := (mem_henselizationField.1 (hle hh)).1.isIntegral
  let ι : adjoinTuple D.field D.a →+* hensRing D :=
    { toFun := fun x => ⟨x, adjoinTuple_le_hensRing D x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h₁ : p.eval₂ ι ⟨h, hh⟩ = 0 := (hensRing D).subtype_injective (by
    rw [Polynomial.hom_eval₂, map_zero]
    exact hp)
  have h₂ := congrArg P.Q h₁
  rw [Polynomial.hom_eval₂, map_zero] at h₂
  let ψ := RingHom.codRestrict (P.pushAdjoin hP : adjoinTuple D.field D.a →+* HahnSeries ℝ κ)
    (P.imageAdjoin hP) fun x => AlgHom.mem_fieldRange.2 ⟨x, rfl⟩
  have hψ : (algebraMap (P.imageAdjoin hP) (HahnSeries ℝ κ)).comp ψ = P.Q.comp ι :=
    RingHom.ext fun _ => rfl
  refine mem_algHull.2 ⟨p.map ψ, (hpm.map ψ).ne_zero, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hψ, P.Qf_apply_of_mem hh]
  exact h₂

/-- **`u` stays Gauss over the conjugate.** If `τ` is an isometric embedding of `Q(K(a))` with
`τ(Q x) = Q(g_t x)`, then `|P^τ(u)| = ‖P‖_r` for every polynomial `P` over `Q(K(a))`: `τ` lands in
the algebraic hull of `Q(K(a))`, over which `u` is Gauss of radius `r`. -/
theorem isGauss_u_over_conjugate [IsAlgClosed κ] (hP : P.IsPushCore)
    {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {n : ℕ} (hD : D.IsFlatDatum G n) (t : Fin D.q)
    {τ : P.imageAdjoin hP →+* HahnSeries ℝ κ}
    (hτ : IsIsometricEmbedding τ)
    (hτQ : ∀ x : adjoinTuple D.field D.a, τ ⟨P.Qf x, P.mem_imageAdjoin hP x⟩ = P.Qf (D.g t x)) :
    ∀ Pol : MvPolynomial (Fin 1) (P.imageAdjoin hP),
      absVal (MvPolynomial.eval₂ τ ![P.u] Pol) = gaussNorm Pol ![P.r] := by
  classical
  have hu : absVal P.u = P.r := by simpa using hP.gauss_u.absVal_eq 0
  have h₁ : IsGaussTuple (P.imageAdjoin hP) (fun _ : Unit => P.u) fun _ => absVal P.u := by
    simpa [Function.comp_def, hu] using (hP.gauss_u.mono (P.imageAdjoin_le_later hP)).comp
      (f := fun _ : Unit => (0 : Fin 1)) fun a b _ => Subsingleton.elim a b
  have h₂ := isGaussTuple_algHull_of_witness_zero fun c hc =>
    absVal_le_absVal_sub_of_isGaussTuple h₁ hc
  have hH : IsGaussTuple (algHull (P.imageAdjoin hP)) ![P.u] ![P.r] := by
    convert h₂.comp (f := fun _ : Fin 1 => ()) (fun a b _ => Subsingleton.elim a b) using 1
    · funext i
      rw [Fin.fin_one_eq_zero i]
      rfl
    · funext i
      rw [Fin.fin_one_eq_zero i]
      exact hu.symm
  have hmaps : ∀ y, τ y ∈ algHull (P.imageAdjoin hP) := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hy
    have hx : (⟨P.pushAdjoin hP x, hy⟩ : P.imageAdjoin hP) = ⟨P.Qf x, P.mem_imageAdjoin hP x⟩ :=
      Subtype.ext (P.pushAdjoin_apply hP x)
    rw [hx, hτQ x]
    exact P.Qf_mem_algHull_imageAdjoin hP (mem_hensRing_of_isGenericFlow (hD.flow t) x.2)
  set φ := τ.codRestrict (algHull (P.imageAdjoin hP)) hmaps
  intro Pol
  have h := hH (Pol.map φ)
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map] at h
  have hφ : (algebraMap (algHull (P.imageAdjoin hP)) (HahnSeries ℝ κ)).comp φ = τ :=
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
    {C₁ : Chart k κ} (hC₁ : IsMonomialChart D.field C₁)
    (hIso : P.IsIsometricOnChartAdjoin C₁) (t : Fin D.q) :
    ∃ g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, P.IsCompatibleLetter t g := by
  obtain ⟨τ, hτ, hτQ⟩ := P.exists_isometric_conjugate hP hD hC₁ hIso t
  obtain ⟨τ', hτ', hτ'F, hτ'u⟩ := exists_isIsometricEmbedding_adjoinTuple
    (hP.gauss_u.mono (P.imageAdjoin_le_later hP)) (Fin.forall_fin_one.2 hP.r_pos)
    (P.isGauss_u_over_conjugate hP hD t hτ hτQ)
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
    (hC₁ : IsMonomialChart D.field C₁) (hIso : P.IsIsometricOnChartAdjoin C₁) (t : Fin D.q) :
    ∃ g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, P.IsCompatibleLetter t g ∧ FixesGround k g := by
  obtain ⟨g, hg⟩ := P.exists_isCompatibleLetter (p := p) hP hD h0 h1 hC₁ hIso t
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
