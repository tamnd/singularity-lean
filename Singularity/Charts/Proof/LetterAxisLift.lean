/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.CorankDrop
import Singularity.Charts.Proof.LetterAxisSeries
import Singularity.Charts.Proof.ThetaBallExists
import Singularity.Charts.Proof.NearLiftBound

/-!
# Lifts of axis letters are flow translates

Let `F` be a formal flow of `L` with a polynomial model `(t, θ, P)`, let `T` lift an axis letter
of `F` with family `Φ` from a chart `C` to a regular local chart `C'` along `ν`, with `z = zν ν`,
let `B = k[t, θ]`, and let `π₂` be a point of `C'` near the inclusion that fixes `k`. Then at the
point `π₂, X ↦ π₂(ν) s`, the value of `T` at each `f` of `C` that lies in the local ring of `B` is
the flow series `Σ_e π₂(coeff_e α(f)) w^e`, where `w = π₂(zν) π₂(ν) s` and `|w| < 1`.

## Main results

* `Letter.IsLetterOfFamily.lift_apply_eq_hsum`: the lift is the flow series.
* `Letter.IsLetterOfFamily.lift_apply_eq_hsum_div`: on a quotient `p / q` of elements of the
  local ring of `B`, the lift is the quotient of the two flow series.

## Proof outline

Both sides are `k`-algebra maps on the local ring of `B` inside the ring of `C`, near the
inclusion. The right side is the flow translate `translateHom` of `π₂`, a ring hom because the
local ring keeps the coefficients of the flow (`FormalFlow.seriesCoeff_mem_localRing`). The two
maps agree on `t`, where the series are polynomials (`lift_apply_eq_sum`), on the root `θ` of `P`
(`map_eq_of_root`), hence on the local ring of `B` (`eq_of_mem_localRing`).

This is part of step S13 of the corank step (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

universe u

namespace Singularity.Charts

open MvPolynomial Tower HenselFun

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

namespace Letter

variable {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {Φ : Bridge.IsometricFamily K a} {i₀ : Fin N} {ℓ : HenselianPointAction K 1}
  {L : IntermediateField k (HahnSeries ℝ κ)} {F : FormalFlow L} {R : Set (HahnSeries ℝ κ)}
  {z : HahnSeries ℝ κ} {g' : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} {C C' : Chart k κ}
  {ν zν : chartSub K C'}
  {T : (MvPolynomial (Fin 1) (chartSub K C') →+* HahnSeries ℝ κ) → chartSub K C →+* HahnSeries ℝ κ}
  {D : ℕ} {t : Fin D → HahnSeries ℝ κ} {θ : HahnSeries ℝ κ}
  {P : Polynomial (MvPolynomial (Fin D) k)} {B : Subalgebra k (HahnSeries ℝ κ)}
  {π₂ : chartSub K C' →+* HahnSeries ℝ κ} {s : HahnSeries ℝ κ}

variable (hℓ : IsLetterOfFamily Φ i₀ ℓ) (hga : IsGaussTuple K a 1)
  (hΦ : IsAxisFamily L F.toAlgHom R z a i₀ g') (hg : ∀ f ∈ R, Φ.g f = g' f)
  (hC' : IsRegularLocalChart K C') (hν : (ν : K) ≠ 0) (hT : Tower.IsActionLift K ℓ C C' ν T)
  (hzν : ((zν : K) : HahnSeries ℝ κ) * ((ν : K) : HahnSeries ℝ κ) = z)
  (hM : F.IsPolynomialModel t θ P) (htR : ∀ i, t i ∈ R) (hLK : L ≤ K)
  (hB : B = Algebra.adjoin k (insert θ (Set.range t))) (hMC : (B : Set (HahnSeries ℝ κ)) ⊆ C.ring)
  (hMC' : (localRing B : Set (HahnSeries ℝ κ)) ⊆ C'.ring)
  (hπ₂ : ∀ g, absVal (π₂ g - ((g : K) : HahnSeries ℝ κ)) < 1)
  (hπ₂k : ∀ c, π₂ (chartSubOfK K C' c) = algebraMap k (HahnSeries ℝ κ) c)
  (hπ : IsAdmissiblePoint (ballCIdeal (chartSub K C') 1) (extendPt π₂ fun _ => π₂ ν * s))
  (hs : absVal (π₂ zν * (π₂ ν * s)) < 1)

include hℓ hga hΦ hg hC' hν hT hzν hM htR hLK hB hMC hMC' hπ₂ hπ₂k hπ hs

/-- **A lift of an axis letter is a flow translate.** At the point `π₂, X ↦ π₂(ν) s`, the value
of `T` at `f ∈ C` in the local ring of `B = k[t, θ]` is `Σ_e π₂(c_e) (π₂(zν) π₂(ν) s)^e`, where
`c_e = coeff_e α(f)` in `C'`. -/
theorem IsLetterOfFamily.lift_apply_eq_hsum (f : chartSub K C) (hfS : ((f : K) : Ω) ∈ localRing B)
    (cf : ℕ → chartSub K C')
    (hcf : ∀ e, ((cf e : K) : Ω) = seriesCoeff L F.toAlgHom e ((f : K) : Ω)) :
    ∃ h : IsSmall (fun e => π₂ (cf e) * (π₂ zν * (π₂ ν * s)) ^ e),
      T (extendPt π₂ fun _ => π₂ ν * s) f = h.family.hsum := by
  subst hB
  set A := Algebra.adjoin k (insert θ (Set.range t))
  have hBL : A ≤ L.toSubalgebra :=
    Algebra.adjoin_le (by rw [hM.2.1]; exact IntermediateField.subset_adjoin k _)
  have hSL : ∀ x ∈ localRing A, x ∈ L := by
    rintro _ ⟨p, hp, q, hq, -, rfl⟩
    exact div_mem (hBL hp) (hBL hq)
  have hR1 : ∀ x ∈ localRing A, absVal x ≤ 1 := fun x hx => hC'.model.absVal_le_one (hMC' hx)
  have hint' : ∀ x ∈ localRing A, ∀ e, seriesCoeff L F.toAlgHom e x ∈ localRing A :=
    fun x hx e => F.seriesCoeff_mem_localRing hM.2.1 hM.2.2.2.2.2.1 hM.2.2.2.2.2.2.1
      (fun i => (hM.2.2.2.2.2.2.2 i).1) (f := ⟨x, hSL x hx⟩) hx e
  set S := (localRing A).toSubring
  set R₀ := localRing A ⊓ C.ring
  have hR₀ : ∀ x ∈ R₀, absVal x ≤ 1 := fun x hx => hR1 x (Algebra.mem_inf.1 hx).1
  let ι₂ : S →+* chartSub K C' :=
    { toFun := fun x => ⟨⟨x, hLK (hSL x x.2)⟩, hMC' x.2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let j₂ : R₀ →+* S :=
    { toFun := fun x => ⟨x, (Algebra.mem_inf.1 x.2).1⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let j₁ : R₀ →+* chartSub K C :=
    { toFun := fun x => ⟨⟨x, hLK (hSL x (Algebra.mem_inf.1 x.2).1)⟩, (Algebra.mem_inf.1 x.2).2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let π₂S : S →+* Ω := π₂.comp ι₂
  have hball : IsBallPoint k S (Fin.elim0 : Fin 0 → Ω) 1 π₂S :=
    ⟨fun x => hπ₂ (ι₂ x), fun i => i.elim0, fun _ h => (hπ₂ (ι₂ ⟨_, h⟩)).le⟩
  have hα0 : ∀ f : L, PowerSeries.constantCoeff (F.toAlgHom.toRingHom f) = f :=
    fun f => F.constantCoeff_eq f
  have hint : ∀ x ∈ S, ∀ e, (1 : Ω) ^ e * seriesCoeff L F.toAlgHom.toRingHom e x ∈ S :=
    fun x hx e => by rw [one_pow, one_mul]; exact hint' x hx e
  have hk : ∀ (c : k) e, 1 ≤ e → seriesCoeff L F.toAlgHom.toRingHom e (algebraMap k Ω c) = 0 := by
    intro c e he
    have h : ofAmbient L (algebraMap k Ω c) = algebraMap k L c :=
      ofAmbient_of_mem (IntermediateField.algebraMap_mem L c)
    rw [seriesCoeff, h, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
      PowerSeries.algebraMap_apply, PowerSeries.coeff_C, ite_eq_right (Nat.one_le_iff_ne_zero.1 he)]
    try rfl
  have hsm := isSmall_translateTerm (α := F.toAlgHom.toRingHom) (hint := hint)
    (c := π₂ zν * (π₂ ν * s)) hball hR1 hs
  let ψ := translateHom F.toAlgHom.toRingHom π₂S hint (π₂ zν * (π₂ ν * s)) hSL hsm
  have ht : IsFlowTranslate L F.toAlgHom.toRingHom S 1 (π₂ zν * (π₂ ν * s)) ∅ π₂S ψ :=
    isFlowTranslate_translateHom (hint := hint) hα0 hSL hsm fun _ _ h => by simp at h
  have hCe : ∀ y, extendPt π₂ (fun _ : Fin 1 => π₂ ν * s) (MvPolynomial.C y) = π₂ y :=
    fun y => eval₂Hom_C π₂ _ y
  have hXe : extendPt π₂ (fun _ : Fin 1 => π₂ ν * s) (X 0) = π₂ ν * s := eval₂Hom_X' π₂ _ 0
  let Q₁ : R₀ →ₐ[k] Ω :=
    { (T (extendPt π₂ fun _ => π₂ ν * s)).comp j₁ with
      commutes' := fun c => (hT.const c _ hπ).trans ((hCe _).trans (hπ₂k c)) }
  let Q₂ : R₀ →ₐ[k] Ω :=
    { ψ.comp j₂ with
      commutes' := fun c =>
        (ht.map_algebraMap hα0 hk c (Subalgebra.algebraMap_mem (localRing A) c)).trans (hπ₂k c) }
  have hQ₁ : ∀ x : R₀, absVal (Q₁ x - (x : Ω)) < 1 := fun x => by
    have h1 := ((hT.hens (j₁ x)).absVal_sub_lt_and_le_one hπ).1
    rw [hCe] at h1
    have h2 := Valuation.map_add_lt _ h1 (hπ₂ (chartSubIncl K hT.dom.ring_le (j₁ x)))
    rwa [sub_add_sub_cancel] at h2
  have hQ₂ : ∀ x : R₀, absVal (Q₂ x - (x : Ω)) < 1 := fun x => by
    have h1 := ht.absVal_sub_le hα0 hball hR1 hint hs.le (f := j₂ x) (hSL _ (j₂ x).2)
    have h2 := Valuation.map_add_lt _ (h1.trans_lt hs) (hball.near (j₂ x))
    rwa [sub_add_sub_cancel] at h2
  -- the two points agree on elements of `R` whose flow series are polynomials
  have hgen : ∀ x (hx : x ∈ R₀), x ∈ R →
      (∃ d, ∀ e, d < e → seriesCoeff L F.toAlgHom e x = 0) → Q₁ ⟨x, hx⟩ = Q₂ ⟨x, hx⟩ := by
    rintro x hx hxR ⟨d, hd⟩
    let co : ℕ → S := fun e => ⟨_, hint' x (Algebra.mem_inf.1 hx).1 e⟩
    obtain ⟨h, hψ⟩ := ht.2 (j₂ ⟨x, hx⟩) (hSL _ (j₂ ⟨x, hx⟩).2) co fun e => by
      rw [one_pow, one_mul]
      try rfl
    have h1 := hℓ.lift_apply_eq_sum hga hΦ hg hC' hν hT zν hzν (j₁ ⟨x, hx⟩) hxR d
      (fun e => ι₂ (co e)) (fun _ => rfl) hd hπ
    have hz : ∀ e ∉ Finset.range (d + 1), π₂S (co e) * (π₂ zν * (π₂ ν * s)) ^ e = 0 :=
      fun e he => by
        rw [show co e = 0 from Subtype.ext (hd e (by simp at he; omega)), map_zero, zero_mul]
    show T (extendPt π₂ fun _ => π₂ ν * s) (j₁ ⟨x, hx⟩) = ψ (j₂ ⟨x, hx⟩)
    rw [h1, hψ, h.hsum_eq_sum hz]
    simp only [map_sum, map_mul, map_pow, hCe, hXe]
    try rfl
  set E := (AlgHom.equalizer Q₁ Q₂).map R₀.val
  have memE : ∀ g : R₀, Q₁ g = Q₂ g → (g : Ω) ∈ E := fun g hg =>
    Subalgebra.mem_map.2 ⟨g, (AlgHom.mem_equalizer _ _ _).2 hg, rfl⟩
  have ofE : ∀ g : R₀, (g : Ω) ∈ E → Q₁ g = Q₂ g := by
    intro g hg
    obtain ⟨g', hg', hgg⟩ := Subalgebra.mem_map.1 hg
    rw [← Subtype.ext hgg]
    exact (AlgHom.mem_equalizer _ _ _).1 hg'
  have hmemB : ∀ x ∈ insert θ (Set.range t), x ∈ R₀ := fun x hx =>
    Algebra.mem_inf.2 ⟨Monomialization.mem_localRing_of_mem (Algebra.subset_adjoin hx),
      hMC (Algebra.subset_adjoin hx)⟩
  have hS : Algebra.adjoin k (Set.range t) ≤ E := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    have hx := hmemB _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    exact memE ⟨_, hx⟩ (hgen _ hx (htR i) (hM.2.2.2.2.2.2.2 i).2)
  set G := P.map (aeval t).toRingHom
  have hGc : ∀ i, G.coeff i ∈ Algebra.adjoin k (Set.range t) := fun i => by
    rw [Polynomial.coeff_map, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, rfl⟩
  have hGR : ∀ i, G.coeff i ∈ R₀ := fun i => by
    have hB' : G.coeff i ∈ A := Algebra.adjoin_mono (Set.subset_insert _ _) (hGc i)
    exact Algebra.mem_inf.2 ⟨Monomialization.mem_localRing_of_mem hB', hMC hB'⟩
  have hθR := hmemB θ (Set.mem_insert _ _)
  have hθ0 : G.eval θ = 0 := by
    rw [Polynomial.eval_map]
    exact hM.2.2.2.2.2.1
  have hG' : absVal (G.derivative.eval θ) = 1 := by
    rw [Polynomial.derivative_map, Polynomial.eval_map]
    exact hM.2.2.2.2.2.2.1
  have hθ : Q₁ ⟨θ, hθR⟩ = Q₂ ⟨θ, hθR⟩ :=
    map_eq_of_root hR₀ hQ₁ hQ₂ (G := G) hGR (θ := ⟨θ, hθR⟩) hθ0 hG' fun i => ofE _ (hS (hGc i))
  have hBE : A ≤ E :=
    Algebra.adjoin_le (Set.insert_subset (memE ⟨θ, hθR⟩ hθ) (Algebra.subset_adjoin.trans hS))
  -- the value at `f`
  have hf : ((f : K) : Ω) ∈ R₀ := Algebra.mem_inf.2 ⟨hfS, f.2⟩
  let cof : ℕ → S := fun e => ⟨((cf e : K) : Ω), by rw [hcf e]; exact hint' _ hfS e⟩
  obtain ⟨h, hψ⟩ := ht.2 (j₂ ⟨_, hf⟩) (hSL _ hfS) cof fun e => by
    rw [one_pow, one_mul]
    exact hcf e
  exact ⟨h, (eq_of_mem_localRing hQ₂ hBE ⟨_, hf⟩ hfS).trans hψ⟩

/-- **Quotients.** If `f q = p` in the ring of `C`, with `p, q` in the local ring of `B` and
`T π q ≠ 0`, then `T π f` is the quotient of the flow series of `p` and `q`. -/
theorem IsLetterOfFamily.lift_apply_eq_hsum_div {f q p : chartSub K C} (hfq : f * q = p)
    (hpS : ((p : K) : Ω) ∈ localRing B) (hqS : ((q : K) : Ω) ∈ localRing B)
    (cp cq : ℕ → chartSub K C')
    (hcp : ∀ e, ((cp e : K) : Ω) = seriesCoeff L F.toAlgHom e ((p : K) : Ω))
    (hcq : ∀ e, ((cq e : K) : Ω) = seriesCoeff L F.toAlgHom e ((q : K) : Ω))
    (hq0 : T (extendPt π₂ fun _ => π₂ ν * s) q ≠ 0) :
    ∃ (hp : IsSmall (fun e => π₂ (cp e) * (π₂ zν * (π₂ ν * s)) ^ e))
      (hq : IsSmall (fun e => π₂ (cq e) * (π₂ zν * (π₂ ν * s)) ^ e)),
      T (extendPt π₂ fun _ => π₂ ν * s) f = hp.family.hsum / hq.family.hsum := by
  obtain ⟨hp, hTp⟩ := hℓ.lift_apply_eq_hsum hga hΦ hg hC' hν hT hzν hM htR hLK hB hMC hMC'
    hπ₂ hπ₂k hπ hs p hpS cp hcp
  obtain ⟨hq, hTq⟩ := hℓ.lift_apply_eq_hsum hga hΦ hg hC' hν hT hzν hM htR hLK hB hMC hMC'
    hπ₂ hπ₂k hπ hs q hqS cq hcq
  refine ⟨hp, hq, ?_⟩
  rw [← hTp, ← hTq, ← hfq, map_mul, mul_div_cancel_right₀ _ hq0]

end Letter

end Singularity.Charts
