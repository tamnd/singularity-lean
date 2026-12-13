/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.LinkInputsFlat
import Singularity.Charts.Proof.MarkedFlat
import Singularity.Charts.Proof.TinyRadiusPrep

/-!
# Lemma TR: Statement C♭ reduces to data with no translations

Let `D` be a datum of Statement C♭ whose translations `α_l` have integral models `d_l` over `A`, and let `D₀` be `D` with its translations removed and `Ψ` enlarged by the `d_l` (`Charts.Datum.dropTranslations`). A solution of C♭ for `D₀` gives one for `D` (`Charts.Datum.exists_isFlatSolution_of_dropTranslations`): one new Gauss variable `v` of tiny radius, outside the divisible hull of the value group, is added as a monomial coordinate, and a toric refinement puts `v / (d_l b)` in the chart ring for finitely many monomial denominators `b ∈ A[u₀]`.

The proof keeps any set `Λ` of translations in place: if `D` with only the translations in `Λ` (`Charts.Datum.keepTranslations`) has a solution `S₀`, the translations outside `Λ` are realized at the new variable of tiny radius and those in `Λ` stay at their variables of `S₀`, with the same radius (`Charts.Datum.exists_isFlatSolution_of_keepTranslations_of_fields`). For a marked datum (`Charts.Datum.IsMarkedFlatDatum`) with `Λ` the marked translations, the floors therefore carry over (`Charts.Datum.exists_isMarkedFlatSolution_of_dropUnmarked`).

Since clauses (3a) to (3c) are vacuous when `m = 0`, Statement C gives C♭ (`Charts.stableChartFlatWith_of_stableChartWith`, `stableChartFlatOver_of_stableChartOver`, `stableChartFlatFFiniteInDim_of_stableChartFFiniteInDim` and `stableChartFlatPerfectInDim_of_stableChartPerfectInDim`).

## The proof

The solution `S₀ = (u₀, C₀, g'⁰, θ⁰)` of `D₀` gives:

* a radius `c` below every cap and every `|d_l b|`, for `b` in a finite set `B` of monomial denominators of `C₀` in `A[u₀]`, with `-log c` outside the `ℚ`-span of the values of `K(u₀)`, and a Gauss element `v` of radius `c` over `K(u₀, a)`;
* the chart `C₁ = gaussChart C₀ v` of `K(u₀, v)` and a toric refinement `C` of it in which `v / (d_l b)` is an adapted monomial;
* the extensions of `g'⁰_t` and `θ⁰_b` that fix `v`, and a torus flow `v ↦ v (1 + a_0)` over `K(u₀)`.

For (3b), with `v = u_{ℓ(l)}`: `d_l^e coeff_e α'_l(f) ∈ R` for `f ∈ A[u₀]`, since `α'_l` fixes `u₀`, and then `v^e coeff_e α'_l(f) / b = (v / (d_l b)) (v / d_l)^(e-1) d_l^e coeff_e α'_l(f)`. This gives `v^e coeff_e α'_l(z) / z ∈ R` for the monomial coordinates `z` of `C₁` and `C`, which form a group (`Charts.rescaledUnits`), and `v^e coeff_e α'_l(s) ∈ R` for the generators `s` of the model of `C₀`, by dividing `s b` by `b`.
-/

open NNReal

universe u

namespace Singularity.Charts

open scoped Classical

open Monomialization

section Local

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

namespace Datum

/-- The datum `D` with its translations removed and `Ψ` enlarged by the finite set `Ψ'`. -/
noncomputable def dropTranslations (D : Datum k κ) (Ψ' : Finset (HahnSeries ℝ κ)) : Datum k κ where
  K₀ := D.K₀
  j := D.j
  T := D.T
  N := D.N
  a := D.a
  q := D.q
  g := D.g
  m := 0
  σ := Fin.elim0
  dir := fun l => l.elim0
  α := Fin.elim0
  cap := Fin.elim0
  γ := D.γ
  A := D.A
  Ψ := D.Ψ ∪ Ψ'

/-- Removing the translations of a datum of C♭ and adding non-zero elements of `K` to `Ψ` gives a datum of C♭. -/
theorem IsFlatDatum.dropTranslations {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {n : ℕ}
    {D : Datum k κ} (hD : D.IsFlatDatum G n) {Ψ' : Finset (HahnSeries ℝ κ)}
    (hΨ' : ∀ ψ ∈ Ψ', ψ ∈ D.field ∧ ψ ≠ 0) : (D.dropTranslations Ψ').IsFlatDatum G n where
  fg := hD.fg
  trdeg_le := hD.trdeg_le
  lm := hD.lm
  algebraicIndependent := hD.algebraicIndependent
  full := hD.full
  N_pos := hD.N_pos
  gauss := hD.gauss
  flow := hD.flow
  groupLaw := hD.groupLaw
  torus := hD.torus
  integralModel l := l.elim0
  cap_pos l := l.elim0
  cap_lt_one l := l.elim0
  one_lt_γ := hD.one_lt_γ
  model := hD.model
  Ψ_mem ψ hψ := (Finset.mem_union.1 hψ).elim (hD.Ψ_mem ψ) (hΨ' ψ)

/-- The datum `D` with only the translations in `Λ` kept, numbered in increasing order by `Fin Λ.card` (`Finset.orderEmbOfFin`), and `Ψ` enlarged by the finite set `Ψ'`. -/
noncomputable def keepTranslations (D : Datum k κ) (Λ : Finset (Fin D.m))
    (Ψ' : Finset (HahnSeries ℝ κ)) : Datum k κ where
  K₀ := D.K₀
  j := D.j
  T := D.T
  N := D.N
  a := D.a
  q := D.q
  g := D.g
  m := Λ.card
  σ l := D.σ (Λ.orderEmbOfFin rfl l)
  dir l := D.dir (Λ.orderEmbOfFin rfl l)
  α l := D.α (Λ.orderEmbOfFin rfl l)
  cap l := D.cap (Λ.orderEmbOfFin rfl l)
  γ := D.γ
  A := D.A
  Ψ := D.Ψ ∪ Ψ'

/-- Keeping only some translations of a datum of C♭ and adding non-zero elements of `K` to `Ψ` gives a datum of C♭. -/
theorem IsFlatDatum.keepTranslations {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {n : ℕ}
    {D : Datum k κ} (hD : D.IsFlatDatum G n) (Λ : Finset (Fin D.m))
    {Ψ' : Finset (HahnSeries ℝ κ)} (hΨ' : ∀ ψ ∈ Ψ', ψ ∈ D.field ∧ ψ ≠ 0) :
    (D.keepTranslations Λ Ψ').IsFlatDatum G n where
  fg := hD.fg
  trdeg_le := hD.trdeg_le
  lm := hD.lm
  algebraicIndependent := hD.algebraicIndependent
  full := hD.full
  N_pos := hD.N_pos
  gauss := hD.gauss
  flow := hD.flow
  groupLaw := hD.groupLaw
  torus := hD.torus
  integralModel _ := hD.integralModel _
  cap_pos _ := hD.cap_pos _
  cap_lt_one _ := hD.cap_lt_one _
  one_lt_γ := hD.one_lt_γ
  model := hD.model
  Ψ_mem ψ hψ := (Finset.mem_union.1 hψ).elim (hD.Ψ_mem ψ) (hΨ' ψ)

/-- A solution of `D` with its translations removed, read as a solution of `D` keeping no translation. -/
def Solution.keepEmpty {D : Datum k κ} {Ψ' : Finset (HahnSeries ℝ κ)}
    (S : (D.dropTranslations Ψ').Solution) : (D.keepTranslations ∅ Ψ').Solution where
  d := S.d
  u := S.u
  c := S.c
  ℓ l := (Fin.cast (Finset.card_empty (α := Fin D.m)) l).elim0
  C := S.C
  g' := S.g'
  θ := S.θ
  α' l := (Fin.cast (Finset.card_empty (α := Fin D.m)) l).elim0

/-- A solution of C♭ of `D` with its translations removed is one of `D` keeping no translation. -/
theorem Solution.IsFlatSolution.keepEmpty {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    {D : Datum k κ} {Ψ' : Finset (HahnSeries ℝ κ)} {S : (D.dropTranslations Ψ').Solution}
    (hS : S.IsFlatSolution G) : S.keepEmpty.IsFlatSolution G where
  radius_pos := hS.radius_pos
  radius_lt_one := hS.radius_lt_one
  gauss := hS.gauss
  chart := hS.chart
  denominators := hS.denominators
  adapted_Ψ := hS.adapted_Ψ
  adapted_u := hS.adapted_u
  flow := hS.flow
  flow_eq := hS.flow_eq
  flow_fix := hS.flow_fix
  flow_stable := hS.flow_stable
  torus := hS.torus
  torus_isTorusFlow := hS.torus_isTorusFlow
  torus_stable := hS.torus_stable
  extension l := (Fin.cast (Finset.card_empty (α := Fin D.m)) l).elim0
  extension_fix l := (Fin.cast (Finset.card_empty (α := Fin D.m)) l).elim0
  cap l := (Fin.cast (Finset.card_empty (α := Fin D.m)) l).elim0
  integral l := (Fin.cast (Finset.card_empty (α := Fin D.m)) l).elim0
  integral_z l := (Fin.cast (Finset.card_empty (α := Fin D.m)) l).elim0

/-- A datum of C♭ with no translations is a datum of Statement C: (H5) is vacuous. -/
theorem IsFlatDatum.isDatum_of_m_eq_zero {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    {n : ℕ} {D : Datum k κ} (hD : D.IsFlatDatum G n) (hm : D.m = 0) : D.IsDatum G n where
  fg := hD.fg
  trdeg_le := hD.trdeg_le
  lm := hD.lm
  algebraicIndependent := hD.algebraicIndependent
  full := hD.full
  N_pos := hD.N_pos
  gauss := hD.gauss
  flow := hD.flow
  groupLaw := hD.groupLaw
  torus := hD.torus
  chart l := (Fin.cast hm l).elim0
  translation l := (Fin.cast hm l).elim0
  cap_pos := hD.cap_pos
  cap_lt_one := hD.cap_lt_one
  one_lt_γ := hD.one_lt_γ
  model := hD.model
  Ψ_mem := hD.Ψ_mem

set_option maxHeartbeats 1000000 in
/-- **Lemma TR (tiny radius), keeping some translations.** Let `k`, `κ`, `G` and `D` be as in `Charts.Datum.exists_isFlatSolution_of_dropTranslations_of_fields`, let `Λ` be a set of translations, and let `d_l ≠ 0` in `R_A` with `d_l^e coeff_e α_l(f) ∈ R_A` for `f ∈ R_A` and `l ∉ Λ`. If `D` with only the translations in `Λ` and with `Ψ ∪ Ψ'`, where `Ψ'` contains every `d_l` with `l ∉ Λ`, has a solution `S₀` of C♭, then `D` has a solution `S` of C♭ in which every kept translation sits at the variable of `S₀` that carries it, with the same radius. The translations outside `Λ` sit at one new variable of tiny radius. So a lower bound on the radius of a kept translation, such as the floor of a marked translation, survives: the tiny radius is used only for the translations outside `Λ`. -/
theorem exists_isFlatSolution_of_keepTranslations_of_fields {p : ℕ} [Fact p.Prime] [CharP k p]
    [IsAlgClosed κ] (h₀ : Cardinal.aleph0 < Algebra.trdeg k κ)
    (h₁ : Cardinal.mk k < Algebra.trdeg k κ) {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    (hGiso : ∀ g, G g → IsIsometric g)
    (hG : ∀ g τ, G g → IsIsometric τ → FixesGround k τ → G (τ.trans g))
    (hG1 : G (RingEquiv.refl _)) {D : Datum k κ} (hDfg : D.K₀.FG) (hDN : 0 < D.N)
    (hDgauss : IsGaussTuple D.field D.a fun _ => 1) (hDcap : ∀ l, 0 < D.cap l)
    (hDint : ∀ l, HasIntegralModel D.field D.A (D.α l)) (hDmodel : IsAffineModelIn D.field D.A)
    (Λ : Finset (Fin D.m)) (Ψ' : Finset (HahnSeries ℝ κ)) (d : Fin D.m → HahnSeries ℝ κ)
    (hd : ∀ l ∉ Λ, d l ∈ localRing D.A) (hd0 : ∀ l ∉ Λ, d l ≠ 0)
    (hdα : ∀ l ∉ Λ, ∀ f ∈ localRing D.A, ∀ e : ℕ,
      d l ^ e * seriesCoeff D.field (D.α l) e f ∈ localRing D.A)
    (hΨ' : ∀ l ∉ Λ, d l ∈ Ψ') (S₀ : (D.keepTranslations Λ Ψ').Solution)
    (hS₀ : S₀.IsFlatSolution G) :
    ∃ S : D.Solution, S.IsFlatSolution G ∧
      ∀ l', S.c (S.ℓ (Λ.orderEmbOfFin rfl l')) = S₀.c (S₀.ℓ l') := by
  classical
  obtain ⟨d₀, u₀, c₀, ℓ₀, C₀, g₀, θ₀, α₀⟩ := S₀
  have hc₀ : ∀ b, 0 < c₀ b := hS₀.radius_pos
  have hc₀1 : ∀ b, c₀ b < 1 := hS₀.radius_lt_one
  have hgauss₀ : IsGaussTuple (adjoinTuple D.field D.a) u₀ c₀ := hS₀.gauss
  have hC₀ : IsMonomialChart (adjoinTuple D.field u₀) C₀ := hS₀.chart
  have hden₀ : HasMonomialDenominators C₀
      (Algebra.adjoin k ((D.A : Set (HahnSeries ℝ κ)) ∪ Set.range u₀)) := hS₀.denominators
  have hΨ₀ : ∀ ψ ∈ D.Ψ ∪ Ψ', IsAdapted C₀ ψ := hS₀.adapted_Ψ
  have hu₀ : ∀ b, IsAdapted C₀ (u₀ b) := hS₀.adapted_u
  have hflow₀ : ∀ t : Fin D.q, IsGenericFlow G (adjoinTuple D.field u₀) D.a (g₀ t) := hS₀.flow
  have hflow_eq₀ : ∀ t : Fin D.q, ∀ f ∈ D.field, g₀ t f = D.g t f := hS₀.flow_eq
  have hflow_fix₀ : ∀ (t : Fin D.q) b, g₀ t (u₀ b) = u₀ b := hS₀.flow_fix
  have hflow_st₀ : ∀ t : Fin D.q, IsStableAt C₀ D.a (g₀ t) := hS₀.flow_stable
  have hθ₀ : ∀ b, IsGenericFlow G (adjoinTuple D.field u₀) D.a (θ₀ b) := hS₀.torus
  have hθT₀ : ∀ b, IsTorusFlow D.field u₀ b D.a (θ₀ b) := hS₀.torus_isTorusFlow
  have hθst₀ : ∀ b, IsStableAt C₀ D.a (θ₀ b) := hS₀.torus_stable
  have hext₀ := hS₀.extension
  have hfix₀ := hS₀.extension_fix
  have hcap₀ := hS₀.cap
  have hint₀ := hS₀.integral
  have hintz₀ := hS₀.integral_z
  clear hS₀
  set F := adjoinTuple D.field u₀ with hF
  have hKfg : D.field.FG := fg_adjoinTuple hDfg D.T
  have hFfg : F.FG := fg_adjoinTuple hKfg u₀
  have hFtr : Algebra.trdeg k F ≤ Cardinal.aleph0 := (trdeg_lt_aleph0_of_fg hFfg).le
  have hFa : adjoinTuple F D.a = adjoinTuple (adjoinTuple D.field D.a) u₀ := by
    rw [hF, adjoinTuple_adjoinTuple, adjoinTuple_adjoinTuple]
    exact adjoinTuple_congr_range (by rw [Set.Sum.elim_range, Set.Sum.elim_range, Set.union_comm])
  have hreflK : IsGenericFlow G D.field D.a (RingEquiv.refl _) := ⟨hG1, fun _ => rfl, by simp⟩
  have hreflF : IsGenericFlow G F D.a (RingEquiv.refl _) := ⟨hG1, fun _ => rfl, by simp⟩
  have haF : IsGaussTuple F D.a fun _ => 1 :=
    (hreflK.exists_extend_model h₀ h₁ (trdeg_lt_aleph0_of_fg hKfg).le hGiso hG hDgauss hc₀
      hgauss₀ (ε := fun _ => 1) (fun _ => subset_henselization _ (one_mem _))
      (fun _ => map_one _)).1
  -- the finite set `B` of monomial denominators
  obtain ⟨s, hs⟩ := hC₀.model.1
  set A₁ := Algebra.adjoin k ((D.A : Set (HahnSeries ℝ κ)) ∪ Set.range u₀) with hA₁
  choose! bf hbfA hbfm hbfmul using hden₀.2
  have hz₀ := hC₀.z_ne_zero
  have hne : ∀ {x}, IsMonomial C₀ x → x ≠ 0 := by
    rintro _ ⟨e, he, m, rfl⟩
    exact mul_ne_zero he.2.1 (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hz₀ i))
  have hsR : ∀ x ∈ s, x ∈ C₀.ring := fun x hx =>
    mem_localRing_of_mem (hs ▸ Algebra.subset_adjoin hx)
  obtain ⟨B, hBdef⟩ : ∃ B : Finset (HahnSeries ℝ κ), B = insert 1 (s.image bf ∪
      Finset.univ.image (fun i => bf (C₀.z i)) ∪
      Finset.univ.image (fun i => C₀.z i * bf (C₀.z i))) := ⟨_, rfl⟩
  have hB : ∀ b ∈ B, b ∈ A₁ ∧ IsMonomial C₀ b := by
    intro b hb
    rw [hBdef] at hb
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hb
    rcases hb with rfl | (⟨x, hx, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact ⟨one_mem _, Monomialization.isMonomial_one⟩
    · exact ⟨hbfA x (hsR x hx), hbfm x (hsR x hx)⟩
    · exact ⟨hbfA _ (hC₀.z_mem i), hbfm _ (hC₀.z_mem i)⟩
    · exact ⟨hbfmul _ (hC₀.z_mem i),
        isMonomial_mul hz₀ (isMonomial_z i) (hbfm _ (hC₀.z_mem i))⟩
  have hB1 : (1 : HahnSeries ℝ κ) ∈ B := by rw [hBdef]; exact Finset.mem_insert_self _ _
  have hBs : ∀ x ∈ s, bf x ∈ B := fun x hx => by
    rw [hBdef]
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)))
  have hBb : ∀ i, bf (C₀.z i) ∈ B := fun i => by
    rw [hBdef]
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩)))
  have hBg : ∀ i, C₀.z i * bf (C₀.z i) ∈ B := fun i => by
    rw [hBdef]
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩))
  -- the denominators `d'_l`, equal to `d_l` for `l ∉ Λ` and to `1` for `l ∈ Λ`
  obtain ⟨d', hd'def⟩ : ∃ d' : Fin D.m → HahnSeries ℝ κ, d' = fun l => if l ∈ Λ then 1 else d l :=
    ⟨_, rfl⟩
  have hd'out : ∀ l ∉ Λ, d' l = d l := fun l hl => by rw [hd'def]; simp [hl]
  have hd0' : ∀ l, d' l ≠ 0 := fun l => by
    rw [hd'def]; dsimp only; split_ifs with hl
    exacts [one_ne_zero, hd0 l hl]
  have hdm : ∀ l, IsMonomial C₀ (d' l) := fun l => by
    rw [hd'def]; dsimp only; split_ifs with hl
    · exact Monomialization.isMonomial_one
    · exact (hΨ₀ (d l) (Finset.mem_union_right _ (hΨ' l hl))).1
  -- the radius `c`
  obtain ⟨c, hc0, hc1, hct, hlog⟩ := exists_tinyRadius hFfg
    (Sum.elim D.cap fun p : Fin D.m × B => absVal (d' p.1 * p.2.1)) (by
      rintro (l | ⟨l, b, hb⟩)
      · exact hDcap l
      · show 0 < absVal (d' l * b)
        exact (Valuation.pos_iff _).2 (mul_ne_zero (hd0' l) (hne (hB b hb).2)))
  have hccap : ∀ l, c < D.cap l := fun l => hct (Sum.inl l)
  have hcdb : ∀ l, ∀ b ∈ B, c < absVal (d' l * b) := fun l b hb => hct (Sum.inr (l, ⟨b, hb⟩))
  -- the Gauss element `v`
  obtain ⟨ω, hω⟩ := exists_isGaussTuple h₀ h₁ (F := adjoinTuple F D.a)
    (trdeg_lt_aleph0_of_fg (fg_adjoinTuple hFfg D.a)).le (fun _ : Fin 1 => c) fun _ => hc0
  obtain ⟨v, hvG⟩ : ∃ v : HahnSeries ℝ κ,
      IsGaussTuple (adjoinTuple F D.a) (fun _ : Unit => v) fun _ => c :=
    ⟨_, hω.comp (f := fun _ : Unit => (0 : Fin 1)) fun _ _ _ => rfl⟩
  have hv1 : absVal v = c := hvG.absVal_eq ()
  have hv0 : v ≠ 0 := fun h => by rw [h, map_zero] at hv1; exact hc0.ne hv1
  have hvlt : absVal v < 1 := hv1 ▸ hc1
  have hvF : IsGaussTuple F (fun _ : Unit => v) fun _ => absVal v := by
    rw [hv1]
    exact hvG.mono (le_adjoinTuple _ _)
  have hv1F : ∀ g ∈ F, ∀ n : ℤ, absVal (g * v ^ n) = 1 → n = 0 :=
    eq_zero_of_absVal_mul_zpow_eq_one fun e he => absVal_pow_notMem_valueSet hv1 hc0 hlog e he
  -- the tuple `u = (u₀, v)` and the chart `C₁ = C₀[v]`
  set C₁ := gaussChart C₀ v with hC₁def
  have hC₁ : IsMonomialChart (adjoinOne F v) C₁ := isMonomialChart_gaussChart hC₀ hvF hv0 hvlt hv1F
  have hz₁ : ∀ j, C₁.z j ≠ 0 := gaussChart_z_ne_zero hz₀ hv0
  have hmon₁ : ∀ {x}, IsMonomial C₀ x → IsMonomial C₁ x := fun h =>
    isMonomial_gaussChart hC₀ hv0 hvlt.le h
  have hz₁last : C₁.z (Fin.last C₀.r) = v := snocChart_z_last
  have hz₁cast : ∀ i, C₁.z (Fin.castSucc i) = C₀.z i := fun i => snocChart_z_castSucc i
  obtain ⟨u, hudef⟩ : ∃ u : Fin (d₀ + 1) → HahnSeries ℝ κ,
      u = Fin.snoc (α := fun _ => HahnSeries ℝ κ) u₀ v := ⟨_, rfl⟩
  have hulast : u (Fin.last d₀) = v := by
    rw [hudef]; exact Fin.snoc_last (α := fun _ => HahnSeries ℝ κ) ..
  have hucast : ∀ i, u (Fin.castSucc i) = u₀ i := fun i => by
    rw [hudef]; exact Fin.snoc_castSucc (α := fun _ => HahnSeries ℝ κ) ..
  have hfield : adjoinTuple D.field u = adjoinOne F v := by
    rw [hudef]; exact adjoinTuple_snoc _ _ _
  -- the toric refinement `C` of `C₁`
  obtain ⟨Ψ₁, hΨ₁def⟩ : ∃ Ψ₁ : Finset (HahnSeries ℝ κ), Ψ₁ = D.Ψ ∪ Finset.univ.image u ∪
      (Finset.univ ×ˢ B).image (fun p => v / (d' p.1 * p.2)) := ⟨_, rfl⟩
  have hΨΨ₁ : ∀ ψ ∈ D.Ψ, ψ ∈ Ψ₁ := fun ψ hψ => by
    rw [hΨ₁def]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hψ)
  have huΨ₁ : ∀ b, u b ∈ Ψ₁ := fun b => by
    rw [hΨ₁def]
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
  have hφΨ₁ : ∀ l, ∀ b ∈ B, v / (d' l * b) ∈ Ψ₁ := fun l b hb => by
    rw [hΨ₁def]
    exact Finset.mem_union_right _
      (Finset.mem_image.2 ⟨(l, b), Finset.mem_product.2 ⟨Finset.mem_univ l, hb⟩, rfl⟩)
  have hΨ₁ : ∀ ψ ∈ Ψ₁, IsMonomial C₁ ψ := by
    intro ψ hψ
    rw [hΨ₁def] at hψ
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_product, Prod.exists] at hψ
    rcases hψ with (hψ | ⟨b, rfl⟩) | ⟨l, b, hb, rfl⟩
    · exact hmon₁ (hΨ₀ ψ (Finset.mem_union_left _ hψ)).1
    · induction b using Fin.lastCases with
      | last => rw [hulast]; exact isMonomial_self_gaussChart
      | cast i => rw [hucast]; exact hmon₁ (hu₀ i).1
    · rw [div_eq_mul_inv]
      exact isMonomial_mul hz₁ isMonomial_self_gaussChart
        (isMonomial_inv (isMonomial_mul hz₁ (hmon₁ (hdm l)) (hmon₁ (hB b hb).2)))
  obtain ⟨bb, hT, hle, hx, hα, -, hmd, had, -⟩ := exists_toricRefinement hC₁ Ψ₁ hΨ₁
  set C := toricChart C₁ bb with hCdef
  have hTR := isToricRefinement_toricChart bb hT hx hα
  -- inclusions
  have hR₀ : ∀ x ∈ C₀.ring, x ∈ C.ring := fun x hx => hle (ring_le_gaussChart hx)
  have hR₁C : ∀ x ∈ C₁.ring, x ∈ C.ring := fun x hx => hle hx
  have hKF : D.field ≤ F := le_adjoinTuple _ _
  have hKu : D.field ≤ adjoinTuple D.field u := le_adjoinTuple _ _
  have hFL : F ≤ adjoinTuple D.field u := by rw [hfield]; exact le_adjoinOne F v
  have hR₀F : ∀ x ∈ C₀.ring, x ∈ F := fun x hx => hC₀.model.localRing_subset hx
  have hR₀L : ∀ x ∈ C₀.ring, x ∈ adjoinTuple D.field u := fun x hx => hFL (hR₀F x hx)
  have hR₁L : ∀ x ∈ C₁.ring, x ∈ adjoinTuple D.field u := fun x hx => by
    rw [hfield]; exact hC₁.model.localRing_subset hx
  have hCL : (C.model : Set (HahnSeries ℝ κ)) ⊆ adjoinTuple D.field u := by
    rw [hfield]; exact hT.model.2.1
  have hFE : ∀ x ∈ F, x ∈ henselization (adjoinTuple F D.a) := fun x hx =>
    subset_henselization _ (le_adjoinTuple _ _ hx)
  have hRE : (C₀.ring : Set (HahnSeries ℝ κ)) ⊆ henselization (adjoinTuple F D.a) :=
    fun x hx => hFE x (hR₀F x hx)
  have hu₀F : ∀ i, u₀ i ∈ F := fun i => mem_adjoinTuple _ _ i
  have hu₀L : ∀ i, u₀ i ∈ adjoinTuple D.field u := fun i => hFL (hu₀F i)
  have hvL : v ∈ adjoinTuple D.field u := by rw [← hulast]; exact mem_adjoinTuple _ _ _
  have hSL : (D.A : Set (HahnSeries ℝ κ)) ∪ Set.range u₀ ⊆ adjoinTuple D.field u :=
    Set.union_subset (fun x hx => hKu (hDmodel.2.1 hx)) (Set.range_subset_iff.2 hu₀L)
  have hA₁L : ∀ y ∈ A₁, y ∈ adjoinTuple D.field u := fun y hy =>
    (Algebra.adjoin_le (S := (adjoinTuple D.field u).toSubalgebra) hSL) hy
  have hA₁C : ∀ y ∈ A₁, y ∈ C.ring := fun y hy => hR₀ y (hden₀.1 hy)
  have hDA : ∀ y ∈ localRing D.A, y ∈ C.ring := fun y hy => hR₀ y
    (localRing_le_localRing (fun x hx => hden₀.1 (Algebra.subset_adjoin (Or.inl hx))) hy)
  -- clause (1)
  have hAu : Algebra.adjoin k (insert v (A₁ : Set (HahnSeries ℝ κ))) =
      Algebra.adjoin k ((D.A : Set (HahnSeries ℝ κ)) ∪ Set.range u) := by
    apply le_antisymm
    · refine Algebra.adjoin_le (Set.insert_subset_iff.2
        ⟨Algebra.subset_adjoin (Or.inr ⟨Fin.last d₀, hulast⟩), ?_⟩)
      exact SetLike.coe_subset_coe.2 (Algebra.adjoin_mono (Set.union_subset_union_right _
        (Set.range_subset_iff.2 fun i => ⟨Fin.castSucc i, hucast i⟩)))
    · refine Algebra.adjoin_le (Set.union_subset (fun x hx => Algebra.subset_adjoin
        (Set.mem_insert_of_mem _ (Algebra.subset_adjoin (Or.inl hx)))) ?_)
      rintro _ ⟨b, rfl⟩
      induction b using Fin.lastCases with
      | last => rw [hulast]; exact Algebra.subset_adjoin (Set.mem_insert _ _)
      | cast i =>
        rw [hucast]
        exact Algebra.subset_adjoin
          (Set.mem_insert_of_mem _ (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)))
  have hden : HasMonomialDenominators C
      (Algebra.adjoin k ((D.A : Set (HahnSeries ℝ κ)) ∪ Set.range u)) := by
    have h := hmd (Algebra.adjoin k (insert v (A₁ : Set (HahnSeries ℝ κ)))).toSubring
      (hasMonomialDenominators_gaussChart hC₀ hden₀ hv0 hvlt.le)
    rwa [Subalgebra.coe_toSubring, hAu] at h
  -- clause (2): the flows
  have hH1 : ∀ C' : Chart k κ, (1 : HahnSeries ℝ κ) ∈ chartHensel C' D.a := fun _ =>
    (hensClosure _).one_mem
  have hstab : ∀ g g₀ : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, IsStableAt C₀ D.a g₀ →
      g₀ '' henselization (adjoinTuple F D.a) = henselization (adjoinTuple F D.a) →
      (∀ x ∈ henselization (adjoinTuple F D.a), g x = g₀ x) → IsIsometric g →
      (∀ i, g (D.a i) = D.a i) → g v / v ∈ chartHensel C₁ D.a →
      g.symm v / v ∈ chartHensel C₁ D.a → IsStableAt C D.a g :=
    fun g g₀ h₀' hE hgE hg ha hgv hgv' =>
      (isStableAt_gaussChart_of_eqOn h₀' hRE hE hgE hg ha hz₀ hC₀.z_mem hv0 hgv
        hgv').toricRefinement hTR hz₁ hg
  have hfixv : ∀ g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, g v = v →
      g v / v ∈ chartHensel C₁ D.a ∧ g.symm v / v ∈ chartHensel C₁ D.a := fun g hg => by
    rw [hg, (RingEquiv.symm_apply_eq g).2 hg.symm, div_self hv0]
    exact ⟨hH1 _, hH1 _⟩
  choose ge hge hgeE hgev using fun t =>
    (hflow₀ t).exists_extend_fixing_model h₀ h₁ hFtr hGiso hG haF (fun _ => hc0) hvG
  choose θe hθe hθeE hθev using fun b =>
    (hθ₀ b).exists_extend_fixing_model h₀ h₁ hFtr hGiso hG haF (fun _ => hc0) hvG
  have hN := hDN
  have ha₀1 : absVal (1 + D.a ⟨0, hN⟩) = 1 := by
    have h := (hDgauss.mul_add (ε := 1) (e := 1) (fun _ => by simp) fun _ => by simp).absVal_eq
      ⟨0, hN⟩
    simpa [add_comm] using h
  have ha₀0 : 1 + D.a ⟨0, hN⟩ ≠ 0 := fun h => by
    rw [h, map_zero] at ha₀1; exact zero_ne_one ha₀1
  obtain ⟨-, θv, hθv, hθvE, hθvv⟩ := hreflF.exists_extend_model h₀ h₁ hFtr hGiso hG haF
    (fun _ => hc0) hvG (ε := fun _ => 1 + D.a ⟨0, hN⟩)
    (fun _ => subset_henselization _ (add_mem (one_mem _) (mem_adjoinTuple _ _ _)))
    fun _ => ha₀1
  have hθvv' : θv v = (1 + D.a ⟨0, hN⟩) * v := hθvv ()
  have hθvF : ∀ x ∈ F, θv x = x := fun x hx => hθvE x (hFE x hx)
  have hθvsymm : θv.symm v = (1 + D.a ⟨0, hN⟩)⁻¹ * v := by
    rw [RingEquiv.symm_apply_eq, map_mul, map_inv₀, hθvv', map_add, map_one, hθv.2.1,
      inv_mul_cancel_left₀ ha₀0]
  have ha₀H : 1 + D.a ⟨0, hN⟩ ∈ chartHensel C₁ D.a :=
    (hensClosure _).add_mem (hensClosure _).one_mem
      (le_hensClosure _ (Subring.subset_closure (Or.inr ⟨_, rfl⟩)))
  have hθvH : θv v / v ∈ chartHensel C₁ D.a ∧ θv.symm v / v ∈ chartHensel C₁ D.a := by
    rw [hθvv', hθvsymm, mul_div_assoc, mul_div_assoc, div_self hv0, mul_one, mul_one]
    exact ⟨ha₀H, (isHenselClosed_hensClosure _).1 _ ha₀H ha₀1⟩
  have hreflC₀ : IsStableAt C₀ D.a (RingEquiv.refl _) :=
    ⟨by simp, fun i => by rw [RingEquiv.refl_apply, div_self (hz₀ i)]; exact hH1 _⟩
  obtain ⟨θ, hθlast, hθcast⟩ : ∃ θ : Fin (d₀ + 1) → HahnSeries ℝ κ ≃+* HahnSeries ℝ κ,
      θ (Fin.last d₀) = θv ∧ ∀ i, θ (Fin.castSucc i) = θe i :=
    ⟨Fin.snoc (α := fun _ => HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) θe θv,
      Fin.snoc_last (α := fun _ => HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) ..,
      fun i => Fin.snoc_castSucc (α := fun _ => HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) ..⟩
  -- the radii and the extensions `α'_l`
  obtain ⟨c', hc'def⟩ : ∃ c' : Fin (d₀ + 1) → ℝ≥0, c' = Fin.snoc (α := fun _ => ℝ≥0) c₀ c :=
    ⟨_, rfl⟩
  have hc'last : c' (Fin.last d₀) = c := by
    rw [hc'def]; exact Fin.snoc_last (α := fun _ => ℝ≥0) ..
  have hc'cast : ∀ i, c' (Fin.castSucc i) = c₀ i := fun i => by
    rw [hc'def]; exact Fin.snoc_castSucc (α := fun _ => ℝ≥0) ..
  have hcpos : ∀ b, 0 < c' b := fun b => by
    induction b using Fin.lastCases with
    | last => rw [hc'last]; exact hc0
    | cast i => rw [hc'cast]; exact hc₀ i
  have hgauss : IsGaussTuple (adjoinTuple D.field D.a) u c' := by
    rw [hudef, hc'def]
    exact hgauss₀.snoc (by rw [← hFa]; exact hvG)
  have hind : AlgebraicIndependent D.field u :=
    (hgauss.mono (le_adjoinTuple _ _)).algebraicIndependent hcpos
  obtain ⟨α', hα'⟩ : ∃ α' : Fin D.m → adjoinTuple D.field u →+* PowerSeries (adjoinTuple D.field u),
      ∀ l, α' l = extendTupleHom (D.α l).toRingHom (fun f => (hDint l).1 f) hind :=
    ⟨_, fun _ => rfl⟩
  have hα0' : ∀ l (f : adjoinTuple D.field u), PowerSeries.constantCoeff (α' l f) = f :=
    fun l f => by rw [hα']; exact constantCoeff_extendTupleHom _ _ hind f
  have hk' : ∀ l (r : k), α' l (algebraMap k (adjoinTuple D.field u) r) =
      PowerSeries.C (algebraMap k (adjoinTuple D.field u) r) := fun l r => by
    have h : algebraMap k (adjoinTuple D.field u) r =
        inclAdjoinTuple D.field u (algebraMap k D.field r) :=
      ((IntermediateField.inclusion (le_adjoinTuple D.field u)).commutes r).symm
    have hc : (D.α l).toRingHom (algebraMap k D.field r) = PowerSeries.C (algebraMap k D.field r) :=
      ((D.α l).commutes r).trans PowerSeries.algebraMap_apply
    rw [hα', h]
    exact (extendTupleHom_incl _ _ hind _).trans
      ((congrArg (PowerSeries.map (inclAdjoinTuple D.field u)) hc).trans (by rw [PowerSeries.map_C]))
  have hext : ∀ l, ∀ f ∈ D.field, ∀ e, seriesCoeff (adjoinTuple D.field u) (α' l) e f =
      seriesCoeff D.field (D.α l) e f := fun l f hf e => by
    rw [hα']; exact seriesCoeff_extendTupleHom _ _ hind hf e
  have hfix : ∀ l b, α' l (ofAmbient (adjoinTuple D.field u) (u b)) =
      PowerSeries.C (ofAmbient (adjoinTuple D.field u) (u b)) := fun l b => by
    rw [hα']; exact extendTupleHom_fix _ _ hind b
  -- clause (3b)
  have hSC : Algebra.adjoin k ((s : Set (HahnSeries ℝ κ)) ∪ Set.range C₁.z ∪ Set.range C.z) =
      C.model := by
    apply le_antisymm
    · refine Algebra.adjoin_le (Set.union_subset (Set.union_subset ?_ ?_) ?_)
      · intro x hx
        exact model_le_refine (C := C₁) (model_le_gaussChart (hs ▸ Algebra.subset_adjoin hx))
      · rintro _ ⟨i, rfl⟩
        exact model_le_refine (C := C₁) (z_mem_refine_model (C := snocChart C₀ v) i)
      · rintro _ ⟨j, rfl⟩
        exact z_mem_refine_model (C := C₁) j
    · have h₁ : C₁.model ≤
          Algebra.adjoin k ((s : Set (HahnSeries ℝ κ)) ∪ Set.range C₁.z ∪ Set.range C.z) := by
        change Algebra.adjoin k ((C₀.model : Set (HahnSeries ℝ κ)) ∪
          Set.range (snocChart C₀ v).z) ≤ _
        refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
        · rw [← hs]
          exact SetLike.coe_subset_coe.2 (Algebra.adjoin_mono fun x hx => Or.inl (Or.inl hx))
        · rintro _ ⟨i, rfl⟩
          exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
      change Algebra.adjoin k ((C₁.model : Set (HahnSeries ℝ κ)) ∪ Set.range C.z) ≤ _
      exact Algebra.adjoin_le (Set.union_subset (fun x hx => h₁ hx)
        fun x hx => Algebra.subset_adjoin (Or.inr hx))
  have hz₁or : ∀ i, C₁.z i = v ∨ C₁.z i ∈ Set.range C₀.z := by
    intro i
    induction i using Fin.lastCases with
    | last => exact Or.inl hz₁last
    | cast i => exact Or.inr ⟨i, (hz₁cast i).symm⟩
  -- the variables `u_{ℓ(l)}`: the kept ones from `S₀`, the others at `v`
  have hmemΛ : ∀ l ∈ Λ, ∃ l', Λ.orderEmbOfFin rfl l' = l := fun l hl =>
    ⟨(Λ.orderIsoOfFin rfl).symm ⟨l, hl⟩, by
      rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]⟩
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ : Fin D.m → Fin (d₀ + 1), ℓ = fun l => if h : l ∈ Λ then
      Fin.castSucc (ℓ₀ ((Λ.orderIsoOfFin rfl).symm ⟨l, h⟩)) else Fin.last d₀ := ⟨_, rfl⟩
  have hℓout : ∀ l ∉ Λ, ℓ l = Fin.last d₀ := fun l hl => by rw [hℓdef]; simp [hl]
  have hℓin : ∀ l', ℓ (Λ.orderEmbOfFin rfl l') = Fin.castSucc (ℓ₀ l') := fun l' => by
    have hmem := Λ.orderEmbOfFin_mem rfl l'
    have h : (⟨Λ.orderEmbOfFin rfl l', hmem⟩ : Λ) = Λ.orderIsoOfFin rfl l' :=
      Subtype.ext (Finset.coe_orderIsoOfFin_apply _ _ _).symm
    rw [hℓdef]; simp only [hmem, ↓reduceDIte]; rw [h, OrderIso.symm_apply_apply]
  have hind₀ : AlgebraicIndependent D.field u₀ :=
    (hgauss₀.mono (le_adjoinTuple _ _)).algebraicIndependent hc₀
  have hint : ∀ l, (∀ f ∈ C.ring, ∀ e,
      u (ℓ l) ^ e * seriesCoeff (adjoinTuple D.field u) (α' l) e f ∈ C.ring) ∧
      ∀ j e, u (ℓ l) ^ e * seriesCoeff (adjoinTuple D.field u) (α' l) e (C.z j) / C.z j ∈
        C.ring := by
    intro l
    have hfv : α' l (ofAmbient (adjoinTuple D.field u) v) =
        PowerSeries.C (ofAmbient (adjoinTuple D.field u) v) := by
      have := hfix l (Fin.last d₀)
      rwa [hulast] at this
    by_cases hl : l ∈ Λ
    · -- a kept translation: (3b) passes from `C₀` to `C`
      obtain ⟨l', rfl⟩ := hmemΛ l hl
      rw [hℓin, hucast]
      have hagree : ∀ x ∈ F, ∀ n, seriesCoeff (adjoinTuple D.field u)
          (α' (Λ.orderEmbOfFin rfl l')) n x = seriesCoeff F (α₀ l') n x := fun x hx n =>
        seriesCoeff_eq_of_adjoinTuple hind₀ hFL
          (fun f hf n => (hext _ f hf n).trans (hext₀ l' f hf n).symm) (hfix₀ l')
          (fun i => by have := hfix (Λ.orderEmbOfFin rfl l') (Fin.castSucc i); rwa [hucast] at this)
          hx n
      exact rescaled_integral_kept (hα0' _) (hk' _) hvL (hu₀L _) hfv hCL hSC
        (fun x hx n => by
          rw [hagree x (hR₀F x (hsR x hx)) n]; exact hR₀ _ (hint₀ l' x (hsR x hx) n))
        (fun i => ⟨hR₀L _ (hC₀.z_mem i), hz₀ i, fun n => by
          rw [hagree _ (hR₀F _ (hC₀.z_mem i)) n]; exact hR₀ _ (hintz₀ l' i n)⟩) hz₁or
        (fun i => hR₁C _ (hC₁.z_mem i)) hz₁ (M := fun j i => bb j i) (fun _ => rfl) hT.z_mem
        hT.z_ne_zero
    -- a dropped translation: (3b) at the tiny radius
    rw [hℓout l hl, hulast]
    have hdL : d l ∈ adjoinTuple D.field u := hKu (hDmodel.localRing_subset (hd l hl))
    -- `d_l^e coeff_e α'_l(y) ∈ R` for `y ∈ A[u₀]`
    have hgen : ∀ x : adjoinTuple D.field u,
        (x : HahnSeries ℝ κ) ∈ (D.A : Set (HahnSeries ℝ κ)) ∪ Set.range u₀ →
        PowerSeries.rescale (⟨d l, hdL⟩ : adjoinTuple D.field u) (α' l x) ∈
          seriesSubring (adjoinTuple D.field u) C.ring := by
      rintro x (hx | ⟨i, hi⟩) e
      · rw [coe_coeff_rescale, hext l _ (hDmodel.2.1 hx)]
        exact hDA _ (hdα l hl _ (mem_localRing_of_mem hx) e)
      · have hfi : α' l (ofAmbient (adjoinTuple D.field u) (u₀ i)) =
            PowerSeries.C (ofAmbient (adjoinTuple D.field u) (u₀ i)) := by
          have := hfix l (Fin.castSucc i)
          rwa [hucast] at this
        rw [coe_coeff_rescale, ← hi, seriesCoeff_of_fixed (hu₀L i) hfi e]
        split_ifs
        · exact mul_mem (pow_mem (hDA _ (hd l hl)) _)
            (hA₁C _ (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)))
        · rw [mul_zero]; exact zero_mem _
        · rw [mul_zero]; exact zero_mem _
    have hA : ∀ y ∈ A₁, ∀ e,
        d l ^ e * seriesCoeff (adjoinTuple D.field u) (α' l) e y ∈ C.ring := by
      intro y hy e
      have h := rescale_mem_of_mem_adjoin (α := α' l) (v := ⟨d l, hdL⟩) (R := C.ring) (hk' l)
        hSL hgen ⟨y, hA₁L y hy⟩ hy e
      rwa [coe_coeff_rescale] at h
    -- `v / (d_l b) ∈ R` for `b ∈ B`
    have hvdb : ∀ b ∈ B, v / (d l * b) ∈ C.ring := fun b hb => by
      rw [← hd'out l hl]
      refine (had _ (hφΨ₁ l b hb)).2.1 ?_
      rw [map_div₀, hv1]
      exact div_le_one_of_le₀ (hcdb l b hb).le zero_le
    exact rescaled_integral_tinyRadius (hα0' l) (hk' l) hvL (hd0 l hl) hfv hCL hSC hA₁L hA
      (fun b hb => ⟨(hB b hb).1, hne (hB b hb).2⟩) hB1 hvdb
      (fun x hx => ⟨hR₀L x (hsR x hx), hR₀ x (hsR x hx), hBs x hx, hbfmul x (hsR x hx)⟩)
      (fun i => ⟨hR₀L _ (hC₀.z_mem i), hz₀ i, hBb i, hBg i⟩) hz₁or
      (fun i => hR₁C _ (hC₁.z_mem i)) hz₁ (M := fun j i => bb j i) (fun _ => rfl) hT.z_mem
      hT.z_ne_zero
  -- the solution
  refine ⟨⟨d₀ + 1, u, c', ℓ, C, ge, θ, α'⟩, ?_, fun l' => ?_⟩
  swap
  · show c' (ℓ _) = c₀ (ℓ₀ l')
    rw [hℓin, hc'cast]
  exact
  { radius_pos := hcpos
    radius_lt_one := fun b => by
      show c' b < 1
      induction b using Fin.lastCases with
      | last => rw [hc'last]; exact hc1
      | cast i => rw [hc'cast]; exact hc₀1 i
    gauss := hgauss
    chart := by
      show IsMonomialChart (adjoinTuple D.field u) C
      rw [hfield]; exact hT
    denominators := hden
    adapted_Ψ := fun ψ hψ => had ψ (hΨΨ₁ ψ hψ)
    adapted_u := fun b => had (u b) (huΨ₁ b)
    flow := fun t => by
      show IsGenericFlow G (adjoinTuple D.field u) D.a (ge t)
      rw [hfield]; exact hge t
    flow_eq := fun t f hf => by
      show ge t f = D.g t f
      rw [hgeE t f (hFE f (hKF hf))]; exact hflow_eq₀ t f hf
    flow_fix := fun t b => by
      show ge t (u b) = u b
      induction b using Fin.lastCases with
      | last => rw [hulast]; exact hgev t ()
      | cast i => rw [hucast, hgeE t _ (hFE _ (hu₀F i))]; exact hflow_fix₀ t i
    flow_stable := fun t => by
      have h := hfixv (ge t) (hgev t ())
      exact hstab (ge t) (g₀ t) (hflow_st₀ t) (hflow₀ t).2.2 (hgeE t) (hGiso _ (hge t).1)
        (hge t).2.1 h.1 h.2
    torus := fun b => by
      show IsGenericFlow G (adjoinTuple D.field u) D.a (θ b)
      rw [hfield]
      induction b using Fin.lastCases with
      | last => rw [hθlast]; exact hθv
      | cast i => rw [hθcast]; exact hθe i
    torus_isTorusFlow := fun b => by
      show IsTorusFlow D.field u b D.a (θ b)
      induction b using Fin.lastCases with
      | last =>
        rw [hθlast]
        refine ⟨fun f hf => hθvF f (hKF hf), ⟨⟨0, hN⟩, ?_⟩, fun i' hi' => ?_⟩
        · rw [hulast, hθvv', mul_comm]
        · induction i' using Fin.lastCases with
          | last => exact absurd rfl hi'
          | cast j => rw [hucast]; exact hθvF _ (hu₀F j)
      | cast i =>
        rw [hθcast]
        obtain ⟨hT1, ⟨l, hl⟩, hT3⟩ := hθT₀ i
        refine ⟨fun f hf => by rw [hθeE i f (hFE f (hKF hf))]; exact hT1 f hf, ⟨l, ?_⟩,
          fun i' hi' => ?_⟩
        · rw [hucast, hθeE i _ (hFE _ (hu₀F i))]; exact hl
        · induction i' using Fin.lastCases with
          | last => rw [hulast]; exact hθev i ()
          | cast j =>
            rw [hucast, hθeE i _ (hFE _ (hu₀F j))]
            exact hT3 j fun h => hi' (congrArg Fin.castSucc h)
    torus_stable := fun b => by
      show IsStableAt C D.a (θ b)
      induction b using Fin.lastCases with
      | last =>
        rw [hθlast]
        exact hstab θv (RingEquiv.refl _) hreflC₀ (by simp) hθvE (hGiso _ hθv.1) hθv.2.1
          hθvH.1 hθvH.2
      | cast i =>
        rw [hθcast]
        have h := hfixv (θe i) (hθev i ())
        exact hstab (θe i) (θ₀ i) (hθst₀ i) (hθ₀ i).2.2 (hθeE i) (hGiso _ (hθe i).1)
          (hθe i).2.1 h.1 h.2
    extension := hext
    extension_fix := hfix
    cap := fun l => by
      show c' (ℓ l) ≤ D.cap l
      by_cases hl : l ∈ Λ
      · obtain ⟨l', rfl⟩ := hmemΛ l hl
        rw [hℓin, hc'cast]; exact hcap₀ l'
      · rw [hℓout l hl, hc'last]; exact (hccap l).le
    integral := fun l f hf e => (hint l).1 f hf e
    integral_z := fun l j e => (hint l).2 j e }

/-- **Lemma TR (tiny radius).** Let `k` have characteristic `p`, `κ ⊇ k` algebraically closed of transcendence degree over `k` larger than `ℵ₀` and than `#k`, and `G` a class of isometric automorphisms of `Ω` that contains the identity and is closed under composition on the right with isometric automorphisms fixing `k`. Let `D` be a datum in which `K₀` is finitely generated, `N > 0`, `a` is a Gauss tuple of radius `1` over `K`, the caps are positive, and `A` is an affine model of `K` over which the translations `α_l` have integral models, and let `d_l ≠ 0` in `R_A` with `d_l^e coeff_e α_l(f) ∈ R_A` for `f ∈ R_A`. If `D` with no translations and with `Ψ ∪ {d_l}` has a solution of C♭, then `D` has one. No other hypothesis of C♭ is used, and `D` need not be full; `Charts.Datum.exists_isFlatSolution_of_dropTranslations` is the form for a datum of C♭. -/
theorem exists_isFlatSolution_of_dropTranslations_of_fields {p : ℕ} [Fact p.Prime] [CharP k p]
    [IsAlgClosed κ] (h₀ : Cardinal.aleph0 < Algebra.trdeg k κ)
    (h₁ : Cardinal.mk k < Algebra.trdeg k κ) {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    (hGiso : ∀ g, G g → IsIsometric g)
    (hG : ∀ g τ, G g → IsIsometric τ → FixesGround k τ → G (τ.trans g))
    (hG1 : G (RingEquiv.refl _)) {D : Datum k κ} (hDfg : D.K₀.FG) (hDN : 0 < D.N)
    (hDgauss : IsGaussTuple D.field D.a fun _ => 1) (hDcap : ∀ l, 0 < D.cap l)
    (hDint : ∀ l, HasIntegralModel D.field D.A (D.α l)) (hDmodel : IsAffineModelIn D.field D.A)
    (d : Fin D.m → HahnSeries ℝ κ) (hd : ∀ l, d l ∈ localRing D.A) (hd0 : ∀ l, d l ≠ 0)
    (hdα : ∀ l, ∀ f ∈ localRing D.A, ∀ e : ℕ,
      d l ^ e * seriesCoeff D.field (D.α l) e f ∈ localRing D.A)
    (S₀ : (D.dropTranslations (Finset.univ.image d)).Solution) (hS₀ : S₀.IsFlatSolution G) :
    ∃ S : D.Solution, S.IsFlatSolution G :=
  (exists_isFlatSolution_of_keepTranslations_of_fields h₀ h₁ hGiso hG hG1 hDfg hDN hDgauss hDcap
    hDint hDmodel ∅ _ d (fun l _ => hd l) (fun l _ => hd0 l) (fun l _ => hdα l)
    (fun l _ => Finset.mem_image_of_mem _ (Finset.mem_univ l)) S₀.keepEmpty
    hS₀.keepEmpty).imp fun _ h => h.1

/-- **Lemma TR (tiny radius)** for a datum of C♭: under the hypotheses of `Charts.Datum.exists_isFlatSolution_of_dropTranslations_of_fields` on `k`, `κ` and `G`, let `D` be a datum of C♭ and `d_l ≠ 0` in `R_A` with `d_l^e coeff_e α_l(f) ∈ R_A` for `f ∈ R_A`. If `D` with no translations and with `Ψ ∪ {d_l}` has a solution of C♭, then `D` has one. -/
theorem exists_isFlatSolution_of_dropTranslations {p : ℕ} [Fact p.Prime] [CharP k p]
    [IsAlgClosed κ] (h₀ : Cardinal.aleph0 < Algebra.trdeg k κ)
    (h₁ : Cardinal.mk k < Algebra.trdeg k κ) {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    (hGiso : ∀ g, G g → IsIsometric g)
    (hG : ∀ g τ, G g → IsIsometric τ → FixesGround k τ → G (τ.trans g))
    (hG1 : G (RingEquiv.refl _)) {n : ℕ} {D : Datum k κ} (hD : D.IsFlatDatum G n)
    (d : Fin D.m → HahnSeries ℝ κ) (hd : ∀ l, d l ∈ localRing D.A) (hd0 : ∀ l, d l ≠ 0)
    (hdα : ∀ l, ∀ f ∈ localRing D.A, ∀ e : ℕ,
      d l ^ e * seriesCoeff D.field (D.α l) e f ∈ localRing D.A)
    (S₀ : (D.dropTranslations (Finset.univ.image d)).Solution) (hS₀ : S₀.IsFlatSolution G) :
    ∃ S : D.Solution, S.IsFlatSolution G :=
  exists_isFlatSolution_of_dropTranslations_of_fields h₀ h₁ hGiso hG hG1 hD.fg hD.N_pos hD.gauss
    hD.cap_pos hD.integralModel hD.model d hd hd0 hdα S₀ hS₀

/-- The marking of `D` keeping only its marked translations, all of them marked with their floors. -/
noncomputable def Marking.keep {D : Datum k κ} (M : D.Marking) (Ψ' : Finset (HahnSeries ℝ κ)) :
    (D.keepTranslations M.Λ Ψ').Marking :=
  ⟨Finset.univ, fun l => M.ρ (M.Λ.orderEmbOfFin rfl l)⟩

/-- Keeping only the marked translations of a marked datum of C♭, all of them marked with their floors, and adding non-zero elements of `K` to `Ψ` gives a marked datum of C♭. -/
theorem IsMarkedFlatDatum.keepTranslations {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    {n : ℕ} {D : Datum k κ} {M : D.Marking} (hD : D.IsMarkedFlatDatum G n M)
    {Ψ' : Finset (HahnSeries ℝ κ)} (hΨ' : ∀ ψ ∈ Ψ', ψ ∈ D.field ∧ ψ ≠ 0) :
    (D.keepTranslations M.Λ Ψ').IsMarkedFlatDatum G n (M.keep Ψ') where
  flat := hD.flat.keepTranslations M.Λ hΨ'
  floor_pos l _ := hD.floor_pos _ (M.Λ.orderEmbOfFin_mem rfl l)
  floor_le_cap l _ := hD.floor_le_cap _ (M.Λ.orderEmbOfFin_mem rfl l)
  floor_norm l _ := hD.floor_norm _ (M.Λ.orderEmbOfFin_mem rfl l)

/-- **Lemma TR for a marked datum.** Under the hypotheses of `Charts.Datum.exists_isFlatSolution_of_dropTranslations_of_fields` on `k`, `κ` and `G`, let `D` be a marked datum of C♭ with marking `M`, and let `d_l ≠ 0` in `R_A` with `d_l^e coeff_e α_l(f) ∈ R_A` for `f ∈ R_A`, for the unmarked translations `l` only. If `D` with only its marked translations, all of them marked with their floors, and with `Ψ ∪ {d_l}` has a marked solution `S₀`, then `D` has a marked solution: the marked translations keep their variables and radii from `S₀`, and only the unmarked ones are realized at tiny radius. -/
theorem exists_isMarkedFlatSolution_of_dropUnmarked {p : ℕ} [Fact p.Prime] [CharP k p]
    [IsAlgClosed κ] (h₀ : Cardinal.aleph0 < Algebra.trdeg k κ)
    (h₁ : Cardinal.mk k < Algebra.trdeg k κ) {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    (hGiso : ∀ g, G g → IsIsometric g)
    (hG : ∀ g τ, G g → IsIsometric τ → FixesGround k τ → G (τ.trans g))
    (hG1 : G (RingEquiv.refl _)) {n : ℕ} {D : Datum k κ} {M : D.Marking}
    (hD : D.IsMarkedFlatDatum G n M) (d : Fin D.m → HahnSeries ℝ κ)
    (hd : ∀ l ∉ M.Λ, d l ∈ localRing D.A) (hd0 : ∀ l ∉ M.Λ, d l ≠ 0)
    (hdα : ∀ l ∉ M.Λ, ∀ f ∈ localRing D.A, ∀ e : ℕ,
      d l ^ e * seriesCoeff D.field (D.α l) e f ∈ localRing D.A)
    (S₀ : (D.keepTranslations M.Λ (M.Λᶜ.image d)).Solution)
    (hS₀ : S₀.IsMarkedFlatSolution G (M.keep _)) :
    ∃ S : D.Solution, S.IsMarkedFlatSolution G M := by
  obtain ⟨S, hS, hc⟩ := exists_isFlatSolution_of_keepTranslations_of_fields h₀ h₁ hGiso hG hG1
    hD.flat.fg hD.flat.N_pos hD.flat.gauss hD.flat.cap_pos hD.flat.integralModel hD.flat.model
    M.Λ _ d hd hd0 hdα (fun l hl => Finset.mem_image_of_mem _ (Finset.mem_compl.2 hl)) S₀
    hS₀.flat
  refine ⟨S, hS, fun l hl => ?_⟩
  obtain ⟨l', rfl⟩ : l ∈ Set.range (M.Λ.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hl
  rw [hc l']
  exact hS₀.floor l' (Finset.mem_univ _)

/-- With the empty marking, `Charts.Datum.exists_isMarkedFlatSolution_of_dropUnmarked` gives back Lemma TR for a datum of C♭ (`Charts.Datum.exists_isFlatSolution_of_dropTranslations`). -/
theorem exists_isFlatSolution_of_dropUnmarked_empty {p : ℕ} [Fact p.Prime] [CharP k p]
    [IsAlgClosed κ] (h₀ : Cardinal.aleph0 < Algebra.trdeg k κ)
    (h₁ : Cardinal.mk k < Algebra.trdeg k κ) {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    (hGiso : ∀ g, G g → IsIsometric g)
    (hG : ∀ g τ, G g → IsIsometric τ → FixesGround k τ → G (τ.trans g))
    (hG1 : G (RingEquiv.refl _)) {n : ℕ} {D : Datum k κ} (hD : D.IsFlatDatum G n)
    (d : Fin D.m → HahnSeries ℝ κ) (hd : ∀ l, d l ∈ localRing D.A) (hd0 : ∀ l, d l ≠ 0)
    (hdα : ∀ l, ∀ f ∈ localRing D.A, ∀ e : ℕ,
      d l ^ e * seriesCoeff D.field (D.α l) e f ∈ localRing D.A)
    (S₀ : (D.dropTranslations ((Marking.empty D).Λᶜ.image d)).Solution)
    (hS₀ : S₀.IsFlatSolution G) : ∃ S : D.Solution, S.IsFlatSolution G :=
  (exists_isMarkedFlatSolution_of_dropUnmarked h₀ h₁ hGiso hG hG1
    (isMarkedFlatDatum_empty_iff.2 hD) d (fun l _ => hd l) (fun l _ => hd0 l)
    (fun l _ => hdα l) S₀.keepEmpty
    ⟨hS₀.keepEmpty, fun l => (Fin.cast (Finset.card_empty (α := Fin D.m)) l).elim0⟩).imp
    fun _ h => Solution.isMarkedFlatSolution_empty_iff.1 h

end Datum

end Local

section Global

variable (k : Type u) [Field k]

/-- Statement C♭ for data with no translations. -/
def StableChartFlatNoTranslationsWith (n : ℕ)
    (G : ∀ (κ : Type u) [Field κ] [Algebra k κ], (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop) :
    Prop :=
  ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] [Algebra k κ],
    Cardinal.aleph0 < Algebra.trdeg k κ → Cardinal.mk k < Algebra.trdeg k κ →
      ∀ D : Datum k κ, D.IsFlatDatum (G κ) n → D.m = 0 → ∃ S : D.Solution, S.IsFlatSolution (G κ)

variable {k}

/-- **Lemma TR, global form.** Over a field of characteristic `p`, for a class `G` of isometric automorphisms that contains the identity and is closed under composition on the right with isometric automorphisms fixing `k`, Statement C♭ follows from its case with no translations. -/
theorem stableChartFlatWith_of_noTranslations {p : ℕ} [Fact p.Prime] [CharP k p] {n : ℕ}
    {G : ∀ (κ : Type u) [Field κ] [Algebra k κ], (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    (hGiso : ∀ (κ : Type u) [Field κ] [Algebra k κ] g, G κ g → IsIsometric g)
    (hG : ∀ (κ : Type u) [Field κ] [Algebra k κ] g τ, G κ g → IsIsometric τ →
      FixesGround k τ → G κ (τ.trans g))
    (hG1 : ∀ (κ : Type u) [Field κ] [Algebra k κ], G κ (RingEquiv.refl _))
    (h : StableChartFlatNoTranslationsWith k n G) : StableChartFlatWith k n G := by
  intro κ _ _ _ h₀ h₁ D hD
  choose _ d hd hd0 hdα using fun l => hD.integralModel l
  have hΨ : ∀ ψ ∈ Finset.univ.image d, ψ ∈ D.field ∧ ψ ≠ 0 := by
    intro ψ hψ
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hψ
    obtain ⟨a, ha, s, hs, -, he⟩ := hd l
    exact ⟨he ▸ div_mem (hD.model.2.1 ha) (hD.model.2.1 hs), hd0 l⟩
  obtain ⟨S₀, hS₀⟩ := h κ h₀ h₁ _ (hD.dropTranslations hΨ) rfl
  exact Datum.exists_isFlatSolution_of_dropTranslations h₀ h₁ (hGiso κ) (hG κ) (hG1 κ) hD d hd
    hd0 hdα S₀ hS₀

/-- **Statement C gives Statement C♭.** Under the hypotheses of `Charts.stableChartFlatWith_of_noTranslations`, Statement C for the class `G` gives C♭ for `G`: a datum of C♭ with no translations is a datum of C, and a solution of C is a solution of C♭. -/
theorem stableChartFlatWith_of_stableChartWith {p : ℕ} [Fact p.Prime] [CharP k p] {n : ℕ}
    {G : ∀ (κ : Type u) [Field κ] [Algebra k κ], (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    (hGiso : ∀ (κ : Type u) [Field κ] [Algebra k κ] g, G κ g → IsIsometric g)
    (hG : ∀ (κ : Type u) [Field κ] [Algebra k κ] g τ, G κ g → IsIsometric τ →
      FixesGround k τ → G κ (τ.trans g))
    (hG1 : ∀ (κ : Type u) [Field κ] [Algebra k κ], G κ (RingEquiv.refl _))
    (h : StableChartWith k n G) : StableChartFlatWith k n G :=
  stableChartFlatWith_of_noTranslations (p := p) hGiso hG hG1
    fun κ _ _ _ h₀ h₁ D hD hm => by
      obtain ⟨S, hS⟩ := h κ h₀ h₁ D (hD.isDatum_of_m_eq_zero hm)
      exact ⟨S, hS.isFlatSolution⟩

end Global

end Singularity.Charts

namespace Singularity

open Charts

/-- **Statement C gives Statement C♭** over a field `k` of characteristic `p`, for flows near the identity on `k`. -/
theorem stableChartFlatOver_of_stableChartOver {k : Type u} [Field k] {p : ℕ} [Fact p.Prime]
    [CharP k p] {n : ℕ} (h : StableChartOver k n) : StableChartFlatOver k n :=
  stableChartFlatWith_of_stableChartWith (p := p) (by intro κ _ _ g hg; exact hg.1)
    (by intro κ _ _ g τ hg hτ hτk; exact nearIdentityFlows_trans hg hτ hτk)
    (by intro κ _ _; exact nearIdentityFlows_refl) h

/-- **Statement C gives Statement C♭** over every F-finite field of characteristic `p`, in transcendence degree at most `n`. -/
theorem stableChartFlatFFiniteInDim_of_stableChartFFiniteInDim {p n : ℕ} [Fact p.Prime]
    (h : StableChartFFiniteInDim.{u} p n) : StableChartFlatFFiniteInDim.{u} p n := by
  intro k _ _ hk
  exact stableChartFlatOver_of_stableChartOver (p := p) (h k hk)

/-- **Statement C gives Statement C♭** over every perfect field of characteristic `p`, for flows that fix the ground field. -/
theorem stableChartFlatPerfectInDim_of_stableChartPerfectInDim {p n : ℕ} [Fact p.Prime]
    (h : StableChartPerfectInDim.{u} p n) : StableChartFlatPerfectInDim.{u} p n := by
  intro k _ _ _
  exact stableChartFlatWith_of_stableChartWith (p := p) (by intro κ _ _ g hg; exact hg.1)
    (by intro κ _ _ g τ hg hτ hτk; exact groundFixingFlows_trans hg hτ hτk)
    (by intro κ _ _; exact groundFixingFlows_refl) (h k)

end Singularity
