/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.CorankZeroCase

/-!
# Data of Statement C have polynomial models

Item SC7c of the proof of Statement C (Section 21.3 of Volume 10). The configuration of a datum of Statement C satisfies hypothesis (H5''): each of its formal flows, a coordinate translation `α_l` of a regular local chart `C = σ_l`, has a polynomial model (`Charts.Datum.hasPolynomialModels_toConfiguration`). So the corank `0` case `Charts.conclusionsUpToCorank_zero` and the corank step apply to the configurations of data.

## Main results

* `Charts.exists_monic_lift`: a monic polynomial over `Ω` whose coefficients lie in `k[t]` is the image of a monic polynomial over `k[T]`.
* `Charts.IsRegularLocalChart.eq_adjoin_of_ring_eq`: if the ring of a regular local chart of `L` is the local ring of `k[S]` with `S` in the ring, then `L = k(S)`.
* `Charts.IsRegularLocalChart.hasPolynomialModel_of_coord`: a formal flow of `L` whose images of the coordinates of a regular local chart `C` of `L` are polynomials in `X` over the ring of `C` has a polynomial model.
* `Charts.IsCoordinateTranslation.seriesCoeff_coord`: the coefficients of the images of the coordinates under a coordinate translation.
* `Charts.Datum.hasPolynomialModels_toConfiguration`: **item SC7c**, the configuration of a datum has polynomial models.

## The proof

Let `C` be a regular local chart of `L` with coordinates `ξ`. Lemma 13.3.3(c) (`Monomialization.IsRegularLocalChart.standardEtalePresentation`) gives `θ` in the ring `R` of `C` whose minimal polynomial `G` over `k(ξ)` has coefficients in `k[ξ]`, with `|G'(θ)| = 1` and `R` the local ring of `k[ξ, θ]`. Number the coordinates, `t = ξ ∘ e⁻¹` for a bijection `e` of the coordinates with `Fin D`, and lift `G` coefficientwise along `k[T] → k[t]` to a monic `P`. Then `P(t, θ) = G(θ) = 0` and `∂_Y P(t, θ) = G'(θ)`. The field `L` is the fraction field of the model of `C`, which lies in `R`, so `L = k(t, θ)`. As `G'(θ) ≠ 0`, `θ` is separable over `k(t)`, and so is `k(t)(θ) ⊇ L`. The elements `t_i` and `θ` lie in `R`, so have absolute value at most `1`.

A coordinate translation `α` along `ξ_l` has `α(ξ_l) = ξ_l + n_l X` and `α(ξ_m) = ξ_m` for `m ≠ l`, with `ξ_m, n_l ∈ R`. So the coefficients of `α(t_i)` lie in `R` and vanish beyond degree `1`.
-/

open NNReal Polynomial

open scoped IntermediateField

universe u

namespace Singularity.Charts

open Monomialization

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- A monic polynomial `G` over `Ω` whose coefficients lie in `k[t]` is the image of a monic polynomial `P` over `k[T]` under `T ↦ t`. -/
theorem exists_monic_lift {ι : Type*} (t : ι → HahnSeries ℝ κ) {G : (HahnSeries ℝ κ)[X]}
    (hG : G.Monic) (hc : ∀ i, G.coeff i ∈ Algebra.adjoin k (Set.range t)) :
    ∃ P : Polynomial (MvPolynomial ι k), P.Monic ∧
      P.map (MvPolynomial.aeval t).toRingHom = G := by
  have hl : G ∈ Polynomial.lifts (MvPolynomial.aeval (R := k) t).toRingHom := by
    refine (Polynomial.lifts_iff_coeff_lifts _).2 fun i => ?_
    have h := hc i
    rw [Algebra.adjoin_range_eq_range_aeval] at h
    obtain ⟨x, hx⟩ := (AlgHom.mem_range _).1 h
    exact ⟨x, hx⟩
  obtain ⟨P, hP, -, hm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hG
  exact ⟨P, hm, hP⟩

/-- The local ring of `k[S]` lies in `k(S)`. -/
theorem localRing_adjoin_subset (S : Set (HahnSeries ℝ κ)) :
    (localRing (Algebra.adjoin k S) : Set (HahnSeries ℝ κ)) ⊆ IntermediateField.adjoin k S := by
  rintro f ⟨a, ha, s, hs, -, rfl⟩
  exact div_mem (IntermediateField.algebra_adjoin_le_adjoin k S ha)
    (IntermediateField.algebra_adjoin_le_adjoin k S hs)

/-- If the ring `R` of a regular local chart of `L` is the local ring of `k[S]` with `S ⊆ R`, then `L = k(S)`: `L` is the fraction field of the model of the chart, which lies in `R`. -/
theorem IsRegularLocalChart.eq_adjoin_of_ring_eq {L : IntermediateField k (HahnSeries ℝ κ)}
    {C : Chart k κ} (hC : IsRegularLocalChart L C) {S : Set (HahnSeries ℝ κ)}
    (hS : S ⊆ C.ring) (hR : C.ring = localRing (Algebra.adjoin k S)) :
    L = IntermediateField.adjoin k S := by
  apply le_antisymm
  · intro f hf
    have h : ∀ x ∈ C.model, x ∈ IntermediateField.adjoin k S := fun x hx => by
      have hx' : x ∈ C.ring := mem_localRing_of_mem hx
      rw [hR] at hx'
      exact localRing_adjoin_subset S hx'
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hC.model.2.2.1 f hf
    exact div_mem (h a ha) (h b hb)
  · exact IntermediateField.adjoin_le_iff.2 fun x hx => hC.model.localRing_subset (hS hx)

/-- A formal flow `F` of `L` has a polynomial model if, for a regular local chart `C` of `L`, the images `F(ξ_m)` of the coordinates of `C` are polynomials in `X` with coefficients in the ring of `C`. The model is `(t, θ, P)` with `t` the coordinates, `θ` the element of Lemma 13.3.3(c) and `P` a lift of its minimal polynomial over `k(t)`. -/
theorem IsRegularLocalChart.hasPolynomialModel_of_coord {L : IntermediateField k (HahnSeries ℝ κ)}
    {C : Chart k κ} (hC : IsRegularLocalChart L C) (F : FormalFlow L)
    (hF : ∀ m, (∀ e, seriesCoeff L F.toAlgHom e (C.coord m) ∈ C.ring) ∧
      ∃ N, ∀ e, N < e → seriesCoeff L F.toAlgHom e (C.coord m) = 0) :
    F.HasPolynomialModel := by
  obtain ⟨-, θ, hθ, hcoef, hder, hR⟩ :=
    Monomialization.IsRegularLocalChart.standardEtalePresentation hC
  set K := IntermediateField.adjoin k (Set.range C.coord) with hK
  have hmin : minpoly K θ ≠ 0 := fun h0 => by simp [h0] at hder
  have hint : IsIntegral K θ := minpoly.ne_zero_iff.1 hmin
  set e := Fintype.equivFin C.Idx
  set t : Fin (Fintype.card C.Idx) → HahnSeries ℝ κ := C.coord ∘ e.symm with ht_def
  have ht : Set.range t = Set.range C.coord := e.symm.surjective.range_comp _
  obtain ⟨P, hPm, hPG⟩ := exists_monic_lift t ((minpoly.monic hint).map (algebraMap K _))
    fun i => by rw [ht, coeff_map]; exact hcoef i
  have hR' : C.ring = localRing (Algebra.adjoin k (insert θ (Set.range t))) := by
    rw [ht]; exact hR
  have hS : insert θ (Set.range C.coord) ⊆ C.ring :=
    Set.insert_subset hθ (by
      rintro _ ⟨m, rfl⟩; exact Monomialization.IsRegularLocalChart.coord_mem hC m)
  have hL : L = IntermediateField.adjoin k (insert θ (Set.range C.coord)) :=
    hC.eq_adjoin_of_ring_eq hS hR
  -- `θ` is separable over `k(t)`, as `G'(θ) ≠ 0`.
  have hsepθ : IsSeparable K θ := by
    refine (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)).2
      fun h0 => ?_
    rw [h0, map_zero, map_zero] at hder
    exact zero_ne_one hder
  have hsep : Algebra.IsSeparable K K⟮θ⟯ :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K _).2 hsepθ
  refine ⟨_, t, θ, P, hPm, by rw [ht]; exact hL, fun f hf => ?_,
    fun i => hC.absVal_coord_le_one _, hC.model.absVal_le_one hθ, ?_, ?_, fun i =>
      ⟨fun e' => by rw [← hR']; exact (hF (e.symm i)).1 e', (hF (e.symm i)).2⟩⟩
  · rw [ht]
    have hf' : f ∈ K⟮θ⟯ := by
      rw [hL] at hf
      refine (IntermediateField.adjoin_le_iff.2 ?_ :
        IntermediateField.adjoin k (insert θ (Set.range C.coord)) ≤ K⟮θ⟯.restrictScalars k) hf
      rintro x (rfl | ⟨m, rfl⟩)
      · exact IntermediateField.mem_adjoin_simple_self K x
      · exact K⟮θ⟯.algebraMap_mem (⟨C.coord m, IntermediateField.subset_adjoin k _ ⟨m, rfl⟩⟩ : K)
    have h := Algebra.IsSeparable.isSeparable K (⟨f, hf'⟩ : K⟮θ⟯)
    rwa [IsSeparable, IntermediateField.minpoly_eq] at h
  · rw [← Polynomial.eval_map, hPG, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  · rw [← Polynomial.eval_map, ← Polynomial.derivative_map, hPG, Polynomial.derivative_map,
      Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hder

/-- The coefficients of the images of the coordinates under a coordinate translation `α` along `ξ_l`: `coeff_0 α(ξ_m) = ξ_m`, `coeff_1 α(ξ_m) = n_l` if `m = l` and `0` otherwise, and `coeff_e α(ξ_m) = 0` for `e ≥ 2`. -/
theorem IsCoordinateTranslation.seriesCoeff_coord {L : IntermediateField k (HahnSeries ℝ κ)}
    {C : Chart k κ} {l : C.Idx} {α : L →ₐ[k] PowerSeries L} (hC : IsRegularLocalChart L C)
    (h : IsCoordinateTranslation L C l α) (m : C.Idx) (e : ℕ) :
    seriesCoeff L α e (C.coord m) =
      if e = 0 then C.coord m else if e = 1 ∧ m = l then C.normalizer l else 0 := by
  by_cases hm : m = l
  · subst hm
    rw [seriesCoeff, h.map_self, map_add, PowerSeries.coeff_C, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X, ofAmbient_of_mem (hC.coord_mem _),
      ofAmbient_of_mem (hC.normalizer_mem _)]
    split_ifs <;> simp_all
  · rw [seriesCoeff, h.map_other m hm, PowerSeries.coeff_C, ofAmbient_of_mem (hC.coord_mem m)]
    split_ifs <;> simp_all

/-- The images of the coordinates under a coordinate translation are polynomials of degree at most `1` in `X` with coefficients in the ring of the chart. -/
theorem IsCoordinateTranslation.seriesCoeff_coord_mem {L : IntermediateField k (HahnSeries ℝ κ)}
    {C : Chart k κ} {l : C.Idx} {α : L →ₐ[k] PowerSeries L} (hC : IsRegularLocalChart L C)
    (h : IsCoordinateTranslation L C l α) (m : C.Idx) :
    (∀ e, seriesCoeff L α e (C.coord m) ∈ C.ring) ∧
      ∃ N, ∀ e, N < e → seriesCoeff L α e (C.coord m) = 0 := by
  refine ⟨fun e => ?_, 1, fun e he => ?_⟩
  · rw [h.seriesCoeff_coord hC m e]
    split_ifs
    · exact Monomialization.IsRegularLocalChart.coord_mem hC m
    · exact Monomialization.IsRegularLocalChart.normalizer_mem_ring hC l
    · exact C.ring.zero_mem
  · have h0 : e ≠ 0 := by omega
    have h1 : ¬(e = 1 ∧ m = l) := fun h' => absurd h'.1 (by omega)
    rw [h.seriesCoeff_coord hC m e, ite_eq_right h0, ite_eq_right h1]

namespace Datum

variable {p : ℕ} [Fact p.Prime] [CharP k p]

/-- **Item SC7c** (Section 21.3 of Volume 10). The configuration of a datum of Statement C over an F-finite field has polynomial models (hypothesis (H5'')): each coordinate translation `α_l` of the regular local chart `σ_l` has the polynomial model given by the coordinates of `σ_l` and the element `θ` of Lemma 13.3.3(c). -/
theorem hasPolynomialModels_toConfiguration (hk : IsFFiniteField k p)
    {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {n : ℕ} {D : Datum k κ}
    (hD : D.IsDatum G n) : (D.toConfiguration hk hD).HasPolynomialModels := fun l =>
  (hD.chart l).hasPolynomialModel_of_coord _ fun m =>
    (hD.translation l).seriesCoeff_coord_mem (hD.chart l) m

end Datum

end

end Singularity.Charts
