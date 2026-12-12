/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ChartAscent
import Singularity.Charts.Proof.ConclusionCorank
import Singularity.Charts.Proof.DatumPolynomialModel
import Singularity.Charts.Proof.FormalFlowExtension

/-!
# The shift chart of a configuration

Part of the good radius (item SC9 of #1435, the induction step of Statement C). Let `X` be a configuration with base field `K₀` of positive corank and field `K = K₀(T)`. We build a monomial chart `C` of `K`, a non-monomial coordinate `y_j` of `C`, and a formal flow `F` of `K` that is the coordinate translation along `y_j`, with `|y_j|` below its cap, which fixes `T` and agrees on `K₀` with a formal flow `F₀` of `K₀` that has a polynomial model.

**The construction.** Take monomial charts `D` of `K₀` and `C` of `K` such that `C` extends `D` along `T` (`Charts.Configuration.IsConfiguration.exists_extendsAlong`): `C` has the non-monomial coordinates `y` of `D`, and its coordinates `z`, `w` lie in `k(z_D, w_D, T)`. As `cork(K₀) > 0`, `D` has a coordinate `y_j`. Let `α₀` be the coordinate translation of `D` along `y_j` (Lemma 20.1.8(b), over the F-finite field `k`), with a cap between `|y_j|` and `1`, and `F₀` the formal flow it defines. Its coefficients on the coordinates of `D` are coordinates, normalizers or `0`, so `F₀` has a polynomial model. Let `F` be the extension of `F₀` to `K₀(T)` that fixes `T`.

**Why `F` translates along `y_j` in `C`.** On `K₀`, `F` is `α₀`, so it fixes `z_D` and `w_D` and translates `y_j`; it fixes `T`. A `k`-algebra map to `K⟦X⟧` that fixes a set fixes the field the set generates (`Charts.map_ofAmbient_eq_C_of_mem_adjoin`). So `F` fixes `k(z_D, w_D, T)`, which contains the coordinates `z`, `w` of `C`, and it acts on the coordinates `y` of `C`, which are those of `D`, as `α₀` does.

## Main results

* `Charts.map_ofAmbient_eq_C_of_mem_adjoin`: a `k`-algebra map `L → L⟦X⟧` that fixes a set fixes the field it generates.
* `Charts.Configuration.IsConfiguration.exists_shiftChart`: the shift chart of a configuration.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-- A `k`-algebra map `α : L → L⟦X⟧` that fixes every element of a set `s` with `k(s) ⊆ L` fixes every element of `k(s)`. The fixed elements form a subfield: sums and products are clear, and for `x ≠ 0` both `α(x⁻¹)` and `x⁻¹` are inverses of `α(x) = x` in the domain `L⟦X⟧`. -/
theorem map_ofAmbient_eq_C_of_mem_adjoin {L : IntermediateField k Ω}
    (α : L →ₐ[k] PowerSeries L) {s : Set Ω} (hs : IntermediateField.adjoin k s ≤ L)
    (hgen : ∀ x ∈ s, α (ofAmbient L x) = PowerSeries.C (ofAmbient L x)) {x : Ω}
    (hx : x ∈ IntermediateField.adjoin k s) :
    α (ofAmbient L x) = PowerSeries.C (ofAmbient L x) := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hgen x hx
  | algebraMap r =>
    have e : ofAmbient L (algebraMap k Ω r) = algebraMap k L r :=
      ofAmbient_coe (algebraMap k L r)
    rw [e, AlgHom.commutes, PowerSeries.algebraMap_apply]
  | add x y hx hy ihx ihy =>
    have e : ofAmbient L (x + y) = ofAmbient L x + ofAmbient L y := by
      rw [ofAmbient_of_mem (hs (add_mem hx hy)), ofAmbient_of_mem (hs hx),
        ofAmbient_of_mem (hs hy)]
      rfl
    rw [e, map_add, map_add, ihx, ihy]
  | mul x y hx hy ihx ihy =>
    have e : ofAmbient L (x * y) = ofAmbient L x * ofAmbient L y := by
      rw [ofAmbient_of_mem (hs (mul_mem hx hy)), ofAmbient_of_mem (hs hx),
        ofAmbient_of_mem (hs hy)]
      rfl
    rw [e, map_mul, map_mul, ihx, ihy]
  | inv x hx ih =>
    have e : ofAmbient L x⁻¹ = (ofAmbient L x)⁻¹ := by
      rw [ofAmbient_of_mem (hs (inv_mem hx)), ofAmbient_of_mem (hs hx)]
      rfl
    rw [e]
    rcases eq_or_ne (ofAmbient L x) 0 with h0 | h0
    · rw [h0, inv_zero, map_zero, map_zero]
    have hC0 : PowerSeries.C (ofAmbient L x) ≠ 0 := fun h =>
      h0 (PowerSeries.C_injective (h.trans (map_zero _).symm))
    have h1 : α (ofAmbient L x)⁻¹ * α (ofAmbient L x) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ h0, map_one]
    have h2 : PowerSeries.C (ofAmbient L x)⁻¹ * PowerSeries.C (ofAmbient L x) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ h0, map_one]
    rw [ih] at h1
    exact mul_right_cancel₀ hC0 (h1.trans h2.symm)

/-- **The shift chart** (item SC9). Let `X` be a configuration whose allowed automorphisms are isometric, with `cork(K₀) > 0`, over an F-finite field `k`. Then there are a monomial chart `C` of `K = K₀(T)`, a non-monomial coordinate `y_j` of `C`, a formal flow `F` of `K` that is the coordinate translation along `y_j` with `|y_j|` below its cap, and a formal flow `F₀` of `K₀` with a polynomial model, such that `F` fixes each `T_i` and agrees with `F₀` on `K₀`. -/
theorem Configuration.IsConfiguration.exists_shiftChart {p : ℕ} [Fact p.Prime] [CharP k p]
    (hk : IsFFiniteField k p) {G : (Ω ≃+* Ω) → Prop} {n : ℕ} {X : Configuration k κ}
    (hX : X.IsConfiguration G n) (hG : ∀ g, G g → IsIsometric g)
    (hc : 0 < Monomialization.corank X.K₀) :
    ∃ (C : Chart k κ) (j : Fin C.c) (F : FormalFlow X.field) (F₀ : FormalFlow X.K₀),
      IsMonomialChart X.field C ∧
        IsCoordinateTranslation X.field C (Sum.inr (Sum.inl j)) F.toAlgHom ∧
      absVal (C.y j) < F.cap ∧ F₀.HasPolynomialModel ∧
      (∀ i, F.toAlgHom (ofAmbient _ (X.T i)) = PowerSeries.C (ofAmbient _ (X.T i))) ∧
      ∀ f ∈ X.K₀, ∀ e,
        seriesCoeff X.field F.toAlgHom e f = seriesCoeff X.K₀ F₀.toAlgHom e f := by
  obtain ⟨C, D, hC, hD, h, hy, hz, hw⟩ := hX.exists_extendsAlong hG
  have hDR := hD.toIsRegularLocalChart
  have hind := hX.algebraicIndependent
  have hDc : 0 < D.c := by
    rw [hD.c_eq_corank]
    exact hc
  let jD : Fin D.c := ⟨0, hDc⟩
  let j : Fin C.c := Fin.cast h.symm jD
  have hyj : C.y j = D.y jD := hy j
  -- the translation `α₀` of `D` along `y_j`, its formal flow `F₀` and the extension `F`
  obtain ⟨α₀, hα₀, -⟩ :=
    hDR.existsUnique_isCoordinateTranslation hk (Sum.inr (Sum.inl jD))
  obtain ⟨cap, hcap, hcap1⟩ := exists_between (hDR.absVal_y_lt_one jD)
  let F₀ := hα₀.toFormalFlow hk hDR cap (lt_of_le_of_lt zero_le hcap) hcap1
  let F := F₀.extendTuple hind
  -- on `K₀`, `F` is `α₀`
  have hincl : ∀ x ∈ X.K₀,
      inclAdjoinTuple X.K₀ X.T (ofAmbient X.K₀ x) = ofAmbient (adjoinTuple X.K₀ X.T) x :=
    fun x hx => by
      rw [ofAmbient_of_mem hx, ofAmbient_of_mem (le_adjoinTuple X.K₀ X.T hx)]
      rfl
  have htr : ∀ x ∈ X.K₀, F.toAlgHom (ofAmbient (adjoinTuple X.K₀ X.T) x) =
      PowerSeries.map (inclAdjoinTuple X.K₀ X.T) (α₀ (ofAmbient X.K₀ x)) := fun x hx => by
    rw [← hincl x hx]
    exact extendTupleHom_incl F₀.toAlgHom.toRingHom F₀.constantCoeff_eq hind _
  have hDfix : ∀ m, m ≠ Sum.inr (Sum.inl jD) →
      F.toAlgHom (ofAmbient (adjoinTuple X.K₀ X.T) (D.coord m)) =
        PowerSeries.C (ofAmbient (adjoinTuple X.K₀ X.T) (D.coord m)) := fun m hm => by
    rw [htr _ (hDR.coord_mem m), hα₀.map_other m hm, PowerSeries.map_C,
      hincl _ (hDR.coord_mem m)]
  -- `F` fixes `k(z_D, w_D, T)`
  have hle : D.zwField (Set.range X.T) ≤ adjoinTuple X.K₀ X.T := by
    refine IntermediateField.adjoin_le_iff.2 fun x hx => ?_
    rcases hx with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact le_adjoinTuple X.K₀ X.T (hDR.coord_mem (Sum.inl i))
    · exact le_adjoinTuple X.K₀ X.T (hDR.coord_mem (Sum.inr (Sum.inr i)))
    · exact mem_adjoinTuple X.K₀ X.T i
  have hfix : ∀ x ∈ D.zwField (Set.range X.T), F.toAlgHom (ofAmbient _ x) =
      PowerSeries.C (ofAmbient _ x) := fun x hx => by
    refine map_ofAmbient_eq_C_of_mem_adjoin F.toAlgHom hle ?_ hx
    rintro x ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact hDfix (Sum.inl i) Sum.inl_ne_inr
    · exact hDfix (Sum.inr (Sum.inr i)) fun he => Sum.inr_ne_inl (Sum.inr.inj he)
    · exact F₀.extendTuple_fix hind i
  -- `F` is the translation of `C` along `y_j`
  have ht : IsCoordinateTranslation (adjoinTuple X.K₀ X.T) C (Sum.inr (Sum.inl j))
      F.toAlgHom := by
    refine ⟨F.constantCoeff_eq, ?_, ?_⟩
    · have hs : F.toAlgHom (ofAmbient _ (D.coord (Sum.inr (Sum.inl jD)))) =
          PowerSeries.C (ofAmbient _ (D.coord (Sum.inr (Sum.inl jD)))) +
            PowerSeries.C (ofAmbient _ (D.normalizer (Sum.inr (Sum.inl jD)))) *
              PowerSeries.X := by
        rw [htr _ (hDR.coord_mem _), hα₀.map_self, map_add, map_mul, PowerSeries.map_C,
          PowerSeries.map_C, PowerSeries.map_X, hincl _ (hDR.coord_mem _),
          hincl _ (hDR.normalizer_mem _)]
      change F.toAlgHom (ofAmbient _ (C.y j)) = PowerSeries.C (ofAmbient _ (C.y j)) +
        PowerSeries.C (ofAmbient _ (D.normalizer (Sum.inr (Sum.inl jD)))) * PowerSeries.X
      rw [hyj]
      exact hs
    · rintro (i | j' | i) hm
      · exact hfix _ (hz i)
      · change F.toAlgHom (ofAmbient _ (C.y j')) = PowerSeries.C (ofAmbient _ (C.y j'))
        rw [hy j']
        refine hDfix (Sum.inr (Sum.inl (Fin.cast h j'))) fun he => hm ?_
        have hv : (Fin.cast h j').val = jD.val := congrArg Fin.val (Sum.inl.inj (Sum.inr.inj he))
        rw [show j' = j from Fin.ext hv]
      · exact hfix _ (hw i)
  refine ⟨C, j, F, F₀, hC, ht, ?_, hDR.hasPolynomialModel_of_coord F₀
    (hα₀.seriesCoeff_coord_mem hDR), F₀.extendTuple_fix hind,
    fun f hf e => F₀.seriesCoeff_extendTuple hind hf e⟩
  rw [hyj]
  exact hcap

end Singularity.Charts
