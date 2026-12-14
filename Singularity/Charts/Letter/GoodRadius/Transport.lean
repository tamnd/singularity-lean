/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Large
import Singularity.Charts.Letter.Defs
import Singularity.Charts.Letter.GoodRadius.Disc
import Singularity.Charts.Proof.NearLiftBound
import Singularity.Monomialization.Abhyankar.Inequality
import Singularity.Monomialization.Chart.StandardEtale

/-!
# The good radius of a coordinate: transport along isometric automorphisms

Let `C` be a monomial chart of a function field `K ⊆ Ω` and `r` the good radius of its coordinate `y_j` (`Charts.Letter.goodFlow`). This file proves part (i) of the good radius property of `r` and the transport lemmas used for part (iii) (part B3.1b of plan block R1 for Statement C, #1435):

* when `Ω` is large over `k`, every point `P` of `K` is the restriction of a `k`-automorphism `g` of `Ω` that keeps the absolute value, and `Ω` has Gauss elements of all radii;
* every shift of size at most `r` along `y_j` of a point `P` has the leading terms of `P`: move by `g⁻¹ b` with the point of the translation along `y_j`, extend to `K`, and compose with `g`;
* Gauss tuples move along the automorphisms of `Ω` that keep the absolute value;
* for a Gauss element `b` of radius `s`, the terms of the point `Q_b` bound `Q_b(f) - f` from degree `1` on, and a map of `K` that shifts the coordinates of `C` like `Q_b` agrees with `Q_b` on the ring.

## Main results

* `Charts.Letter.exists_algEquiv_extend`, `Charts.Letter.hasGaussElements_of_isLarge`.
* `Charts.Letter.closedDiscShiftsSameGraded_goodRadius`.
* `Charts.Letter.isGaussTuple_map_algEquiv`.
* `Charts.Letter.absVal_seriesCoeff_mul_le_point_sub`, `Charts.Letter.restrict_eq_point`.
-/

open NNReal

universe u

namespace Singularity.Charts.Letter

open Monomialization IsCoordinateTranslation

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

/-! ### Points as restrictions of automorphisms -/

/-- **Isometric extension of a point.** If `Ω` is large over `k` and `trdeg_k K ≤ ℵ₀`, every point `P` of `K` is the restriction of a `k`-automorphism of `Ω` that keeps the absolute value. -/
theorem exists_algEquiv_extend (hκ : IsLarge k κ) (hK : Algebra.trdeg k K ≤ Cardinal.aleph0)
    {P : K →ₐ[k] HahnSeries ℝ κ} (hP : IsPt P) :
    ∃ g : HahnSeries ℝ κ ≃ₐ[k] HahnSeries ℝ κ, IsIsometric g.toRingEquiv ∧
      ∀ f : K, g f = P f := by
  obtain ⟨g, hg, hgP⟩ := (hκ K hK).1 (P : K →+* HahnSeries ℝ κ) hP
  exact ⟨AlgEquiv.ofRingEquiv (f := g) fun c => (hgP (algebraMap k K c)).trans (P.commutes c),
    hg, hgP⟩

/-- If `Ω` is large over `k`, it has Gauss elements of all radii. -/
theorem hasGaussElements_of_isLarge (hκ : IsLarge k κ) : HasGaussElements k κ := by
  intro F hF ρ hρ
  obtain ⟨a, ha⟩ := (hκ F (trdeg_lt_aleph0_of_fg hF).le).2 1 one_pos (fun _ => ρ) fun _ => hρ
  refine ⟨a 0, ?_⟩
  have e : (fun _ : Fin 1 => a 0) = a := funext fun i => by rw [Fin.fin_one_eq_zero i]
  rw [e]
  exact ha

/-! ### Part (i) of the good radius -/

section Shift

variable {p : ℕ} [Fact p.Prime] [CharP k p] (hk : IsFFiniteField k p) (hC : IsMonomialChart K C)
  (j : Fin C.c)

/-- **Part (i) of the good radius.** If `Ω` is large over `k` and `K` is a full function field with local monomialization, then for every point `P` of `K` and every `b` with `|b| ≤ r` some translate of `P` by `b` along `y_j` has the leading terms of `P`. -/
theorem closedDiscShiftsSameGraded_goodRadius (hκ : IsLarge k κ) (hK : IsFunctionFieldIn K)
    (hLM : HasLM K) (hfull : IsFull K) :
    ClosedDiscShiftsSameGraded K C j (goodFlow hk hC j).radius := by
  intro P b hP hbr
  obtain ⟨-, hrc, hnt⟩ := goodRadius_pos_lt hk hC j (hasGaussElements_of_isLarge hκ) hLM hfull
  obtain ⟨g, hg, hgP⟩ := exists_algEquiv_extend hκ (trdeg_lt_aleph0_of_fg hK.1).le hP
  have hg' : ∀ x, absVal (g x) = absVal x := hg
  have hP' : ∀ f : K, absVal (P f) = absVal (f : HahnSeries ℝ κ) := hP
  have hR := hC.toIsRegularLocalChart
  have hα := isCoordinateTranslation_yTranslation hk hC j
  have hb' : absVal (g.symm b) = absVal b := by
    rw [← hg' (g.symm b), g.apply_symm_apply]
  have hbr' : absVal (g.symm b) ≤ (goodFlow hk hC j).radius := hb' ▸ hbr
  have hb1 : absVal (g.symm b) < 1 := hbr'.trans_lt (hrc.trans (goodCap_lt_one hC j))
  obtain ⟨Q, hQR, hQ⟩ := exists_algHom_extend hR (point hR hα hb1)
    (absVal_point_sub_lt hR hα (goodFlow hk hC j).isNormNonincreasingAt_radius hnt hbr' hb1)
  have key : ∀ f : K, ((g : HahnSeries ℝ κ →ₐ[k] HahnSeries ℝ κ).comp Q) f - P f =
      g (Q f - (f : HahnSeries ℝ κ)) := fun f => by
    rw [map_sub, hgP f]
    rfl
  refine ⟨(g : HahnSeries ℝ κ →ₐ[k] HahnSeries ℝ κ).comp Q,
    And.intro (fun f hf => ?_) fun l f hf => ?_, ?_⟩
  · rw [key, hg']
    rcases eq_or_ne f 0 with rfl | hf0
    · simp
    · exact (hQ f hf0).trans_le (hR.model.absVal_le_one hf)
  · have hmem := Monomialization.IsRegularLocalChart.coord_mem hR l
    have hf' : f = ofAmbient K ((⟨C.coord l, hmem⟩ : C.ring) : HahnSeries ℝ κ) := by
      rw [ofAmbient_of_mem (hR.model.localRing_subset hmem)]
      exact Subtype.ext hf
    rw [← hgP f, AlgHom.comp_apply, AlgEquiv.coe_algHom, hf', hQR, ← hf', hf]
    split_ifs with hl
    · subst hl
      rw [point_coord_self hR hα hb1 hmem, map_add, map_mul,
        show C.normalizer (Sum.inr (Sum.inl j)) = 1 from rfl, map_one, one_mul,
        g.apply_symm_apply]
    · rw [point_coord_of_ne hR hα hb1 hl hmem, add_zero]
  · intro f hf
    change absVal (((g : HahnSeries ℝ κ →ₐ[k] HahnSeries ℝ κ).comp Q) f - P f) < absVal (P f)
    rw [key, hg', hP' f]
    exact hQ f hf

end Shift

/-! ### Transport of Gauss tuples -/

/-- **Gauss tuples move along isometric automorphisms.** If `g` keeps the absolute value and maps `F` onto `F'`, it maps a Gauss tuple of radii `c` over `F` to one over `F'`. -/
theorem isGaussTuple_map_algEquiv {F F' : IntermediateField k (HahnSeries ℝ κ)} {ι : Type*}
    {a : ι → HahnSeries ℝ κ} {c : ι → ℝ≥0} (g : HahnSeries ℝ κ ≃ₐ[k] HahnSeries ℝ κ)
    (hg : IsIsometric g.toRingEquiv) (hFF' : ∀ x, x ∈ F' ↔ g.symm x ∈ F)
    (ha : IsGaussTuple F a c) : IsGaussTuple F' (fun i => g (a i)) c := by
  have hg' : ∀ x, absVal (g x) = absVal x := hg
  have hgs : ∀ x, absVal (g.symm x) = absVal x := fun x => by
    rw [← hg' (g.symm x), g.apply_symm_apply]
  let φ : F' →+* F :=
    { toFun := fun x => ⟨g.symm x, (hFF' x).1 x.2⟩
      map_one' := Subtype.ext (map_one g.symm)
      map_mul' := fun x y => Subtype.ext (map_mul g.symm x y)
      map_zero' := Subtype.ext (map_zero g.symm)
      map_add' := fun x y => Subtype.ext (map_add g.symm x y) }
  have hφ : Function.Injective φ := fun x y hxy =>
    Subtype.ext (g.symm.injective (congrArg Subtype.val hxy))
  intro P'
  have hP := ha (MvPolynomial.map φ P')
  have heval : MvPolynomial.aeval (fun i => g (a i)) P' =
      g (MvPolynomial.aeval a (MvPolynomial.map φ P')) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    change _ = (g : HahnSeries ℝ κ →+* HahnSeries ℝ κ) _
    rw [MvPolynomial.eval₂_comp_left]
    congr 1
    ext x
    exact (g.apply_symm_apply x).symm
  rw [heval, hg', hP, MvPolynomial.support_map_of_injective _ hφ]
  refine Finset.sup_congr rfl fun d _ => ?_
  rw [MvPolynomial.coeff_map]
  exact congrArg (· * _) (hgs _)

/-! ### The point of a Gauss element -/

section Point

variable (hR : IsRegularLocalChart K C) {j : Fin C.c} {α : K →ₐ[k] PowerSeries K}
  (h : IsCoordinateTranslation K C (Sum.inr (Sum.inl j)) α) {b : HahnSeries ℝ κ}
  (hb : absVal b < 1)

/-- **The Gauss bound of the move.** If `b` is a Gauss element of radius `s` over `K`, each term of `Q_b(f)` of degree `e ≥ 1` is bounded by the move: `|coeff_e α(f)| s^e ≤ |Q_b(f) - f|`. -/
theorem absVal_seriesCoeff_mul_le_point_sub {s : ℝ≥0}
    (hu : IsGaussTuple K (fun _ : Fin 1 => b) fun _ => s) (f : C.ring) {e : ℕ} (he : e ≠ 0) :
    absVal (seriesCoeff K α e f) * s ^ e ≤ absVal (point hR h hb f - (f : HahnSeries ℝ κ)) := by
  have hbs : absVal b = s := hu.absVal_eq 0
  have hs : s < 1 := hbs ▸ hb
  have hRK : (C.ring : Set (HahnSeries ℝ κ)) ⊆ K := hR.model.localRing_subset
  set a : ℕ → K := fun d => if d = 0 then 0 else PowerSeries.coeff d (α ⟨f, hRK f.2⟩) with ha
  have hac : ∀ d, d ≠ 0 → seriesCoeff K α d f = (a d : HahnSeries ℝ κ) := fun d hd => by
    rw [seriesCoeff, ofAmbient_of_mem (hRK f.2), ha]
    simp [hd]
  rw [hac e he]
  rcases eq_or_ne (absVal (a e : HahnSeries ℝ κ) * s ^ e) 0 with h0 | h0
  · rw [h0]
    exact zero_le
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 h0) hs
  have heN : e < max n (e + 1) := lt_of_lt_of_le (Nat.lt_succ_self e) (le_max_right _ _)
  have hT := hu.le_absVal_sum a heN
  have htrunc : truncEval b (ringSeries hR h f) (max n (e + 1)) - (f : HahnSeries ℝ κ) =
      ∑ d ∈ Finset.range (max n (e + 1)), (a d : HahnSeries ℝ κ) * b ^ d := by
    rw [truncEval_eq_sum, ← Nat.succ_pred_eq_of_pos (heN.trans_le' (Nat.zero_le e)),
      Finset.sum_range_succ', Finset.sum_range_succ']
    have h0f : ((PowerSeries.coeff 0 (ringSeries hR h f) : C.ring) : HahnSeries ℝ κ) = f := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact coe_constantCoeff_ringSeries hR h f
    rw [pow_zero, mul_one, h0f, add_sub_cancel_right, show a 0 = 0 from if_pos rfl,
      ZeroMemClass.coe_zero, add_zero]
    exact Finset.sum_congr rfl fun d _ => by
      rw [coe_coeff_ringSeries, hac (d + 1) d.succ_ne_zero]
  have htail := absVal_truncEval_sub_seriesEval_le (fun _ hs => hR.model.absVal_le_one hs) hb
    (ringSeries hR h f) (max n (e + 1))
  rw [← sub_sub_sub_cancel_right _ _ (f : HahnSeries ℝ κ), htrunc, ← point_apply hR h hb,
    hbs] at htail
  have hlt : absVal (∑ d ∈ Finset.range (max n (e + 1)), (a d : HahnSeries ℝ κ) * b ^ d -
      (point hR h hb f - (f : HahnSeries ℝ κ))) < absVal (a e : HahnSeries ℝ κ) * s ^ e :=
    htail.trans_lt ((pow_le_pow_of_le_one zero_le hs.le (le_max_left _ _)).trans_lt hn)
  refine hT.trans ?_
  have hmax := Valuation.map_add absVal
    (∑ d ∈ Finset.range (max n (e + 1)), (a d : HahnSeries ℝ κ) * b ^ d - (point hR h hb f - (f : HahnSeries ℝ κ)))
    (point hR h hb f - (f : HahnSeries ℝ κ))
  rw [sub_add_cancel] at hmax
  rcases le_max_iff.1 hmax with h1 | h1
  · exact absurd (hT.trans h1) (not_le.2 hlt)
  · exact h1

/-- **Identification of translates.** A `k`-algebra map `Q` of `K` that moves the ring of `C` by less than `1`, adds `b` to `y_j` and fixes the other coordinates agrees with `Q_b` on the ring. -/
theorem restrict_eq_point {Q : K →ₐ[k] HahnSeries ℝ κ}
    (hQ : ∀ f : C.ring, absVal (Q (ofAmbient K f) - (f : HahnSeries ℝ κ)) < 1)
    (hQc : ∀ (l : C.Idx) (f : K), (f : HahnSeries ℝ κ) = C.coord l →
      Q f = f + if l = Sum.inr (Sum.inl j) then b else 0) (f : C.ring) :
    Q (ofAmbient K f) = point hR h hb f := by
  have hRK : (C.ring : Set (HahnSeries ℝ κ)) ⊆ K := hR.model.localRing_subset
  have hι : ∀ g : C.ring, Q.comp (subalgebraIncl hRK) g = Q (ofAmbient K g) := fun g => by
    rw [AlgHom.comp_apply, ofAmbient_of_mem (hRK g.2)]
    rfl
  have hext := Charts.IsRegularLocalChart.algHom_ext hR (Q₁ := Q.comp (subalgebraIncl hRK))
    (Q₂ := point hR h hb) (fun g => by rw [hι]; exact hQ g)
    (absVal_point_sub_lt_one hR h hb) fun l hl => by
      rw [hι, hQc l _ (by rw [ofAmbient_of_mem (hRK hl)])]
      rw [ofAmbient_of_mem (hRK hl)]
      split_ifs with hjl
      · subst hjl
        rw [point_coord_self hR h hb hl]
        simp [Chart.normalizer]
      · rw [point_coord_of_ne hR h hb hjl hl, add_zero]
  rw [← hι, hext]

end Point

end Singularity.Charts.Letter
