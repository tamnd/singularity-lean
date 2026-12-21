/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.StartTransportAdjoin
import Singularity.Charts.Proof.BoundaryPush

/-!
# The transported realization of a flow with a polynomial model

Let `F` be a formal flow of `L` with a polynomial model `(t, θ, P)`, so `L = k(t, θ)`
(`Charts.FormalFlow.IsPolynomialModel`), and let `O` be the local ring of `k[t, θ]` at its
centre, read inside `L`. Let `σ : L → Ω` be an isometric ring map. The coefficients of `α(f)`
for `f ∈ O` have absolute value at most `1`
(`Charts.FormalFlow.IsPolynomialModel.absVal_coeff_le_one`), so the transported realization
`Q^σ_b(f) = Σ_e σ(coeff_e α(f)) b^e` converges on `O` for `|b| < 1`. It is a ring map there.

Let `F` be norm-nonincreasing at some `ρ < 1` and not tight at `ρ`, and let `|b| ≤ ρ`. Then
`|Q^σ_b(f) - σ(f)| < |σ(f)|` for every non-zero `f ∈ O`, so `Q^σ_b` is injective on `O` and
extends to `L`, the field of fractions of `O`
(`Charts.FormalFlow.IsPolynomialModel.isFractionRing`), with the leading terms of `σ`. The
extension is `Q^σ_b(f)` at every `f ∈ L` whose series converges.

Finally, let `w` be a Gauss tuple of positive radii over `L` and `P` an isometric embedding of
`L(w)` that is `σ` on `L`. For every ring map `ρ` of `L` with the leading terms of `σ`, some
isometric embedding of `L(w)` is `ρ` on `L`, is `P` on `w`, and has the leading terms of `P`.

## Main results

* `Charts.FormalFlow.IsPolynomialModel.absVal_realizeVia_sub_lt`: the strict bound on `O`.
* `Charts.FormalFlow.IsPolynomialModel.exists_realizeVia`: the extension to `L`.
* `Charts.exists_adjoinTuple_of_hasSameLeadingTerms`: the extension to a Gauss extension of `L`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)}

/-- The elements of `L` that lie in the local ring of `k[t, θ]` at its centre. -/
noncomputable abbrev modelLocalRing (L : IntermediateField k (HahnSeries ℝ κ)) {D : ℕ}
    (t : Fin D → HahnSeries ℝ κ) (θ : HahnSeries ℝ κ) : Subalgebra k L :=
  (localRing (Algebra.adjoin k (insert θ (Set.range t)))).comap L.val

namespace FormalFlow

variable {F : FormalFlow L} {σ : L →+* HahnSeries ℝ κ} {D : ℕ} {t : Fin D → HahnSeries ℝ κ}
  {θ : HahnSeries ℝ κ} {P : Polynomial (MvPolynomial (Fin D) k)}

/-- A flow that is norm-nonincreasing and not tight at `ρ` satisfies the strict inequalities
`|coeff_e α(f)| ρ^e < |f|` for `f ≠ 0` and `e ≥ 1`. The case `ρ = r(F)` is
`Charts.FormalFlow.absVal_coeff_mul_radius_lt`. -/
theorem absVal_coeff_mul_lt {ρ : ℝ≥0} (hρ : IsNormNonincreasingAt L F.toAlgHom ρ)
    (ht : ¬ IsTightAt L F.toAlgHom ρ) {f : L} (hf : f ≠ 0) {e : ℕ} (he : 1 ≤ e) :
    absVal ((PowerSeries.coeff e (F.toAlgHom f) : L) : HahnSeries ℝ κ) * ρ ^ e <
      absVal (f : HahnSeries ℝ κ) :=
  lt_of_le_of_ne (F.absVal_coeff_mul_le hρ f e) fun h =>
    ht ⟨hρ, f, hf, e, he, by simpa [seriesCoeff, ofAmbient_coe] using h⟩

variable (hσ : ∀ x : L, absVal (σ x) = absVal (x : HahnSeries ℝ κ))

include hσ in
/-- With a polynomial model and `|b| < 1`, the transported realization converges on `O`. -/
theorem IsPolynomialModel.absValTendsToZero_realizeTermVia (hM : F.IsPolynomialModel t θ P)
    {b : HahnSeries ℝ κ} (hb : absVal b < 1) {f : L} (hf : f ∈ modelLocalRing L t θ) :
    AbsValTendsToZero (F.realizeTermVia σ b f) := by
  refine absValTendsToZero_of_le (C := 1) hb fun e => ?_
  rw [realizeTermVia, map_mul, map_pow, one_mul, hσ]
  exact (mul_le_mul_of_nonneg_right (hM.absVal_coeff_le_one hf e) zero_le).trans_eq (one_mul _)

/-- With a polynomial model and `|b| < 1`, the transported realization is a ring map on `O`. -/
noncomputable def IsPolynomialModel.realizeModelRingVia (hM : F.IsPolynomialModel t θ P)
    {b : HahnSeries ℝ κ} (hb : absVal b < 1) : modelLocalRing L t θ →+* HahnSeries ℝ κ where
  toFun x := F.realizeVia σ b x
  map_one' := by
    show F.realizeVia σ b 1 = 1
    rw [F.realizeVia_of_map_eq_C σ b (by rw [map_one, map_one]), map_one]
  map_mul' x y := realizeVia_mul_of (hM.absValTendsToZero_realizeTermVia hσ hb x.2)
    (hM.absValTendsToZero_realizeTermVia hσ hb y.2)
    (hM.absValTendsToZero_realizeTermVia hσ hb (x * y).2)
  map_zero' := by
    show F.realizeVia σ b 0 = 0
    rw [F.realizeVia_of_map_eq_C σ b (by rw [map_zero, map_zero]), map_zero]
  map_add' x y := realizeVia_add_of (hM.absValTendsToZero_realizeTermVia hσ hb x.2)
    (hM.absValTendsToZero_realizeTermVia hσ hb y.2)
    (hM.absValTendsToZero_realizeTermVia hσ hb (x + y).2)

variable {ρ : ℝ≥0} (hρ : IsNormNonincreasingAt L F.toAlgHom ρ)
  (ht : ¬ IsTightAt L F.toAlgHom ρ) (hρ1 : ρ < 1) {b : HahnSeries ℝ κ} (hb : absVal b ≤ ρ)

include hσ hρ ht hρ1 hb in
/-- Let `F` be norm-nonincreasing and not tight at `ρ < 1`, and `|b| ≤ ρ`. Then `Q^σ_b` moves
`σ(f)`, for each non-zero `f ∈ O`, by less than `|σ(f)|`. -/
theorem IsPolynomialModel.absVal_realizeVia_sub_lt (hM : F.IsPolynomialModel t θ P) {x : L}
    (hx : x ∈ modelLocalRing L t θ) (hx0 : x ≠ 0) :
    absVal (F.realizeVia σ b x - σ x) < absVal (σ x) := by
  classical
  have hf := hM.absValTendsToZero_realizeTermVia hσ (hb.trans_lt hρ1) hx
  have hpos : 0 < absVal (σ x) := by
    rw [hσ]
    exact pos_iff_ne_zero.2 ((map_ne_zero absVal).2 (by simpa using hx0))
  rw [show F.realizeVia σ b x - σ x =
      (hf.family - HahnSeries.SummableFamily.single 0 (σ x)).hsum by
    rw [HahnSeries.SummableFamily.hsum_sub, HahnSeries.SummableFamily.hsum_single,
      realizeVia_eq hf]]
  refine absVal_hsum_lt _ hpos fun e => ?_
  rw [HahnSeries.SummableFamily.sub_apply, AbsValTendsToZero.family_apply,
    HahnSeries.SummableFamily.single_toFun]
  rcases eq_or_ne e 0 with rfl | he
  · rwa [Pi.single_eq_same, realizeTermVia_zero, sub_self, map_zero]
  · rw [Pi.single_eq_of_ne he, sub_zero, realizeTermVia, map_mul, map_pow, hσ, hσ]
    calc _ ≤ absVal ((PowerSeries.coeff e (F.toAlgHom x) : L) : HahnSeries ℝ κ) * ρ ^ e :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hb e) zero_le
      _ < _ := absVal_coeff_mul_lt hρ ht hx0 (Nat.one_le_iff_ne_zero.2 he)

include hρ ht hb in
/-- Under the same hypotheses, `Q^σ_b` is injective on `O`. -/
theorem IsPolynomialModel.realizeModelRingVia_injective (hM : F.IsPolynomialModel t θ P) :
    Function.Injective (hM.realizeModelRingVia hσ (hb.trans_lt hρ1)) := by
  refine (injective_iff_map_eq_zero (hM.realizeModelRingVia hσ (hb.trans_lt hρ1))).2
    fun x hx => ?_
  by_contra hx0
  have := hM.absVal_realizeVia_sub_lt hσ hρ ht hρ1 hb x.2 fun h => hx0 (Subtype.ext h)
  rw [show F.realizeVia σ b x = 0 from hx, zero_sub, Valuation.map_neg] at this
  exact lt_irrefl _ this

include hσ hρ ht hρ1 hb in
/-- **The transported realization on `L`.** Let `(t, θ, P)` be a polynomial model of `F`, let
`F` be norm-nonincreasing and not tight at `ρ < 1`, let `σ : L → Ω` be an isometric ring map
fixing `k`, and `|b| ≤ ρ`. Then some ring map `τ : L → Ω` has the leading terms of `σ`, fixes
`k`, and is `Q^σ_b(f)` at every `f ∈ L` whose series converges. -/
theorem IsPolynomialModel.exists_realizeVia (hM : F.IsPolynomialModel t θ P)
    (hσk : ∀ c : k, σ (algebraMap k L c) = algebraMap k (HahnSeries ℝ κ) c) :
    ∃ τ : L →+* HahnSeries ℝ κ, HasSameLeadingTerms L σ τ ∧
      (∀ c : k, τ (algebraMap k L c) = algebraMap k (HahnSeries ℝ κ) c) ∧
      ∀ f : L, AbsValTendsToZero (F.realizeTermVia σ b f) → τ f = F.realizeVia σ b f := by
  have : IsFractionRing (modelLocalRing L t θ) L := hM.isFractionRing
  have hinj := hM.realizeModelRingVia_injective hσ hρ ht hρ1 hb
  have hconv : ∀ y : modelLocalRing L t θ, AbsValTendsToZero (F.realizeTermVia σ b y) :=
    fun y => hM.absValTendsToZero_realizeTermVia hσ (hb.trans_lt hρ1) y.2
  obtain ⟨τ, hτO⟩ : ∃ τ : L →+* HahnSeries ℝ κ,
      ∀ y : modelLocalRing L t θ, τ y = F.realizeVia σ b y :=
    ⟨IsFractionRing.lift hinj, fun y => IsFractionRing.lift_algebraMap hinj y⟩
  have key : ∀ y : modelLocalRing L t θ, (y : L) ≠ 0 →
      absVal (τ y - σ y) < absVal (σ y) := fun y hy => by
    rw [hτO]
    exact hM.absVal_realizeVia_sub_lt hσ hρ ht hρ1 hb y.2 hy
  refine ⟨τ, fun x hx0 => ?_, fun c => ?_, fun f hf => ?_⟩
  · obtain ⟨a, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := modelLocalRing L t θ) x
    have hd0 : algebraMap _ L d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
    have ha0 : algebraMap _ L a ≠ 0 := fun ha => hx0 (by rw [ha, zero_div])
    rw [map_div₀, map_div₀]
    exact absVal_div_sub_lt (key a ha0) (key d hd0)
  · exact (hτO ⟨_, (modelLocalRing L t θ).algebraMap_mem c⟩).trans
      ((F.realizeVia_of_map_eq_C σ b (f := algebraMap k L c)
        (by rw [AlgHom.commutes, PowerSeries.algebraMap_apply])).trans (hσk c))
  · obtain ⟨n, d, hd, hnd⟩ := IsFractionRing.div_surjective (A := modelLocalRing L t θ) f
    have hd0 : (d : L) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
    have hfd : f * d = n := (eq_div_iff hd0).1 hnd.symm
    have hn : F.realizeVia σ b n = F.realizeVia σ b f * F.realizeVia σ b d := by
      rw [← hfd]
      exact realizeVia_mul_of hf (hconv d) (by rw [hfd]; exact hconv n)
    have h1 : τ f * τ d = F.realizeVia σ b f * τ d := by
      rw [← map_mul, hfd, hτO n, hn, hτO d]
    exact mul_right_cancel₀ ((map_ne_zero τ).2 hd0) h1

end FormalFlow

/-- **Leading terms on a Gauss extension.** Let `w` be a Gauss tuple of positive radii `c` over
`L`, `P` an isometric embedding of `L(w)` that is `σ` on `L`, and `ρ` a ring map of `L` with the
leading terms of `σ`. Then some isometric embedding `τ` of `L(w)` is `ρ` on `L`, is `P` on `w`,
and has the leading terms of `P`. The case where `ρ` is the transported realization of a
coordinate translation is `Charts.FormalFlow.exists_realizeAdjoinVia`. -/
theorem exists_adjoinTuple_of_hasSameLeadingTerms {ι : Type*} {w : ι → HahnSeries ℝ κ}
    {c : ι → ℝ≥0} (hw : IsGaussTuple L w c) (hc : ∀ i, 0 < c i)
    (P : adjoinTuple L w →+* HahnSeries ℝ κ) (hP : IsIsometricEmbedding P)
    {σ ρ : L →+* HahnSeries ℝ κ} (hPσ : ∀ f : L, P ⟨f, le_adjoinTuple L w f.2⟩ = σ f)
    (hρ : HasSameLeadingTerms L σ ρ) :
    ∃ τ : adjoinTuple L w →+* HahnSeries ℝ κ, IsIsometricEmbedding τ ∧
      (∀ f : L, τ ⟨f, le_adjoinTuple L w f.2⟩ = ρ f) ∧
      (∀ i, τ ⟨w i, mem_adjoinTuple L w i⟩ = P ⟨w i, mem_adjoinTuple L w i⟩) ∧
      HasSameLeadingTerms (adjoinTuple L w) P τ := by
  set a' : ι → HahnSeries ℝ κ := fun i => P ⟨w i, mem_adjoinTuple L w i⟩
  have hσ : ∀ x : L, absVal (σ x) = absVal (x : HahnSeries ℝ κ) := fun x => by
    rw [← hPσ x]
    exact hP _
  have hPι : P.comp (IntermediateField.inclusion (le_adjoinTuple L w)).toRingHom = σ :=
    RingHom.ext hPσ
  have hPR : ∀ R : MvPolynomial ι L, P (MvPolynomial.eval₂
      (IntermediateField.inclusion (le_adjoinTuple L w)).toRingHom
      (fun i => (⟨w i, mem_adjoinTuple L w i⟩ : adjoinTuple L w)) R) =
        MvPolynomial.eval₂ σ a' R := fun R => by
    rw [map_eval₂_adjoinTuple, hPι]
  have hRw : ∀ R : MvPolynomial ι L, absVal (MvPolynomial.eval₂ σ a' R) = gaussNorm R c :=
    fun R => by rw [← hPR, hP, coe_eval₂_adjoinTuple]; exact hw R
  have hdiff : ∀ R : MvPolynomial ι L, R ≠ 0 →
      absVal (MvPolynomial.eval₂ ρ a' R - MvPolynomial.eval₂ σ a' R) < gaussNorm R c :=
    fun R hR => absVal_eval₂_sub_eval₂_lt ρ σ (fun x hx => (hρ x hx).trans_eq (hσ x))
      (fun i => (hP _).trans (hw.absVal_eq i)) hc hR
  have hρR : ∀ R : MvPolynomial ι L, absVal (MvPolynomial.eval₂ ρ a' R) = gaussNorm R c := by
    intro R
    rcases eq_or_ne R 0 with rfl | hR
    · simp [gaussNorm]
    · rw [← hRw R]
      exact Valuation.map_eq_of_sub_lt _ ((hdiff R hR).trans_eq (hRw R).symm)
  obtain ⟨τ, hτ, hτL, hτw⟩ := exists_isIsometricEmbedding_adjoinTuple (σ := ρ) (a' := a') hw hc hρR
  refine ⟨τ, hτ, hτL, hτw, fun x hx0 => ?_⟩
  have hτR : ∀ R : MvPolynomial ι L, τ (MvPolynomial.eval₂
      (IntermediateField.inclusion (le_adjoinTuple L w)).toRingHom
      (fun i => (⟨w i, mem_adjoinTuple L w i⟩ : adjoinTuple L w)) R) =
        MvPolynomial.eval₂ ρ a' R := fun R => by
    rw [map_eval₂_adjoinTuple]
    congr 1
    · exact RingHom.ext hτL
    · exact funext hτw
  obtain ⟨R, S, hS, hx⟩ := exists_eq_div_of_mem_adjoinTuple x.2
  have key : ∀ R : MvPolynomial ι L, MvPolynomial.aeval w R ≠ 0 →
      absVal (MvPolynomial.eval₂ ρ a' R - MvPolynomial.eval₂ σ a' R) <
        absVal (MvPolynomial.eval₂ σ a' R) := fun R hR => by
    rw [hRw]
    exact hdiff R fun h0 => hR (by rw [h0, map_zero])
  have hR : MvPolynomial.aeval w R ≠ 0 := fun h0 => hx0 (Subtype.ext (by simp [hx, h0]))
  have hxRS : x = MvPolynomial.eval₂ (IntermediateField.inclusion (le_adjoinTuple L w)).toRingHom
      (fun i => (⟨w i, mem_adjoinTuple L w i⟩ : adjoinTuple L w)) R /
      MvPolynomial.eval₂ (IntermediateField.inclusion (le_adjoinTuple L w)).toRingHom
      (fun i => (⟨w i, mem_adjoinTuple L w i⟩ : adjoinTuple L w)) S :=
    Subtype.ext (by
      rw [IntermediateField.coe_div, coe_eval₂_adjoinTuple, coe_eval₂_adjoinTuple, hx])
  rw [hxRS, map_div₀, map_div₀, hτR, hτR, hPR, hPR]
  exact absVal_div_sub_lt (key R hR) (key S hS)

end Singularity.Charts
