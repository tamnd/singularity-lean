/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Ascent
import Singularity.Charts.GaussExtension
import Singularity.Charts.Stable
import Singularity.Charts.Translation
import Singularity.Monomialization.Chart.Monomial

/-!
# Norm-nonincreasing maps and rescaled translations

This file proves Lemma 21.1.8 and Remark 21.1.6(a) of Volume 10. Let `β` be a Hasse-Schmidt map of a subfield `L` of `Ω`, and for `v ∈ L` let `β_v(f) = β(f)(vX)`, so that the coefficient of `X^e` in `β_v(f)` is `v^e coeff_e β(f)`. Clause (3b) of a solution of Statement C asks that `β_v(R) ⊆ R[[X]]` and `β_v(z_i) / z_i ∈ R[[X]]` for the ring `R` and the monomial coordinates `z_i` of a chart.

Lemma 21.1.8(a): if `u` is a Gauss tuple over `L` and `β'` is a ring map of `L(u)` that agrees with `β` on `L` and fixes `u`, then `β'` is norm-nonincreasing at `s` whenever `β` is (`Charts.IsNormNonincreasingAt.adjoinTuple`). The first assertion of (a), that it is enough to check a subring with fraction field `L`, is Lemma 20.1.9(b) (`HasseSchmidtMap.isIsometricAt_of_isFractionRing`).

Lemma 21.1.8(b): if the ring `R` of a chart is the local ring of `k[S]` and `β_v(ξ) ∈ R[[X]]` for every `ξ ∈ S`, then `β_v(R) ⊆ R[[X]]` (`Charts.rescaled_mem_ring`).

Lemma 21.1.8(c): the two conditions of clause (3b) pass from a chart to each of its toric refinements (`Charts.IsToricRefinement.rescaled_mem_ring`).

Example 21.1.9, Step 8: a translation that is norm-nonincreasing at `1` forces every solution to use its cap (`Charts.Datum.Solution.IsSolution.c_eq_cap`). By (a), the rescaled coefficients of positive index then have absolute value less than `1`, so clause (3c) fails unless the radius of the new variable is the cap. The same argument at any `ρ > 0` gives the bound of Worked example 20.4.6, Step 1: a translation that is norm-nonincreasing at `ρ` forces `ρ ≤ c` for a solution below the cap (`Charts.Datum.Solution.IsSolution.le_c_of_lt_cap`), hence `r(α) ≤ c` (`Charts.Datum.Solution.IsSolution.radius_le_c`).

Remark 21.1.6(a): the second half of clause (3a), `c < γ s` for every `s > 0` at which `α` is not norm-nonincreasing, says `c ≤ γ r(α)` (`Charts.IsCoordinateTranslation.forall_lt_mul_iff`, `Charts.Datum.Solution.IsSolution.c_le_mul_radius`).

## The proofs

For (a), write an element of `L(u)` as `P(u) / Q(u)`. The coefficient of `X^e` in `β'(P(u))` is `∑_d coeff_e β(P_d) u^d` (`Charts.seriesCoeff_aeval_of_extension`), so the Gauss property bounds it by `|P(u)| / s^e`, and the bound passes to the quotient as in Lemma 20.1.9(b).

The series over `L` with coefficients in a subring `R` of `Ω` form a subring `R[[X]]` of `L[[X]]` (`Charts.seriesSubring`). If `F G = H` with `F, H ∈ R[[X]]` and the constant coefficient of `F` invertible in `R`, then `G ∈ R[[X]]`, by induction on the degree (`Charts.mem_seriesSubring_of_mul_eq`). For (b), the elements `f` of `L` with `β_v(f) ∈ R[[X]]` form a subring that contains `k`, so it contains `k[S]`, and the remark gives the quotients `a / s` with `|s| = 1`. For (c), the map `f ↦ β_v(f) / f` is a homomorphism from the units of `L` to the units of `L[[X]]`, and the units of `R'[[X]]` whose inverses lie in `R'[[X]]` form a subgroup. It contains the images of the `z_i = ∏_j z'_j ^ M_ij`, hence those of the `z'_j`, because the determinant of `M` is `±1` (`Charts.mem_of_prod_pow_mem`). Then (b) applies to the generators of the model `A[z']` of `C'`.

## The choices

The map `β'` of (a) is any ring map `L(u) → L(u)[[X]]` that agrees with `β` on `L` and fixes `u`, as in clause (3) of a solution, and `β` is any map `L → L[[X]]` with constant coefficient the identity. In (b) and (c), `β` is a ring map that fixes `k` and has constant coefficient the identity, and `v ∈ L`; the book's `v ∈ R` is not used. The conditions `β_v(f) ∈ R[[X]]` are stated as `v^e coeff_e β(f) ∈ R` for every `e`, the form of clause (3b). In (b), `R` is the local ring of an affine model `A = k[S]` contained in `L`, which is how the book's `R`, the localization of `B = k[ξ_1, …, ξ_M]` at its centre, is a ring of a chart.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity

namespace Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section Gauss

variable {L : IntermediateField k (HahnSeries ℝ κ)} {ι : Type*} {u : ι → HahnSeries ℝ κ}
  {α : L → PowerSeries L} {α' : adjoinTuple L u →+* PowerSeries (adjoinTuple L u)}

/-- The coefficients of an extension that fixes `u`: if `α'` agrees with `α` on `L` and fixes each `u_i`, then the coefficient of `X^e` in `α'(P(u))` is `∑_d coeff_e α(P_d) u^d`. -/
theorem seriesCoeff_aeval_of_extension
    (hext : ∀ f ∈ L, ∀ e, seriesCoeff (adjoinTuple L u) α' e f = seriesCoeff L α e f)
    (hfix : ∀ i, α' (ofAmbient _ (u i)) = PowerSeries.C (ofAmbient _ (u i)))
    (P : MvPolynomial ι L) (e : ℕ) :
    seriesCoeff (adjoinTuple L u) α' e (MvPolynomial.aeval u P) =
      MvPolynomial.aeval u
        (∑ d ∈ P.support, MvPolynomial.monomial d (PowerSeries.coeff e (α (P.coeff d)))) := by
  let ιL : L →+* adjoinTuple L u := (IntermediateField.inclusion (le_adjoinTuple L u)).toRingHom
  let y : ι → adjoinTuple L u := fun i => ⟨u i, mem_adjoinTuple L u i⟩
  have hcoe : ∀ Q : MvPolynomial ι L,
      MvPolynomial.aeval u Q = ((Q.eval₂ ιL y : adjoinTuple L u) : HahnSeries ℝ κ) := fun Q => by
    rw [MvPolynomial.aeval_def]
    exact (MvPolynomial.hom_eval₂ Q ιL (algebraMap (adjoinTuple L u) (HahnSeries ℝ κ)) y).symm
  have hy : ∀ i, α' (y i) = PowerSeries.C (y i) := fun i => by
    simpa only [ofAmbient_of_mem (mem_adjoinTuple L u i)] using hfix i
  have ha : ∀ (a : L) e, PowerSeries.coeff e (α' (ιL a)) = ιL (PowerSeries.coeff e (α a)) :=
    fun a e => by
      have := hext a a.2 e
      rw [seriesCoeff, seriesCoeff, ofAmbient_coe, ofAmbient_of_mem (le_adjoinTuple L u a.2)] at this
      exact Subtype.ext this
  have hprod : ∀ d : ι →₀ ℕ, α' (d.prod fun i n => y i ^ n) =
      PowerSeries.C (d.prod fun i n => y i ^ n) := fun d => by
    rw [map_finsuppProd, map_finsuppProd]
    exact Finsupp.prod_congr fun i _ => by rw [map_pow, hy, map_pow]
  rw [hcoe, hcoe, seriesCoeff, ofAmbient_coe]
  congr 1
  conv_lhs => rw [P.as_sum]
  rw [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.eval₂_monomial, MvPolynomial.eval₂_monomial, map_mul, hprod,
    PowerSeries.coeff_mul_C, ha]

/-- **Lemma 21.1.8(a)** (Volume 10), second assertion. Let `u` be a Gauss tuple over `L`, `α` a map `L → L[[X]]` with constant coefficient the identity, and `α'` a ring map of `L(u)` that agrees with `α` on `L` and fixes `u`. If `α` is norm-nonincreasing at `s`, so is `α'`. -/
theorem IsNormNonincreasingAt.adjoinTuple {c : ι → ℝ≥0} (hu : IsGaussTuple L u c)
    (hα0 : ∀ f, PowerSeries.constantCoeff (α f) = f)
    (hext : ∀ f ∈ L, ∀ e, seriesCoeff (adjoinTuple L u) α' e f = seriesCoeff L α e f)
    (hfix : ∀ i, α' (ofAmbient _ (u i)) = PowerSeries.C (ofAmbient _ (u i))) {s : ℝ≥0}
    (h : IsNormNonincreasingAt L α s) : IsNormNonincreasingAt (adjoinTuple L u) α' s := by
  classical
  have hmem : ∀ P : MvPolynomial ι L, MvPolynomial.aeval u P ∈ Charts.adjoinTuple L u :=
    aeval_mem_of_le (le_adjoinTuple L u) (mem_adjoinTuple L u)
  have hP : ∀ (P : MvPolynomial ι L) e, absVal (seriesCoeff (Charts.adjoinTuple L u) α' e (MvPolynomial.aeval u P)) *
      s ^ e ≤ absVal (MvPolynomial.aeval u P) := by
    intro P e
    rw [seriesCoeff_aeval_of_extension hext hfix, hu, hu]
    change gaussNorm _ c * s ^ e ≤ gaussNorm P c
    rcases eq_or_ne (s ^ e) 0 with hs | hs
    · rw [hs, mul_zero]
      exact zero_le
    rw [← le_div_iff₀ (pos_iff_ne_zero.2 hs)]
    refine gaussNorm_sum_le _ _ fun d _ => ?_
    rw [gaussNorm_monomial, le_div_iff₀ (pos_iff_ne_zero.2 hs), mul_right_comm]
    have := h (P.coeff d) e
    rw [seriesCoeff, ofAmbient_coe] at this
    exact (mul_le_mul_left this _).trans (coeff_mul_le_gaussNorm P c d)
  have hP0 : ∀ P : MvPolynomial ι L, seriesCoeff (Charts.adjoinTuple L u) α' 0 (MvPolynomial.aeval u P) =
      MvPolynomial.aeval u P := by
    intro P
    rw [seriesCoeff_aeval_of_extension hext hfix]
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, hα0]
    rw [← P.as_sum]
  have hdiv : ∀ f : (Charts.adjoinTuple L u), ∃ P Q : MvPolynomial ι L, (⟨_, hmem Q⟩ : (Charts.adjoinTuple L u)) ≠ 0 ∧
      (⟨_, hmem Q⟩ : (Charts.adjoinTuple L u)) * f = ⟨_, hmem P⟩ := by
    intro f
    obtain ⟨P, Q, hQ, hf⟩ := exists_eq_div_of_mem_adjoinTuple f.2
    refine ⟨P, Q, fun h => hQ (congrArg Subtype.val h), Subtype.ext ?_⟩
    change MvPolynomial.aeval u Q * (f : HahnSeries ℝ κ) = MvPolynomial.aeval u P
    rw [hf, mul_div_cancel₀ _ hQ]
  have hcc : ∀ f : (Charts.adjoinTuple L u), PowerSeries.constantCoeff (α' f) = f := by
    intro f
    obtain ⟨P, Q, hQ, hmul⟩ := hdiv f
    have h0 : ∀ R : MvPolynomial ι L, PowerSeries.constantCoeff (α' ⟨_, hmem R⟩) = ⟨_, hmem R⟩ :=
      fun R => by
        have := hP0 R
        rw [seriesCoeff, ofAmbient_of_mem (hmem R), PowerSeries.coeff_zero_eq_constantCoeff_apply]
          at this
        exact Subtype.ext this
    have := congrArg (fun x => PowerSeries.constantCoeff (α' x)) hmul
    simp only [map_mul, h0] at this
    exact mul_left_cancel₀ hQ (this.trans hmul.symm)
  let θ : HasseSchmidtMap (Charts.adjoinTuple L u) := ⟨α', hcc⟩
  intro f e
  obtain ⟨P, Q, hQ, hmul⟩ := hdiv f
  have hb : ∀ (R : MvPolynomial ι L) m,
      absVal.comap (algebraMap (Charts.adjoinTuple L u) (HahnSeries ℝ κ)) (θ.coeff m ⟨_, hmem R⟩) * s ^ m ≤
        absVal.comap (algebraMap (Charts.adjoinTuple L u) (HahnSeries ℝ κ)) ⟨_, hmem R⟩ := fun R m => by
    have := hP R m
    rw [seriesCoeff, ofAmbient_of_mem (hmem R)] at this
    exact this
  have := θ.coeff_mul_pow_le_of_mul_eq hQ hmul (hb P) (hb Q) e
  rw [seriesCoeff, ofAmbient_coe]
  exact this

end Gauss

section Rescaled

variable {L : IntermediateField k (HahnSeries ℝ κ)}

/-- The series over `L` whose coefficients lie in the subring `R` of `Ω`: the ring `R[[X]]`, read inside `L[[X]]`. -/
def seriesSubring (L : IntermediateField k (HahnSeries ℝ κ)) (R : Subalgebra k (HahnSeries ℝ κ)) :
    Subring (PowerSeries L) where
  carrier := {F | ∀ e, ((PowerSeries.coeff e F : L) : HahnSeries ℝ κ) ∈ R}
  mul_mem' {F G} hF hG e := by
    simp only [PowerSeries.coeff_mul]
    push_cast
    exact sum_mem fun p _ => mul_mem (hF _) (hG _)
  one_mem' e := by
    simp only [PowerSeries.coeff_one]
    split_ifs
    · exact one_mem R
    · exact zero_mem R
  add_mem' {F G} hF hG e := by
    simp only [map_add]
    push_cast
    exact add_mem (hF e) (hG e)
  zero_mem' e := by simp
  neg_mem' {F} hF e := by
    simp only [map_neg]
    push_cast
    exact neg_mem (hF e)

theorem mem_seriesSubring {R : Subalgebra k (HahnSeries ℝ κ)} {F : PowerSeries L} :
    F ∈ seriesSubring L R ↔ ∀ e, ((PowerSeries.coeff e F : L) : HahnSeries ℝ κ) ∈ R :=
  Iff.rfl

/-- If `F G = H` with `F` and `H` in `R[[X]]` and the constant coefficient of `F` invertible in `R`, then `G` lies in `R[[X]]`: `F_0 G_e = H_e - ∑_{i ≥ 1} F_i G_{e - i}`, by induction on `e`. -/
theorem mem_seriesSubring_of_mul_eq {R : Subalgebra k (HahnSeries ℝ κ)} {F G H : PowerSeries L}
    (hFG : F * G = H) (hF : F ∈ seriesSubring L R) (hH : H ∈ seriesSubring L R)
    (hF0 : PowerSeries.constantCoeff F ≠ 0)
    (hF0' : ((PowerSeries.constantCoeff F : L) : HahnSeries ℝ κ)⁻¹ ∈ R) :
    G ∈ seriesSubring L R := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
  have key : PowerSeries.coeff e G = (PowerSeries.constantCoeff F)⁻¹ * (PowerSeries.coeff e H -
      ∑ i ∈ Finset.range e, PowerSeries.coeff (i + 1) F * PowerSeries.coeff (e - (i + 1)) G) := by
    have := congrArg (PowerSeries.coeff e) hFG
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ'] at this
    simp only [Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
    rw [← this, add_sub_cancel_left, inv_mul_cancel_left₀ hF0]
  rw [key]
  push_cast
  refine mul_mem hF0' (sub_mem (hH e) (sum_mem fun i hi => mul_mem (hF _) (ih _ ?_)))
  have := Finset.mem_range.1 hi
  omega

/-- The coefficient of `X^e` in `α(f)(vX)`, read in `Ω`, is `v^e coeff_e α(f)`. -/
theorem coe_coeff_rescale (α : L → PowerSeries L) (v : L) (e : ℕ) (f : L) :
    ((PowerSeries.coeff e (PowerSeries.rescale v (α f)) : L) : HahnSeries ℝ κ) =
      (v : HahnSeries ℝ κ) ^ e * seriesCoeff L α e f := by
  rw [PowerSeries.coeff_rescale, seriesCoeff, ofAmbient_coe]
  push_cast
  rfl

variable {α : L →+* PowerSeries L} {v : L}

/-- The first step of Lemma 21.1.8(b): if `α` fixes `k` and `α(ξ)(vX) ∈ R[[X]]` for every `ξ` in a subset `S` of `L`, then `α(f)(vX) ∈ R[[X]]` for every `f ∈ k[S]`, since the `f` with this property form a subring that contains `k`. -/
theorem rescale_mem_of_mem_adjoin
    (hk : ∀ c : k, α (algebraMap k L c) = PowerSeries.C (algebraMap k L c))
    {R : Subalgebra k (HahnSeries ℝ κ)} {S : Set (HahnSeries ℝ κ)} (hSL : S ⊆ L)
    (hgen : ∀ x : L, (x : HahnSeries ℝ κ) ∈ S → PowerSeries.rescale v (α x) ∈ seriesSubring L R)
    (x : L) (hx : (x : HahnSeries ℝ κ) ∈ Algebra.adjoin k S) :
    PowerSeries.rescale v (α x) ∈ seriesSubring L R := by
  set β := (PowerSeries.rescale v).comp α
  set U : Subring (HahnSeries ℝ κ) := ((seriesSubring L R).comap β).map L.val.toRingHom
  have hSU : Subring.closure (Set.range (algebraMap k (HahnSeries ℝ κ)) ∪ S) ≤ U := by
    refine Subring.closure_le.2 (Set.union_subset ?_ fun y hy => ⟨⟨y, hSL hy⟩, hgen ⟨y, hSL hy⟩ hy, rfl⟩)
    rintro _ ⟨c, rfl⟩
    refine ⟨algebraMap k L c, fun e => ?_, rfl⟩
    change ((PowerSeries.coeff e (PowerSeries.rescale v (α (algebraMap k L c))) : L) :
      HahnSeries ℝ κ) ∈ R
    rw [hk, PowerSeries.coeff_rescale, PowerSeries.coeff_C]
    split_ifs with he
    · simp [he]
    · simp
  have hxU : (x : HahnSeries ℝ κ) ∈ U := by
    apply hSU
    rw [← Algebra.adjoin_eq_ring_closure]
    exact hx
  obtain ⟨x', hx', hxx'⟩ := hxU
  rwa [show x = x' from Subtype.ext hxx'.symm]

/-- The second step of Lemma 21.1.8(b): if `α` has constant coefficient the identity and `α(f)(vX) ∈ R_A[[X]]` for every `f ∈ A`, then also for every `f` in the local ring `R_A`. For `f = a / s` with `a, s ∈ A` and `|s| = 1`, the constant coefficient of `α(s)(vX)` is `s`, and `s⁻¹ ∈ R_A`. -/
theorem rescale_mem_of_mem_localRing (hα0 : ∀ f, PowerSeries.constantCoeff (α f) = f)
    {A : Subalgebra k (HahnSeries ℝ κ)} (hAL : (A : Set (HahnSeries ℝ κ)) ⊆ L)
    (hA : ∀ x : L, (x : HahnSeries ℝ κ) ∈ A →
      PowerSeries.rescale v (α x) ∈ seriesSubring L (localRing A))
    (x : L) (hx : (x : HahnSeries ℝ κ) ∈ localRing A) :
    PowerSeries.rescale v (α x) ∈ seriesSubring L (localRing A) := by
  obtain ⟨a, ha, s, hs, hs1, hxas⟩ := mem_localRing.1 hx
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs1
  set a' : L := ⟨a, hAL ha⟩
  set s' : L := ⟨s, hAL hs⟩
  have hs0' : s' ≠ 0 := fun h => hs0 (congrArg Subtype.val h)
  have hmul : PowerSeries.rescale v (α s') * PowerSeries.rescale v (α x) =
      PowerSeries.rescale v (α a') := by
    rw [← map_mul, ← map_mul]
    congr 2
    exact Subtype.ext (by change s * (x : HahnSeries ℝ κ) = a; rw [hxas, mul_div_cancel₀ _ hs0])
  have hcc : PowerSeries.constantCoeff (PowerSeries.rescale v (α s')) = s' := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, hα0]
  refine mem_seriesSubring_of_mul_eq hmul (hA s' hs) (hA a' ha) (by rwa [hcc]) ?_
  rw [hcc]
  exact Monomialization.inv_mem_localRing (Monomialization.mem_localRing_of_mem hs) hs1

/-- **Lemma 21.1.8(b)** (Volume 10). Let `α` be a ring map `L → L[[X]]` that fixes `k` and has constant coefficient the identity, let `v ∈ L`, and let `C` be a chart whose affine model `A = k[S]` is contained in `L`. If `v^e coeff_e α(ξ) ∈ R` for every `ξ ∈ S` and every `e`, then `v^e coeff_e α(f) ∈ R` for every `f ∈ R` and every `e`: the map `α_v` sends `R` into `R[[X]]`. -/
theorem rescaled_mem_ring (hα0 : ∀ f, PowerSeries.constantCoeff (α f) = f)
    (hk : ∀ c : k, α (algebraMap k L c) = PowerSeries.C (algebraMap k L c))
    {C : Chart k κ} (hL : (C.model : Set (HahnSeries ℝ κ)) ⊆ L) {S : Set (HahnSeries ℝ κ)}
    (hS : Algebra.adjoin k S = C.model)
    (hgen : ∀ x ∈ S, ∀ e, (v : HahnSeries ℝ κ) ^ e * seriesCoeff L α e x ∈ C.ring)
    {f : HahnSeries ℝ κ} (hf : f ∈ C.ring) (e : ℕ) :
    (v : HahnSeries ℝ κ) ^ e * seriesCoeff L α e f ∈ C.ring := by
  have hSL : S ⊆ L := fun x hx => hL (hS ▸ Algebra.subset_adjoin hx)
  have hfL : f ∈ L := by
    obtain ⟨a, ha, s, hs, -, rfl⟩ := mem_localRing.1 hf
    exact div_mem (hL ha) (hL hs)
  have := rescale_mem_of_mem_localRing hα0 hL (fun x hx => rescale_mem_of_mem_adjoin hk hSL
    (fun x hx e => by rw [coe_coeff_rescale]; exact hgen x hx e) x (hS ▸ hx)) ⟨f, hfL⟩ hf e
  rwa [coe_coeff_rescale] at this


/-- **Lemma 21.1.8(c)** (Volume 10). Let `α` be a ring map `L → L[[X]]` that fixes `k` and has constant coefficient the identity, let `v ∈ L`, and let `C` be a chart with affine model contained in `L` and nonzero monomial coordinates, with `v^e coeff_e α(f) ∈ R` for `f ∈ R` and `v^e coeff_e α(z_i) / z_i ∈ R` for every `i` and `e`. Then the same holds for the ring `R'` and the coordinates `z'_j` of a toric refinement `C'` of `C`. -/
theorem IsToricRefinement.rescaled_mem_ring (hα0 : ∀ f, PowerSeries.constantCoeff (α f) = f)
    (hk : ∀ c : k, α (algebraMap k L c) = PowerSeries.C (algebraMap k L c)) {C : Chart k κ}
    {z' : Fin C.r → HahnSeries ℝ κ} {w' : Fin C.s → HahnSeries ℝ κ}
    {M : Matrix (Fin C.r) (Fin C.r) ℕ} (hT : IsToricRefinement L C z' w' M)
    (hL : (C.model : Set (HahnSeries ℝ κ)) ⊆ L) (hz : ∀ i, C.z i ≠ 0)
    (hR : ∀ f ∈ C.ring, ∀ e, (v : HahnSeries ℝ κ) ^ e * seriesCoeff L α e f ∈ C.ring)
    (hRz : ∀ i e, (v : HahnSeries ℝ κ) ^ e * seriesCoeff L α e (C.z i) / C.z i ∈ C.ring) :
    (∀ f ∈ (C.refine z' w').ring, ∀ e,
      (v : HahnSeries ℝ κ) ^ e * seriesCoeff L α e f ∈ (C.refine z' w').ring) ∧
    ∀ j e, (v : HahnSeries ℝ κ) ^ e * seriesCoeff L α e (z' j) / z' j ∈ (C.refine z' w').ring := by
  set R' := (C.refine z' w').ring
  set β := (PowerSeries.rescale v).comp α
  have hRR' : ∀ x ∈ C.ring, x ∈ R' := fun x hx => C.ring_subset_refine z' w' hx
  have hz'0 := hT.ne_zero hz
  have hzL : ∀ i, C.z i ∈ L := fun i => by
    rw [hT.z_eq i]
    exact prod_mem fun j _ => pow_mem (hT.mem j) _
  -- the units `f ↦ β(f) / f`
  let φ : Lˣ →* (PowerSeries L)ˣ :=
    Units.map β.toMonoidHom * (Units.map (PowerSeries.C : L →+* PowerSeries L).toMonoidHom).comp
      (invMonoidHom : Lˣ →* Lˣ)
  have hφ : ∀ x : Lˣ, ((φ x : (PowerSeries L)ˣ) : PowerSeries L) =
      β x * PowerSeries.C ((x⁻¹ : Lˣ) : L) := fun x => rfl
  have hcoeff : ∀ (x : Lˣ) e, ((PowerSeries.coeff e ((φ x : (PowerSeries L)ˣ) : PowerSeries L) : L) :
      HahnSeries ℝ κ) = (v : HahnSeries ℝ κ) ^ e * seriesCoeff L α e ((x : L) : HahnSeries ℝ κ) /
        ((x : L) : HahnSeries ℝ κ) := fun x e => by
    rw [hφ, PowerSeries.coeff_mul_C, IntermediateField.coe_mul, div_eq_mul_inv]
    change ((PowerSeries.coeff e (PowerSeries.rescale v (α x)) : L) : HahnSeries ℝ κ) * _ = _
    rw [coe_coeff_rescale, Units.val_inv_eq_inv_val, IntermediateField.coe_inv]
  have hcc : ∀ x : Lˣ, PowerSeries.constantCoeff ((φ x : (PowerSeries L)ˣ) : PowerSeries L) = 1 :=
    fun x => by
      rw [hφ, map_mul, PowerSeries.constantCoeff_C, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      change PowerSeries.coeff 0 (PowerSeries.rescale v (α x)) * _ = 1
      rw [PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        hα0, Units.mul_inv]
  set S := (seriesSubring L R').toSubmonoid.units
  have hS : ∀ x : Lˣ, ((φ x : (PowerSeries L)ˣ) : PowerSeries L) ∈ seriesSubring L R' → φ x ∈ S :=
    fun x hx => (Submonoid.mem_units_iff _ _).2 ⟨hx, mem_seriesSubring_of_mul_eq (φ x).mul_inv hx
      (one_mem _) (by rw [hcc]; exact one_ne_zero) (by rw [hcc]; simp)⟩
  set Z : Fin C.r → Lˣ := fun j => Units.mk0 ⟨z' j, hT.mem j⟩ fun h => hz'0 j (congrArg Subtype.val h)
  have hprod : ∀ i, ∏ j, φ (Z j) ^ M i j ∈ S := fun i => by
    have hφprod : φ (∏ j, Z j ^ M i j) = ∏ j, φ (Z j) ^ M i j := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun j _ => map_pow φ (Z j) (M i j)
    have hzi : (((∏ j, Z j ^ M i j : Lˣ) : L) : HahnSeries ℝ κ) = C.z i := by
      simp only [Units.coe_prod, Units.val_pow_eq_pow_val, Units.val_mk0, Z]
      push_cast
      exact (hT.z_eq i).symm
    refine Eq.mp (congrArg (· ∈ S) hφprod) (hS _ fun e => ?_)
    rw [hcoeff, hzi]
    exact hRR' _ (hRz i e)
  have hz' : ∀ j e, (v : HahnSeries ℝ κ) ^ e * seriesCoeff L α e (z' j) / z' j ∈ R' := fun j e => by
    have := ((Submonoid.mem_units_iff _ _).1 (mem_of_prod_pow_mem hT.isUnit_det hprod j)).1 e
    rwa [hcoeff] at this
  refine ⟨fun f hf e => ?_, hz'⟩
  have hAL : ((C.refine z' w').model : Set (HahnSeries ℝ κ)) ⊆ L :=
    Algebra.adjoin_le (Set.union_subset hL (Set.range_subset_iff.2 hT.mem))
  have hfL : f ∈ L := by
    obtain ⟨a, ha, s, hs, -, rfl⟩ := mem_localRing.1 hf
    exact div_mem (hAL ha) (hAL hs)
  have := rescale_mem_of_mem_localRing (v := v) hα0 hAL (fun x hx => rescale_mem_of_mem_adjoin (v := v) hk
    (Set.union_subset hL (Set.range_subset_iff.2 hT.mem)) (fun x hx e => ?_) x hx) ⟨f, hfL⟩ hf e
  · rwa [coe_coeff_rescale] at this
  rw [coe_coeff_rescale]
  rcases hx with hx | ⟨j, hj⟩
  · exact hRR' _ (hR _ (Monomialization.mem_localRing_of_mem hx) e)
  · rw [← hj, ← div_mul_cancel₀ ((v : HahnSeries ℝ κ) ^ e * seriesCoeff L α e (z' j)) (hz'0 j)]
    exact mul_mem (hz' j e) (Monomialization.mem_localRing_of_mem
      (Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)))

end Rescaled

section Cap

/-- A Gauss tuple over a subfield `E` of `Ω` is a Gauss tuple with the same radii over every subfield `F ≤ E`. -/
theorem IsGaussTuple.mono {F E : IntermediateField k (HahnSeries ℝ κ)} {ι : Type*}
    {a : ι → HahnSeries ℝ κ} {c : ι → ℝ≥0} (hFE : F ≤ E) (h : IsGaussTuple E a c) :
    IsGaussTuple F a c := by
  intro P
  have h' := h (MvPolynomial.map (IntermediateField.inclusion hFE).toRingHom P)
  rw [MvPolynomial.support_map_of_injective _ (IntermediateField.inclusion hFE).toRingHom.injective,
    MvPolynomial.aeval_def, MvPolynomial.eval₂_map] at h'
  have hcomp : (algebraMap E (HahnSeries ℝ κ)).comp (IntermediateField.inclusion hFE).toRingHom =
      algebraMap F (HahnSeries ℝ κ) := RingHom.ext fun _ => rfl
  rw [hcomp, ← MvPolynomial.aeval_def] at h'
  simp only [MvPolynomial.coeff_map] at h'
  exact h'

/-- **Remark 21.1.6(a)** (Volume 10): the second half of clause (3a). For a coordinate translation `α` of a regular local chart of `L` and `γ > 0`, the radius `c` satisfies `c < γ s` for every `s > 0` at which `α` is not norm-nonincreasing if and only if `c ≤ γ r(α)`. The set of such `s` is `(r(α), ∞)` by Lemma 20.1.9(a). -/
theorem IsCoordinateTranslation.forall_lt_mul_iff {L : IntermediateField k (HahnSeries ℝ κ)}
    {C : Chart k κ} {j : C.Idx} {α : L →ₐ[k] PowerSeries L} (hσ : IsRegularLocalChart L C)
    (h : IsCoordinateTranslation L C j α) {γ c : ℝ≥0} (hγ : 0 < γ) :
    (∀ s : ℝ≥0, 0 < s → ¬ IsNormNonincreasingAt L α s → c < γ * s) ↔
      (c : ENNReal) ≤ γ * h.radius := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ≥0, (R : ENNReal) = h.radius :=
    ⟨_, ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.one_ne_top (h.radius_le_one hσ))⟩
  have hN : ∀ s, IsNormNonincreasingAt L α s ↔ s ≤ R := fun s => by
    rw [h.isNormNonincreasingAt_iff hσ, ← hR, ENNReal.coe_le_coe]
  rw [← hR, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  simp only [hN, not_le]
  refine ⟨fun H => not_lt.1 fun hlt => ?_, fun H s _ hs => H.trans_lt (mul_lt_mul_of_pos_left hs hγ)⟩
  have hs : R < c / γ := (lt_div_iff₀ hγ).2 (by rwa [mul_comm])
  have := H (c / γ) (zero_le.trans_lt hs) hs
  rw [mul_div_cancel₀ _ hγ.ne'] at this
  exact lt_irrefl _ this

/-- **Example 21.1.9**, Step 8 (Volume 10), in the form of Worked example 20.4.6, Step 1: if the translation `α_l` is norm-nonincreasing at `ρ > 0` and a solution has `c_{ℓ(l)} < cap(α_l)`, then `ρ ≤ c_{ℓ(l)}`. By Lemma 21.1.8(a) the extension `α'_l` is norm-nonincreasing at `ρ` on `K(u)`, so if `c_{ℓ(l)} < ρ`, then for `e ≥ 1` the elements `v^e coeff_e α'_l(f)` with `f ∈ R` and `v^e coeff_e α'_l(z_i) / z_i` have absolute value at most `c_{ℓ(l)} / ρ < 1`, and clause (3c) fails. Nothing about the chart is used. -/
theorem Datum.Solution.IsSolution.le_c_of_lt_cap {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    {D : Datum k κ} {S : D.Solution} (hS : S.IsSolution G) {l : Fin D.m}
    (hα0 : ∀ f, PowerSeries.constantCoeff (D.α l f) = f) {ρ : ℝ≥0} (hρ : 0 < ρ)
    (h : IsNormNonincreasingAt D.field (D.α l) ρ) (hlt : S.c (S.ℓ l) < D.cap l) :
    ρ ≤ S.c (S.ℓ l) := by
  refine not_lt.1 fun hcρ => ?_
  have hN := h.adjoinTuple (hS.gauss.mono (le_adjoinTuple D.field D.a)) hα0 (hS.extension l)
    (hS.extension_fix l)
  have hv : absVal (S.u (S.ℓ l)) = S.c (S.ℓ l) := hS.gauss.absVal_eq _
  have hq1 : S.c (S.ℓ l) / ρ < 1 := (div_lt_one hρ).2 hcρ
  have hbound : ∀ e, 1 ≤ e → ∀ f ∈ S.field,
      absVal (S.u (S.ℓ l) ^ e * seriesCoeff S.field (S.α' l) e f) ≤
        S.c (S.ℓ l) / ρ * absVal f := by
    intro e he f hf
    have hNf := hN ⟨f, hf⟩ e
    rw [map_mul, map_pow, hv]
    calc S.c (S.ℓ l) ^ e * absVal (seriesCoeff S.field (S.α' l) e f)
        = (S.c (S.ℓ l) / ρ) ^ e * (absVal (seriesCoeff S.field (S.α' l) e f) * ρ ^ e) := by
          rw [div_pow, mul_comm (absVal _) (ρ ^ e), ← mul_assoc,
            div_mul_cancel₀ _ (pow_ne_zero e hρ.ne')]
      _ ≤ (S.c (S.ℓ l) / ρ) ^ e * absVal f := mul_le_mul_right hNf _
      _ ≤ S.c (S.ℓ l) / ρ * absVal f :=
        mul_le_mul_left (pow_le_of_le_one zero_le hq1.le (by omega)) _
  have hmem : ∀ f ∈ S.C.ring, f ∈ S.field := fun f hf => hS.chart.model.localRing_subset hf
  obtain ⟨e, he, ⟨f, hf, hf1⟩ | ⟨i, hi⟩⟩ := hS.visible l hlt
  · have hle := (hbound e he f (hmem f hf)).trans
      (mul_le_of_le_one_right zero_le (hS.chart.model.absVal_le_one hf))
    rw [hf1] at hle
    exact absurd hq1 (not_lt.2 hle)
  · have hz0 : absVal (S.C.z i) ≠ 0 := (Valuation.ne_zero_iff _).2 (hS.chart.z_ne_zero i)
    have hle := hbound e he _ (hmem _ (hS.chart.z_mem i))
    rw [map_div₀, div_eq_one_iff_eq hz0] at hi
    rw [hi] at hle
    exact absurd hq1 (not_lt.2 ((le_mul_iff_one_le_left (pos_iff_ne_zero.2 hz0)).1 hle))

/-- **Example 21.1.9**, Step 8 (Volume 10): a translation `α_l` that is norm-nonincreasing at `1` forces every solution to use its cap, `c_{ℓ(l)} = cap(α_l)`, since `c_{ℓ(l)} < 1`. -/
theorem Datum.Solution.IsSolution.c_eq_cap {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    {D : Datum k κ} {S : D.Solution} (hS : S.IsSolution G) {l : Fin D.m}
    (hα0 : ∀ f, PowerSeries.constantCoeff (D.α l f) = f)
    (h : IsNormNonincreasingAt D.field (D.α l) 1) : S.c (S.ℓ l) = D.cap l :=
  le_antisymm (hS.cap l) (not_lt.1 fun hlt =>
    (hS.radius_lt_one (S.ℓ l)).not_ge (hS.le_c_of_lt_cap hα0 one_pos h hlt))

/-- Worked example 20.4.6, Step 1 (Volume 10): a solution that does not use the cap of a coordinate translation `α_l` has `r(α_l) ≤ c_{ℓ(l)}`, by `le_c_of_lt_cap` at every `ρ ∈ (0, r(α_l))`. -/
theorem Datum.Solution.IsSolution.radius_le_c {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    {D : Datum k κ} {S : D.Solution} (hS : S.IsSolution G) {l : Fin D.m} {C : Chart k κ}
    {j : C.Idx} (h : IsCoordinateTranslation D.field C j (D.α l))
    (hlt : S.c (S.ℓ l) < D.cap l) : h.radius ≤ S.c (S.ℓ l) :=
  ENNReal.le_of_forall_pos_nnreal_lt fun ρ hρ hρr => ENNReal.coe_le_coe.2
    (hS.le_c_of_lt_cap h.constantCoeff_eq hρ
      ((h.isIsometricAt_iff ρ).1 (HasseSchmidtMap.isIsometricAt_of_le_radius hρ hρr.le)) hlt)

/-- **Remark 21.1.6(a)** (Volume 10) for a solution: clause (3a) gives `c_{ℓ(l)} ≤ γ r(α_l)`. -/
theorem Datum.Solution.IsSolution.c_le_mul_radius {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    {D : Datum k κ} {S : D.Solution} (hS : S.IsSolution G) {l : Fin D.m} {C : Chart k κ}
    {j : C.Idx} (hσ : IsRegularLocalChart D.field C) (h : IsCoordinateTranslation D.field C j (D.α l))
    (hγ : 0 < D.γ) : (S.c (S.ℓ l) : ENNReal) ≤ D.γ * h.radius :=
  (h.forall_lt_mul_iff hσ hγ).1 (hS.radius l)

end Cap

end Charts

end Singularity
