/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.NearLiftBound
import Singularity.Monomialization.Wild.ExchangePoint

/-!
# Points of a chart ring with prescribed coordinates

This file is the first half of part (b) of plan item SC-lift of Statement C. It gives the
general facts that turn a zero of the presentation of a regular local chart, found by the Newton
method, into a point of the chart ring.

* `Charts.absVal_aeval_sub_le_of_forall`: a polynomial over `k` is `1`-Lipschitz on `𝒪^σ`, so
  `|f(x) - f(y)| ≤ η` when `|x_i - y_i| ≤ η` for all `i`.
* `Charts.absVal_det_sub_le`: the same for the determinant of matrices with entries in `𝒪`.
* `Charts.exists_localRing_algHom`: a point `Q₀` of a subalgebra `A` with `|A| ≤ 1` and
  `|Q₀ a - a| ≤ η < 1` extends to the local ring `R_A`, with the same bound.
* `Charts.IsRegularLocalChart.exists_presentation`: the ring `R` of a regular local chart is
  the local ring of `k[ξ, θ]`, where `θ` is a root of a polynomial `G` over `k` in the variables
  `(ξ, Y)` with `|∂_Y G(ξ, θ)| = 1`, and every polynomial that vanishes at `(ξ, θ)` is a multiple
  of `G`.
* `Charts.exists_algHom_of_root`: a zero `x` of such a `G` near `(ξ, θ)` gives a point `Q'` of
  `R` with `Q'(P(ξ, θ)) = P(x)` for every polynomial `P`.

## The proofs

The Lipschitz bound is the induction `f X_i (x) - f X_i (y) = (f(x) - f(y)) x_i + f(y) (x_i - y_i)`,
and the determinant is the value of the generic determinant, a polynomial over `k`.

The extension to `R_A` is `Q(a / s) = Q₀ a / Q₀ s`, which is well defined since `|Q₀ s| = 1`
when `|s| = 1`, and the bound on `R_A` is `Charts.absVal_map_sub_le_of_mem_localRing`.

For the presentation, Lemma 13.3.3(c) (`Monomialization.IsRegularLocalChart.exists_minpoly_root`)
gives `θ ∈ R` whose minimal polynomial over `k(ξ)` has coefficients in `k[ξ]`, with
`R = R_{k[ξ, θ]}`. Lift it to a monic polynomial `g` over `k[X]` of the same degree; this is `G`.
If `P(ξ, θ) = 0`, divide `P` by `g` as polynomials in `Y`. The remainder vanishes at `θ` and has
degree less than that of the minimal polynomial, so its image over `k(ξ)` is `0`, and it is `0`
since the coordinates `ξ` are algebraically independent (Lemma 13.3.3(a)).

A zero `x` of `G` therefore defines a map `k[ξ, θ] → Ω`, `P(ξ, θ) ↦ P(x)`, and when `x` is near
`(ξ, θ)` it extends to `R`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization MvPolynomial

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section Lipschitz

variable {σ : Type*}

/-- An element of `k` has absolute value at most `1` in `Ω`. -/
theorem absVal_algebraMap_k_le_one (c : k) : absVal (algebraMap k (HahnSeries ℝ κ) c) ≤ 1 := by
  rw [show algebraMap k (HahnSeries ℝ κ) c = HahnSeries.C (algebraMap k κ c) from rfl]
  exact absVal_C_le_one _

/-- A polynomial over `k` takes values in `𝒪` on `𝒪^σ`. -/
theorem absVal_aeval_le_one_of_le {x : σ → HahnSeries ℝ κ} (hx : ∀ i, absVal (x i) ≤ 1)
    (f : MvPolynomial σ k) : absVal (aeval x f) ≤ 1 := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C]
    exact absVal_algebraMap_k_le_one c
  | add p q hp hq =>
    rw [map_add]
    exact Valuation.map_add_le _ hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X]
    exact mul_le_one' hp (hx i)

/-- A polynomial over `k` is `1`-Lipschitz on `𝒪^σ`: if `|x_i - y_i| ≤ η` for all `i`, then
`|f(x) - f(y)| ≤ η`. -/
theorem absVal_aeval_sub_le_of_forall {x y : σ → HahnSeries ℝ κ} (hx : ∀ i, absVal (x i) ≤ 1)
    (hy : ∀ i, absVal (y i) ≤ 1) {η : ℝ≥0} (hxy : ∀ i, absVal (x i - y i) ≤ η)
    (f : MvPolynomial σ k) : absVal (aeval x f - aeval y f) ≤ η := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact Valuation.map_add_le _ hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X,
      show aeval x p * x i - aeval y p * y i =
        (aeval x p - aeval y p) * x i + aeval y p * (x i - y i) by ring]
    refine Valuation.map_add_le _ ?_ ?_ <;> rw [map_mul]
    · exact (mul_le_mul' hp (hx i)).trans_eq (mul_one η)
    · exact (mul_le_mul' (absVal_aeval_le_one_of_le hy p) (hxy i)).trans_eq (one_mul η)

/-- The determinant is `1`-Lipschitz on matrices with entries in `𝒪`. -/
theorem absVal_det_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n (HahnSeries ℝ κ)} (hA : ∀ i j, absVal (A i j) ≤ 1)
    (hB : ∀ i j, absVal (B i j) ≤ 1) {η : ℝ≥0} (hAB : ∀ i j, absVal (A i j - B i j) ≤ η) :
    absVal (A.det - B.det) ≤ η := by
  have key : ∀ M : Matrix n n (HahnSeries ℝ κ),
      M.det = aeval (fun p : n × n => M p.1 p.2) (Matrix.mvPolynomialX n n κ).det := by
    intro M
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp [Matrix.mvPolynomialX_apply]
  rw [key A, key B]
  exact absVal_aeval_sub_le_of_forall (k := κ) (fun p => hA _ _) (fun p => hB _ _)
    (fun p => hAB _ _) _

end Lipschitz

section LocalExt

variable {A : Subalgebra k (HahnSeries ℝ κ)} (Q₀ : A →ₐ[k] HahnSeries ℝ κ)

/-- An element of `R_A` as a quotient `a / s` with `a, s ∈ A` and `|s| = 1`. -/
theorem exists_localRing_rep (f : localRing A) :
    ∃ p : A × A, absVal (p.2 : HahnSeries ℝ κ) = 1 ∧
      (f : HahnSeries ℝ κ) = (p.1 : HahnSeries ℝ κ) / p.2 := by
  obtain ⟨a, ha, s, hs, hs1, hf⟩ := f.2
  exact ⟨(⟨a, ha⟩, ⟨s, hs⟩), hs1, hf⟩

/-- `Q₀ a / Q₀ s` depends only on `a / s`, when `Q₀ s ≠ 0` for `|s| = 1`. -/
theorem map_div_map_eq (hQ : ∀ s : A, absVal (s : HahnSeries ℝ κ) = 1 → Q₀ s ≠ 0) {p q : A × A}
    (hp : absVal (p.2 : HahnSeries ℝ κ) = 1) (hq : absVal (q.2 : HahnSeries ℝ κ) = 1)
    (h : (p.1 : HahnSeries ℝ κ) / p.2 = (q.1 : HahnSeries ℝ κ) / q.2) :
    Q₀ p.1 / Q₀ p.2 = Q₀ q.1 / Q₀ q.2 := by
  have hp0 : (p.2 : HahnSeries ℝ κ) ≠ 0 := fun h0 => by simp [h0] at hp
  have hq0 : (q.2 : HahnSeries ℝ κ) ≠ 0 := fun h0 => by simp [h0] at hq
  have e : p.1 * q.2 = q.1 * p.2 := Subtype.ext (by
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul]
    exact (div_eq_div_iff hp0 hq0).1 h)
  rw [div_eq_div_iff (hQ _ hp) (hQ _ hq), ← map_mul, ← map_mul, e]

/-- The extension `a / s ↦ Q₀ a / Q₀ s` of `Q₀` to `R_A`, when `Q₀ s ≠ 0` for `|s| = 1`. -/
noncomputable def localRingExt (hQ : ∀ s : A, absVal (s : HahnSeries ℝ κ) = 1 → Q₀ s ≠ 0) :
    localRing A →ₐ[k] HahnSeries ℝ κ where
  toFun f := Q₀ (exists_localRing_rep f).choose.1 / Q₀ (exists_localRing_rep f).choose.2
  map_one' := by
    refine (map_div_map_eq Q₀ hQ (exists_localRing_rep 1).choose_spec.1 (q := (1, 1)) (by simp)
      ?_).trans (by simp)
    rw [← (exists_localRing_rep 1).choose_spec.2]
    simp
  map_mul' f g := by
    have hp := (exists_localRing_rep f).choose_spec
    have hq := (exists_localRing_rep g).choose_spec
    have hfg := (exists_localRing_rep (f * g)).choose_spec
    set p := (exists_localRing_rep f).choose
    set q := (exists_localRing_rep g).choose
    rw [map_div_map_eq Q₀ hQ hfg.1 (q := (p.1 * q.1, p.2 * q.2))
      (by rw [Subalgebra.coe_mul, map_mul, hp.1, hq.1, one_mul]) (by
        rw [← hfg.2, Subalgebra.coe_mul, hp.2, hq.2, Subalgebra.coe_mul, Subalgebra.coe_mul,
          div_mul_div_comm])]
    simp only [map_mul]
    exact (div_mul_div_comm _ _ _ _).symm
  map_zero' := by
    refine (map_div_map_eq Q₀ hQ (exists_localRing_rep 0).choose_spec.1 (q := (0, 1)) (by simp)
      ?_).trans (by simp)
    rw [← (exists_localRing_rep 0).choose_spec.2]
    simp
  map_add' f g := by
    have hp := (exists_localRing_rep f).choose_spec
    have hq := (exists_localRing_rep g).choose_spec
    have hfg := (exists_localRing_rep (f + g)).choose_spec
    set p := (exists_localRing_rep f).choose
    set q := (exists_localRing_rep g).choose
    have hp0 : (p.2 : HahnSeries ℝ κ) ≠ 0 := fun h0 => by simp [h0] at hp
    have hq0 : (q.2 : HahnSeries ℝ κ) ≠ 0 := fun h0 => by simp [h0] at hq
    rw [map_div_map_eq Q₀ hQ hfg.1 (q := (p.1 * q.2 + p.2 * q.1, p.2 * q.2))
      (by rw [Subalgebra.coe_mul, map_mul, hp.1, hq.1, one_mul]) (by
        rw [← hfg.2, Subalgebra.coe_add, hp.2, hq.2, div_add_div _ _ hp0 hq0]
        simp only [Subalgebra.coe_add, Subalgebra.coe_mul])]
    simp only [map_add, map_mul]
    rw [div_add_div _ _ (hQ _ hp.1) (hQ _ hq.1)]
  commutes' c := by
    refine (map_div_map_eq Q₀ hQ (exists_localRing_rep _).choose_spec.1
      (q := (algebraMap k A c, 1)) (by simp) ?_).trans (by simp)
    rw [← (exists_localRing_rep _).choose_spec.2]
    simp

theorem localRingExt_apply (hQ : ∀ s : A, absVal (s : HahnSeries ℝ κ) = 1 → Q₀ s ≠ 0)
    (f : localRing A) {p : A × A} (hp : absVal (p.2 : HahnSeries ℝ κ) = 1)
    (hf : (f : HahnSeries ℝ κ) = (p.1 : HahnSeries ℝ κ) / p.2) :
    localRingExt Q₀ hQ f = Q₀ p.1 / Q₀ p.2 :=
  map_div_map_eq Q₀ hQ (exists_localRing_rep f).choose_spec.1 hp
    ((exists_localRing_rep f).choose_spec.2.symm.trans hf)

/-- **Extension to the local ring.** Let `|A| ≤ 1` and `Q₀ : A →ₐ[k] Ω` with `|Q₀ a - a| ≤ η` on
`A` for some `η < 1`. Then `Q₀` extends to `Q : R_A →ₐ[k] Ω` with `|Q f - f| ≤ η` on `R_A`. -/
theorem exists_localRing_algHom (hA : ∀ a ∈ A, absVal a ≤ 1) {η : ℝ≥0} (hη : η < 1)
    (hQ₀ : ∀ a : A, absVal (Q₀ a - (a : HahnSeries ℝ κ)) ≤ η) :
    ∃ Q : localRing A →ₐ[k] HahnSeries ℝ κ,
      (∀ a : A, Q ⟨a, mem_localRing_of_mem a.2⟩ = Q₀ a) ∧
        ∀ f : localRing A, absVal (Q f - (f : HahnSeries ℝ κ)) ≤ η := by
  have hQ : ∀ s : A, absVal (s : HahnSeries ℝ κ) = 1 → Q₀ s ≠ 0 := by
    intro s hs h
    have := hQ₀ s
    rw [h, zero_sub, Valuation.map_neg, hs] at this
    exact absurd hη (not_lt.2 this)
  have hval : ∀ a : A, localRingExt Q₀ hQ ⟨a, mem_localRing_of_mem a.2⟩ = Q₀ a := by
    intro a
    rw [localRingExt_apply Q₀ hQ _ (p := (a, 1)) (by simp) (by simp), map_one, div_one]
  refine ⟨localRingExt Q₀ hQ, hval, fun f => ?_⟩
  have hR : ∀ f ∈ localRing A, absVal f ≤ 1 := fun f hf => absVal_le_one_of_mem_localRing hA hf
  have hT : A ≤ nearSubalgebra (localRingExt Q₀ hQ) hR η hη.le := fun a ha =>
    ⟨mem_localRing_of_mem ha, by
      rw [show (⟨a, mem_localRing_of_mem ha⟩ : localRing A) =
        ⟨(⟨a, ha⟩ : A), mem_localRing_of_mem ha⟩ from rfl, hval]
      exact hQ₀ ⟨a, ha⟩⟩
  exact absVal_map_sub_le_of_mem_localRing _ hR hη hT f f.2

end LocalExt

section Root

variable {σ : Type*}

/-- **A point from a zero.** Let `pt, x ∈ 𝒪^σ` and `G` a polynomial over `k` such that every
polynomial that vanishes at `pt` is a multiple of `G`. If `G(x) = 0` and `|x_i - pt_i| ≤ η < 1`,
then `P(pt) ↦ P(x)` is a point `Q` of the local ring of `k[pt]` with `|Q f - f| ≤ η`. -/
theorem exists_algHom_of_root {pt x : σ → HahnSeries ℝ κ} {G : MvPolynomial σ k}
    (hpt : ∀ i, absVal (pt i) ≤ 1) (hker : ∀ P, aeval pt P = 0 → G ∣ P)
    (hx : ∀ i, absVal (x i) ≤ 1) (hG : aeval x G = 0) {η : ℝ≥0} (hη : η < 1)
    (hxη : ∀ i, absVal (x i - pt i) ≤ η) :
    ∃ Q : localRing (aeval (R := k) pt).range →ₐ[k] HahnSeries ℝ κ,
      (∀ (P : MvPolynomial σ k) (h : aeval pt P ∈ localRing (aeval (R := k) pt).range), Q ⟨aeval pt P, h⟩ = aeval x P) ∧
        ∀ f, absVal (Q f - (f : HahnSeries ℝ κ)) ≤ η := by
  set T := (aeval (R := k) pt).range
  let ψ : (MvPolynomial σ k ⧸ RingHom.ker (aeval (R := k) pt)) →ₐ[k] HahnSeries ℝ κ :=
    Ideal.Quotient.liftₐ _ (aeval x) fun P hP => by
      obtain ⟨H, rfl⟩ := hker P hP
      rw [map_mul, hG, zero_mul]
  let Q₀ : T →ₐ[k] HahnSeries ℝ κ :=
    ψ.comp (Ideal.quotientKerEquivRange (aeval (R := k) pt)).symm.toAlgHom
  have hQ₀ : ∀ P, Q₀ ⟨aeval pt P, AlgHom.mem_range_self _ P⟩ = aeval x P := by
    intro P
    have h : (Ideal.quotientKerEquivRange (aeval (R := k) pt)).symm
        ⟨aeval pt P, AlgHom.mem_range_self _ P⟩ = Ideal.Quotient.mk _ P := by
      rw [AlgEquiv.symm_apply_eq]
      rfl
    change ψ ((Ideal.quotientKerEquivRange (aeval (R := k) pt)).symm _) = _
    rw [h]
    rfl
  have hT : ∀ a ∈ T, absVal a ≤ 1 := by
    rintro _ ⟨P, rfl⟩
    exact absVal_aeval_le_one_of_le hpt P
  have hb : ∀ a : T, absVal (Q₀ a - (a : HahnSeries ℝ κ)) ≤ η := by
    rintro ⟨_, P, rfl⟩
    rw [show (⟨_, P, rfl⟩ : T) = ⟨aeval pt P, AlgHom.mem_range_self _ P⟩ from rfl, hQ₀]
    exact absVal_aeval_sub_le_of_forall hx hpt hxη P
  obtain ⟨Q, hQ, hQb⟩ := exists_localRing_algHom Q₀ hT hη hb
  exact ⟨Q, fun P h => hQ ⟨aeval pt P, AlgHom.mem_range_self _ P⟩ |>.trans (hQ₀ P), hQb⟩

/-- `polyOption` inverts `MvPolynomial.optionEquivLeft`. -/
theorem polyOption_optionEquivLeft {ι : Type*} (P : MvPolynomial (Option ι) k) :
    polyOption (optionEquivLeft k ι P) = P := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    rw [optionEquivLeft_C, polyOption, Polynomial.eval₂_C]
    simp
  | add p q hp hq =>
    rw [map_add, polyOption, Polynomial.eval₂_add, ← polyOption, ← polyOption, hp, hq]
  | mul_X p o hp =>
    rw [map_mul, polyOption, Polynomial.eval₂_mul, ← polyOption, hp]
    cases o <;> simp

end Root

namespace IsRegularLocalChart

variable {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

/-- **The presentation of a regular local chart.** The ring `R` of a regular local chart is the
local ring of `k[ξ, θ]` for some `θ ∈ R` that is a root of a polynomial `G` over `k` in the
variables `(ξ, Y)` with `|∂_Y G(ξ, θ)| = 1`, and every polynomial over `k` that vanishes at
`(ξ, θ)` is a multiple of `G` (Lemma 13.3.3). -/
theorem exists_presentation (hC : IsRegularLocalChart L C) :
    ∃ θ ∈ C.ring, ∃ G : MvPolynomial (Option C.Idx) k,
      C.ring = localRing (aeval (R := k) (etalePoint C θ)).range ∧
        aeval (etalePoint C θ) G = 0 ∧
        absVal (aeval (etalePoint C θ) (pderiv none G)) = 1 ∧
        ∀ P, aeval (etalePoint C θ) P = 0 → G ∣ P := by
  obtain ⟨θ, hθR, hcoeff, hder, hReq⟩ :=
    Monomialization.IsRegularLocalChart.exists_minpoly_root hC
  set F := IntermediateField.adjoin k (Set.range C.coord)
  have hint : IsIntegral F θ := by
    by_contra h
    rw [minpoly.eq_zero h, Polynomial.derivative_zero, map_zero, map_zero] at hder
    exact zero_ne_one hder
  set p := minpoly F θ with hp
  let φ : MvPolynomial C.Idx k →ₐ[k] F :=
    aeval fun m => (⟨C.coord m, IntermediateField.subset_adjoin k _ ⟨m, rfl⟩⟩ : F)
  have hφ' : (IsScalarTower.toAlgHom k F (HahnSeries ℝ κ)).comp φ = aeval C.coord :=
    MvPolynomial.algHom_ext fun m => by simp [φ]
  have hφ : ∀ q, algebraMap F (HahnSeries ℝ κ) (φ q) = aeval C.coord q :=
    fun q => DFunLike.congr_fun hφ' q
  have hinj : Function.Injective φ := fun a b h =>
    (algebraicIndependent_iff_injective_aeval.1
      (Monomialization.IsRegularLocalChart.algebraicIndependent_coord hC))
      (by rw [← hφ, ← hφ, h])
  have hlifts : p ∈ Polynomial.lifts φ.toRingHom := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    have hi := hcoeff i
    rw [Algebra.adjoin_range_eq_range_aeval] at hi
    obtain ⟨q, hq⟩ := (AlgHom.mem_range _).1 hi
    refine ⟨q, (algebraMap F (HahnSeries ℝ κ)).injective ?_⟩
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hφ, hq]
    rfl
  obtain ⟨g, hgmap, hgdeg, hgmonic⟩ :=
    Polynomial.lifts_and_degree_eq_and_monic hlifts (minpoly.monic hint)
  set x := etalePoint C θ with hx
  have hxs : x ∘ some = C.coord := rfl
  have hxn : x none = θ := rfl
  -- the value of `polyOption q` at `(ξ, θ)` is the value at `θ` of `q` over `k(ξ)`
  have hval : ∀ q : Polynomial (MvPolynomial C.Idx k),
      aeval x (polyOption q) = Polynomial.aeval θ (q.map φ.toRingHom) := by
    intro q
    rw [aeval_polyOption, hxs, hxn, Polynomial.aeval_def, Polynomial.eval₂_map,
      Polynomial.eval_map]
    congr 1
    exact RingHom.ext fun r => (hφ r).symm
  have hA : Algebra.adjoin k (insert θ (Set.range C.coord)) = (aeval (R := k) x).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval k x]
    exact congrArg (Algebra.adjoin k) (Option.range_elim θ C.coord).symm
  refine ⟨θ, hθR, polyOption g, hA ▸ hReq, ?_, ?_, fun P hP => ?_⟩
  · rw [hval, hgmap]
    exact minpoly.aeval F θ
  · rw [pderiv_none_polyOption, hval, ← Polynomial.derivative_map, hgmap]
    exact hder
  · -- divide by `g` as polynomials in `Y`
    set P' := optionEquivLeft k C.Idx P
    have hdiv := Polynomial.modByMonic_add_div P' g
    set r := P' %ₘ g
    have hr0 : r.map φ.toRingHom = 0 := by
      by_contra hne
      have h1 : Polynomial.aeval θ (r.map φ.toRingHom) = 0 := by
        have hP0 : Polynomial.aeval θ (P'.map φ.toRingHom) = 0 := by
          rw [← hval, polyOption_optionEquivLeft, hP]
        rw [← hdiv, Polynomial.map_add, Polynomial.map_mul, hgmap, map_add, map_mul,
          minpoly.aeval, zero_mul, add_zero] at hP0
        exact hP0
      have h2 := minpoly.degree_le_of_ne_zero F θ hne h1
      have h3 : r.degree < p.degree := by
        rw [← hgdeg]
        exact Polynomial.degree_modByMonic_lt _ hgmonic
      exact absurd ((h2.trans (Polynomial.degree_map_le)).trans_lt h3) (lt_irrefl _)
    have hr : r = 0 := by
      rw [← Polynomial.map_zero φ.toRingHom] at hr0
      exact Polynomial.map_injective _ hinj hr0
    have hP' : P' = g * (P' /ₘ g) := by
      rw [hr, zero_add] at hdiv
      exact hdiv.symm
    refine ⟨polyOption (P' /ₘ g), ?_⟩
    calc P = polyOption P' := (polyOption_optionEquivLeft P).symm
      _ = polyOption (g * (P' /ₘ g)) := by rw [← hP']
      _ = polyOption g * polyOption (P' /ₘ g) := by
        unfold polyOption
        exact Polynomial.eval₂_mul _ _

end IsRegularLocalChart

end Singularity.Charts
