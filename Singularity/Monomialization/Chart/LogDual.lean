/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Translation
import Singularity.Monomialization.Chart.Differentials

/-!
# Log-dual derivations

Lemma 13.3.6 of Volume 10 of the handbook. Let `C = (R; x; y; W)` be a regular local chart of `L`,
with coordinates `z = (x, y, W)`, and put `ν_j = x_j` for a monomial coordinate and `ν_j = 1`
otherwise (`Chart.normalizer`). There are unique `k`-derivations `d_1, …, d_n` of `L` with
`d_j(z_i) = δ_ij ν_i`. They map `R` into `R`, `d_j(x^a) = a_j x^a` for a monomial coordinate and
`d_j(x^a) = 0` otherwise, so `d_j(x^a R) ⊆ x^a R`, and every `k`-derivation `∂` of `L` into an
`L`-vector space is `∂ = ∑_j ν_j⁻¹ ∂(z_j) d_j`.

The proof follows the book. By Lemma 13.3.3(a) `z` is a separating transcendence basis of `L`, so
the partial derivatives `∂_j = ∂/∂z_j` of `L` exist (Lemma 17.1.2), and `d_j = ν_j ∂_j`.
Since `Ω_{R/k}` is free on `dz`, the coordinate functional of `dz_j` is a derivation of `R` into
`R`, and it agrees with `∂_j` on `R`; so `d_j` maps `R` into `R`.

## Main definitions

* `IsRegularLocalChart.coordIn`, `IsRegularLocalChart.normalizerIn`: the coordinates `z_m` and
  the normalizers `ν_m`, as elements of `L`.
* `IsRegularLocalChart.partialCoord`: the partial derivative `∂/∂z_j` of `L`.
* `IsRegularLocalChart.logDual`: the log-dual derivation `d_j = ν_j ∂/∂z_j`.

## Main results

* `IsRegularLocalChart.logDual_coord`, `IsRegularLocalChart.eq_logDual`: `d_j(z_i) = δ_ij ν_i`,
  and `d_j` is the only derivation with these values.
* `IsRegularLocalChart.partialCoord_mem`, `IsRegularLocalChart.logDual_mem`: `∂/∂z_j` and `d_j`
  map `R` into `R`.
* `IsRegularLocalChart.logDual_monomial`: `d_j(x^a) = a_j x^a`, and `0` for `j` not monomial.
* `IsRegularLocalChart.exists_logDual_monomial_mul`: `d_j(x^a R) ⊆ x^a R`.
* `IsRegularLocalChart.derivation_eq_sum_logDual`: `∂ = ∑_j ν_j⁻¹ ∂(z_j) d_j`.
* `IsRegularLocalChart.logDual_eq_neg_div`: `d_j(θ) = -ν_j (∂_{z_j} G)(θ) / G'(θ)` for the minimal
  polynomial `G` of `θ` over `k(z)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Monomialization

open Charts KaehlerDifferential

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

namespace IsRegularLocalChart

variable {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
  (hC : IsRegularLocalChart L C)

/-- The coordinate `z_m` of a regular local chart of `L`, as an element of `L`. -/
def coordIn (m : C.Idx) : L :=
  ⟨C.coord m, hC.model.localRing_subset (coord_mem hC m)⟩

/-- The normalizer `ν_m` of a regular local chart of `L` (`ν_m = x_m` for a monomial coordinate
and `ν_m = 1` otherwise), as an element of `L`. -/
noncomputable def normalizerIn (m : C.Idx) : L :=
  ⟨C.normalizer m, hC.normalizer_mem m⟩

include hC

theorem coe_coordIn (m : C.Idx) : (coordIn hC m : HahnSeries ℝ κ) = C.coord m := rfl

theorem coe_normalizerIn (m : C.Idx) : (normalizerIn hC m : HahnSeries ℝ κ) = C.normalizer m :=
  rfl

theorem ofAmbient_coord (m : C.Idx) : ofAmbient L (C.coord m) = coordIn hC m :=
  ofAmbient_of_mem _

theorem ofAmbient_normalizer (m : C.Idx) : ofAmbient L (C.normalizer m) = normalizerIn hC m :=
  ofAmbient_of_mem _

theorem normalizer_mem_ring (m : C.Idx) : C.normalizer m ∈ C.ring := by
  rcases m with i | m
  exacts [hC.z_mem i, one_mem _]

theorem normalizerIn_ne_zero (m : C.Idx) : normalizerIn hC m ≠ 0 := fun h =>
  (hC.absVal_normalizer_pos m).ne' (by
    rw [← coe_normalizerIn hC, h, IntermediateField.coe_zero, map_zero])

/-- `L` is separable over `k(z)`, in the form used by the partial derivatives. -/
theorem isSeparable_adjoin_coordIn :
    Algebra.IsSeparable (IntermediateField.adjoin k (Set.range (coordIn hC))) L :=
  isSeparable_adjoin_coord hC

/-- **Lemma 13.3.6**, the partial derivative `∂/∂z_j` of `L` (Lemma 17.1.2), which exists since
`z` is a separating transcendence basis of `L` (Lemma 13.3.3(a)). -/
noncomputable def partialCoord [DecidableEq C.Idx] (j : C.Idx) : Derivation k L L :=
  have := isSeparable_adjoin_coordIn hC
  (exists_partialDerivative (t := coordIn hC) (isTranscendenceBasis_coord hC).1 j).choose

theorem partialCoord_coordIn [DecidableEq C.Idx] (i j : C.Idx) :
    partialCoord hC j (coordIn hC i) = if i = j then 1 else 0 :=
  have := isSeparable_adjoin_coordIn hC
  (exists_partialDerivative (t := coordIn hC) (isTranscendenceBasis_coord hC).1 j).choose_spec i

/-- **Lemma 13.3.6**, the log-dual derivation `d_j = ν_j ∂/∂z_j` of a regular local chart. -/
noncomputable def logDual [DecidableEq C.Idx] (j : C.Idx) : Derivation k L L :=
  normalizerIn hC j • partialCoord hC j

theorem logDual_apply [DecidableEq C.Idx] (j : C.Idx) (f : L) :
    logDual hC j f = normalizerIn hC j * partialCoord hC j f :=
  rfl

/-- **Lemma 13.3.6**: `d_j(z_i) = δ_ij ν_i`. -/
theorem logDual_coord [DecidableEq C.Idx] (i j : C.Idx) :
    logDual hC j (coordIn hC i) = if i = j then normalizerIn hC i else 0 := by
  rw [logDual_apply, partialCoord_coordIn]
  split_ifs with h
  · rw [h, mul_one]
  · rw [mul_zero]

/-- A derivation of `L` into an `L`-vector space that vanishes on the coordinates of a regular
local chart is `0`. -/
theorem derivation_eq_zero_of_map_coordIn {M : Type*} [AddCommGroup M] [Module L M] [Module k M]
    [IsScalarTower k L M] (δ : Derivation k L M) (h : ∀ i, δ (coordIn hC i) = 0) : δ = 0 := by
  have := isSeparable_adjoin_coordIn hC
  ext f
  rw [Derivation.zero_apply, ← Module.forall_dual_apply_eq_zero_iff L (δ f)]
  intro φ
  have h0 := derivation_eq_zero_of_map_eq_zero (t := coordIn hC) (φ.compDer δ) fun i => by
    show φ (δ (coordIn hC i)) = 0
    rw [h i, map_zero]
  have := DFunLike.congr_fun h0 f
  rw [Derivation.zero_apply] at this
  exact this

/-- **Lemma 13.3.6**, uniqueness: `d_j` is the only derivation of `L` with `d_j(z_i) = δ_ij ν_i`. -/
theorem eq_logDual [DecidableEq C.Idx] (j : C.Idx) (d : Derivation k L L)
    (hd : ∀ i, d (coordIn hC i) = if i = j then normalizerIn hC i else 0) :
    d = logDual hC j :=
  sub_eq_zero.1 (derivation_eq_zero_of_map_coordIn hC _ fun i => by
    rw [Derivation.sub_apply, hd, logDual_coord, sub_self])

/-- **Lemma 13.3.6**: every `k`-derivation `∂` of `L` into an `L`-vector space `M` is
`∂ = ∑_j ν_j⁻¹ ∂(z_j) d_j`. -/
theorem derivation_eq_sum_logDual [DecidableEq C.Idx] {M : Type*} [AddCommGroup M] [Module L M]
    [Module k M] [IsScalarTower k L M] (δ : Derivation k L M) (f : L) :
    δ f = ∑ j, ((normalizerIn hC j)⁻¹ * logDual hC j f) • δ (coordIn hC j) := by
  let g : C.Idx → Derivation k L M := fun j =>
    (LinearMap.toSpanSingleton L M ((normalizerIn hC j)⁻¹ • δ (coordIn hC j))).compDer
      (logDual hC j)
  have hsum : ∀ x, (∑ j, g j) x =
      ∑ j, ((normalizerIn hC j)⁻¹ * logDual hC j x) • δ (coordIn hC j) := by
    intro x
    rw [show (∑ j, g j) x = ∑ j, g j x from
      (congrFun (map_sum Derivation.coeFnAddMonoidHom g Finset.univ) x).trans
        (Finset.sum_apply _ _ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    show logDual hC j x • ((normalizerIn hC j)⁻¹ • δ (coordIn hC j)) = _
    rw [smul_smul, mul_comm]
  have hE : δ - ∑ j, g j = 0 := derivation_eq_zero_of_map_coordIn hC _ fun i => by
    rw [Derivation.sub_apply, hsum]
    simp only [logDual_coord, mul_ite, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte,
      inv_mul_cancel₀ (normalizerIn_ne_zero hC i), one_smul, sub_self]
  have := DFunLike.congr_fun hE f
  rw [Derivation.sub_apply, hsum, Derivation.zero_apply, sub_eq_zero] at this
  exact this

/-- **Lemma 13.3.6**: `∂/∂z_j` maps the ring `R` of the chart into `R`. The coordinate
functional of `dz_j` in the basis `dz` of `Ω_{R/k}` is a derivation of `R` into `R` which agrees
with `∂/∂z_j` on the coordinates, hence on `R`. -/
theorem partialCoord_mem [DecidableEq C.Idx] (j : C.Idx) {f : L}
    (hf : (f : HahnSeries ℝ κ) ∈ C.ring) : (partialCoord hC j f : HahnSeries ℝ κ) ∈ C.ring := by
  have hsub : ∀ f : C.ring, (f : HahnSeries ℝ κ) ∈ L := fun f => hC.model.localRing_subset f.2
  let i : C.ring →+* L :=
    { toFun := fun f => ⟨f, hsub f⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let : Algebra C.ring L := i.toAlgebra
  have : IsScalarTower k C.ring L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  -- the derivation `∂_j` of `R` into `R`
  let δR : Derivation k C.ring C.ring := ((basisD hC).coord j).compDer (D k C.ring)
  let A : Derivation k C.ring L := (Algebra.linearMap C.ring L).compDer δR
  let B : Derivation k C.ring L := (partialCoord hC j).compAlgebraMap C.ring
  have hAB : A.liftKaehlerDifferential = B.liftKaehlerDifferential := by
    refine (basisD hC).ext fun m => ?_
    rw [basisD_apply, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D]
    show algebraMap C.ring L ((basisD hC).coord j (D k C.ring _)) =
      partialCoord hC j (coordIn hC m)
    rw [← basisD_apply hC, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, partialCoord_coordIn]
    split_ifs <;> simp_all
  have h : A ⟨f, hf⟩ = B ⟨f, hf⟩ := by
    rw [← Derivation.liftKaehlerDifferential_comp_D A, hAB,
      Derivation.liftKaehlerDifferential_comp_D]
  have h' : partialCoord hC j f = algebraMap C.ring L (δR ⟨f, hf⟩) := h.symm
  rw [h']
  exact (δR ⟨f, hf⟩).2

/-- **Lemma 13.3.6**: `d_j = ν_j ∂/∂z_j` maps the ring `R` of the chart into `R`, since `∂/∂z_j`
does and `ν_j ∈ R`. -/
theorem logDual_mem [DecidableEq C.Idx] (j : C.Idx) {f : L}
    (hf : (f : HahnSeries ℝ κ) ∈ C.ring) : (logDual hC j f : HahnSeries ℝ κ) ∈ C.ring := by
  rw [logDual_apply, IntermediateField.coe_mul]
  exact mul_mem (normalizer_mem_ring hC j) (partialCoord_mem hC j hf)

/-- The monomial coordinate `x_i` of a regular local chart, as an element of `L`. -/
theorem coordIn_inl (i : Fin C.r) : (coordIn hC (.inl i) : HahnSeries ℝ κ) = C.z i := rfl

/-- **Lemma 13.3.6**: `d_j(x^a) = a_j x^a` for a monomial coordinate `x_j`, and `d_j(x^a) = 0` for
the other coordinates. -/
theorem logDual_monomial [DecidableEq C.Idx] (j : C.Idx) (a : Fin C.r → ℕ) :
    logDual hC j (∏ i, coordIn hC (.inl i) ^ a i) =
      Sum.elim (fun i => (a i : L)) (fun _ => 0) j * ∏ i, coordIn hC (.inl i) ^ a i := by
  classical
  -- `d_j(x_i^n) = [j = i] n x_i^n`
  have hpow : ∀ (i : Fin C.r) (n : ℕ), logDual hC j (coordIn hC (.inl i) ^ n) =
      (if (.inl i : C.Idx) = j then (n : L) else 0) * coordIn hC (.inl i) ^ n := by
    intro i n
    rw [Derivation.leibniz_pow, logDual_coord]
    rcases n with _ | n
    · simp
    split_ifs with h
    · rw [nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel,
        show normalizerIn hC (.inl i) = coordIn hC (.inl i) from rfl]
      push_cast
      ring
    · simp
  have key : ∀ s : Finset (Fin C.r), logDual hC j (∏ i ∈ s, coordIn hC (.inl i) ^ a i) =
      (∑ i ∈ s, if (.inl i : C.Idx) = j then (a i : L) else 0) *
        ∏ i ∈ s, coordIn hC (.inl i) ^ a i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert b s hb ih =>
      rw [Finset.prod_insert hb, Derivation.leibniz, ih, hpow, Finset.sum_insert hb,
        smul_eq_mul, smul_eq_mul]
      ring
  rw [key]
  congr 1
  rcases j with j | j
  · simp [Finset.sum_ite_eq']
  · simp

/-- **Lemma 13.3.6**: `d_j(x^a R) ⊆ x^a R`: `d_j(x^a g) = x^a (a_j g + d_j g)` with
`a_j g + d_j g ∈ R` for `g ∈ R`. -/
theorem exists_logDual_monomial_mul [DecidableEq C.Idx] (j : C.Idx) (a : Fin C.r → ℕ) {g : L}
    (hg : (g : HahnSeries ℝ κ) ∈ C.ring) :
    ∃ h : L, (h : HahnSeries ℝ κ) ∈ C.ring ∧
      logDual hC j ((∏ i, coordIn hC (.inl i) ^ a i) * g) =
        (∏ i, coordIn hC (.inl i) ^ a i) * h := by
  refine ⟨Sum.elim (fun i => (a i : L)) (fun _ => 0) j * g + logDual hC j g, ?_, ?_⟩
  · rw [IntermediateField.coe_add, IntermediateField.coe_mul]
    refine add_mem (mul_mem ?_ hg) (logDual_mem hC j hg)
    rcases j with j | j
    · show ((a j : L) : HahnSeries ℝ κ) ∈ C.ring
      rw [show ((a j : L) : HahnSeries ℝ κ) = (a j : HahnSeries ℝ κ) from map_natCast L.val (a j)]
      exact natCast_mem _ _
    · show ((0 : L) : HahnSeries ℝ κ) ∈ C.ring
      rw [IntermediateField.coe_zero]
      exact zero_mem _
  · rw [Derivation.leibniz, logDual_monomial, smul_eq_mul, smul_eq_mul]
    ring

omit hC in
/-- A derivation `D` of `L` applied to the value `p(x)` of a polynomial over `L`:
`D(p(x)) = (D p)(x) + p'(x) D(x)`, where `D p = ∑_n D(p_n) X^n` applies `D` to the coefficients. -/
theorem derivation_eval (D : Derivation k L L) (p : Polynomial L) (x : L) :
    D (p.eval x) = p.sum (fun n a => D a * x ^ n) + (Polynomial.derivative p).eval x * D x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval_add, map_add, hp, hq, Polynomial.sum_add_index _ _ _ (by simp)
      (fun n a b => by rw [map_add, add_mul]), Polynomial.derivative_add, Polynomial.eval_add]
    ring
  | monomial n a =>
    rw [Polynomial.eval_monomial, Derivation.leibniz, Derivation.leibniz_pow,
      Polynomial.sum_monomial_index _ _ (by simp), Polynomial.derivative_monomial,
      Polynomial.eval_monomial]
    simp only [smul_eq_mul, nsmul_eq_mul]
    ring

/-- **Lemma 13.3.6**, the value of `d_j` at an element `θ` of `L`. Let `G` be the minimal
polynomial of `θ` over `k(z)` and `∂_{z_j} G` the polynomial obtained by applying `∂/∂z_j` to its
coefficients. Then `d_j(θ) = -ν_j (∂_{z_j} G)(θ) / G'(θ)`. Applying `∂/∂z_j` to `G(θ) = 0` gives
`(∂_{z_j} G)(θ) + G'(θ) ∂_j(θ) = 0`, and `G'(θ) ≠ 0` since `L` is separable over `k(z)`. For the
`θ` of Lemma 13.3.3(c) (`IsRegularLocalChart.exists_minpoly_root`), `G` has its coefficients in
`k[z]`, where `∂/∂z_j` is the partial derivative of polynomials. -/
theorem logDual_eq_neg_div [DecidableEq C.Idx] (j : C.Idx) (θ : L) :
    logDual hC j θ = -(normalizerIn hC j *
      ((minpoly (IntermediateField.adjoin k (Set.range (coordIn hC))) θ).map
        (algebraMap (IntermediateField.adjoin k (Set.range (coordIn hC))) L)).sum
          (fun n a => partialCoord hC j a * θ ^ n)) /
      Polynomial.aeval θ (Polynomial.derivative
        (minpoly (IntermediateField.adjoin k (Set.range (coordIn hC))) θ)) := by
  set F := IntermediateField.adjoin k (Set.range (coordIn hC))
  have := isSeparable_adjoin_coordIn hC
  set G := (minpoly F θ).map (algebraMap F L)
  have hG : Polynomial.aeval θ (Polynomial.derivative (minpoly F θ)) =
      (Polynomial.derivative G).eval θ := by
    rw [Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
  have h0 : Polynomial.aeval θ (Polynomial.derivative (minpoly F θ)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable F θ).aeval_derivative_ne_zero (minpoly.aeval F θ)
  have h := derivation_eval (partialCoord hC j) G θ
  rw [Polynomial.eval_map_algebraMap, minpoly.aeval, map_zero, ← hG] at h
  rw [logDual_apply, eq_div_iff h0]
  linear_combination -(normalizerIn hC j) * h

end IsRegularLocalChart

end Singularity.Monomialization
