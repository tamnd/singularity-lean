/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Polydisc.SmoothZeroFinite
import Singularity.Flows.Proof.Polydisc.SmoothZeroSeparable
import Singularity.Flows.Proof.Tate.NewtonApprox

/-!
# Common zeros of a smooth system of restricted series

For the proof of Statement F (issue #1434). Let `E` and `P` be complete ultrametric normed fields,
with `P` a normed `E`-algebra, and let `f = (f_1, ..., f_j)` be restricted series over `E` in `j`
variables. Suppose that the Jacobian determinant of `f`, read over `P`, has norm at least `c > 0` on
the closed unit polydisc of `P`. Then the common zeros of `f` in that polydisc form a finite set,
and every coordinate of such a zero is separable over `E`.

## Main results

* `Singularity.Tate.NewtonBounds.comap`: Newton bounds descend along an isometric embedding.
* `Singularity.Tate.exists_zero_mem_of_finiteDimensional`: Newton's method inside a finite
  extension of `E` in `P`, when the norm of `E` is not trivial.
* `Singularity.Tate.finite_and_isSeparable_of_le_det`: the zeros are finitely many and separable.

## Proof

Let `M ≥ 1` bound the coefficients of `f` and put `L = M^j / c`. Choose `ε ≤ 1` with `L ε ≤ 1/4`
and `M L² ε ≤ 1/4`, and polynomials `g_i` whose coefficients are within `ε` of those of `f_i`. Then
`g` has the same Newton bounds as `f`. Two zeros of `f` within `L ε` of each other coincide. A zero
`a` of `f` has `‖g(a)‖ ≤ ε`, so Newton's method gives a zero `a'` of `g` within `L ε` of `a`, and
`a'` is a smooth zero of the polynomial system `g`. Sending `a` to `a'` is injective, and the smooth
zeros of `g` are finitely many, so the zeros of `f` are finitely many.

By the Jacobian criterion the field `E(a')` is finite and separable over `E`. If some element of
`E` has norm neither `0` nor `1`, then `E(a')` is closed in `P`, hence complete, and Newton's method
for `f` inside `E(a')` starting from `a'` gives a zero of `f` within `L ε` of `a`. It equals `a`, so
the coordinates of `a` lie in `E(a')`. Otherwise every nonzero element of `E` has norm `1`, the
coefficients of `f - g` vanish, and `a` is itself a smooth zero of `g`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries

noncomputable section

namespace Singularity.Tate

open Polydisc

variable {j : ℕ}

section Poly

/-- Mapping the coefficients of a polynomial commutes with viewing it as a power series. -/
theorem map_coe_mvPolynomial {R S : Type*} [CommRing R] [CommRing S] (ψ : R →+* S)
    (p : MvPolynomial (Fin j) R) :
    map ψ (p : MvPowerSeries (Fin j) R) = (MvPolynomial.map ψ p : MvPowerSeries (Fin j) S) := by
  ext u
  rw [coeff_map, MvPolynomial.coeff_coe, MvPolynomial.coeff_coe, MvPolynomial.coeff_map]

variable {E P : Type*} [NormedField E] [NormedField P] [Algebra E P]

/-- The values of a family of polynomials over `E`, read over `P`, are given by `aeval`. -/
theorem valuesAt_map_coe (g : Fin j → MvPolynomial (Fin j) E) (a : Fin j → P) (i : Fin j) :
    valuesAt (fun i => map (algebraMap E P) (g i : MvPowerSeries (Fin j) E)) a i =
      MvPolynomial.aeval a (g i) := by
  show eval a (map (algebraMap E P) (g i : MvPowerSeries (Fin j) E)) = _
  rw [map_coe_mvPolynomial, eval_coe, MvPolynomial.eval_map, MvPolynomial.aeval_def]

/-- The Jacobian matrix of a family of polynomials over `E`, read over `P`, is given by `aeval` of
the polynomial partial derivatives. -/
theorem jacobianAt_map_coe (g : Fin j → MvPolynomial (Fin j) E) (a : Fin j → P) :
    jacobianAt (fun i => map (algebraMap E P) (g i : MvPowerSeries (Fin j) E)) a =
      Matrix.of fun i m => MvPolynomial.aeval a (MvPolynomial.pderiv m (g i)) := by
  ext i m
  show eval a (pderiv m (map (algebraMap E P) (g i : MvPowerSeries (Fin j) E))) = _
  rw [pderiv_map, pderiv_coe, map_coe_mvPolynomial, eval_coe, MvPolynomial.eval_map,
    Matrix.of_apply, MvPolynomial.aeval_def]

end Poly

/-- **Descent of the Newton bounds.** If the family `F` mapped along a norm preserving ring
homomorphism `φ` satisfies the Newton bounds, so does `F`. -/
theorem NewtonBounds.comap {K L : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedField L] [IsUltrametricDist L] [CompleteSpace L] (φ : K →+* L)
    (hφ : ∀ x, ‖φ x‖ = ‖x‖) {F : Fin j → MvPowerSeries (Fin j) K} {M c : ℝ}
    (hN : NewtonBounds (fun i => map φ (F i)) M c) : NewtonBounds F M c := by
  have hF : ∀ i, IsRestrictedSeries (F i) := fun i => isRestrictedSeries_iff.2 fun δ hδ => by
    simpa only [norm_coeff_map φ hφ] using isRestrictedSeries_iff.1 (hN.restricted i) δ hδ
  refine ⟨hF, fun i u => ?_, hN.one_le, hN.pos, fun a ha => ?_⟩
  · rw [← norm_coeff_map φ hφ]
    exact hN.coeff_le i u
  · have h := hN.le_det (fun k => φ (a k)) fun k => (hφ (a k)).trans_le (ha k)
    rwa [jacobianAt_map φ hφ hF ha, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hφ] at h

/-- A choice of the approximation size: some `0 < ε ≤ 1` has `L ε ≤ 1/4` and `M L² ε ≤ 1/4`. -/
theorem exists_pos_mul_le_quarter {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ L * ε ≤ 1 / 4 ∧ M * L ^ 2 * ε ≤ 1 / 4 := by
  have hML : 0 ≤ M * L ^ 2 := mul_nonneg hM (sq_nonneg L)
  have hD : 0 < 4 * (1 + L + M * L ^ 2) := by linarith
  refine ⟨1 / (4 * (1 + L + M * L ^ 2)), one_div_pos.2 hD, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hD]
    linarith
  · rw [mul_one_div, div_le_iff₀ hD]
    linarith
  · rw [mul_one_div, div_le_iff₀ hD]
    linarith

variable {E P : Type*} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] [NormedField P]
  [IsUltrametricDist P] [CompleteSpace P] [NormedAlgebra E P]

omit [IsUltrametricDist E] in
/-- **Newton's method in a finite extension.** Suppose some element of `E` has norm neither `0`
nor `1`, and let `K` be an intermediate field of `P / E` of finite degree. If the family `f` over
`E` satisfies the Newton bounds over `P`, the start `a` has coordinates in `K`, and `η` is as in
Newton's method, then the zero found near `a` also has coordinates in `K`. -/
theorem exists_zero_mem_of_finiteDimensional (hE : ∃ e : E, e ≠ 0 ∧ ‖e‖ ≠ 1)
    (K : IntermediateField E P) [FiniteDimensional E K] {f : Fin j → MvPowerSeries (Fin j) E}
    {M c : ℝ} (hN : NewtonBounds (fun i => map (algebraMap E P) (f i)) M c) {a : Fin j → P}
    (ha : ∀ i, ‖a i‖ ≤ 1) (haK : ∀ i, a i ∈ K) {η : ℝ}
    (hη : ‖valuesAt (fun i => map (algebraMap E P) (f i)) a‖ ≤ η) (hLη : M ^ j / c * η ≤ 1)
    (hq : M * (M ^ j / c) ^ 2 * η ≤ 1 / 2) :
    ∃ b : Fin j → P, (∀ i, b i ∈ K) ∧ (∀ i, ‖b i‖ ≤ 1) ∧
      valuesAt (fun i => map (algebraMap E P) (f i)) b = 0 ∧ ‖b - a‖ ≤ M ^ j / c * η := by
  have : ContinuousSMul E P := inferInstance
  have hcl : IsClosed (K : Set P) := by
    let : NontriviallyNormedField E := NontriviallyNormedField.ofNormNeOne hE
    exact Submodule.closed_of_finiteDimensional (𝕜 := E) K.toSubalgebra.toSubmodule
  have : CompleteSpace K := hcl.completeSpace_coe
  have : IsUltrametricDist K := IsUltrametricDist.subtype _
  have hι : ∀ x : K, ‖algebraMap K P x‖ = ‖x‖ := fun x => rfl
  have hmap : ∀ i, map (algebraMap K P) (map (algebraMap E K) (f i)) =
      map (algebraMap E P) (f i) := fun i => by
    rw [MvPowerSeries.map_map, ← IsScalarTower.algebraMap_eq]
  have hNK : NewtonBounds (fun i => map (algebraMap E K) (f i)) M c :=
    NewtonBounds.comap (algebraMap K P) hι (by simpa only [hmap] using hN)
  -- the values over `K` are the values over `P`
  have hval : ∀ x : Fin j → K, (∀ i, ‖x i‖ ≤ 1) → ∀ i,
      valuesAt (fun i => map (algebraMap E P) (f i)) (fun k => algebraMap K P (x k)) i =
        algebraMap K P (valuesAt (fun i => map (algebraMap E K) (f i)) x i) := fun x hx i => by
    show eval _ (map (algebraMap E P) (f i)) = algebraMap K P (eval x (map (algebraMap E K) (f i)))
    rw [← hmap]
    exact eval_map_of_norm_map _ hι (hNK.restricted i) hx
  let aK : Fin j → K := fun i => ⟨a i, haK i⟩
  have haK1 : ∀ i, ‖aK i‖ ≤ 1 := ha
  have hηK : ‖valuesAt (fun i => map (algebraMap E K) (f i)) aK‖ ≤ η := by
    refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hη)).2 fun i => ?_
    rw [← hι, ← hval aK haK1 i]
    exact (norm_le_pi_norm _ i).trans hη
  obtain ⟨b, hb, hzb, hbd⟩ := hNK.exists_zero_near haK1 hηK hLη hq
  refine ⟨fun k => algebraMap K P (b k), fun k => (b k).2, hb, ?_, ?_⟩
  · funext i
    simp only [hval b hb i, hzb, Pi.zero_apply, map_zero]
  · refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hbd)).2 fun k => ?_
    have h := (norm_le_pi_norm (b - aK) k).trans hbd
    rw [Pi.sub_apply, ← hι, map_sub] at h
    exact h

omit [IsUltrametricDist E] in
/-- **Smooth common zeros.** Let `f` be a family of restricted series over `E` whose Jacobian
determinant, read over `P`, has norm at least `c > 0` on the closed unit polydisc of `P`. Then the
common zeros of `f` in that polydisc form a finite set, and their coordinates are separable over
`E`. -/
theorem finite_and_isSeparable_of_le_det {f : Fin j → MvPowerSeries (Fin j) E}
    (hf : ∀ i, IsRestrictedSeries (f i)) {c : ℝ} (hc : 0 < c)
    (hdet : ∀ a : Fin j → P, (∀ i, ‖a i‖ ≤ 1) →
      c ≤ ‖(jacobianAt (fun i => map (algebraMap E P) (f i)) a).det‖) :
    {a : Fin j → P | (∀ i, ‖a i‖ ≤ 1) ∧
        valuesAt (fun i => map (algebraMap E P) (f i)) a = 0}.Finite ∧
      ∀ a : Fin j → P, (∀ i, ‖a i‖ ≤ 1) →
        valuesAt (fun i => map (algebraMap E P) (f i)) a = 0 → ∀ i, IsSeparable E (a i) := by
  have hφ : ∀ x : E, ‖algebraMap E P x‖ = ‖x‖ := norm_algebraMap' P
  obtain ⟨M, hM1, hfM⟩ := exists_coeff_bound hf
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  have hL0 : 0 ≤ M ^ j / c := div_nonneg (pow_nonneg hM0.le j) hc.le
  obtain ⟨ε, hε0, hε1, hLε, hq⟩ := exists_pos_mul_le_quarter hL0 hM0.le
  have hεc : ε * M ^ j < c := by
    have h := hLε
    rw [div_mul_eq_mul_div, div_le_iff₀ hc] at h
    linarith
  -- polynomials approximating `f`
  have hg0 : ∀ i, ∃ p : MvPolynomial (Fin j) E,
      ∀ u, ‖coeff u (f i - (p : MvPowerSeries (Fin j) E))‖ < ε := fun i => by
    obtain ⟨N, hN⟩ := exists_norm_coeff_sub_truncTotal_lt (hf i) hε0
    exact ⟨_, hN⟩
  choose g hg using hg0
  have hc1 : ∀ i u, ‖coeff u (map (algebraMap E P) (f i) -
      map (algebraMap E P) (g i : MvPowerSeries (Fin j) E))‖ ≤ ε := fun i u => by
    rw [← map_sub, norm_coeff_map _ hφ]
    exact (hg i u).le
  have hc2 : ∀ i u, ‖coeff u (map (algebraMap E P) (g i : MvPowerSeries (Fin j) E) -
      map (algebraMap E P) (f i))‖ ≤ ε := fun i u => by
    rw [← neg_sub, map_neg, norm_neg]
    exact hc1 i u
  have hNf : NewtonBounds (fun i => map (algebraMap E P) (f i)) M c :=
    ⟨fun i => isRestrictedSeries_map _ hφ (hf i),
      fun i u => (norm_coeff_map _ hφ (f i) u).trans_le (hfM i u), hM1, hc, hdet⟩
  have hgr : ∀ i, IsRestrictedSeries (g i : MvPowerSeries (Fin j) E) := fun i =>
    isRestrictedSeries_iff.2 fun δ hδ => (g i).support.finite_toSet.subset fun t ht => by
      rw [Finset.mem_coe, MvPolynomial.mem_support_iff]
      intro h0
      rw [Set.mem_ofPred_eq, MvPolynomial.coeff_coe, h0, norm_zero] at ht
      exact absurd ht (not_le.2 hδ)
  have hNg : NewtonBounds (fun i => map (algebraMap E P) (g i : MvPowerSeries (Fin j) E)) M c := by
    refine hNf.of_norm_coeff_sub_le (fun i => isRestrictedSeries_map _ hφ (hgr i))
      (fun i u => ?_) hε0.le hc2 hεc
    have h := IsUltrametricDist.norm_add_le_max (coeff u (map (algebraMap E P) (f i)))
      (coeff u (map (algebraMap E P) (g i : MvPowerSeries (Fin j) E) -
        map (algebraMap E P) (f i)))
    have h2 := hc2 i u
    rw [map_sub] at h h2
    rw [add_sub_cancel] at h
    exact h.trans (max_le (hNf.coeff_le i u) (h2.trans (hε1.trans hM1)))
  -- two zeros of `f` within `L ε` coincide
  have huniq : ∀ a b : Fin j → P, (∀ i, ‖a i‖ ≤ 1) → (∀ i, ‖b i‖ ≤ 1) →
      valuesAt (fun i => map (algebraMap E P) (f i)) a = 0 →
      valuesAt (fun i => map (algebraMap E P) (f i)) b = 0 → ‖b - a‖ ≤ M ^ j / c * ε → a = b :=
    fun a b ha hb hza hzb hab => hNf.eq_of_valuesAt_eq_zero ha hb hza hzb (by
      calc M * (M ^ j / c) * ‖b - a‖ ≤ M * (M ^ j / c) * (M ^ j / c * ε) :=
            mul_le_mul_of_nonneg_left hab (mul_nonneg hM0.le hL0)
        _ = M * (M ^ j / c) ^ 2 * ε := by ring
        _ < 1 := by linarith)
  have htri : ∀ x y z : Fin j → P, ‖x - y‖ ≤ M ^ j / c * ε → ‖y - z‖ ≤ M ^ j / c * ε →
      ‖x - z‖ ≤ M ^ j / c * ε := fun x y z h1 h2 => by
    rw [← sub_add_sub_cancel x y z]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)
  -- a zero of `f` has a nearby zero of `g`
  have hpart : ∀ a : Fin j → P, (∀ i, ‖a i‖ ≤ 1) →
      valuesAt (fun i => map (algebraMap E P) (f i)) a = 0 → ∃ b : Fin j → P, (∀ i, ‖b i‖ ≤ 1) ∧
        valuesAt (fun i => map (algebraMap E P) (g i : MvPowerSeries (Fin j) E)) b = 0 ∧
        ‖b - a‖ ≤ M ^ j / c * ε := by
    intro a ha hz
    refine hNg.exists_zero_near ha ((pi_norm_le_iff_of_nonneg hε0.le).2 fun i => ?_)
      (by linarith) (by linarith)
    have h := norm_valuesAt_sub_le_of_coeff hNf.restricted hNg.restricted hε0.le hc2 ha i
    rwa [hz, Pi.zero_apply, sub_zero] at h
  -- the zeros of `g` in the polydisc are smooth
  have hsmooth : ∀ b : Fin j → P, (∀ i, ‖b i‖ ≤ 1) →
      valuesAt (fun i => map (algebraMap E P) (g i : MvPowerSeries (Fin j) E)) b = 0 →
      b ∈ {b : Fin j → P | (∀ i, MvPolynomial.aeval b (g i) = 0) ∧
        (Matrix.of fun i m => MvPolynomial.aeval b (MvPolynomial.pderiv m (g i))).det ≠ 0} := by
    intro b hb hz
    refine ⟨fun i => by rw [← valuesAt_map_coe g b i, hz, Pi.zero_apply], fun h0 => ?_⟩
    have hd := hNg.le_det b hb
    rw [jacobianAt_map_coe, h0, norm_zero] at hd
    linarith
  refine ⟨?_, fun a ha hz => ?_⟩
  · choose! q hq1 hq2 hq3 using hpart
    refine Set.Finite.of_finite_image (f := q)
      ((finite_setOf_smoothZero_aeval (L := P) g).subset ?_) ?_
    · rintro _ ⟨a, ⟨ha, hz⟩, rfl⟩
      exact hsmooth _ (hq1 a ha hz) (hq2 a ha hz)
    · rintro a ⟨ha, hz⟩ b ⟨hb, hzb⟩ hab
      refine huniq a b ha hb hz hzb (htri _ (q a) _ ?_ (hq3 a ha hz))
      rw [hab, norm_sub_rev]
      exact hq3 b hb hzb
  by_cases hE : ∃ e : E, e ≠ 0 ∧ ‖e‖ ≠ 1
  · obtain ⟨a', ha', hza', hda'⟩ := hpart a ha hz
    obtain ⟨hgz, hgdet⟩ := hsmooth a' ha' hza'
    obtain ⟨hfin, hsep⟩ := finiteDimensional_isSeparable_of_jacobian hgz hgdet
    have hη : ‖valuesAt (fun i => map (algebraMap E P) (f i)) a'‖ ≤ ε := by
      refine (pi_norm_le_iff_of_nonneg hε0.le).2 fun i => ?_
      have h := norm_valuesAt_sub_le_of_coeff hNg.restricted hNf.restricted hε0.le hc1 ha' i
      rwa [hza', Pi.zero_apply, sub_zero] at h
    obtain ⟨b, hbK, hb, hzb, hbd⟩ := exists_zero_mem_of_finiteDimensional hE
      (IntermediateField.adjoin E (Set.range a')) hNf ha'
      (fun k => IntermediateField.subset_adjoin E (Set.range a') ⟨k, rfl⟩) hη (by linarith)
      (by linarith)
    rw [huniq a b ha hb hz hzb (htri b a' a hbd hda')]
    exact fun i => IntermediateField.isSeparable_of_mem_isSeparable E P (hbK i)
  · simp only [not_exists, not_and, not_not] at hE
    -- every nonzero coefficient has norm `1`, so `g = f`
    have hfg : ∀ i, f i = g i := fun i => by
      ext u
      by_contra h
      have h1 := hg i u
      rw [map_sub, hE _ (sub_ne_zero.2 h)] at h1
      linarith
    have hz' : valuesAt (fun i => map (algebraMap E P) (g i : MvPowerSeries (Fin j) E)) a = 0 := by
      simpa only [hfg] using hz
    obtain ⟨hgz, hgdet⟩ := hsmooth a ha hz'
    obtain ⟨-, hsep⟩ := finiteDimensional_isSeparable_of_jacobian hgz hgdet
    exact fun i => IntermediateField.isSeparable_of_mem_isSeparable E P
      (IntermediateField.subset_adjoin E (Set.range a) ⟨i, rfl⟩)

end Singularity.Tate
