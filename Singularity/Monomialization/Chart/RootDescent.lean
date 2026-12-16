/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.MonomialCriterion
import Singularity.Monomialization.Chart.Refinement
import Singularity.Monomialization.Chart.RootDegree
import Singularity.Monomialization.Chart.RootFlat

/-!
# Descent along the root of a unit Hensel datum: the general steps

Parts of the proof of Proposition 13.3.4(b) of Volume 10 of the handbook that do not depend on the construction of the chart `C` of `K`. Let `B` be an affine model of `K`, `H` a unit Hensel datum over `R_B` with root `Z`, and `deg H = [K(Z) : K]`.

* Step 1: the local ring at the centre of `R_B[Z]` is the local ring at the centre of `B[Z]`.
* Steps 4 and 5: the identity `(*)` of Step 1 at a Newton iterate `Z_n`. If `H(Z_n) ∈ μ^N R`, then `Q(Z) - Q(Z_n) ∈ μ^N R` for every `Q ∈ A[X]`, in any local ring `R = R_T` containing `A` and `Z`.
* Step 6: the map from `R_B` to the local ring `R'` at the centre of `R_B[Z]` is faithfully flat, and `R' ∩ K = R_B`. Let `C = (R_B; x; y; W)` and let `C'` be a monomial chart of `K(Z)` with ring `R'`, with `x_i = u_i x'_i` for units `u_i` of `R'`, `y_j - y'_j ∈ (x')R'` and `|W_l - W'_l| < 1`. Then `C` is a monomial chart of `K`, and `C` and `C'` have the same monomials, adapted monomials and multiples of the full monomial in `K` (Step 2).
* If `H(0) = 0`, then `Z = 0`.

The book proves (C1) for `C` by Nakayama's lemma in `R'` and faithful flatness. Here `y'_j ∈ (x, y)R'` directly, and an expression in `(x, y)R'` descends to `(x, y)R_B` by `exists_eq_sum_of_eq_sum_localRing_adjoin_insert`. The regularity and the dimension of `R_B` [Mat, Theorems 23.7 and 15.1] are not needed.

## Main results

* `localRing_adjoin_insert_localRing`: `R_{R_B[Z]} = R_{B[Z]}`.
* `exists_eval_sub_eval_eq_pow_mul`: `Q(Z) - Q(Z_n) ∈ μ^N R`.
* `faithfullyFlat_localRing_adjoin_insert_of_natDegree_eq`: faithful flatness, from `deg H = [K(Z) : K]`.
* `mem_localRing_of_mem_localRing_adjoin_insert`: `R' ∩ K = R_B`.
* `isMonomial_iff_of_localRing_adjoin_insert`: the monomials of `C` and `C'` in `K` agree, and so do the adapted monomials and the multiples of the full monomial.
* `isMonomialChart_of_localRing_adjoin_insert`: the descended chart `C` is a monomial chart of `K`.
* `eq_zero_of_eval_zero`: the root of a unit Hensel datum with `H(0) = 0` is `0`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section HenselDatum

variable {A T : Subalgebra k (HahnSeries ℝ κ)} {H : (HahnSeries ℝ κ)[X]} {Z : HahnSeries ℝ κ}

/-- A unit Hensel datum over `A` is one over any ring containing `A`. -/
theorem IsUnitHenselDatumRoot.mono (hH : IsUnitHenselDatumRoot A H Z)
    (hAT : A ≤ T) : IsUnitHenselDatumRoot T H Z :=
  ⟨⟨fun i => hAT (hH.1.1 i), hH.1.2.1, hH.1.2.2⟩, hH.2⟩

/-- A unit Hensel datum is nonzero, since `|H'(0)| = 1`. -/
theorem IsUnitHenselDatumRoot.ne_zero (hH : IsUnitHenselDatumRoot A H Z) : H ≠ 0 := fun h => by
  have := hH.1.2.2
  simp [h] at this

end HenselDatum

section LocalRing

variable {T : Subalgebra k (HahnSeries ℝ κ)} {Z : HahnSeries ℝ κ}

/-- Step 1 of the proof of Proposition 13.3.4 of Volume 10: the local ring at the centre of `R_B[Z]` is the local ring at the centre of `B[Z]`. -/
theorem localRing_adjoin_insert_localRing :
    localRing (Algebra.adjoin k (insert Z (localRing T : Set (HahnSeries ℝ κ)))) =
      localRing (Algebra.adjoin k (insert Z (T : Set (HahnSeries ℝ κ)))) := by
  refine le_antisymm (localRing_le_localRing (Algebra.adjoin_le (Set.insert_subset_iff.2
    ⟨mem_localRing_of_mem (Algebra.subset_adjoin (Set.mem_insert _ _)), ?_⟩)))
    (localRing_mono (Algebra.adjoin_mono (Set.insert_subset_insert fun _ hx =>
      mem_localRing_of_mem hx)))
  exact fun _ hx => localRing_mono (fun _ hy => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hy)) hx

end LocalRing

section Newton

variable {A T : Subalgebra k (HahnSeries ℝ κ)} {H : (HahnSeries ℝ κ)[X]} {Z : HahnSeries ℝ κ}

/-- The ring `A[e^{-1}]` lies in `R_T` when `A` does and `|e| = 1` (Step 4 of the proof of Proposition 13.3.4 of Volume 10). -/
theorem awayIn_le_localRing (hAT : A ≤ localRing T) {e : HahnSeries ℝ κ} (he : e ∈ A)
    (he1 : absVal e = 1) : awayIn A e ≤ localRing T :=
  Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨inv_mem_localRing (hAT he) he1, fun _ hx => hAT hx⟩)

/-- If `H(0)` is small and `H'(0)` a unit, then `H'(w)` is a unit for every `w` with `|w| < 1` in a ring `R` with `|R| ≤ 1` containing the coefficients of `H`. -/
theorem absVal_derivative_eval_eq_one {R : Subalgebra k (HahnSeries ℝ κ)}
    (hR : ∀ x ∈ R, absVal x ≤ 1) (hH : IsUnitHenselDatum R H) {w : HahnSeries ℝ κ} (hw : w ∈ R)
    (hw1 : absVal w < 1) : absVal (H.derivative.eval w) = 1 := by
  have hH'R : ∀ i, H.derivative.coeff i ∈ R := fun i => by
    rw [coeff_derivative]
    exact mul_mem (hH.1 _) (add_mem (natCast_mem R i) (one_mem R))
  obtain ⟨c, hc, hdc⟩ := exists_eval_sub_eval_eq hH'R hw (zero_mem R)
  rw [sub_zero, sub_eq_iff_eq_add'] at hdc
  rw [hdc, absVal.map_add_eq_of_lt_left, hH.2.2]
  rw [hH.2.2, map_mul]
  exact (mul_le_of_le_one_right zero_le (hR c hc)).trans_lt hw1

/-- Steps 4 and 5 of the proof of Proposition 13.3.4 of Volume 10, the identity `(*)` at a Newton iterate. Let `|T| ≤ 1`, let `H` be a unit Hensel datum over `A ⊆ R_T` with root `Z ∈ R_T`, and let `Z_n = a / e ∈ H(0) A[e^{-1}]` with `a, e ∈ A` and `|e| = 1`. If `H(Z_n) ∈ μ^N R_T`, then `Q(Z) - Q(Z_n) ∈ μ^N R_T` for every `Q` over `A`. -/
theorem exists_eval_sub_eval_eq_pow_mul (hT : ∀ a ∈ T, absVal a ≤ 1) (hAT : A ≤ localRing T)
    (hH : IsUnitHenselDatumRoot A H Z) (hZ : Z ∈ localRing T) {a e : HahnSeries ℝ κ}
    (he : e ∈ A) (he1 : absVal e = 1) (hZn : ∃ s ∈ awayIn A e, a / e = H.eval 0 * s)
    {μ : HahnSeries ℝ κ} {N : ℕ} (hHn : ∃ s ∈ localRing T, H.eval (a / e) = μ ^ N * s)
    {Q : (HahnSeries ℝ κ)[X]} (hQ : ∀ i, Q.coeff i ∈ A) :
    ∃ s ∈ localRing T, Q.eval Z - Q.eval (a / e) = μ ^ N * s := by
  have hR : ∀ x ∈ localRing T, absVal x ≤ 1 := fun _ hx => absVal_le_one_of_mem_localRing hT hx
  have hHT := hH.mono hAT
  obtain ⟨s, hs, hw⟩ := hZn
  have hsT := awayIn_le_localRing hAT he he1 hs
  have hH0R : H.eval 0 ∈ localRing T := by rw [← coeff_zero_eq_eval_zero]; exact hHT.1.1 0
  have hwR : a / e ∈ localRing T := hw ▸ mul_mem hH0R hsT
  have hw1 : absVal (a / e) < 1 := by
    rw [hw, map_mul]
    exact (mul_le_of_le_one_right zero_le (hR s hsT)).trans_lt hH.1.2.1
  have hZw : absVal (Z - a / e) < 1 := (absVal.map_sub Z (a / e)).trans_lt (max_lt hH.2.2 hw1)
  obtain ⟨t, ht, hQt⟩ := exists_eval_sub_eval_eq_mul hR (fun x hx h1 => inv_mem_localRing hx h1)
    hHT.1.1 (fun i => hAT (hQ i)) hZ hwR hH.2.1 (absVal_derivative_eval_eq_one hR hHT.1 hwR hw1)
    hZw
  obtain ⟨u, hu, hHu⟩ := hHn
  exact ⟨u * t, mul_mem hu ht, by rw [hQt, hHu, mul_assoc]⟩

/-- The root of a unit Hensel datum `H` over `A` with `|A| ≤ 1` and `H(0) = 0` is `0`: `H(Z) = Z (H'(0) + c Z)` with `|H'(0) + c Z| = 1`. -/
theorem eq_zero_of_eval_zero (hA : ∀ a ∈ A, absVal a ≤ 1) (hH : IsUnitHenselDatumRoot A H Z)
    (h0 : H.eval 0 = 0) : Z = 0 := by
  obtain ⟨⟨hcoeff, -, hH1⟩, hHZ, hZ1⟩ := hH
  set T := Algebra.adjoin k (insert Z (A : Set (HahnSeries ℝ κ)))
  have hT : ∀ x ∈ T, absVal x ≤ 1 := fun _ hx => absVal_le_one_of_mem_adjoin_insert hA hZ1.le hx
  obtain ⟨c, hc, hTay⟩ := exists_eval_add_eq (T := T)
    (fun i => Algebra.subset_adjoin (Set.mem_insert_of_mem _ (hcoeff i))) (zero_mem T)
    (Algebra.subset_adjoin (Set.mem_insert _ _))
  rw [zero_add, hHZ, h0, zero_add] at hTay
  have hunit : absVal (H.derivative.eval 0 + c * Z) = 1 := by
    rw [absVal.map_add_eq_of_lt_left, hH1]
    rw [hH1, map_mul]
    exact (mul_le_of_le_one_left zero_le (hT c hc)).trans_lt hZ1
  have hne : H.derivative.eval 0 + c * Z ≠ 0 := fun h => by simp [h] at hunit
  have : Z * (H.derivative.eval 0 + c * Z) = 0 := by linear_combination -hTay
  exact (mul_eq_zero.1 this).resolve_right hne

end Newton

section Flat

variable {K : IntermediateField k (HahnSeries ℝ κ)} {B : Subalgebra k (HahnSeries ℝ κ)}
  {H : (HahnSeries ℝ κ)[X]} {Z : HahnSeries ℝ κ}

/-- A root of a nonzero polynomial with coefficients in `K` is algebraic over `K`. -/
theorem isAlgebraic_of_coeff_mem (hH0 : H ≠ 0) (hHK : ∀ i, H.coeff i ∈ K) (hHZ : H.eval Z = 0) :
    IsAlgebraic K Z := by
  obtain ⟨HK, hHK'⟩ : ∃ q : K[X], q.map (algebraMap K (HahnSeries ℝ κ)) = H :=
    (lifts_iff_coeff_lifts H).2 fun n => ⟨⟨_, hHK n⟩, rfl⟩
  refine ⟨HK, fun h => hH0 (by rw [← hHK', h, Polynomial.map_zero]), ?_⟩
  rw [aeval_def, eval₂_eq_eval_map, hHK', hHZ]

/-- Step 6 of the proof of Proposition 13.3.4 of Volume 10: for an affine model `B` of `K` and `H` over `R_B` with `H(Z) = 0` and `deg H = [K(Z) : K]`, every `p` over `R_B` with `p(Z) = 0` has `c p = H q` with `c ∈ R_B` nonzero and `q` over `R_B`. -/
theorem exists_C_mul_eq_mul_of_isAffineModelIn (hB : IsAffineModelIn K B) (hH0 : H ≠ 0)
    (hHB : ∀ i, H.coeff i ∈ localRing B) (hHZ : H.eval Z = 0)
    (hdeg : H.natDegree = K.relfinrank (adjoinOne K Z)) (p : (HahnSeries ℝ κ)[X])
    (hp : ∀ i, p.coeff i ∈ localRing B) (hpZ : p.eval Z = 0) :
    ∃ c ∈ localRing B, c ≠ 0 ∧ ∃ q : (HahnSeries ℝ κ)[X], (∀ i, q.coeff i ∈ localRing B) ∧
      C c * p = H * q := by
  refine exists_C_mul_eq_mul_of_natDegree_eq_relfinrank hB.localRing_subset (fun f hf => ?_)
    hH0 hHB hHZ hdeg hp hpZ
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hB.2.2.1 f hf
  exact ⟨a, mem_localRing_of_mem ha, b, mem_localRing_of_mem hb, hb0, rfl⟩

/-- Step 6 of the proof of Proposition 13.3.4 of Volume 10: let `B` be an affine model of `K`, `H` a unit Hensel datum over `R_B` with root `Z`, and `deg H = [K(Z) : K]`. Then the inclusion of `R_B` into the local ring at the centre of `R_B[Z]` is faithfully flat. The book identifies that ring with the localization `S` of `R_B[X]/(H)`, which embeds into `K[X]/(H) ≅ K(Z)`; here the divisibility needed by `faithfullyFlat_localRing_adjoin_insert` comes from `exists_C_mul_eq_mul_of_natDegree_eq_relfinrank`. -/
theorem faithfullyFlat_localRing_adjoin_insert_of_natDegree_eq (hB : IsAffineModelIn K B)
    (hH : IsUnitHenselDatumRoot (localRing B) H Z)
    (hdeg : H.natDegree = K.relfinrank (adjoinOne K Z)) :
    RingHom.FaithfullyFlat (Subalgebra.inclusion (le_localRing_adjoin_insert
      (R := localRing B) (Z := Z)) : localRing B →+*
        localRing (Algebra.adjoin k (insert Z (localRing B : Set (HahnSeries ℝ κ))))) :=
  faithfullyFlat_localRing_adjoin_insert hB.2.2.2 hH
    (exists_C_mul_eq_mul_of_isAffineModelIn hB hH.ne_zero hH.1.1 hH.2.1 hdeg)

/-- Step 6 of the proof of Proposition 13.3.4 of Volume 10, `R' ∩ K = R`: under the hypotheses of `faithfullyFlat_localRing_adjoin_insert_of_natDegree_eq`, an element of `K` in the local ring at the centre of `R_B[Z]` lies in `R_B`. -/
theorem mem_localRing_of_mem_localRing_adjoin_insert (hB : IsAffineModelIn K B)
    (hH : IsUnitHenselDatumRoot (localRing B) H Z)
    (hdeg : H.natDegree = K.relfinrank (adjoinOne K Z)) {g : HahnSeries ℝ κ} (hg : g ∈ K)
    (hg' : g ∈ localRing (Algebra.adjoin k (insert Z (localRing B : Set (HahnSeries ℝ κ))))) :
    g ∈ localRing B := by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hB.2.2.1 g hg
  exact div_mem_of_div_mem_localRing_adjoin_insert
    (faithfullyFlat_localRing_adjoin_insert_of_natDegree_eq hB hH hdeg) (mem_localRing_of_mem ha)
    (mem_localRing_of_mem hb) hb0 hg'

variable {C C' : Chart k κ}

/-- Steps 2 and 6 of the proof of Proposition 13.3.4 of Volume 10: let `C` be a chart whose model is an affine model of `K` with coordinates `x_i ∈ K`, let `H` be a unit Hensel datum over `R_C` with root `Z` and `deg H = [K(Z) : K]`, and let `C'` be a chart whose ring is the local ring at the centre of `R_C[Z]`, with `x_i = u_i x'_{σ i}` for units `u_i` of `R_{C'}`. Then an element of `K` is a monomial, an adapted monomial, or a multiple of the full monomial of `C` if and only if it is one of `C'`. -/
theorem isMonomial_iff_of_localRing_adjoin_insert (hB : IsAffineModelIn K C.model)
    (hH : IsUnitHenselDatumRoot C.ring H Z) (hdeg : H.natDegree = K.relfinrank (adjoinOne K Z))
    (hR' : C'.ring = localRing (Algebra.adjoin k (insert Z (C.ring : Set (HahnSeries ℝ κ)))))
    (hzK : ∀ i, C.z i ∈ K) (σ : Fin C.r ≃ Fin C'.r)
    (hu : ∀ i, IsUnitIn C'.ring (C.z i / C'.z (σ i))) {g : HahnSeries ℝ κ} (hg : g ∈ K) :
    (IsMonomial C g ↔ IsMonomial C' g) ∧ (IsAdapted C g ↔ IsAdapted C' g) ∧
      (g / ∏ i, C.z i ∈ C.ring ↔ g / ∏ j, C'.z j ∈ C'.ring) := by
  have hRR' : C.ring ≤ C'.ring := hR' ▸ le_localRing_adjoin_insert
  have hK : ∀ g ∈ K, g ∈ C'.ring → g ∈ C.ring := fun g hg hg' =>
    mem_localRing_of_mem_localRing_adjoin_insert hB hH hdeg hg (hR' ▸ hg')
  exact ⟨isMonomial_iff_of_isUnitIn_div σ hRR' hK hzK hu hg,
    isAdapted_iff_of_isUnitIn_div σ hRR' hK hzK hu hg,
    div_prod_mem_iff_of_isUnitIn_div σ hRR' hK hzK hu hg⟩

/-- Step 6 of the proof of Proposition 13.3.4 of Volume 10, the descended chart. Let `C'` be a monomial chart of `K(Z)` and `C = (R; x; y; W)` a chart whose model is an affine model of `K` with coordinates in `R`, let `H` be a unit Hensel datum over `R` with root `Z` and `deg H = [K(Z) : K]`, and let `R_{C'}` be the local ring at the centre of `R[Z]`. Assume, up to bijections `σ, τ, π` of the indices, that `x_i = u_i x'_{σ i}` with `u_i` units of `R_{C'}`, that `y_j - y'_{τ j}` lies in the ideal `(x')` of `R_{C'}`, and that `|W_l - W'_{π l}| < 1`. Then `C` is a monomial chart of `K`.

The book shows `m_{R'} = (x, y)R'` by Nakayama's lemma and descends it by faithful flatness. Here `y'_{τ j} ∈ (x, y)R'` directly, and the descent is `exists_eq_sum_of_eq_sum_localRing_adjoin_insert`. Regularity of `R` [Mat, Theorem 23.7] and its dimension [Mat, Theorem 15.1] are not needed, since a monomial chart asks only for (C1) to (C4). -/
theorem isMonomialChart_of_localRing_adjoin_insert (hC' : IsMonomialChart (adjoinOne K Z) C')
    (hB : IsAffineModelIn K C.model) (hH : IsUnitHenselDatumRoot C.ring H Z)
    (hdeg : H.natDegree = K.relfinrank (adjoinOne K Z))
    (hR' : C'.ring = localRing (Algebra.adjoin k (insert Z (C.ring : Set (HahnSeries ℝ κ)))))
    (hz : ∀ i, C.z i ∈ C.ring) (hy : ∀ j, C.y j ∈ C.ring) (hw : ∀ l, C.w l ∈ C.ring)
    (σ : Fin C.r ≃ Fin C'.r) (hu : ∀ i, IsUnitIn C'.ring (C.z i / C'.z (σ i)))
    (τ : Fin C.c ≃ Fin C'.c)
    (hyy : ∀ j, ∃ g : Fin C'.r → HahnSeries ℝ κ, (∀ l, g l ∈ C'.ring) ∧
      C.y j - C'.y (τ j) = ∑ l, g l * C'.z l)
    (π : Fin C.s ≃ Fin C'.s) (hww : ∀ l, absVal (C.w l - C'.w (π l)) < 1) :
    IsMonomialChart K C := by
  have hB1 : ∀ a ∈ C.model, absVal a ≤ 1 := hB.2.2.2
  have hB'1 : ∀ a ∈ C'.model, absVal a ≤ 1 := hC'.model.2.2.2
  have hRR' : C.ring ≤ C'.ring := hR' ▸ le_localRing_adjoin_insert
  have hZ : IsAlgebraic K Z := isAlgebraic_of_coeff_mem hH.ne_zero
    (fun i => hB.localRing_subset (hH.1.1 i)) hH.2.1
  have hr : C.r = C'.r := by simpa using Fintype.card_congr σ
  have hc : C.c = C'.c := by simpa using Fintype.card_congr τ
  have hs : C.s = C'.s := by simpa using Fintype.card_congr π
  have hu1 : ∀ i, absVal (C.z i / C'.z (σ i)) = 1 := fun i =>
    ((isUnitIn_localRing_iff hB'1).1 (hu i)).2
  have hz' : ∀ i, C.z i = C.z i / C'.z (σ i) * C'.z (σ i) := fun i =>
    (div_mul_cancel₀ _ (hC'.z_ne_zero (σ i))).symm
  have hz1 : ∀ i, absVal (C.z i) = absVal (C'.z (σ i)) := fun i => by
    rw [hz' i, map_mul, hu1, one_mul]
  have hy1 : ∀ j, absVal (C.y j) < 1 := fun j => by
    obtain ⟨g, hg, hyt⟩ := hyy j
    rw [← sub_add_cancel (C.y j) (C'.y (τ j)), hyt, add_comm]
    refine absVal.map_add_lt (hC'.absVal_y_lt_one _) (absVal.map_sum_lt one_ne_zero fun l _ => ?_)
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le (absVal_le_one_of_mem_localRing hB'1 (hg l))).trans_lt
      (hC'.absVal_z_lt_one l)
  have hres : (fun l => residue (C.w l)) = (fun l => residue (C'.w l)) ∘ π :=
    funext fun l => residue_eq_of_absVal_sub_lt_one (hww l)
  -- The chart `(R_{C'}; x; y; W)` with the coordinates of `C`.
  set D : Chart k κ := { C with model := Algebra.adjoin k (insert Z (C.ring : Set (HahnSeries ℝ κ))) }
  have hD : D.ring = C'.ring := hR'.symm
  have hz0 : ∀ i, C.z i ≠ 0 := fun i => (div_ne_zero_iff.1 (hu i).2.1).1
  have hDz : ∀ l, IsInCoordIdeal D (C'.z l) := fun l => by
    have h := (isInCoordIdeal_z (C := D) (σ.symm l)).mul_left (hD.ge (hu (σ.symm l)).2.2)
    change IsInCoordIdeal D ((C.z (σ.symm l) / C'.z (σ (σ.symm l)))⁻¹ * C.z (σ.symm l)) at h
    rwa [inv_mul_eq_div, div_div_cancel₀ (hz0 _), Equiv.apply_symm_apply] at h
  have hDy : ∀ j, IsInCoordIdeal D (C'.y j) := fun j => by
    obtain ⟨g, hg, hyt⟩ := hyy (τ.symm j)
    rw [Equiv.apply_symm_apply] at hyt
    have h := (isInCoordIdeal_y (C := D) (τ.symm j)).add
      ((isInCoordIdeal_sum Finset.univ fun l _ => (hDz l).mul_left (hD.ge (hg l))).mul_left
        (neg_mem (one_mem D.ring)))
    have he : C'.y j = C.y (τ.symm j) + -1 * ∑ l, g l * C'.z l := by linear_combination -hyt
    rw [he]
    exact h
  exact
  { model := hB
    z_mem := hz
    y_mem := hy
    w_mem := hw
    z_ne_zero := hz0
    absVal_z_lt_one := fun i => hz1 i ▸ hC'.absVal_z_lt_one (σ i)
    absVal_y_lt_one := hy1
    maximalIdeal := by
      intro f hf
      refine ⟨fun hf1 => ?_, fun h => IsInCoordIdeal.absVal_lt_one (C := C) hB1
        (fun i => hz1 i ▸ hC'.absVal_z_lt_one (σ i)) hy1 h⟩
      obtain ⟨g, h, hg, hh, hfgh⟩ := IsInCoordIdeal.of_subset hD.ge hDz hDy
        ((hC'.maximalIdeal f (hRR' hf)).1 hf1)
      obtain ⟨b, hb, hfb⟩ := exists_eq_sum_of_eq_sum_localRing_adjoin_insert
        (faithfullyFlat_localRing_adjoin_insert_of_natDegree_eq hB hH hdeg)
        (v := Sum.elim C.z C.y) (fun | .inl i => hz i | .inr j => hy j) hf
        (a := Sum.elim g h) (fun | .inl i => hg i | .inr j => hh j)
        (by rw [Fintype.sum_sum_type]; exact hfgh)
      refine ⟨fun i => b (.inl i), fun j => b (.inr j), fun i => hb _, fun j => hb _, ?_⟩
      rw [hfb, Fintype.sum_sum_type]
      rfl
    residue_algebraicIndependent := by
      rw [hres]
      exact hC'.residue_algebraicIndependent.comp π π.injective
    residue_isSeparable := fun f hf => by
      rw [hres, Set.range_comp, Set.range_eq_univ.2 π.surjective, Set.image_univ]
      exact hC'.residue_isSeparable f (hRR' hf)
    card_eq_trdeg := by
      rw [hr, hc, hs, hC'.card_eq_trdeg, trdeg_adjoinOne_of_isAlgebraic hZ]
    order_linearIndependent := by
      have : (fun i => (C.z i).order) = (fun l => (C'.z l).order) ∘ σ := funext fun i => by
        rw [Function.comp_apply, hz' i, HahnSeries.order_mul (hu i).2.1 (hC'.z_ne_zero (σ i)),
          order_eq_zero_of_absVal_eq_one (hu1 i), zero_add]
      rw [this]
      exact hC'.order_linearIndependent.comp σ σ.injective
    r_eq := by rw [hr, hC'.r_eq, ratRank_adjoinOne_of_isAlgebraic hZ]
    s_eq := by rw [hs, hC'.s_eq, residueTrdeg_adjoinOne_of_isAlgebraic hZ] }

end Flat

end Singularity.Monomialization
