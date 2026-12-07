/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.FreeModule.PID
import Singularity.Frames.Toric.StarSubdivision

/-!
# Primitive generators and lattice points of simplicial cones

This file sets up the measure used to show that star subdivisions of a simplicial fan reach a regular fan (Theorem 6.5.3(3)). A simplicial cone `σ` has a unique set of primitive linearly independent generators (`IsPrimGens`, `IsSimplicial.exists_isPrimGens`, `IsPrimGens.eq`), written `gens σ`. The lattice points of the half-open parallelepiped spanned by a finite set `s` of integer vectors form a finite set `latticePoints s` that contains `0`. For primitive linearly independent `s`, the cone `⟨s⟩` is regular exactly when `latticePoints s = {0}` (`isRegular_cone_iff`).

## The proof

Primitive generators are unique: for `w ∈ s` the ray `⟨w⟩` is a face of `⟨s⟩ = ⟨s'⟩`, hence spanned by a subset of `s'`. A nonzero vector of that subset is a positive multiple of `w`, and two primitive vectors on the same ray are equal (`IsPrimitive.eq_of_toReal_eq_smul`).

If `⟨s⟩` is regular, then `s` is part of a basis `b` of `ℤ^r` by uniqueness, and a lattice point `y = ∑ a_w w` with `0 ≤ a_w < 1` has integer coordinates `a_w` in `b`, so `y = 0`. Conversely, if the only lattice point is `0`, then `ℤ^r / ℤ s` is torsion free: if `k y = ∑ n_w w`, then `y - ∑ ⌊n_w / k⌋ w` is a lattice point, so it is `0`. The quotient is then free, the sequence `0 → ℤ s → ℤ^r → ℤ^r / ℤ s → 0` splits, and `s` together with a basis of the quotient is a basis of `ℤ^r`.

## Main results

* `Toric.IsPrimitive.eq_of_toReal_eq_smul`: two primitive vectors on the same ray are equal.
* `Toric.IsSimplicial.exists_isPrimGens`, `Toric.IsPrimGens.eq`: a simplicial cone has a unique set of primitive linearly independent generators.
* `Toric.eq_sum_crd`: the coordinates of a point in the span of linearly independent integer vectors.
* `Toric.latticePoints_finite`: there are finitely many lattice points in the half-open parallelepiped.
* `Toric.isRegular_cone_iff`: the cone on primitive linearly independent vectors is regular exactly when the parallelepiped has no lattice point but `0`.
-/

open scoped Matrix

namespace Singularity

namespace Toric

variable {r : ℕ}

section ToReal

lemma toReal_sub (a b : Fin r → ℤ) : toReal (a - b) = toReal a - toReal b := by
  funext i
  simp [toReal]

lemma toReal_zsmul (k : ℤ) (a : Fin r → ℤ) : toReal (k • a) = (k : ℝ) • toReal a := by
  funext i
  simp [toReal]

lemma toReal_sum' {ι : Type*} (s : Finset ι) (n : ι → ℤ) (f : ι → Fin r → ℤ) :
    toReal (∑ k ∈ s, n k • f k) = ∑ k ∈ s, (n k : ℝ) • toReal (f k) := by
  funext i
  simp [toReal, Finset.sum_apply]

lemma toReal_sum (s : Finset (Fin r → ℤ)) (n : (Fin r → ℤ) → ℤ) :
    toReal (∑ w ∈ s, n w • w) = ∑ w ∈ s, (n w : ℝ) • toReal w :=
  toReal_sum' s n fun w => w

/-- `toReal` as a `ℤ`-linear map. -/
def toRealL : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℝ) where
  toFun := toReal
  map_add' a b := by
    funext i
    simp [toReal]
  map_smul' c a := by
    show toReal (c • a) = c • toReal a
    rw [toReal_zsmul, Int.cast_smul_eq_zsmul]

end ToReal

section Primitive

lemma IsPrimitive.eq_one_of_dvd {w : Fin r → ℤ} (hw : IsPrimitive w) {d : ℕ}
    (hd : ∀ i, (d : ℤ) ∣ w i) : d = 1 :=
  hw d (fun i => w i / d) (funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, Int.mul_ediv_cancel' (hd i)])

/-- Two primitive vectors on the same ray are equal. -/
lemma IsPrimitive.eq_of_toReal_eq_smul {w w' : Fin r → ℤ} (hw : IsPrimitive w)
    (hw' : IsPrimitive w') {c : ℝ} (hc : 0 ≤ c) (h : toReal w' = c • toReal w) : w' = w := by
  have hw0 := toReal_ne_zero hw
  have hw0' := toReal_ne_zero hw'
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    refine Function.ne_iff.mp fun h0 => hw0 ?_
    rw [h0]
    funext i
    simp [toReal]
  set q : ℚ := (w' i : ℚ) / (w i : ℚ) with hq
  have hcq : c = q := by
    have := congrFun h i
    simp only [toReal, Pi.smul_apply, smul_eq_mul] at this
    rw [hq, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, eq_div_iff (by exact_mod_cast hi)]
    exact this.symm
  have hj : ∀ j, (w' j : ℚ) = q * w j := fun j => by
    have := congrFun h j
    simp only [toReal, Pi.smul_apply, smul_eq_mul, hcq] at this
    exact_mod_cast this
  have hq0 : 0 < q := by
    have h1 : (0 : ℝ) ≤ q := hcq ▸ hc
    refine lt_of_le_of_ne (by exact_mod_cast h1) fun h0 => hw0' (funext fun j => ?_)
    have := hj j
    rw [← h0, zero_mul] at this
    simp [toReal, show w' j = 0 by exact_mod_cast this]
  have hint : ∀ j, w' j * q.den = q.num * w j := fun j => by
    have h2 : ((w' j * q.den : ℤ) : ℚ) = ((q.num * w j : ℤ) : ℚ) := by
      push_cast
      rw [hj j, ← Rat.mul_den_eq_num]
      ring
    exact_mod_cast h2
  have hcop : IsCoprime q.num (q.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd] using q.reduced
  have hnum : q.num.natAbs = 1 := hw'.eq_one_of_dvd fun j => by
    rw [Int.natAbs_of_nonneg (Rat.num_pos.mpr hq0).le]
    exact hcop.dvd_of_dvd_mul_right ⟨w j, hint j⟩
  have hden : q.den = 1 := hw.eq_one_of_dvd fun j =>
    hcop.symm.dvd_of_dvd_mul_left ⟨w' j, by rw [← hint j, mul_comm]⟩
  have hq1 : q = 1 := by
    have h1 := Rat.mul_den_eq_num q
    have h2 : q.num = 1 := by
      have := Int.natAbs_of_nonneg (Rat.num_pos.mpr hq0).le
      rw [hnum] at this
      exact this.symm
    rw [hden, h2] at h1
    simpa using h1
  funext j
  have := hj j
  rw [hq1, one_mul] at this
  exact_mod_cast this

/-- The gcd of the entries of an integer vector. -/
def entryGcd (w : Fin r → ℤ) : ℕ := Finset.univ.gcd fun j => (w j).natAbs

/-- The primitive vector on the ray of a nonzero integer vector. -/
def prim (w : Fin r → ℤ) : Fin r → ℤ := fun i => w i / (entryGcd w : ℤ)

lemma entryGcd_dvd (w : Fin r → ℤ) (i : Fin r) : (entryGcd w : ℤ) ∣ w i :=
  Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i))

lemma entryGcd_pos {w : Fin r → ℤ} (hw : w ≠ 0) : 0 < entryGcd w := by
  refine Nat.pos_of_ne_zero fun h => hw (funext fun i => ?_)
  rw [entryGcd, Finset.gcd_eq_zero_iff] at h
  exact Int.natAbs_eq_zero.mp (h i (Finset.mem_univ i))

lemma eq_entryGcd_smul_prim (w : Fin r → ℤ) : w = (entryGcd w : ℤ) • prim w :=
  funext fun i => by rw [Pi.smul_apply, smul_eq_mul, prim, Int.mul_ediv_cancel' (entryGcd_dvd w i)]

lemma isPrimitive_prim {w : Fin r → ℤ} (hw : w ≠ 0) : IsPrimitive (prim w) := by
  intro k z hz
  have hdvd : entryGcd w * k ∣ entryGcd w := Finset.dvd_gcd fun i _ => by
    have hwi := congrFun (eq_entryGcd_smul_prim w) i
    rw [hz] at hwi
    simp only [Pi.smul_apply, smul_eq_mul] at hwi
    exact Int.natCast_dvd.mp ⟨z i, by rw [hwi]; push_cast; ring⟩
  exact Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_left (entryGcd_pos hw) (by rwa [mul_one]))

lemma toReal_prim (w : Fin r → ℤ) : toReal w = (entryGcd w : ℝ) • toReal (prim w) := by
  conv_lhs => rw [eq_entryGcd_smul_prim w]
  rw [toReal_zsmul]
  norm_cast

lemma toReal_prim_eq {w : Fin r → ℤ} (hw : w ≠ 0) :
    toReal (prim w) = (entryGcd w : ℝ)⁻¹ • toReal w := by
  have h : (entryGcd w : ℝ) ≠ 0 := by exact_mod_cast (entryGcd_pos hw).ne'
  rw [toReal_prim w, smul_smul, inv_mul_cancel₀ h, one_smul]

/-- `s` is a set of primitive linearly independent integer vectors that spans `σ`. -/
def IsPrimGens (s : Finset (Fin r → ℤ)) (σ : PointedCone ℝ (Fin r → ℝ)) : Prop :=
  (∀ w ∈ s, IsPrimitive w) ∧ LinearIndepOn ℝ toReal (s : Set (Fin r → ℤ)) ∧ σ = cone s

/-- A simplicial cone is spanned by primitive linearly independent integer vectors. -/
lemma IsSimplicial.exists_isPrimGens {σ : PointedCone ℝ (Fin r → ℝ)} (h : IsSimplicial σ) :
    ∃ s, IsPrimGens s σ := by
  classical
  obtain ⟨s, hs, rfl⟩ := h
  have hne : ∀ w ∈ s, w ≠ 0 := fun w hw h0 =>
    hs.ne_zero ⟨w, hw⟩ (by simp only [h0]; funext i; simp [toReal])
  have hpos : ∀ w ∈ s, (0 : ℝ) < entryGcd w := fun w hw => by
    exact_mod_cast entryGcd_pos (hne w hw)
  have hs' : LinearIndepOn ℝ toReal (s : Set (Fin r → ℤ)) := hs
  have hli : LinearIndependent ℝ fun x : (s : Set (Fin r → ℤ)) => toReal (prim (x : Fin r → ℤ)) := by
    let u := fun x : (s : Set (Fin r → ℤ)) =>
      Units.mk0 ((entryGcd (x : Fin r → ℤ) : ℝ)⁻¹) (inv_ne_zero (hpos x x.2).ne')
    have h1 : LinearIndependent ℝ (u • fun x : (s : Set (Fin r → ℤ)) => toReal (x : Fin r → ℤ)) :=
      hs'.units_smul u
    have heq : (u • fun x : (s : Set (Fin r → ℤ)) => toReal (x : Fin r → ℤ)) =
        fun x : (s : Set (Fin r → ℤ)) => toReal (prim (x : Fin r → ℤ)) := by
      funext x
      rw [Pi.smul_apply', Units.smul_def, Units.val_mk0, toReal_prim_eq (hne x x.2)]
    exact heq ▸ h1
  refine ⟨s.image prim, fun w hw => ?_, ?_, ?_⟩
  · obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hw
    exact isPrimitive_prim (hne w' hw')
  · rw [Finset.coe_image]
    exact LinearIndepOn.image_of_comp prim toReal hli
  · refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨w, hw, rfl⟩
      rw [toReal_prim w]
      exact smul_mem_of_nonneg (hpos w hw).le
        (subset_cone (Finset.mem_image_of_mem prim (Finset.mem_coe.mp hw)))
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      rw [toReal_prim_eq (hne w hw)]
      exact smul_mem_of_nonneg (inv_nonneg.mpr (hpos w hw).le) (subset_cone hw)

lemma IsPrimGens.subset {s s' : Finset (Fin r → ℤ)} {σ : PointedCone ℝ (Fin r → ℝ)}
    (h : IsPrimGens s σ) (h' : IsPrimGens s' σ) : s ⊆ s' := by
  classical
  intro w hw
  have hface : IsFace (cone {w}) (cone s') := by
    rw [← h'.2.2, h.2.2]
    exact isFace_cone_of_subset h.2.1 (Finset.singleton_subset_iff.mpr hw)
  obtain ⟨u, hu, hcu⟩ := hface.exists_subset
  have hw0 := toReal_ne_zero (h.1 w hw)
  obtain ⟨w', hw'⟩ : u.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    have hmem : toReal w ∈ cone (∅ : Finset (Fin r → ℤ)) := by
      rw [← hcu]
      exact subset_cone (Finset.mem_singleton_self w)
    obtain ⟨c, -, hc⟩ := mem_cone.mp hmem
    exact hw0 (by simpa using hc)
  have hmem : toReal w' ∈ cone {w} := by
    rw [hcu]
    exact subset_cone hw'
  obtain ⟨c, hc, hcw⟩ := mem_cone.mp hmem
  rw [Finset.sum_singleton] at hcw
  have heq := (h.1 w hw).eq_of_toReal_eq_smul (h'.1 w' (hu hw')) (hc w (Finset.mem_singleton_self w)) hcw
  exact heq ▸ hu hw'

/-- The primitive generators of a simplicial cone are unique. -/
lemma IsPrimGens.eq {s s' : Finset (Fin r → ℤ)} {σ : PointedCone ℝ (Fin r → ℝ)}
    (h : IsPrimGens s σ) (h' : IsPrimGens s' σ) : s = s' :=
  subset_antisymm (h.subset h') (h'.subset h)

open Classical in
/-- The primitive generators of a simplicial cone, and `∅` for other cones. -/
noncomputable def gens (σ : PointedCone ℝ (Fin r → ℝ)) : Finset (Fin r → ℤ) :=
  if h : ∃ s, IsPrimGens s σ then h.choose else ∅

lemma gens_eq {s : Finset (Fin r → ℤ)} {σ : PointedCone ℝ (Fin r → ℝ)} (h : IsPrimGens s σ) :
    gens σ = s := by
  have h' : ∃ s, IsPrimGens s σ := ⟨s, h⟩
  rw [gens, dif_pos h']
  exact h'.choose_spec.eq h

lemma isPrimGens_gens {σ : PointedCone ℝ (Fin r → ℝ)} (h : IsSimplicial σ) :
    IsPrimGens (gens σ) σ := by
  obtain ⟨s, hs⟩ := h.exists_isPrimGens
  rw [gens_eq hs]
  exact hs

end Primitive

section Coordinates

lemma exists_coord {s : Finset (Fin r → ℤ)} (hs : LinearIndepOn ℝ toReal (s : Set (Fin r → ℤ)))
    (w : Fin r → ℤ) :
    ∃ m : Fin r → ℚ, ∀ w' ∈ s, ratToReal m ⬝ᵥ toReal w' = if w' = w then 1 else 0 := by
  classical
  obtain ⟨m, -, hm, -⟩ := exists_face_functional hs (Finset.erase_subset w s)
  refine ⟨m, fun w' hw' => ?_⟩
  rw [hm w' hw']
  by_cases h : w' = w
  · simp [h]
  · simp [h, Finset.mem_erase, hw']

open Classical in
/-- A rational linear form that is `1` on `w` and `0` on the rest of `s`. -/
noncomputable def coord (s : Finset (Fin r → ℤ)) (w : Fin r → ℤ) : Fin r → ℚ :=
  if h : LinearIndepOn ℝ toReal (s : Set (Fin r → ℤ)) then (exists_coord h w).choose else 0

/-- The coordinate of `p` along `w` with respect to `s`. -/
noncomputable def crd (s : Finset (Fin r → ℤ)) (w : Fin r → ℤ) (p : Fin r → ℝ) : ℝ :=
  ratToReal (coord s w) ⬝ᵥ p

variable {s : Finset (Fin r → ℤ)}

lemma crd_toReal (hs : LinearIndepOn ℝ toReal (s : Set (Fin r → ℤ))) (w : Fin r → ℤ)
    {w' : Fin r → ℤ} (hw' : w' ∈ s) : crd s w (toReal w') = if w' = w then 1 else 0 := by
  rw [crd, coord, dif_pos hs]
  exact (exists_coord hs w).choose_spec w' hw'

lemma crd_toReal_int (s : Finset (Fin r → ℤ)) (w y : Fin r → ℤ) :
    crd s w (toReal y) = ((coord s w ⬝ᵥ toRat y : ℚ) : ℝ) :=
  ratToReal_dotProduct_toReal _ _

lemma crd_add (w : Fin r → ℤ) (p p' : Fin r → ℝ) : crd s w (p + p') = crd s w p + crd s w p' :=
  dotProduct_add _ _ _

lemma crd_sub (w : Fin r → ℤ) (p p' : Fin r → ℝ) : crd s w (p - p') = crd s w p - crd s w p' :=
  dotProduct_sub _ _ _

lemma crd_smul (w : Fin r → ℤ) (a : ℝ) (p : Fin r → ℝ) : crd s w (a • p) = a * crd s w p := by
  rw [crd, crd, dotProduct_smul, smul_eq_mul]

/-- The coordinate along `w ∈ s` of a combination of a subset `t` of `s`. -/
lemma crd_sum (hs : LinearIndepOn ℝ toReal (s : Set (Fin r → ℤ))) (w : Fin r → ℤ)
    {t : Finset (Fin r → ℤ)} (hts : t ⊆ s) (a : (Fin r → ℤ) → ℝ) :
    crd s w (∑ w' ∈ t, a w' • toReal w') = if w ∈ t then a w else 0 := by
  rw [crd, dotProduct_sum]
  simp_rw [dotProduct_smul, smul_eq_mul]
  rw [Finset.sum_congr rfl fun w' hw' => by rw [← crd, crd_toReal hs w (hts hw')]]
  simp [mul_ite, Finset.sum_ite_eq']

lemma mem_span_of_mem_cone {u : Fin r → ℝ} (hu : u ∈ cone s) :
    u ∈ Submodule.span ℝ (toReal '' (s : Set (Fin r → ℤ))) := by
  obtain ⟨c, -, rfl⟩ := mem_cone.mp hu
  exact Submodule.sum_mem _ fun w hw => Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, hw, rfl⟩)

/-- A point of the span of linearly independent integer vectors is the combination of them with its coordinates. -/
lemma eq_sum_crd (hs : LinearIndepOn ℝ toReal (s : Set (Fin r → ℤ))) {p : Fin r → ℝ}
    (hp : p ∈ Submodule.span ℝ (toReal '' (s : Set (Fin r → ℤ)))) :
    p = ∑ w ∈ s, crd s w p • toReal w := by
  classical
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w₀, hw₀, rfl⟩ := hx
    rw [Finset.sum_congr rfl fun w _ => by rw [crd_toReal hs w (Finset.mem_coe.mp hw₀)]]
    simp [ite_smul, Finset.sum_ite_eq, Finset.mem_coe.mp hw₀]
  | zero => simp [crd]
  | add x y _ _ hx hy =>
    conv_lhs => rw [hx, hy]
    simp only [crd_add, add_smul, Finset.sum_add_distrib]
  | smul a x _ hx =>
    conv_lhs => rw [hx]
    simp only [crd_smul, Finset.smul_sum, smul_smul]

/-- Coefficients of a combination of linearly independent integer vectors are determined. -/
lemma coeff_eq_crd (hs : LinearIndepOn ℝ toReal (s : Set (Fin r → ℤ))) {w : Fin r → ℤ} (hw : w ∈ s)
    (a : (Fin r → ℤ) → ℝ) : crd s w (∑ w' ∈ s, a w' • toReal w') = a w := by
  rw [crd_sum hs w subset_rfl, if_pos hw]

end Coordinates

section LatticePoints

/-- The lattice points of the half-open parallelepiped `{∑ a_w w : 0 ≤ a_w < 1}` spanned by `s`. -/
def latticePoints (s : Finset (Fin r → ℤ)) : Set (Fin r → ℤ) :=
  {y | ∃ a : (Fin r → ℤ) → ℝ, (∀ w ∈ s, 0 ≤ a w ∧ a w < 1) ∧ toReal y = ∑ w ∈ s, a w • toReal w}

lemma zero_mem_latticePoints (s : Finset (Fin r → ℤ)) : 0 ∈ latticePoints s :=
  ⟨0, fun _ _ => ⟨le_rfl, zero_lt_one⟩, by funext i; simp [toReal]⟩

/-- The half-open parallelepiped has finitely many lattice points. -/
lemma latticePoints_finite (s : Finset (Fin r → ℤ)) : (latticePoints s).Finite := by
  let B : Fin r → ℤ := fun i => ∑ w ∈ s, |w i|
  refine (Set.Finite.pi (t := fun i => Set.Icc (-B i) (B i)) fun i => Set.finite_Icc _ _).subset
    fun y ⟨a, ha, hy⟩ => ?_
  have key : ∀ i, |(y i : ℝ)| ≤ (B i : ℝ) := fun i => by
    have := congrFun hy i
    simp only [toReal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [this]
    push_cast [B]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w hw => ?_)
    rw [abs_mul, abs_of_nonneg (ha w hw).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (ha w hw).2.le
  refine Set.mem_univ_pi.mpr fun i => ⟨?_, ?_⟩
  · have h := (abs_le.mp (key i)).1
    exact_mod_cast h
  · have h := (abs_le.mp (key i)).2
    exact_mod_cast h

/-- If the cone on primitive linearly independent vectors `s` is regular, the parallelepiped of `s` has no lattice point but `0`. -/
lemma latticePoints_eq_of_isRegular {s : Finset (Fin r → ℤ)} (hs : IsPrimGens s (cone s))
    (h : IsRegular (cone s)) : latticePoints s = {0} := by
  classical
  obtain ⟨b, t, hbt⟩ := h
  have hstd : ∀ z : Fin r → ℤ, toReal z ∈ Submodule.span ℝ (Set.range (toReal ∘ b)) := fun z => by
    rw [← b.sum_repr z, toReal_sum']
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range (toReal ∘ b)) := by
    rintro x -
    rw [pi_eq_sum_univ x]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    convert hstd fun j => if i = j then 1 else 0 using 1
    funext j
    simp only [toReal]
    split_ifs <;> simp
  have hli : LinearIndependent ℝ (toReal ∘ b) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan (by
      rw [Fintype.card_fin, Module.finrank_fin_fun])
  have hprim : ∀ i, IsPrimitive (b i) := fun i k z hz => by
    have h1 : (1 : ℤ) = k * b.repr z i := by
      have := congrArg (fun x => b.repr x i) hz
      simp only [Module.Basis.repr_self, LinearEquiv.map_smul, Finsupp.single_eq_same,
        Finsupp.smul_apply, smul_eq_mul] at this
      exact this
    exact Nat.dvd_one.mp (Int.natCast_dvd.mp ⟨_, h1⟩)
  have hgen : IsPrimGens (t.image b) (cone s) := by
    refine ⟨fun w hw => ?_, ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
      exact hprim i
    · rw [Finset.coe_image]
      exact LinearIndepOn.image_of_comp b toReal (hli.linearIndepOn _)
    · rw [hbt, cone, Finset.coe_image]
  have hst : s = t.image b := hs.eq hgen
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨zero_mem_latticePoints s, fun y ⟨a, ha, hy⟩ => ?_⟩
  rw [hst, Finset.sum_image fun i _ j _ h => b.injective h] at hy
  have hy' : toReal y = ∑ j, (b.repr y j : ℝ) • (toReal ∘ b) j := by
    conv_lhs => rw [← b.sum_repr y]
    rw [toReal_sum']
    rfl
  have hcoef := Fintype.linearIndependent_iff.mp hli
    (fun j => (if j ∈ t then a (b j) else 0) - (b.repr y j : ℝ)) (by
      simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul]
      rw [← hy', Finset.sum_ite_mem, Finset.univ_inter, hy]
      simp)
  have hrepr : ∀ j, b.repr y j = 0 := fun j => by
    have hj := sub_eq_zero.mp (hcoef j)
    by_cases hjt : j ∈ t
    · rw [if_pos hjt] at hj
      have h0 := (ha (b j) (hst ▸ Finset.mem_image_of_mem b hjt)).1
      have h1 := (ha (b j) (hst ▸ Finset.mem_image_of_mem b hjt)).2
      rw [hj] at h0 h1
      have h0' : 0 ≤ b.repr y j := by exact_mod_cast h0
      have h1' : b.repr y j < 1 := by exact_mod_cast h1
      omega
    · rw [if_neg hjt] at hj
      exact_mod_cast hj.symm
  rw [← b.sum_repr y]
  simp [hrepr]

/-- If the parallelepiped of linearly independent vectors `s` has no lattice point but `0`, the cone on `s` is regular. -/
lemma isRegular_of_latticePoints {s : Finset (Fin r → ℤ)}
    (hs : LinearIndepOn ℝ toReal (s : Set (Fin r → ℤ))) (h : latticePoints s = {0}) :
    IsRegular (cone s) := by
  classical
  let P : Submodule ℤ (Fin r → ℤ) :=
    Submodule.span ℤ (Set.range fun w : (s : Set (Fin r → ℤ)) => (w : Fin r → ℤ))
  have hP : P = Submodule.span ℤ (s : Set (Fin r → ℤ)) := by
    simp only [P, Subtype.range_coe_subtype, Set.ofPred_mem_eq]
  have hliZ : LinearIndependent ℤ fun w : (s : Set (Fin r → ℤ)) => (w : Fin r → ℤ) :=
    LinearIndependent.of_comp toRealL (LinearIndependent.restrict_scalars' ℤ hs)
  have htf : Module.IsTorsionFree ℤ ((Fin r → ℤ) ⧸ P) := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun k q hkq => ?_
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective P q
    by_cases hk : k = 0
    · exact Or.inl hk
    right
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hP] at hkq
    rw [Submodule.Quotient.mk_eq_zero, hP]
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hkq
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    have hy : toReal y = ∑ w ∈ s, ((f w : ℝ) / k) • toReal w := by
      have h1 : (k : ℝ) • toReal y = ∑ w ∈ s, (f w : ℝ) • toReal w := by
        rw [← toReal_zsmul, ← hf, toReal_sum]
      calc toReal y = (k : ℝ)⁻¹ • ((k : ℝ) • toReal y) := by
            rw [smul_smul, inv_mul_cancel₀ hk', one_smul]
        _ = _ := by
            rw [h1, Finset.smul_sum]
            simp_rw [smul_smul, div_eq_inv_mul]
    have hz : y - ∑ w ∈ s, ⌊(f w : ℝ) / k⌋ • w ∈ latticePoints s := by
      refine ⟨fun w => Int.fract ((f w : ℝ) / k), fun w _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
      rw [toReal_sub, toReal_sum, hy, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← sub_smul, Int.self_sub_floor]
    rw [h, Set.mem_singleton_iff, sub_eq_zero] at hz
    rw [hz]
    exact Submodule.sum_mem _ fun w hw => Submodule.smul_mem _ _ (Submodule.subset_span hw)
  have : Module.Free ℤ ((Fin r → ℤ) ⧸ P) := Module.free_of_finite_type_torsion_free'
  obtain ⟨l, hl⟩ := Module.projective_lifting_property P.mkQ LinearMap.id P.mkQ_surjective
  obtain ⟨e, he1, -⟩ := ((LinearMap.exact_subtype_mkQ P).splitSurjectiveEquiv
    Subtype.val_injective) ⟨l, hl⟩
  let bP : Module.Basis (s : Set (Fin r → ℤ)) ℤ P := Module.Basis.span hliZ
  let bQ := Module.Free.chooseBasis ℤ ((Fin r → ℤ) ⧸ P)
  let bb := (bP.prod bQ).map e.symm
  have hcard : Fintype.card ((s : Set (Fin r → ℤ)) ⊕ Module.Free.ChooseBasisIndex ℤ ((Fin r → ℤ) ⧸ P)) = r :=
    (Module.finrank_eq_card_basis bb).symm.trans (Module.finrank_fin_fun ℤ)
  let eqv := Fintype.equivFinOfCardEq hcard
  let b := bb.reindex eqv
  have hb : ∀ w : (s : Set (Fin r → ℤ)), b (eqv (Sum.inl w)) = w := fun w => by
    have h1 := LinearMap.congr_fun he1 (bP w)
    simp only [Submodule.subtype_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.inl_apply, LinearEquiv.coe_coe] at h1
    simp only [b, bb, Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply,
      Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]
    rw [← h1, Module.Basis.span_apply]
  refine ⟨b, Finset.univ.image fun w : (s : Set (Fin r → ℤ)) => eqv (Sum.inl w), ?_⟩
  have hbt : b '' ((Finset.univ.image fun w : (s : Set (Fin r → ℤ)) => eqv (Sum.inl w) :
      Finset (Fin r)) : Set (Fin r)) = s := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp,
      show b ∘ (fun w : (s : Set (Fin r → ℤ)) => eqv (Sum.inl w)) = Subtype.val from funext hb,
      Subtype.range_coe]
  rw [hbt]
  rfl

/-- The cone on primitive linearly independent integer vectors `s` is regular exactly when the parallelepiped of `s` has no lattice point but `0`. -/
theorem isRegular_cone_iff {s : Finset (Fin r → ℤ)} (hs : IsPrimGens s (cone s)) :
    IsRegular (cone s) ↔ latticePoints s = {0} :=
  ⟨latticePoints_eq_of_isRegular hs, isRegular_of_latticePoints hs.2.1⟩

end LatticePoints

end Toric

end Singularity
