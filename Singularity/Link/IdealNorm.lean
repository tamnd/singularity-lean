/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Noetherian
import Singularity.Scheme.StalkIdeal
import Singularity.Statements.Link

/-!
# The values of ideals at points of `X^beth`

This file proves Proposition 7.1.6 of Volume 10, on the norm `|J|_w` of an ideal sheaf `J` at a point `w` of `X^beth` (`Singularity.BethPoint.idealNorm`). The norm is the supremum of `|f|_w` over the stalk `J_x` at the centre `x` of `w`.

## The proof

A multiplicative seminorm `v` bounded by `1` is nonarchimedean, since `v(a + b)^m ≤ (m + 1) max(v a, v b)^m` for every `m` (`Singularity.seminorm_add_le_max`). So the norm of a finitely generated ideal is attained at one of its elements (`Singularity.exists_seminormIdeal_eq`), the norm of a sum of ideals is the maximum of the norms, and the norm of a product is the product of the norms. An element `f` with `f^N + a_1 f^(N-1) + ... + a_N = 0` and `a_i ∈ I^i` has `v f ≤ |I|`, since otherwise `v(f)^N ≤ |I| v(f)^(N-1) < v(f)^N`. In a local ring where `v < 1` on the maximal ideal, a finitely generated ideal has norm smaller than `1` exactly when it is proper. On a scheme, taking stalks commutes with sums, products and powers of ideal sheaves (`Singularity.stalkIdeal_sup`, `Singularity.stalkIdeal_mul`), and the stalk is proper exactly at the points of the support.

## Main results

* `Singularity.seminormIdeal_sup`, `Singularity.seminormIdeal_mul`, `Singularity.seminormIdeal_pow`: the norm of a sum, a product and a power of ideals, for a multiplicative seminorm bounded by `1`.
* `Singularity.seminormIdeal_le_of_integral`: an element integral over `I` has value at most `|I|` (Proposition 7.1.6(3)).
* `Singularity.BethPoint.exists_idealNorm_eq`: `|J|_w` is attained at an element of the stalk (Proposition 7.1.6(1)).
* `Singularity.BethPoint.idealNorm_mul`, `Singularity.BethPoint.idealNorm_sup`, `Singularity.BethPoint.idealNorm_pow`, `Singularity.BethPoint.idealNorm_mono`: Proposition 7.1.6(2).
* `Singularity.BethPoint.idealNorm_lt_one_iff`: `|J|_w < 1` if and only if the centre of `w` is in the support of `J` (Proposition 7.1.6(4)).

## What is not proved

A point of `X^beth` in `Singularity.BethPoint` has no field for the point `ξ_w` of its kernel. So the second half of Proposition 7.1.6(4) is stated here as `Singularity.BethPoint.idealNorm_eq_zero_iff`: `|J|_w = 0` if and only if `J_x` is in the kernel of the seminorm. The form with the point `ξ_w` is `Singularity.BethPoint.idealNorm_eq_zero_iff_kernelPoint_mem` in `Singularity/Link/ValuationRing.lean`. Proposition 7.1.6(3) is stated here for one integral equation. The form with the integral closure of an ideal sheaf is in `Singularity/Link/IdealNormIntegral.lean`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry IsLocalRing

universe u

namespace Singularity

section Seminorm

variable {R : Type*} [CommRing R] (v : MulRingSeminorm R)

/-- The binomial bound `v(a + b)^m ≤ (m + 1) max(v a, v b)^m` for a multiplicative seminorm bounded by `1`. -/
theorem seminorm_add_pow_le (hv : ∀ x, v x ≤ 1) (a b : R) (m : ℕ) :
    v (a + b) ^ m ≤ (m + 1) * max (v a) (v b) ^ m := by
  rw [← map_pow, add_pow]
  calc v (∑ i ∈ Finset.range (m + 1), a ^ i * b ^ (m - i) * (m.choose i : R))
      ≤ ∑ i ∈ Finset.range (m + 1), v (a ^ i * b ^ (m - i) * (m.choose i : R)) :=
        Finset.le_sum_of_subadditive v (map_zero v).le (map_add_le_add v) _ _
    _ ≤ ∑ _i ∈ Finset.range (m + 1), max (v a) (v b) ^ m := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [map_mul, map_mul, map_pow, map_pow]
        calc v a ^ i * v b ^ (m - i) * v (m.choose i : R)
            ≤ max (v a) (v b) ^ i * max (v a) (v b) ^ (m - i) * 1 := by
              gcongr
              · exact le_max_left _ _
              · exact le_max_right _ _
              · exact hv _
          _ = max (v a) (v b) ^ m := by rw [mul_one, ← pow_add, Nat.add_sub_cancel' hi]
    _ = (m + 1) * max (v a) (v b) ^ m := by simp

/-- A multiplicative seminorm bounded by `1` is nonarchimedean. -/
theorem seminorm_add_le_max (hv : ∀ x, v x ≤ 1) (a b : R) : v (a + b) ≤ max (v a) (v b) := by
  have hM : 0 ≤ max (v a) (v b) := le_max_of_le_left (apply_nonneg v a)
  rcases hM.eq_or_lt with h0 | hpos
  · have h := seminorm_add_pow_le v hv a b 1
    rw [← h0] at h
    simpa [← h0] using h
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  obtain ⟨m, hm⟩ := Real.exists_natCast_add_one_lt_pow_of_one_lt ((one_lt_div hpos).mpr hc)
  rw [div_pow, lt_div_iff₀ (pow_pos hpos m)] at hm
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
  exact le_of_pow_le_pow_left₀ hm0 (hpos.trans hc).le ((seminorm_add_pow_le v hv a b m).trans hm.le)

/-- The norm of a finitely generated ideal for a multiplicative seminorm bounded by `1` is the seminorm of one of its elements. -/
theorem exists_seminormIdeal_eq (hv : ∀ x, v x ≤ 1) {I : Ideal R} (hI : I.FG) :
    ∃ g ∈ I, seminormIdeal v I = v g := by
  classical
  obtain ⟨s, rfl⟩ := hI
  obtain ⟨g, hg, hmax⟩ := (insert 0 s).exists_max_image v (Finset.insert_nonempty 0 s)
  have hgI : g ∈ Ideal.span (s : Set R) := by
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact zero_mem _
    · exact Ideal.subset_span hg
  have hle : ∀ f ∈ Ideal.span (s : Set R), v f ≤ v g := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx => exact hmax x (Finset.mem_insert_of_mem hx)
    | zero => simp
    | add x y _ _ hx hy => exact (seminorm_add_le_max v hv x y).trans (max_le hx hy)
    | smul r x _ hx =>
      rw [smul_eq_mul, map_mul]
      exact (mul_le_of_le_one_left (apply_nonneg v x) (hv r)).trans hx
  refine ⟨g, hgI, le_antisymm (ciSup_le fun f => hle f f.2) ?_⟩
  exact le_ciSup (f := fun f : Ideal.span (s : Set R) => v f)
    ⟨v g, by rintro _ ⟨f, rfl⟩; exact hle f f.2⟩ ⟨g, hgI⟩

variable {v}

theorem seminormIdeal_nonneg (I : Ideal R) : 0 ≤ seminormIdeal v I :=
  Real.iSup_nonneg fun _ => apply_nonneg v _

theorem le_seminormIdeal (hv : ∀ x, v x ≤ 1) {I : Ideal R} {f : R} (hf : f ∈ I) :
    v f ≤ seminormIdeal v I :=
  le_ciSup (f := fun g : I => v g) ⟨1, by rintro _ ⟨g, rfl⟩; exact hv g⟩ ⟨f, hf⟩

theorem seminormIdeal_le {I : Ideal R} {c : ℝ} (h : ∀ f ∈ I, v f ≤ c) :
    seminormIdeal v I ≤ c :=
  ciSup_le fun f => h f f.2

theorem seminormIdeal_le_one (hv : ∀ x, v x ≤ 1) (I : Ideal R) : seminormIdeal v I ≤ 1 :=
  seminormIdeal_le fun f _ => hv f

@[simp]
theorem seminormIdeal_bot : seminormIdeal v ⊥ = 0 :=
  le_antisymm (seminormIdeal_le fun f hf => by rw [(Submodule.mem_bot R).mp hf, map_zero])
    (seminormIdeal_nonneg ⊥)

theorem seminormIdeal_top (hv : ∀ x, v x ≤ 1) : seminormIdeal v ⊤ = 1 :=
  le_antisymm (seminormIdeal_le_one hv ⊤)
    (by simpa using le_seminormIdeal hv (Submodule.mem_top (x := (1 : R))))

theorem seminormIdeal_mono (hv : ∀ x, v x ≤ 1) {I J : Ideal R} (h : I ≤ J) :
    seminormIdeal v I ≤ seminormIdeal v J :=
  seminormIdeal_le fun _ hf => le_seminormIdeal hv (h hf)

/-- The norm of a sum of ideals is the maximum of the norms. -/
theorem seminormIdeal_sup (hv : ∀ x, v x ≤ 1) (I J : Ideal R) :
    seminormIdeal v (I ⊔ J) = max (seminormIdeal v I) (seminormIdeal v J) := by
  refine le_antisymm (seminormIdeal_le fun f hf => ?_)
    (max_le (seminormIdeal_mono hv le_sup_left) (seminormIdeal_mono hv le_sup_right))
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hf
  exact (seminorm_add_le_max v hv a b).trans
    (max_le_max (le_seminormIdeal hv ha) (le_seminormIdeal hv hb))

/-- The norm of a product of ideals is the product of the norms. -/
theorem seminormIdeal_mul (hv : ∀ x, v x ≤ 1) (I J : Ideal R) :
    seminormIdeal v (I * J) = seminormIdeal v I * seminormIdeal v J := by
  refine le_antisymm (seminormIdeal_le fun f hf => ?_) ?_
  · refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) fun x y hx hy => ?_
    · rw [map_mul]
      exact mul_le_mul (le_seminormIdeal hv ha) (le_seminormIdeal hv hb) (apply_nonneg v b)
        (seminormIdeal_nonneg I)
    · exact (seminorm_add_le_max v hv x y).trans (max_le hx hy)
  · rw [show seminormIdeal v I = ⨆ a : I, v a from rfl,
      Real.iSup_mul_of_nonneg (seminormIdeal_nonneg J)]
    refine ciSup_le fun a => ?_
    rw [show seminormIdeal v J = ⨆ b : J, v b from rfl, Real.mul_iSup_of_nonneg (apply_nonneg v _)]
    refine ciSup_le fun b => ?_
    rw [← map_mul]
    exact le_seminormIdeal hv (Ideal.mul_mem_mul a.2 b.2)

/-- The norm of a power of an ideal is the power of the norm. -/
theorem seminormIdeal_pow (hv : ∀ x, v x ≤ 1) (I : Ideal R) (n : ℕ) :
    seminormIdeal v (I ^ n) = seminormIdeal v I ^ n := by
  induction n with
  | zero => simpa using seminormIdeal_top hv
  | succ n ih => rw [pow_succ, seminormIdeal_mul hv, ih, pow_succ]

/-- The norm of an ideal is `0` if and only if the ideal is in the kernel of the seminorm. -/
theorem seminormIdeal_eq_zero_iff (hv : ∀ x, v x ≤ 1) {I : Ideal R} :
    seminormIdeal v I = 0 ↔ ∀ f ∈ I, v f = 0 :=
  ⟨fun h f hf => le_antisymm (h ▸ le_seminormIdeal hv hf) (apply_nonneg v f),
    fun h => le_antisymm (seminormIdeal_le fun f hf => (h f hf).le) (seminormIdeal_nonneg I)⟩

/-- Proposition 7.1.6(3): let `f^N + a_1 f^(N-1) + ... + a_N = 0` with `N ≥ 1` and `a_i ∈ I^i`.
Then `v f ≤ |I|`. -/
theorem seminormIdeal_le_of_integral (hv : ∀ x, v x ≤ 1) {I : Ideal R} {f : R} {N : ℕ}
    (hN : 0 < N) (a : ℕ → R) (ha : ∀ i ∈ Finset.Icc 1 N, a i ∈ I ^ i)
    (h : f ^ N + ∑ i ∈ Finset.Icc 1 N, a i * f ^ (N - i) = 0) : v f ≤ seminormIdeal v I := by
  have hpow := seminormIdeal_pow hv I
  have hc := seminormIdeal_nonneg (v := v) I
  generalize seminormIdeal v I = c at hpow hc ⊢
  by_contra hlt
  push Not at hlt
  have hf0 : 0 ≤ v f := apply_nonneg v f
  have hterm : ∀ i ∈ Finset.Icc 1 N, v (a i * f ^ (N - i)) ≤ c * v f ^ (N - 1) := by
    intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
    rw [map_mul, map_pow]
    calc v (a i) * v f ^ (N - i) ≤ c ^ i * v f ^ (N - i) :=
          mul_le_mul_of_nonneg_right ((le_seminormIdeal hv (ha i hi)).trans_eq (hpow i))
            (pow_nonneg hf0 _)
      _ = c * (c ^ (i - 1) * v f ^ (N - i)) := by
          rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel h1]
      _ ≤ c * (v f ^ (i - 1) * v f ^ (N - i)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc hlt.le _) (pow_nonneg hf0 _)) hc
      _ = c * v f ^ (N - 1) := by
          rw [← pow_add]
          congr 2
          omega
  have hsum : v (∑ i ∈ Finset.Icc 1 N, a i * f ^ (N - i)) ≤ c * v f ^ (N - 1) :=
    Finset.sum_induction _ (fun x => v x ≤ c * v f ^ (N - 1))
      (fun x y hx hy => (seminorm_add_le_max v hv x y).trans (max_le hx hy))
      (by rw [map_zero]; exact mul_nonneg hc (pow_nonneg hf0 _)) hterm
  have hle : v f * v f ^ (N - 1) ≤ c * v f ^ (N - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hN, ← map_pow, eq_neg_of_add_eq_zero_left h,
      map_neg_eq_map]
    exact hsum
  exact (le_of_mul_le_mul_right hle (pow_pos (hc.trans_lt hlt) _)).not_gt hlt

/-- In a local ring, let `v < 1` on the maximal ideal. A finitely generated ideal has norm smaller
than `1` if and only if it is proper. -/
theorem seminormIdeal_lt_one_iff [IsLocalRing R] (hv : ∀ x, v x ≤ 1)
    (hm : ∀ f ∈ maximalIdeal R, v f < 1) {I : Ideal R} (hI : I.FG) :
    seminormIdeal v I < 1 ↔ I ≠ ⊤ := by
  refine ⟨by rintro h rfl; exact h.ne (seminormIdeal_top hv), fun h => ?_⟩
  obtain ⟨g, hg, heq⟩ := exists_seminormIdeal_eq v hv hI
  rw [heq]
  exact hm g (le_maximalIdeal h hg)

end Seminorm

namespace BethPoint

variable {X : Scheme.{u}} (w : BethPoint X)

theorem idealNorm_nonneg (J : X.IdealSheafData) : 0 ≤ w.idealNorm J :=
  seminormIdeal_nonneg _

/-- Proposition 7.1.6(1): `|J|_w ≤ 1`. -/
theorem idealNorm_le_one (J : X.IdealSheafData) : w.idealNorm J ≤ 1 :=
  seminormIdeal_le_one w.le_one _

@[simp]
theorem idealNorm_top : w.idealNorm ⊤ = 1 := by
  simp only [idealNorm, norm, stalkIdeal_top]
  exact seminormIdeal_top w.le_one

@[simp]
theorem idealNorm_bot : w.idealNorm ⊥ = 0 := by
  simp only [idealNorm, norm, stalkIdeal_bot]
  exact seminormIdeal_bot

/-- Proposition 7.1.6(1): if `X` is locally Noetherian, then `|J|_w` is the value of an element of
the stalk of `J` at the centre. -/
theorem exists_idealNorm_eq [IsLocallyNoetherian X] (J : X.IdealSheafData) :
    ∃ g ∈ stalkIdeal J w.centre, w.idealNorm J = w.seminorm g :=
  exists_seminormIdeal_eq w.seminorm w.le_one (IsNoetherian.noetherian _)

/-- Proposition 7.1.6(2): if `I ≤ J`, then `|I|_w ≤ |J|_w`. -/
theorem idealNorm_mono {I J : X.IdealSheafData} (h : I ≤ J) : w.idealNorm I ≤ w.idealNorm J :=
  seminormIdeal_mono w.le_one (stalkIdeal_mono h _)

/-- Proposition 7.1.6(2): `|I + J|_w = max(|I|_w, |J|_w)`. -/
theorem idealNorm_sup (I J : X.IdealSheafData) :
    w.idealNorm (I ⊔ J) = max (w.idealNorm I) (w.idealNorm J) := by
  simp only [idealNorm, norm, stalkIdeal_sup]
  exact seminormIdeal_sup w.le_one _ _

/-- Proposition 7.1.6(2): `|I J|_w = |I|_w |J|_w`. -/
theorem idealNorm_mul (I J : X.IdealSheafData) :
    w.idealNorm (I * J) = w.idealNorm I * w.idealNorm J := by
  simp only [idealNorm, norm, stalkIdeal_mul]
  exact seminormIdeal_mul w.le_one _ _

/-- Proposition 7.1.6(2): `|J^n|_w = |J|_w^n`. -/
theorem idealNorm_pow (J : X.IdealSheafData) (n : ℕ) :
    w.idealNorm (J ^ n) = w.idealNorm J ^ n := by
  simp only [idealNorm, norm, stalkIdeal_pow]
  exact seminormIdeal_pow w.le_one _ _

/-- Proposition 7.1.6(4): if `X` is locally Noetherian, then `|J|_w < 1` if and only if the centre
of `w` is in the support of `J`. -/
theorem idealNorm_lt_one_iff [IsLocallyNoetherian X] {J : X.IdealSheafData} :
    w.idealNorm J < 1 ↔ w.centre ∈ J.support := by
  rw [← stalkIdeal_ne_top_iff]
  exact seminormIdeal_lt_one_iff w.le_one w.lt_one (IsNoetherian.noetherian _)

/-- Proposition 7.1.6(4): `|J|_w = 0` if and only if the stalk of `J` at the centre is in the
kernel of the seminorm. -/
theorem idealNorm_eq_zero_iff {J : X.IdealSheafData} :
    w.idealNorm J = 0 ↔ ∀ f ∈ stalkIdeal J w.centre, w.seminorm f = 0 :=
  seminormIdeal_eq_zero_iff w.le_one

end BethPoint

end Singularity
