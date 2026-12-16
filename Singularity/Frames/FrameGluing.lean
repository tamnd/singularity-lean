/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.FrameLogFns
import Singularity.Patching.PL
import Singularity.Statements.FramePatching

/-!
# Gluing in the patching system of a frame: the normalized PL function

This file proves the first step of the proof of P1 (gluing, Question 11.3.4 of Volume 10 of the handbook) for the patching system `G(A)` of a link frame `A`. P1 asks to glue two models `s` and `t` that match on a band `x ≤ ψ ≤ y` of a PL function `ψ`. The first step normalizes `ψ`: a rational level `c` with `x < c < y` is moved to level `0`, and `ψ - c` is written as `(1/d) (log |a| - log |b|)` for stable ideals `a` and `b` of the cube frame `A_S` and a positive integer `d`.

The move to level `0` is a statement about any patching system. The presentation `ψ - (c - 0)` of `ψ - c` adds the constant `c` to one side of the presentation of `ψ`, and a model sees the constant wherever it is valid, so it sees the new presentation exactly where it sees the old one (`PatchingSystem.visPL_shift`). So P1 follows from P1 for bands around level `0` (`PatchingSystem.gluing_of_gluingAtZero`).

For `G(A)` the two sides of the presentation are log functions `q log |J|` and `q' log |J'|` with stable `J`, `J'` (`FrameSystem.mem_Φ_iff_cube`). With `q = m/d` and `q' = n/d` this is `(1/d) (log |J^m| - log |J'^n|)`, and `J^m`, `J'^n` are stable (Proposition 11.1.5(3)). The constant `-1` is a log function, so the shift by `c` is absorbed into `J` or `J'`, which is the power of `π` of the book. In the form of norms, `|a| = e^{d (ψ - c)} |b|` on `L_S`, so `ψ ≤ c` exactly where `|a| ≤ |b|`.

## Main definitions

* `PatchingSystem.PLFun.shift`: the PL function `ψ - c`, with the constant `c` added to one side of the presentation.
* `PatchingSystem.GluingAtZero`: P1 for bands `x ≤ ψ ≤ y` with `x < 0 < y`.

## Main results

* `PatchingSystem.visPL_shift`: a model sees `ψ - c` exactly where it sees `ψ`.
* `PatchingSystem.gluing_of_gluingAtZero`: P1 follows from P1 for bands around level `0`.
* `LinkFrame.FrameSystem.exists_mul_eval_eq_log_sub_log`: `d ψ = log |a| - log |b|` on `L_S`.
* `LinkFrame.FrameSystem.exists_idealNorm_eq_exp_mul`: for a rational level `c` in `(x, y)`, `|a| = e^{d (ψ - c)} |b|` on `L_S`.
* `LinkFrame.FrameSystem.exists_rat_level`: P.b1, a rational level `c` in `(x, y)` with `ψ ≤ c` exactly where `|a| ≤ |b|` and `ψ < c` exactly where `|a| < |b|`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u v

open Set

namespace Singularity

namespace Patching

namespace PatchingSystem

variable {G : PatchingSystem.{u, v}} {S : Finset Var}

open PLFun

namespace PLFun

/-- The PL function `ψ - c` for a rational `c`, as the difference of `ψ` and the constant `c`. -/
def shift (ψ : G.PLFun S) (c : ℚ) : G.PLFun S :=
  sub ψ (const c)

@[simp] theorem eval_shift (ψ : G.PLFun S) (c : ℚ) (z : G.L S) :
    (ψ.shift c).eval z = ψ.eval z - c := by
  simp [shift]

end PLFun

/-- A model sees a PL function only where it is valid (V1). -/
theorem visPL_subset_val (s : G.M S) (ψ : G.PLFun S) : G.VisPL s ψ ⊆ G.Val s :=
  fun _ hz => G.vis_subset_val s ψ.pos_mem hz.1

/-- A model sees `ψ - c` exactly where it sees `ψ`: it sees the constant `c` on its valid locus. -/
@[simp] theorem visPL_shift (s : G.M S) (ψ : G.PLFun S) (c : ℚ) :
    G.VisPL s (ψ.shift c) = G.VisPL s ψ := by
  rw [PLFun.shift, visPL_sub, inter_eq_left]
  exact (visPL_subset_val s ψ).trans (val_subset_visPL_const s c)

variable (G) in
/-- P1 for bands around level `0`: two models that match on a band `x ≤ ψ ≤ y` of a PL function with `x < 0 < y` glue to one model. -/
def GluingAtZero : Prop :=
  ∀ {S : Finset Var} (C : Set (G.L S)) (ψ : G.PLFun S) (x y : ℝ) (s t : G.M S), x < 0 → 0 < y →
    C ∩ {z | ψ.eval z ≤ y} ⊆ G.VisPL s ψ → C ∩ {z | x ≤ ψ.eval z} ⊆ G.VisPL t ψ →
    C ∩ {z | x ≤ ψ.eval z ∧ ψ.eval z ≤ y} ⊆ G.Mt s t →
    ∃ r : G.M S, C ∩ {z | ψ.eval z ≤ y} ⊆ G.Mt r s ∧ C ∩ {z | x ≤ ψ.eval z} ⊆ G.Mt r t

/-- P1 follows from P1 for bands around level `0`. For a band `x ≤ ψ ≤ y` take a rational `c` with `x < c < y` and glue along the band `x - c ≤ ψ - c ≤ y - c` of `ψ - c`, which a model sees exactly where it sees `ψ` (`visPL_shift`). -/
theorem gluing_of_gluingAtZero (h : G.GluingAtZero) : G.Gluing := by
  intro S C ψ x y s t hxy hs ht hst
  obtain ⟨c, hxc, hcy⟩ := exists_rat_btwn hxy
  have hle : ∀ u : ℝ, {z | (ψ.shift c).eval z ≤ u - c} = {z | ψ.eval z ≤ u} := fun u => by
    ext z
    simp
  have hge : ∀ u : ℝ, {z | u - c ≤ (ψ.shift c).eval z} = {z | u ≤ ψ.eval z} := fun u => by
    ext z
    simp
  have hband : {z | x - c ≤ (ψ.shift c).eval z ∧ (ψ.shift c).eval z ≤ y - c} =
      {z | x ≤ ψ.eval z ∧ ψ.eval z ≤ y} := by
    ext z
    simp
  obtain ⟨r, hr₁, hr₂⟩ := h C (ψ.shift c) (x - c) (y - c) s t (by linarith) (by linarith)
    (by rw [hle, visPL_shift]; exact hs) (by rw [hge, visPL_shift]; exact ht)
    (by rw [hband]; exact hst)
  exact ⟨r, by rwa [hle] at hr₁, by rwa [hge] at hr₂⟩

end PatchingSystem

end Patching

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

namespace FrameSystem

open Patching Patching.PatchingSystem

variable {p : ℕ} (G : A.FrameSystem p) {S : Finset Var}

/-- A PL function on `L_S` is `(1/d) (log |a| - log |b|)` for stable ideals `a` and `b` of the cube frame `A_S` and a positive integer `d`. The sides of the presentation are `q log |J|` and `q' log |J'|`; with `q = m/d` and `q' = n/d` take `a = J^m` and `b = J'^n`. -/
theorem exists_mul_eval_eq_log_sub_log (ψ : G.sys.PLFun S) :
    ∃ (d : ℕ) (a b : (G.cube S).frame.X.IdealSheafData), 0 < d ∧ (G.cube S).frame.IsStable a ∧
      (G.cube S).frame.IsStable b ∧ ∀ z, (d : ℝ) * ψ.eval z =
        Real.log ((G.cubeLink S z).1.idealNorm a) - Real.log ((G.cubeLink S z).1.idealNorm b) := by
  obtain ⟨q, J, hq, hJ, hpos⟩ := (G.mem_Φ_iff_cube _).1 ψ.pos_mem
  obtain ⟨q', J', hq', hJ', hneg⟩ := (G.mem_Φ_iff_cube _).1 ψ.neg_mem
  obtain ⟨m, n, d, -, -, hd, rfl, rfl⟩ := exists_nat_div_eq_of_pos hq hq'
  refine ⟨d, J ^ m, J' ^ n, hd, hJ.pow m, hJ'.pow n, fun z => ?_⟩
  rw [PLFun.eval, hpos, hneg, BethPoint.idealNorm_pow, BethPoint.idealNorm_pow, Real.log_pow,
    Real.log_pow]
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  push_cast
  field_simp

/-- For a rational level `c`, `|a| = e^{d (ψ - c)} |b|` on `L_S` for stable ideals `a` and `b` of the cube frame `A_S` and a positive integer `d`: apply `exists_mul_eval_eq_log_sub_log` to `ψ - c`. The norms of stable ideals are positive, so the logarithms can be removed. -/
theorem exists_idealNorm_eq_exp_mul (ψ : G.sys.PLFun S) (c : ℚ) :
    ∃ (d : ℕ) (a b : (G.cube S).frame.X.IdealSheafData), 0 < d ∧ (G.cube S).frame.IsStable a ∧
      (G.cube S).frame.IsStable b ∧ ∀ z, (G.cubeLink S z).1.idealNorm a =
        Real.exp ((d : ℝ) * (ψ.eval z - c)) * (G.cubeLink S z).1.idealNorm b := by
  obtain ⟨d, a, b, hd, ha, hb, h⟩ := G.exists_mul_eval_eq_log_sub_log (ψ.shift c)
  refine ⟨d, a, b, hd, ha, hb, fun z => ?_⟩
  have hpa := idealNorm_pos ha (G.cubeLink S z).1
  have hpb := idealNorm_pos hb (G.cubeLink S z).1
  rw [← PLFun.eval_shift, h z, Real.exp_sub, Real.exp_log hpa, Real.exp_log hpb,
    div_mul_cancel₀ _ hpb.ne']

/-- P.b1, the normalized PL function for P1 on `G(A)`. For a PL function `ψ` on `L_S` and `x < y` there are a rational level `c` with `x < c < y`, a positive integer `d` and stable ideals `a` and `b` of the cube frame `A_S` with `|a| = e^{d (ψ - c)} |b|` on `L_S`. So `ψ ≤ c` exactly where `|a| ≤ |b|`, and `ψ < c` exactly where `|a| < |b|`. -/
theorem exists_rat_level (ψ : G.sys.PLFun S) {x y : ℝ} (hxy : x < y) :
    ∃ (c : ℚ) (d : ℕ) (a b : (G.cube S).frame.X.IdealSheafData), x < c ∧ (c : ℝ) < y ∧ 0 < d ∧
      (G.cube S).frame.IsStable a ∧ (G.cube S).frame.IsStable b ∧
      (∀ z, (G.cubeLink S z).1.idealNorm a =
        Real.exp ((d : ℝ) * (ψ.eval z - c)) * (G.cubeLink S z).1.idealNorm b) ∧
      (∀ z, ψ.eval z ≤ c ↔ (G.cubeLink S z).1.idealNorm a ≤ (G.cubeLink S z).1.idealNorm b) ∧
      ∀ z, ψ.eval z < c ↔ (G.cubeLink S z).1.idealNorm a < (G.cubeLink S z).1.idealNorm b := by
  obtain ⟨c, hxc, hcy⟩ := exists_rat_btwn hxy
  obtain ⟨d, a, b, hd, ha, hb, h⟩ := G.exists_idealNorm_eq_exp_mul ψ c
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  refine ⟨c, d, a, b, hxc, hcy, hd, ha, hb, h, fun z => ?_, fun z => ?_⟩
  · have hpb := idealNorm_pos hb (G.cubeLink S z).1
    rw [h z, mul_le_iff_le_one_left hpb, ← Real.exp_zero, Real.exp_le_exp]
    constructor
    · intro hz
      exact mul_nonpos_of_nonneg_of_nonpos hd'.le (by linarith)
    · intro hz
      by_contra hc
      linarith [mul_pos hd' (sub_pos.2 (not_le.1 hc))]
  · have hpb := idealNorm_pos hb (G.cubeLink S z).1
    rw [h z, mul_lt_iff_lt_one_left hpb, ← Real.exp_zero, Real.exp_lt_exp]
    constructor
    · intro hz
      exact mul_neg_of_pos_of_neg hd' (by linarith)
    · intro hz
      by_contra hc
      linarith [mul_nonneg hd'.le (sub_nonneg.2 (not_lt.1 hc))]

end FrameSystem

end LinkFrame

end Singularity
