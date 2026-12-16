/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.Toric.ConeComplexStar

/-!
# A regular support function from a regular projective subdivision

The toric step of the resolution of log regular schemes (Theorem 12.1.3 of Volume 10 of the
handbook, Kato [Kat94, Sections 9 and 10]) needs a regular subdivision of the cone complex of the
scheme given by an integral support function (`ConeComplex.HasRegularSupport`). This file
produces one from a regular subdivision `S` of a complex that is projective, that is, has a
compatible support function `φ` (`ConeComplex.Subdivision`).

## The proof

* The cone `σ_t` is a face of itself. So for each cone `σ'` of `S` in `σ_t`, the support
  function gives a rational form `m_{σ'}` with `m_{σ'} ≥ φ_t` on `σ_t` and equality exactly on
  `σ'`. A common denominator `D` for all the cells (`Toric.exists_pos_forall_dvd`) gives integral
  forms `ℓ_{σ'} = D m_{σ'}` (`Toric.exists_toReal_eq_smul_of_dvd`). They lie in `M_t` since
  `φ_t ≥ 0` on `σ_t`.
* Every point of `σ_t` lies in some cone `σ'`, so `min ℓ = D φ_t` on `σ_t`
  (`ConeComplex.Subdivision.exists_mem`). The compatibility `φ_s = φ_t ∘ incl` then gives
  the two inequalities of `ConeComplex.HasRegularSupport`.
* The normal cone of `ℓ_{σ'}` on `σ_t` is `σ'`: at a point `u` of it, `ℓ_{σ'}(u) ≤ D φ_t(u)`, so
  `m_{σ'}(u) = φ_t(u)` and `u ∈ σ'`. So the normal fan of `ℓ` is made of the faces of the cones
  of `S`, which are regular.

## Main results

* `ConeComplex.Subdivision.hasRegularSupport`: a regular projective subdivision of a complex
  gives a regular integral support function.
* `ConeComplex.Subdivision.exists_regularSupport`: the same, where the form of a cell `t` whose
  cone `σ_t` is a cone of `Σ_t` is the minimum of the forms of `t` on `σ_t`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open scoped Matrix

namespace Singularity

namespace Toric

/-- A finite family of positive integers has a positive common multiple. -/
theorem exists_pos_forall_dvd {ι : Type*} [Finite ι] (f : ι → ℕ) (hf : ∀ i, 0 < f i) :
    ∃ D, 0 < D ∧ ∀ i, f i ∣ D := by
  classical
  have := Fintype.ofFinite ι
  exact ⟨∏ i, f i, Finset.prod_pos fun i _ => hf i,
    fun i => Finset.dvd_prod_of_mem f (Finset.mem_univ i)⟩

/-- If `D₀ m` is integral, so is `D m` for every multiple `D` of `D₀`. -/
theorem exists_toReal_eq_smul_of_dvd {r : ℕ} {m : Fin r → ℚ} {D₀ D : ℕ} {L : Fin r → ℤ}
    (hL : toReal L = (D₀ : ℝ) • ratToReal m) (h : D₀ ∣ D) :
    ∃ L' : Fin r → ℤ, toReal L' = (D : ℝ) • ratToReal m := by
  obtain ⟨c, rfl⟩ := h
  refine ⟨(c : ℤ) • L, funext fun i => ?_⟩
  have hi := congrFun hL i
  simp only [toReal, ratToReal, Pi.smul_apply, smul_eq_mul] at hi ⊢
  push_cast
  rw [hi]
  ring

end Toric

open Toric

namespace ConeComplex

namespace Subdivision

variable {K : ConeComplex} (S : K.Subdivision)

/-- **A regular support function from a regular projective subdivision, with its minimum.** If a
complex has a subdivision into regular fans with a compatible support function, then it has a
regular integral support function: for each cell the forms `D m_{σ'}`, one for each cone `σ'`,
where `m_{σ'} ≥ φ_t` with equality exactly on `σ'`. If the cone `σ_t` itself is a cone of `Σ_t`,
its form `ℓ^t_i` is the minimum of the `ℓ^t_j` on all of `σ_t`. -/
theorem exists_regularSupport (hS : ∀ t, IsRegularFan (S.fan t)) :
    ∃ (n : K.Cell → ℕ) (ℓ : ∀ t, Fin (n t) → K.monoid t), (∀ t, 0 < n t) ∧
      (∀ s t (h : s ≤ t), ∀ u ∈ K.cone s,
        (∀ i, ∃ j, toReal (ℓ s j : Fin (K.rank s) → ℤ) ⬝ᵥ u ≤
          toReal (ℓ t i : Fin (K.rank t) → ℤ) ⬝ᵥ incl h u) ∧
        ∀ j, ∃ i, toReal (ℓ t i : Fin (K.rank t) → ℤ) ⬝ᵥ incl h u ≤
          toReal (ℓ s j : Fin (K.rank s) → ℤ) ⬝ᵥ u) ∧
      (∀ t, ∀ τ ∈ normalFan (K.cone t) (fun i => (ℓ t i : Fin (K.rank t) → ℤ)),
        Toric.IsRegular τ) ∧
      ∀ t, K.cone t ∈ S.fan t → ∃ i, ∀ j, ∀ u ∈ K.cone t,
        toReal (ℓ t i : Fin (K.rank t) → ℤ) ⬝ᵥ u ≤ toReal (ℓ t j : Fin (K.rank t) → ℤ) ⬝ᵥ u := by
  classical
  obtain ⟨φ, hφ, hφc⟩ := S.exists_support
  have hφ0 : ∀ t, ∀ u ∈ K.cone t, 0 ≤ φ t u := fun t u hu => (hφ t).1 u (by
    rw [support_faces]
    exact hu)
  have hm : ∀ t (σ : S.fan t), ∃ m : Fin (K.rank t) → ℚ, ∀ u ∈ K.cone t,
      φ t u ≤ ratToReal m ⬝ᵥ u ∧ (ratToReal m ⬝ᵥ u = φ t u ↔ u ∈ (σ : PointedCone ℝ _)) :=
    fun t σ => (hφ t).2 (K.cone t) (isFace_refl _) σ σ.2 (S.le_cone σ.2)
  choose m hm using hm
  have : ∀ t, Finite (S.fan t) := fun t => (S.isFan t).1.to_subtype
  have hD₀ : ∀ x : Σ t, S.fan t, ∃ D₀ : ℕ, 0 < D₀ ∧ ∃ L : Fin (K.rank x.1) → ℤ,
      toReal L = (D₀ : ℝ) • ratToReal (m x.1 x.2) := fun x => by
    obtain ⟨D₀, L, hD₀, hL⟩ := exists_toReal_eq_smul_ratToReal (m x.1 x.2)
    exact ⟨D₀, hD₀, L, hL⟩
  choose D₀ hD₀ L₀ hL₀ using hD₀
  obtain ⟨D, hD, hdvd⟩ := exists_pos_forall_dvd D₀ hD₀
  have hL : ∀ t (σ : S.fan t), ∃ L : Fin (K.rank t) → ℤ,
      toReal L = (D : ℝ) • ratToReal (m t σ) := fun t σ =>
    exists_toReal_eq_smul_of_dvd (hL₀ ⟨t, σ⟩) (hdvd ⟨t, σ⟩)
  choose L hL using hL
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hLu : ∀ t σ u, toReal (L t σ) ⬝ᵥ u = D * (ratToReal (m t σ) ⬝ᵥ u) := fun t σ u => by
    rw [hL, smul_dotProduct, smul_eq_mul]
  have hge : ∀ t σ, ∀ u ∈ K.cone t, D * φ t u ≤ toReal (L t σ) ⬝ᵥ u := fun t σ u hu => by
    rw [hLu]
    exact mul_le_mul_of_nonneg_left (hm t σ u hu).1 hD'.le
  have hfeq : ∀ t (σ : S.fan t), ∀ u ∈ (σ : PointedCone ℝ _),
      toReal (L t σ) ⬝ᵥ u = D * φ t u := fun t σ u hu => by
    rw [hLu, (hm t σ u (S.le_cone σ.2 hu)).2.2 hu]
  have hLM : ∀ t σ, L t σ ∈ K.monoid t := fun t σ => by
    rw [K.monoid_eq t]
    intro u hu
    exact (mul_nonneg hD'.le (hφ0 t u hu)).trans (hge t σ u hu)
  let e : ∀ t, Fin (Nat.card (S.fan t)) ≃ S.fan t := fun t => (Finite.equivFin (S.fan t)).symm
  have hmin : ∀ t, ∀ u ∈ K.cone t, ∃ i, toReal (L t (e t i)) ⬝ᵥ u = D * φ t u :=
    fun t u hu => by
      obtain ⟨σ, hσ, huσ⟩ := S.exists_mem hu
      refine ⟨(e t).symm ⟨σ, hσ⟩, ?_⟩
      rw [Equiv.apply_symm_apply]
      exact hfeq t ⟨σ, hσ⟩ u huσ
  refine ⟨fun t => Nat.card (S.fan t), fun t i => ⟨L t (e t i), hLM t _⟩, fun t => ?_,
    fun s t h u hu => ⟨fun i => ?_, fun j => ?_⟩, fun t τ hτ => ?_, fun t ht => ?_⟩
  · obtain ⟨i, -⟩ := hmin t 0 (zero_mem _)
    exact lt_of_le_of_lt (Nat.zero_le _) i.isLt
  · have hut := (mem_cone_iff h).1 hu
    obtain ⟨j, hj⟩ := hmin s u hu
    refine ⟨j, hj.trans_le ?_⟩
    rw [hφc h u hu]
    exact hge t (e t i) _ hut
  · have hut := (mem_cone_iff h).1 hu
    obtain ⟨i, hi⟩ := hmin t _ hut
    refine ⟨i, hi.trans_le ?_⟩
    rw [← hφc h u hu]
    exact hge s (e s j) u hu
  · obtain ⟨j, hj⟩ := hτ
    have hj' : IsFace τ (e t j : PointedCone ℝ _) := by
      convert hj using 1
      ext u
      rw [mem_normalCone]
      constructor
      · intro hu
        have huσ := S.le_cone (e t j).2 hu
        exact ⟨huσ, fun i => (hfeq t (e t j) u hu).trans_le (hge t (e t i) u huσ)⟩
      · rintro ⟨hu, hle⟩
        obtain ⟨i, hi⟩ := hmin t u hu
        have h1 : toReal (L t (e t j)) ⬝ᵥ u ≤ D * φ t u := (hle i).trans_eq hi
        have h2 := hge t (e t j) u hu
        rw [hLu] at h1 h2
        exact ((hm t (e t j) u hu).2).1 (mul_left_cancel₀ hD'.ne' (le_antisymm h1 h2))
    exact hS t τ ((S.isFan t).2.2.1 _ (e t j).2 τ hj')
  · refine ⟨(e t).symm ⟨K.cone t, ht⟩, fun j u hu => ?_⟩
    change toReal (L t (e t ((e t).symm ⟨K.cone t, ht⟩))) ⬝ᵥ u ≤ toReal (L t (e t j)) ⬝ᵥ u
    rw [Equiv.apply_symm_apply, hfeq t ⟨K.cone t, ht⟩ u hu]
    exact hge t (e t j) u hu

/-- **A regular support function from a regular projective subdivision.** If a complex has a
subdivision into regular fans with a compatible support function, then it has a regular
integral support function (`ConeComplex.Subdivision.exists_regularSupport`). -/
theorem hasRegularSupport (hS : ∀ t, IsRegularFan (S.fan t)) : K.HasRegularSupport :=
  let ⟨n, ℓ, hn, hcomp, hreg, _⟩ := S.exists_regularSupport hS
  ⟨n, ℓ, hn, hcomp, hreg⟩

end Subdivision

end ConeComplex

end Singularity
