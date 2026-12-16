/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Patching.Slice
import Singularity.Patching.Saturated
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Charts near a level fibre from a frozen slice

This file reduces the charts near level fibres hypothesis P8 of a patching system to a statement over finitely many frozen variables. Suppose a model `W ∈ M_U` sees a log function `f` of `L_∅` at every point of `L_U` over the level fibre of `w` where each coordinate `ℓ_u`, `u ∈ U`, takes a fixed value `c_u ∈ (-N_u, 0)`. With slice gluing P2 and independent thickening P6, some model on `L_∅` sees `f` on a neighbourhood of the level fibre of `w`.

The proof has three steps. Pick `U₁ ⊆ U` so that `-1` and the `c_u`, `u ∈ U₁`, are linearly independent over `ℚ` and span the other `c_u`. Slicing along `U \ U₁` with rational combinations of the coordinates gives a model on `L_{U₁}` that sees `f` where the coordinates are `c`. These `|U₁| + 1` log functions have independent values there, so P6 thickens the model to see `f` on a neighbourhood. A compactness argument then moves `c` to a rational point, and slicing along `U₁` at constants finishes.

## Main results

* `PatchingSystem.exists_subset_linearIndependent_span`: the choice of `U₁`.
* `PatchingSystem.exists_isUnivSeen_eval_eq_of_mem_span`: rational combinations of `-1` and the coordinates as universally seen PL functions.
* `PatchingSystem.exists_levelFibre_subset_interior_vis`: the reduction of P8 at one point and one log function.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u v

open Set

namespace Singularity

namespace Patching

namespace PatchingSystem

variable {G : PatchingSystem.{u, v}}

open PLFun

/-- Given values `c_u` for `u ∈ U`, some `U₁ ⊆ U` has `-1` and the `c_u`, `u ∈ U₁`, linearly independent over `ℚ`, and every `c_u`, `u ∈ U`, in their span. -/
theorem exists_subset_linearIndependent_span (U : Finset Var) (c : Var → ℝ) :
    ∃ U₁ ⊆ U, LinearIndependent ℚ
        (Fin.cons (-1) (fun i => c (U₁.equivFin.symm i)) : Fin (U₁.card + 1) → ℝ) ∧
      ∀ u ∈ U, c u ∈ Submodule.span ℚ (insert (-1 : ℝ) (c '' (U₁ : Set Var))) := by
  classical
  let v : Option Var → ℝ := fun o => o.elim (-1) c
  obtain ⟨b, hbt, hnb, hspan, hb⟩ := exists_linearIndepOn_extension
    ((linearIndepOn_singleton_iff ℚ (v := v) (i := none)).2 (by norm_num [v]))
    (singleton_subset_iff.2 (mem_insert none (some '' (U : Set Var))))
  obtain ⟨U₁, hmem⟩ : ∃ U₁ : Finset Var, ∀ u, u ∈ U₁ ↔ u ∈ U ∧ some u ∈ b :=
    ⟨U.filter (fun u => some u ∈ b), fun u => Finset.mem_filter⟩
  refine ⟨U₁, fun u hu => ((hmem u).1 hu).1, ?_, fun u hu => ?_⟩
  · let e : Fin (U₁.card + 1) → Option Var :=
      Fin.cons none (fun i => some (U₁.equivFin.symm i : Var))
    have he : ∀ j, e j ∈ b := by
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa [e] using hnb (mem_singleton none)
      · simpa [e] using ((hmem _).1 (U₁.equivFin.symm i).2).2
    have hinj : Function.Injective e := Fin.cons_injective_of_injective
      (by rintro ⟨i, hi⟩; exact Option.some_ne_none _ hi)
      ((Option.some_injective _).comp (Subtype.val_injective.comp U₁.equivFin.symm.injective))
    convert hb.linearIndependent.comp (fun j => (⟨e j, he j⟩ : b))
      (fun i j hij => hinj (congrArg Subtype.val hij)) using 1
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp [e, v]
  · have h1 : v '' b ⊆ insert (-1 : ℝ) (c '' (U₁ : Set Var)) := by
      rintro _ ⟨o, ho, rfl⟩
      rcases o with _ | x
      · exact mem_insert _ _
      · have hx : x ∈ U := by
          rcases hbt ho with h | ⟨x', hx', h⟩
          · exact absurd h (Option.some_ne_none x)
          · obtain rfl := Option.some_injective _ h
            exact hx'
        exact mem_insert_of_mem _ ⟨x, (hmem x).2 ⟨hx, ho⟩, rfl⟩
    exact Submodule.span_mono h1 (hspan ⟨some u, mem_insert_of_mem _ ⟨u, hu, rfl⟩, rfl⟩)

/-- On a set `C ⊆ L_S` where each coordinate `ℓ_u`, `u ∈ S`, takes the value `c_u`, every element of the `ℚ`-span of `-1` and the `c_u` is the value on `C` of a universally seen PL function. -/
theorem exists_isUnivSeen_eval_eq_of_mem_span {S : Finset Var} {C : Set (G.L S)} {c : Var → ℝ}
    (hC : ∀ z ∈ C, ∀ u ∈ S, G.coord S u z = c u) {x : ℝ}
    (hx : x ∈ Submodule.span ℚ (insert (-1 : ℝ) (c '' (S : Set Var)))) :
    ∃ ψ : G.PLFun S, ψ.IsUnivSeen ∧ ∀ z ∈ C, ψ.eval z = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨u, hu, rfl⟩
    · exact ⟨PLFun.const (-1), isUnivSeen_const _, fun z _ => by simp⟩
    · exact ⟨PLFun.coord u hu, isUnivSeen_coord hu, fun z hz => by
        rw [eval_coord]
        exact hC z hz u hu⟩
  | zero => exact ⟨PLFun.const 0, isUnivSeen_const _, fun z _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨ψ, hψ, hψx⟩ := hx
    obtain ⟨φ, hφ, hφy⟩ := hy
    exact ⟨PLFun.add ψ φ, hψ.add hφ, fun z hz => by rw [eval_add, hψx z hz, hφy z hz]⟩
  | smul a x _ hx =>
    obtain ⟨ψ, hψ, hψx⟩ := hx
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · exact ⟨PLFun.negate (PLFun.smul (-a) (neg_pos.2 ha) ψ), (hψ.smul _ _).negate,
        fun z hz => by
          rw [eval_negate, eval_smul, hψx z hz, Rat.smul_def]
          push_cast
          ring⟩
    · exact ⟨PLFun.const 0, isUnivSeen_const _, fun z _ => by simp⟩
    · exact ⟨PLFun.smul a ha ψ, hψ.smul a ha, fun z hz => by
        rw [eval_smul, hψx z hz, Rat.smul_def]⟩

/-- P8 at one point from a frozen slice. Let `f ∈ Φ_∅` and `w ∈ L_∅`, and let `W ∈ M_U` see `f` at every point of `L_U` over the level fibre of `w` where each coordinate `ℓ_u`, `u ∈ U`, equals `c_u ∈ (-N_u, 0)`. With slice gluing P2 and independent thickening P6 (the hypothesis `hthick`, the field `thickening` of `Hypotheses`), some model on `L_∅` sees `f` on a neighbourhood of the level fibre of `w`. -/
theorem exists_levelFibre_subset_interior_vis (hslice : G.SliceGluingProperty)
    (hthick : ∀ {S : Finset Var} (Z : G.M S) (ψ : G.L S → ℝ), ψ ∈ G.Φ S →
      ∀ C : Set (G.L S), C ⊆ G.Vis Z ψ →
      (∀ z ∈ C, ∃ f : Fin (S.card + 1) → (G.L S → ℝ), (∀ j, f j ∈ G.Φ S) ∧
        (∀ j, z ∈ G.Vis Z (f j)) ∧ LinearIndependent ℚ (fun j => f j z)) →
      ∃ Z' : G.M S, C ⊆ interior (G.Vis Z' ψ) ∧ G.Vis Z ψ ⊆ G.Mt Z' Z)
    {w : G.L ∅} {f : G.L ∅ → ℝ} (hf : f ∈ G.Φ ∅) {U : Finset Var} {c : Var → ℝ} (W : G.M U)
    (hc : ∀ u ∈ U, -u.bound < c u ∧ c u < 0)
    (hW : ∀ z : G.L U, G.base z ∈ G.levelFibre w → (∀ u ∈ U, G.coord U u z = c u) →
      z ∈ G.Vis W (fun z => f (G.base z))) :
    ∃ s : G.M ∅, G.levelFibre w ⊆ interior (G.Vis s f) := by
  obtain ⟨U₁, hU₁, hind, hspan⟩ := exists_subset_linearIndependent_span U c
  obtain ⟨C, hC⟩ : ∃ C : Set (G.L U₁), ∀ z, z ∈ C ↔
      G.base z ∈ G.levelFibre w ∧ ∀ u ∈ U₁, G.coord U₁ u z = c u := ⟨_, fun _ => Iff.rfl⟩
  have hCc : ∀ z ∈ C, ∀ u ∈ U₁, G.coord U₁ u z = c u := fun z hz => ((hC z).1 hz).2
  have hlam : (fun z : G.L U₁ => f (G.base z)) ∈ G.Φ U₁ := G.comp_mem _ hf
  -- Slice `W` along `ℓ_u = c_u`, `u ∈ U \ U₁`, with `c_u` written through `-1` and `ℓ_u`, `u ∈ U₁`.
  have hm : ∀ u, ∃ ψ : G.PLFun U₁, ψ.IsUnivSeen ∧ (u ∈ U → ∀ z ∈ C, ψ.eval z = c u) := by
    intro u
    by_cases hu : u ∈ U
    · obtain ⟨ψ, hψ, hψc⟩ := exists_isUnivSeen_eval_eq_of_mem_span hCc (hspan u hu)
      exact ⟨ψ, hψ, fun _ => hψc⟩
    · exact ⟨PLFun.const 0, isUnivSeen_const 0, fun h => absurd h hu⟩
  choose m hmu hmc using hm
  obtain ⟨Z₁, hZ₁, -⟩ := slice hslice hU₁ hlam m (fun u _ => (hmu u).isDominated hlam) W
    (G.nonempty U₁).some
  have hCZ₁ : C ⊆ G.Vis Z₁ (fun z => f (G.base z)) := by
    intro z hz
    refine (hZ₁ z (fun u hu => ?_) (fun x hx => ?_)).1
    · rw [hmc u (Finset.mem_sdiff.1 hu).1 z hz]
      exact hc u (Finset.mem_sdiff.1 hu).1
    · show x ∈ G.Vis W (fun x => f (G.base (G.proj hU₁ x)))
      simp only [base_proj]
      refine hW x ?_ (fun u hu => ?_)
      · rw [← base_proj hU₁ x, hx.1]
        exact ((hC z).1 hz).1
      · by_cases hu₁ : u ∈ U₁
        · rw [← G.coord_proj hU₁ hu₁, hx.1]
          exact hCc z hz u hu₁
        · rw [hx.2 u (Finset.mem_sdiff.2 ⟨hu, hu₁⟩)]
          exact hmc u hu z hz
  -- Thicken along the independent values `-1` and `c_u`, `u ∈ U₁`.
  obtain ⟨Z₂, hZ₂, -⟩ := hthick Z₁ _ hlam C hCZ₁ (fun z hz => by
    have hz' := G.vis_subset_val Z₁ hlam (hCZ₁ hz)
    refine ⟨(Fin.cons (fun _ => (-1 : ℝ)) (fun i => G.coord U₁ (U₁.equivFin.symm i)) :
      Fin (U₁.card + 1) → G.L U₁ → ℝ), fun j => ?_, fun j => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) j
      · simpa only [Fin.cons_zero] using G.neg_one_mem U₁
      · simpa only [Fin.cons_succ] using G.coord_mem (U₁.equivFin.symm i).2
    · refine Fin.cases ?_ (fun i => ?_) j
      · simpa only [Fin.cons_zero] using G.val_subset_neg_one Z₁ hz'
      · simpa only [Fin.cons_succ] using G.val_subset_coord Z₁ (U₁.equivFin.symm i).2 hz'
    · convert hind using 1
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [Fin.cons_zero]
      · simp only [Fin.cons_succ]
        exact hCc z hz _ (U₁.equivFin.symm i).2)
  -- Move `c` to a rational point `q` near which the slices stay inside the thickened chart.
  let Ψ : G.L U₁ → (U₁ → ℝ) := fun z u => G.coord U₁ u z
  have hΨ : Continuous Ψ := continuous_pi fun u => continuous_coord u.2
  have hE : IsCompact (G.base ⁻¹' G.levelFibre w ∩
      (interior (G.Vis Z₂ (fun z => f (G.base z))))ᶜ) :=
    (((isClosed_levelFibre w).preimage continuous_base).inter
      isOpen_interior.isClosed_compl).isCompact
  have hcE : (fun u : U₁ => c u) ∉ Ψ '' (G.base ⁻¹' G.levelFibre w ∩
      (interior (G.Vis Z₂ (fun z => f (G.base z))))ᶜ) := by
    rintro ⟨z, ⟨hzF, hzN⟩, hzc⟩
    exact hzN (hZ₂ ((hC z).2 ⟨hzF, fun u hu => congrFun hzc ⟨u, hu⟩⟩))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hE.image hΨ).isClosed.isOpen_compl _ hcE
  have hq : ∀ u, ∃ q : ℚ, u ∈ U → -u.bound < q ∧ (q : ℝ) < 0 ∧ |(q : ℝ) - c u| < δ := by
    intro u
    by_cases hu : u ∈ U
    · obtain ⟨h₁, h₂⟩ := hc u hu
      obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn
        (show max (-u.bound) (c u - δ) < min 0 (c u + δ) by
          simp only [max_lt_iff, lt_min_iff]
          exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
      obtain ⟨hq₃, hq₄⟩ := max_lt_iff.1 hq₁
      obtain ⟨hq₅, hq₆⟩ := lt_min_iff.1 hq₂
      exact ⟨q, fun _ => ⟨hq₃, hq₅, abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩⟩⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose q hq using hq
  have hK : ∀ w' ∈ G.levelFibre w, ∀ u ∈ U₁ \ ∅,
      -u.bound < (PLFun.const (q u) : G.PLFun ∅).eval w' ∧
        (PLFun.const (q u) : G.PLFun ∅).eval w' < 0 := by
    intro w' _ u hu
    rw [eval_const]
    obtain ⟨h₁, h₂, -⟩ := hq u (hU₁ (Finset.mem_sdiff.1 hu).1)
    exact ⟨h₁, h₂⟩
  have hKΓ : ∀ w' ∈ G.levelFibre w, G.sliceSet (Finset.empty_subset U₁) (U₁ \ ∅)
      (fun u => (PLFun.const (q u) : G.PLFun ∅).eval) w' ⊆
        interior (G.Vis Z₂ (fun z => f (G.base z))) := by
    intro w' hw' z hz
    by_contra hzN
    have hzu : ∀ u : U₁, G.coord U₁ u z = q u := fun u => by
      rw [hz.2 u (Finset.mem_sdiff.2 ⟨u.2, Finset.notMem_empty _⟩)]
      exact eval_const _ _
    have hzb : Ψ z ∈ Metric.ball (fun u : U₁ => c u) δ := by
      rw [Metric.mem_ball, dist_pi_lt_iff hδ]
      intro u
      show dist (G.coord U₁ u z) (c u) < δ
      rw [Real.dist_eq, hzu u]
      exact (hq u (hU₁ u.2)).2.2
    have e : G.base z = w' := hz.1
    have hzF : G.base z ∈ G.levelFibre w := by
      rw [e]
      exact hw'
    exact hball hzb (mem_image_of_mem Ψ ⟨hzF, hzN⟩)
  obtain ⟨s, hs, -⟩ := slice_interior hslice (Finset.empty_subset U₁) hf
    (fun u => PLFun.const (q u)) (fun u _ => (isUnivSeen_const (q u)).isDominated hf) Z₂
    (G.nonempty ∅).some (K := G.levelFibre w) (C := ∅) (empty_subset _) hK hKΓ
    (empty_subset _) (fun _ h => (notMem_empty _ h).elim)
  exact ⟨s, hs⟩

end PatchingSystem

end Patching

end Singularity
