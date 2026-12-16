/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Patching.Collar
import Singularity.Patching.Glue
import Singularity.Patching.Slice
import Singularity.Patching.Four

/-!
# Spheres give joins

This file proves Proposition 10.4.2 of Volume 10 of the handbook: P1 and P2 alone, with `Sph(i, k + 1)`, imply `Hyp(i, k)`. The proof fills a sphere over a generic level `K ∩ {ψ = c}`, thickens the filling to a band `|ψ - c| ≤ d`, pulls it back to `L_{[i]}` along the graph of a PL function of `ψ` by slicing (Lemma 10.3.6), and glues the result to the two given models.

## Main results

* `PatchingSystem.mem_boxSet_succ`, `PatchingSystem.mem_boxBoundary_succ`: box sets in `L_{[i+1]}` and their images in `L_{[i]}`.
* `PatchingSystem.hypersurfaceJoin_of_sphereFilling`: Proposition 10.4.2.
* `Patching.hypersurfaceJoinOfSphereFilling`: the statement `HypersurfaceJoinOfSphereFilling` holds.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u v

open Set

namespace Singularity

namespace Patching

theorem cube_not_mem_cubeVars (i : ℕ) : Var.cube i ∉ cubeVars i := fun h =>
  lt_irrefl i (cube_mem_cubeVars.mp h)

theorem insert_cube_cubeVars (i : ℕ) : insert (Var.cube i) (cubeVars i) = cubeVars (i + 1) := by
  ext v
  cases v with
  | cube l =>
    simp only [Finset.mem_insert, cube_mem_cubeVars, Var.cube.injEq]
    omega
  | aux j e => simp [aux_not_mem_cubeVars]

namespace PatchingSystem

variable {G : PatchingSystem.{u, v}} {S T : Finset Var}

open PLFun

theorem coord_proj_cube {i : ℕ} (h : cubeVars i ⊆ cubeVars (i + 1)) {l : ℕ} (hl : l < i)
    (z : G.L (cubeVars (i + 1))) :
    G.coord _ (Var.cube l) (G.proj h z) = G.coord _ (Var.cube l) z :=
  G.coord_proj h (cube_mem_cubeVars.mpr hl) z

/-- A point of `L_{[i+1]}` lies in `Box_{i+1}(K, B)` if and only if its image lies in `Box_i(K, B)` and its coordinate `ℓ_i` lies in the `i`-th interval of `B`. -/
theorem mem_boxSet_succ {i : ℕ} (h : cubeVars i ⊆ cubeVars (i + 1)) {K : Set (G.L ∅)} {B : Box}
    {z : G.L (cubeVars (i + 1))} :
    z ∈ G.boxSet (i + 1) K B ↔
      G.proj h z ∈ G.boxSet i K B ∧ G.coord _ (Var.cube i) z ∈ Icc (B.lo i) (B.hi i) := by
  constructor
  · rintro ⟨hb, hc⟩
    refine ⟨⟨by rw [base_proj]; exact hb, fun l hl => ?_⟩, hc i (Nat.lt_succ_self i)⟩
    rw [coord_proj_cube h hl]
    exact hc l (by omega)
  · rintro ⟨⟨hb, hc⟩, hi⟩
    refine ⟨by rwa [base_proj] at hb, fun l hl => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
    · rw [← coord_proj_cube h hl]
      exact hc l hl
    · exact hi

/-- A point of `Box_{i+1}(K, B)` over `∂Box_i(K, B)` lies in `∂Box_{i+1}(K, B)`. -/
theorem mem_boxBoundary_succ {i : ℕ} (h : cubeVars i ⊆ cubeVars (i + 1)) {K : Set (G.L ∅)}
    {B : Box} {z : G.L (cubeVars (i + 1))} (hz : z ∈ G.boxSet (i + 1) K B)
    (hp : G.proj h z ∈ G.boxBoundary i K B) : z ∈ G.boxBoundary (i + 1) K B := by
  obtain ⟨-, l, hl, he⟩ := hp
  refine ⟨hz, l, by omega, ?_⟩
  rwa [coord_proj_cube h hl] at he

/-- A point of `∂Box_{i+1}(K, B)` with `ℓ_i` strictly inside its interval lies over `∂Box_i(K, B)`. -/
theorem proj_mem_boxBoundary {i : ℕ} (h : cubeVars i ⊆ cubeVars (i + 1)) {K : Set (G.L ∅)}
    {B : Box} {z : G.L (cubeVars (i + 1))} (hz : z ∈ G.boxBoundary (i + 1) K B)
    (hlo : B.lo i < G.coord _ (Var.cube i) z) (hhi : G.coord _ (Var.cube i) z < B.hi i) :
    G.proj h z ∈ G.boxBoundary i K B := by
  obtain ⟨hzB, l, hl, he⟩ := hz
  refine ⟨((mem_boxSet_succ h).1 hzB).1, l, ?_, ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
    · exact hl
    · rcases he with he | he
      · exact absurd he (ne_of_gt hlo)
      · exact absurd he (ne_of_lt hhi)
  · have hl' : l < i := by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
      · exact hl
      · rcases he with he | he
        · exact absurd he (ne_of_gt hlo)
        · exact absurd he (ne_of_lt hhi)
    rwa [coord_proj_cube h hl']

theorem mem_interior_of_proj (h : S ⊆ T) {A : Set (G.L S)} {A' : Set (G.L T)}
    (hA : G.proj h ⁻¹' A ⊆ A') {z : G.L T} (hz : G.proj h z ∈ interior A) : z ∈ interior A' :=
  interior_mono hA (preimage_interior_subset_interior_preimage (G.continuous_proj h) hz)

/-- A restriction sees a pulled back log function of `L_∅` on a neighbourhood of each point over a point where the model sees it on a neighbourhood. -/
theorem mem_interior_vis_res_base (h : S ⊆ T) {s : G.M S} {F : G.L ∅ → ℝ} (hF : F ∈ G.Φ ∅)
    {z : G.L T} (hz : G.proj h z ∈ interior (G.Vis s (fun z => F (G.base z)))) :
    z ∈ interior (G.Vis (G.res h s) (fun z => F (G.base z))) := by
  refine mem_interior_of_proj h (fun z' hz' => ?_) hz
  have hfun : (fun z => F (G.base (G.proj h z))) = fun z => F (G.base z) :=
    funext fun z => by rw [base_proj]
  have := G.vis_res' h s (f := fun z => F (G.base z)) (G.comp_mem _ hF) hz'
  rwa [hfun] at this

theorem mem_interior_mt_res (h : S ⊆ T) {s t : G.M S} {z : G.L T}
    (hz : G.proj h z ∈ interior (G.Mt s t)) : z ∈ interior (G.Mt (G.res h s) (G.res h t)) :=
  mem_interior_of_proj h (preimage_mt_subset h s t) hz

/-- Proposition 10.4.2: P1, P2 and `Sph(i, k + 1)` imply `Hyp(i, k)`. -/
theorem hypersurfaceJoin_of_sphereFilling (hglue : G.GluingProperty)
    (hslice : G.SliceGluingProperty) {i k : ℕ} (hS : G.SphereFilling i (k + 1)) : G.HypersurfaceJoin i k := by
  intro K hK hKk B ψ x y hxy lam hlam s t hs ht hst
  set Λ := G.weight lam ψ with hΛdef
  have hΛ : Λ ∈ G.Φ ∅ := weight_mem hlam ψ
  have hΛi : (fun z : G.L (cubeVars i) => Λ (G.base z)) ∈ G.Φ (cubeVars i) := G.comp_mem _ hΛ
  have hΛi' : (fun z : G.L (cubeVars (i + 1)) => Λ (G.base z)) ∈ G.Φ (cubeVars (i + 1)) :=
    G.comp_mem _ hΛ
  have hh : cubeVars i ⊆ cubeVars (i + 1) := cubeVars_mono (Nat.le_succ i)
  have hii : i < i + 1 := Nat.lt_succ_self i
  have hci : Var.cube i ∈ cubeVars (i + 1) := cube_mem_cubeVars.mpr hii
  have hψc : Continuous ψ.eval := ψ.continuous_eval
  have hψb : ∀ {S : Finset Var}, Continuous (fun z : G.L S => ψ.eval (G.base z)) :=
    hψc.comp continuous_base
  set lo := B.lo i with hlo
  set hi := B.hi i with hhi
  have hlohi : lo < hi := B.lo_lt_hi i
  -- Step 1: a cobordism over a generic level.
  obtain ⟨c, ⟨hxc, hcy⟩, hKc⟩ := exists_level_indep hKk ψ hxy
  have hKcs : G.IsSaturated (K ∩ {z | ψ.eval z = c}) := hK.inter_eq ψ c
  -- `s` and `t`, restricted, see `Λ` over the box sets where the hypotheses give it.
  have hs' : ∀ z : G.L (cubeVars (i + 1)), G.proj hh z ∈ G.boxSet i (K ∩ {z | ψ.eval z ≤ y}) B →
      z ∈ interior (G.Vis (G.res hh s) (fun z => Λ (G.base z))) :=
    fun z hz => mem_interior_vis_res_base hh hΛ (hs hz)
  have ht' : ∀ z : G.L (cubeVars (i + 1)), G.proj hh z ∈ G.boxSet i (K ∩ {z | x ≤ ψ.eval z}) B →
      z ∈ interior (G.Vis (G.res hh t) (fun z => Λ (G.base z))) :=
    fun z hz => mem_interior_vis_res_base hh hΛ (ht hz)
  set ℓ : G.PLFun (cubeVars (i + 1)) := cubeCoordPL (i + 1) i with hℓdef
  have hℓ : ∀ z, ℓ.eval z = G.coord _ (Var.cube i) z := eval_cubeCoordPL hii
  have hℓu : ℓ.IsUnivSeen := isUnivSeen_cubeCoordPL _ _
  set b₁ := (2 * lo + hi) / 3 with hb₁
  set c₁ := (lo + 2 * hi) / 3 with hc₁
  have hb₁c₁ : b₁ < c₁ := by rw [hb₁, hc₁]; linarith
  have hKcs_sub : ∀ z, z ∈ K ∩ {z | ψ.eval z = c} → z ∈ K ∩ {z | ψ.eval z ≤ y} :=
    fun z hz => ⟨hz.1, show ψ.eval z ≤ y by rw [hz.2]; exact hcy.le⟩
  have hKcs_sub' : ∀ z, z ∈ K ∩ {z | ψ.eval z = c} → z ∈ K ∩ {z | x ≤ ψ.eval z} :=
    fun z hz => ⟨hz.1, show x ≤ ψ.eval z by rw [hz.2]; exact hxc.le⟩
  have hbd_s : ∀ z ∈ G.boxBoundary (i + 1) (K ∩ {z | ψ.eval z = c}) B,
      z ∈ interior (G.Vis (G.res hh s) (fun z => Λ (G.base z))) := fun z hz =>
    hs' z (boxSet_mono (hKcs_sub) B ((mem_boxSet_succ hh).1 hz.1).1)
  have hbd_t : ∀ z ∈ G.boxBoundary (i + 1) (K ∩ {z | ψ.eval z = c}) B,
      z ∈ interior (G.Vis (G.res hh t) (fun z => Λ (G.base z))) := fun z hz =>
    ht' z (boxSet_mono (hKcs_sub') B ((mem_boxSet_succ hh).1 hz.1).1)
  obtain ⟨g₀, hg₀s, hg₀t⟩ := glue_interior_of hglue (K := G.boxBoundary (i + 1)
      (K ∩ {z | ψ.eval z = c}) B) ℓ hb₁c₁ (s := G.res hh s) (t := G.res hh t)
    (fun z hz => hℓu.interior_val_subset _ (interior_vis_subset_val _ hΛi' (hbd_s z hz.1)))
    (fun z hz => hℓu.interior_val_subset _ (interior_vis_subset_val _ hΛi' (hbd_t z hz.1)))
    (fun z hz => by
      have h₁ : b₁ ≤ G.coord _ (Var.cube i) z := by rw [← hℓ]; exact hz.2.1
      have h₂ : G.coord _ (Var.cube i) z ≤ c₁ := by rw [← hℓ]; exact hz.2.2
      have hp := proj_mem_boxBoundary hh hz.1 (by rw [hb₁] at h₁; linarith)
        (by rw [hc₁] at h₂; linarith)
      refine mem_interior_mt_res hh (hst (boxBoundary_mono (fun w hw => ?_) B hp))
      exact ⟨hw.1, show x ≤ ψ.eval w ∧ ψ.eval w ≤ y by rw [hw.2]; exact ⟨hxc.le, hcy.le⟩⟩)
  have hg₀vis : G.boxBoundary (i + 1) (K ∩ {z | ψ.eval z = c}) B ⊆
      interior (G.Vis g₀ (fun z => Λ (G.base z))) := by
    intro z hz
    by_cases hzc : ℓ.eval z ≤ c₁
    · exact mem_interior_vis_of_mt hΛi' (hg₀s ⟨hz, hzc⟩) (hbd_s z hz)
    · exact mem_interior_vis_of_mt hΛi' (hg₀t ⟨hz, show b₁ ≤ ℓ.eval z by linarith⟩) (hbd_t z hz)
  obtain ⟨Ξ, hΞvis, hΞg₀⟩ := hS _ hKcs hKc B g₀ Λ hΛ hg₀vis
  -- On the boundary `Ξ` matches `s` near the face `ℓ_i = lo` and `t` near the face `ℓ_i = hi`.
  have hΞs : ∀ z ∈ G.boxBoundary (i + 1) (K ∩ {z | ψ.eval z = c}) B, ℓ.eval z ≤ c₁ →
      z ∈ interior (G.Mt Ξ (G.res hh s)) :=
    fun z hz hzc => mem_interior_mt_trans (hΞg₀ hz) (hg₀s ⟨hz, hzc⟩)
  have hΞt : ∀ z ∈ G.boxBoundary (i + 1) (K ∩ {z | ψ.eval z = c}) B, b₁ ≤ ℓ.eval z →
      z ∈ interior (G.Mt Ξ (G.res hh t)) :=
    fun z hz hzc => mem_interior_mt_trans (hΞg₀ hz) (hg₀t ⟨hz, hzc⟩)
  -- Step 2: thickening.
  set A := G.boxSet (i + 1) K B with hAdef
  have hAc : IsCompact A := G.isCompact_boxSet (i + 1) hK.1 B
  have hf₀c : Continuous (fun z : G.L (cubeVars (i + 1)) => |ψ.eval (G.base z) - c|) :=
    (hψb.sub continuous_const).abs
  have hcoordc : Continuous (G.coord (cubeVars (i + 1)) (Var.cube i)) := continuous_coord hci
  have hlev : ∀ z : G.L (cubeVars (i + 1)), |ψ.eval (G.base z) - c| ≤ 0 →
      ψ.eval (G.base z) = c := fun z hz => by
    have := abs_nonpos_iff.1 hz
    linarith
  have hlevA : ∀ z ∈ A, |ψ.eval (G.base z) - c| ≤ 0 →
      z ∈ G.boxSet (i + 1) (K ∩ {z | ψ.eval z = c}) B :=
    fun z hz h0 => ⟨⟨hz.1, hlev z h0⟩, hz.2⟩
  obtain ⟨d₁, hd₁, h₁⟩ := exists_pos_sublevel_subset hAc isOpen_interior hf₀c.continuousOn
    (fun z hz => hΞvis (hlevA z hz.1 hz.2))
  obtain ⟨d₂, hd₂, h₂⟩ := exists_pos_sublevel_subset
    (f := fun z => max |ψ.eval (G.base z) - c| (G.coord _ (Var.cube i) z - lo)) hAc
    (isOpen_interior : IsOpen (interior (G.Mt Ξ (G.res hh s))))
    (hf₀c.max (hcoordc.sub continuous_const)).continuousOn (fun z hz => by
      have h0 : max |ψ.eval (G.base z) - c| (G.coord _ (Var.cube i) z - lo) ≤ 0 := hz.2
      have h0' := max_le_iff.1 h0
      have hzB := hlevA z hz.1 h0'.1
      have hci' : G.coord _ (Var.cube i) z = lo :=
        le_antisymm (by linarith [h0'.2]) (hzB.2 i hii).1
      exact hΞs z ⟨hzB, i, hii, Or.inl hci'⟩ (by rw [hℓ, hci', hc₁]; linarith))
  obtain ⟨d₃, hd₃, h₃⟩ := exists_pos_sublevel_subset
    (f := fun z => max |ψ.eval (G.base z) - c| (hi - G.coord _ (Var.cube i) z)) hAc
    (isOpen_interior : IsOpen (interior (G.Mt Ξ (G.res hh t))))
    (hf₀c.max (continuous_const.sub hcoordc)).continuousOn (fun z hz => by
      have h0 : max |ψ.eval (G.base z) - c| (hi - G.coord _ (Var.cube i) z) ≤ 0 := hz.2
      have h0' := max_le_iff.1 h0
      have hzB := hlevA z hz.1 h0'.1
      have hci' : G.coord _ (Var.cube i) z = hi :=
        le_antisymm (hzB.2 i hii).2 (by linarith [h0'.2])
      exact hΞt z ⟨hzB, i, hii, Or.inr hci'⟩ (by rw [hℓ, hci', hb₁]; linarith))
  set A' := A ∩ G.proj hh ⁻¹' G.boxBoundary i K B with hA'def
  have hA'c : IsCompact A' :=
    hAc.inter_right ((G.isClosed_boxBoundary i hK.isClosed B).preimage (G.continuous_proj hh))
  obtain ⟨d₄, hd₄, h₄⟩ := exists_pos_sublevel_subset hA'c
    (isOpen_interior : IsOpen (interior (G.Mt Ξ (G.res hh s)))) hf₀c.continuousOn
    (fun z hz => by
      have hzB := hlevA z hz.1.1 hz.2
      have hzb : z ∈ G.boxBoundary (i + 1) (K ∩ {z | ψ.eval z = c}) B :=
        mem_boxBoundary_succ hh hzB ⟨((mem_boxSet_succ hh).1 hzB).1, hz.1.2.2⟩
      by_cases hzc : ℓ.eval z ≤ c₁
      · exact hΞs z hzb hzc
      · have hst' : G.proj hh z ∈ interior (G.Mt s t) := by
          refine hst ⟨⟨⟨by rw [base_proj]; exact hzB.1.1, ?_⟩, hz.1.2.1.2⟩, hz.1.2.2⟩
          show x ≤ ψ.eval (G.base (G.proj hh z)) ∧ ψ.eval (G.base (G.proj hh z)) ≤ y
          rw [base_proj, hzB.1.2]
          exact ⟨hxc.le, hcy.le⟩
        exact mem_interior_mt_trans (hΞt z hzb (by linarith))
          (mem_interior_mt_symm (mem_interior_mt_res hh hst')))
  obtain ⟨d, hd, hdle⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ d₁ ∧ d ≤ d₂ ∧ d ≤ d₃ ∧ d ≤ d₄ ∧
      d ≤ (hi - lo) / 2 ∧ d ≤ (c - x) / 2 ∧ d ≤ (y - c) / 2 := by
    refine ⟨min d₁ (min d₂ (min d₃ (min d₄ (min ((hi - lo) / 2) (min ((c - x) / 2)
      ((y - c) / 2)))))), ?_, ?_⟩
    · simp only [lt_min_iff]
      refine ⟨hd₁, hd₂, hd₃, hd₄, by linarith, by linarith, by linarith⟩
    · simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  obtain ⟨hdd₁, hdd₂, hdd₃, hdd₄, hdlh, hdx, hdy⟩ := hdle
  -- Step 3: a slicing function.
  obtain ⟨a, ha₁, ha₂⟩ := exists_rat_btwn (show lo < lo + d by linarith)
  obtain ⟨b, hb₁', hb₂⟩ := exists_rat_btwn (show hi - d < hi by linarith)
  have hab : (a : ℝ) < b := by linarith
  obtain ⟨Aq, hAq⟩ := exists_rat_gt (max (((b : ℝ) - a) / d) 0)
  have hA0 : (0 : ℝ) < Aq := lt_of_le_of_lt (le_max_right _ _) hAq
  have hA0' : (0 : ℚ) < Aq := by exact_mod_cast hA0
  have hAd : (b : ℝ) - a < Aq * d := by
    have := lt_of_le_of_lt (le_max_left _ _) hAq
    rwa [div_lt_iff₀ hd] at this
  obtain ⟨vq, hv₁, hv₂⟩ := exists_rat_btwn
    (show (b : ℝ) - Aq * (c + d / 2) < a - Aq * (c - d / 2) by nlinarith)
  set m : G.PLFun ∅ := PLFun.sup (const a) (PLFun.inf (PLFun.add (PLFun.smul Aq hA0' ψ)
    (const vq)) (const b)) with hmdef
  have hmeval : ∀ z, m.eval z = max (a : ℝ) (min ((Aq : ℝ) * ψ.eval z + vq) b) := fun z => by
    simp [hmdef]
  have hm_ge : ∀ z, (a : ℝ) ≤ m.eval z := fun z => by rw [hmeval]; exact le_max_left _ _
  have hm_le : ∀ z, m.eval z ≤ b := fun z => by
    rw [hmeval]
    exact max_le hab.le (min_le_right _ _)
  have hm_lo : ∀ z, ψ.eval z ≤ c - d / 2 → m.eval z = a := fun z hz => by
    rw [hmeval]
    refine max_eq_left ((min_le_left _ _).trans ?_)
    have : (Aq : ℝ) * ψ.eval z ≤ Aq * (c - d / 2) := mul_le_mul_of_nonneg_left hz hA0.le
    linarith
  have hm_hi : ∀ z, c + d / 2 ≤ ψ.eval z → m.eval z = b := fun z hz => by
    rw [hmeval]
    have : (Aq : ℝ) * (c + d / 2) ≤ Aq * ψ.eval z := mul_le_mul_of_nonneg_left hz hA0.le
    rw [min_eq_right (by linarith), max_eq_right hab.le]
  have hmdom : m.IsDominated Λ :=
    ((isUnivSeen_const a).isDominated hΛ).sup
      ((((isDominated_weight hlam ψ).smul Aq hA0').add ((isUnivSeen_const vq).isDominated hΛ)).inf
        ((isUnivSeen_const b).isDominated hΛ))
  set m' : G.PLFun (cubeVars i) := PLFun.comp (Finset.empty_subset _) m with hm'def
  have hm'eval : ∀ w, m'.eval w = m.eval (G.base w) := fun w => rfl
  have hm'dom : m'.IsDominated (fun z => Λ (G.base z)) := hmdom.comp (Finset.empty_subset _)
  -- Step 4: pull the cobordism back along the graph of `m`.
  obtain ⟨q, -, hq⟩ := slice_one hslice (cube_not_mem_cubeVars i) hh (insert_cube_cubeVars i) hΛi m'
    hm'dom Ξ s t
  have hfun : (fun z => Λ (G.base (G.proj hh z))) = fun z => Λ (G.base z) :=
    funext fun z => by rw [base_proj]
  have hVisΞ : G.Vis Ξ (fun z => Λ (G.base (G.proj hh z))) = G.Vis Ξ (fun z => Λ (G.base z)) := by
    rw [hfun]
  have hbound : ∀ w : G.L (cubeVars i), -(Var.cube i).bound < m'.eval w ∧ m'.eval w < 0 :=
    fun w => by
      have h1 := hm_ge (G.base w)
      have h2 := hm_le (G.base w)
      have h3 := B.neg_one_lt_lo i
      have h4 := B.hi_lt_zero i
      rw [hm'eval]
      refine ⟨?_, ?_⟩
      · show -(1 : ℝ) < _
        linarith
      · linarith
  -- The slices over a point of `Box_i(K_d, B)` lie in `Box_{i+1}(K_d, B)`.
  have hslice : ∀ w ∈ G.boxSet i (K ∩ {z | c - d ≤ ψ.eval z ∧ ψ.eval z ≤ c + d}) B,
      ∀ u ∈ G.sliceSet hh {Var.cube i} (fun _ => m'.eval) w,
      u ∈ A ∧ |ψ.eval (G.base u) - c| ≤ d ∧ G.proj hh u = w ∧
        G.coord _ (Var.cube i) u = m.eval (G.base w) := by
    intro w hw u hu
    have hu₁ : G.proj hh u = w := hu.1
    have hu₂ : G.coord _ (Var.cube i) u = m.eval (G.base w) :=
      hu.2 _ (Finset.mem_singleton_self _)
    have hbu : G.base u = G.base w := by rw [← hu₁, base_proj]
    have hw' : G.proj hh u ∈ G.boxSet i K B := by rw [hu₁]; exact boxSet_mono (fun z hz => hz.1) B hw
    refine ⟨(mem_boxSet_succ hh).2 ⟨hw', ?_⟩, ?_, hu₁, hu₂⟩
    · rw [hu₂]
      exact ⟨by linarith [hm_ge (G.base w)], by linarith [hm_le (G.base w)]⟩
    · rw [hbu, abs_le]
      exact ⟨by linarith [hw.1.2.1], by linarith [hw.1.2.2]⟩
  have hKd_y : K ∩ {z | c - d ≤ ψ.eval z ∧ ψ.eval z ≤ c + d} ⊆ K ∩ {z | ψ.eval z ≤ y} :=
    fun z hz => ⟨hz.1, show ψ.eval z ≤ y by linarith [hz.2.2]⟩
  have hKd_x : K ∩ {z | c - d ≤ ψ.eval z ∧ ψ.eval z ≤ c + d} ⊆ K ∩ {z | x ≤ ψ.eval z} :=
    fun z hz => ⟨hz.1, show x ≤ ψ.eval z by linarith [hz.2.1]⟩
  have hqΞ : ∀ w ∈ G.boxSet i (K ∩ {z | c - d ≤ ψ.eval z ∧ ψ.eval z ≤ c + d}) B,
      G.sliceSet hh {Var.cube i} (fun _ => m'.eval) w ⊆
        interior (G.Vis Ξ (fun z => Λ (G.base (G.proj hh z)))) := fun w hw u hu => by
    obtain ⟨huA, hud, -, -⟩ := hslice w hw u hu
    rw [hVisΞ]
    exact h₁ ⟨huA, hud.trans hdd₁⟩
  have hQ1 : ∀ w ∈ G.boxSet i (K ∩ {z | c - d ≤ ψ.eval z ∧ ψ.eval z ≤ c + d}) B,
      w ∈ interior (G.Vis q (fun z => Λ (G.base z))) :=
    fun w hw => (hq w (hbound w).1 (hbound w).2 (hqΞ w hw)).1
  have hQ2 : ∀ w ∈ G.boxSet i (K ∩ {z | c - d ≤ ψ.eval z ∧ ψ.eval z ≤ c + d}) B,
      (ψ.eval (G.base w) ≤ c - d / 2 ∨
        w ∈ G.boxBoundary i (K ∩ {z | c - d ≤ ψ.eval z ∧ ψ.eval z ≤ c + d}) B) →
      w ∈ interior (G.Mt q s) := by
    intro w hw hC
    refine (hq w (hbound w).1 (hbound w).2 (hqΞ w hw)).2 s (by simp)
      (interior_mono (hm'dom.vis_subset s) (hs (boxSet_mono hKd_y B hw))) (fun u hu => ?_)
    obtain ⟨huA, hud, hu₁, hu₂⟩ := hslice w hw u hu
    rcases hC with hC | hC
    · refine h₂ ⟨huA, max_le (hud.trans hdd₂) ?_⟩
      rw [hu₂, hm_lo _ hC]
      linarith
    · refine h₄ ⟨⟨huA, ?_⟩, hud.trans hdd₄⟩
      show G.proj hh u ∈ G.boxBoundary i K B
      rw [hu₁]
      exact boxBoundary_mono (fun z hz => hz.1) B hC
  have hQ3 : ∀ w ∈ G.boxSet i (K ∩ {z | c - d ≤ ψ.eval z ∧ ψ.eval z ≤ c + d}) B,
      c + d / 2 ≤ ψ.eval (G.base w) → w ∈ interior (G.Mt q t) := by
    intro w hw hC
    refine (hq w (hbound w).1 (hbound w).2 (hqΞ w hw)).2 t (by simp)
      (interior_mono (hm'dom.vis_subset t) (ht (boxSet_mono hKd_x B hw))) (fun u hu => ?_)
    obtain ⟨huA, hud, -, hu₂⟩ := hslice w hw u hu
    refine h₃ ⟨huA, max_le (hud.trans hdd₃) ?_⟩
    rw [hu₂, hm_hi _ hC]
    linarith
  -- Step 5: glue.
  set Ψ : G.PLFun (cubeVars i) := PLFun.comp (Finset.empty_subset _) ψ with hΨdef
  have hΨeval : ∀ w, Ψ.eval w = ψ.eval (G.base w) := fun w => rfl
  have hΨdom : Ψ.IsDominated (fun z => Λ (G.base z)) :=
    (isDominated_weight hlam ψ).comp (Finset.empty_subset _)
  have hΨvis : ∀ (r : G.M (cubeVars i)) (w : G.L (cubeVars i)),
      w ∈ interior (G.Vis r (fun z => Λ (G.base z))) → w ∈ interior (G.VisPL r Ψ) :=
    fun r w hw => interior_mono (hΨdom.vis_subset r) hw
  have hmemKd : ∀ w ∈ G.boxSet i (K ∩ {z | c - d ≤ ψ.eval z}) B, ψ.eval (G.base w) ≤ c + d →
      w ∈ G.boxSet i (K ∩ {z | c - d ≤ ψ.eval z ∧ ψ.eval z ≤ c + d}) B :=
    fun w hw h => ⟨⟨hw.1.1, hw.1.2, h⟩, hw.2⟩
  obtain ⟨r₁, hr₁q, hr₁t⟩ := glue_interior_of hglue (K := G.boxSet i (K ∩ {z | c - d ≤ ψ.eval z}) B) Ψ
    (show c + d / 2 < c + d by linarith) (s := q) (t := t)
    (fun w hw => hΨvis q w (hQ1 w (hmemKd w hw.1 hw.2)))
    (fun w hw => hΨvis t w (ht ⟨⟨hw.1.1.1, show x ≤ ψ.eval (G.base w) by
      linarith [show c - d ≤ ψ.eval (G.base w) from hw.1.1.2]⟩, hw.1.2⟩))
    (fun w hw => hQ3 w (hmemKd w hw.1 hw.2.2) hw.2.1)
  have hR1 : ∀ w ∈ G.boxSet i (K ∩ {z | c - d ≤ ψ.eval z}) B,
      w ∈ interior (G.Vis r₁ (fun z => Λ (G.base z))) := by
    intro w hw
    by_cases hwc : ψ.eval (G.base w) ≤ c + d
    · exact mem_interior_vis_of_mt hΛi (hr₁q ⟨hw, hwc⟩) (hQ1 w (hmemKd w hw hwc))
    · exact mem_interior_vis_of_mt hΛi (hr₁t ⟨hw, show c + d / 2 ≤ Ψ.eval w by
        rw [hΨeval]; linarith⟩) (ht ⟨⟨hw.1.1, show x ≤ ψ.eval (G.base w) by
          linarith [show c - d ≤ ψ.eval (G.base w) from hw.1.2]⟩, hw.2⟩)
  obtain ⟨r, hrs, hrr₁⟩ := glue_interior_of hglue (K := G.boxSet i (K ∩ {z | x ≤ ψ.eval z}) B) Ψ
    (show c - d < c - d / 2 by linarith) (s := s) (t := r₁)
    (fun w hw => hΨvis s w (hs ⟨⟨hw.1.1.1, show ψ.eval (G.base w) ≤ y by
      linarith [show ψ.eval (G.base w) ≤ c - d / 2 from hw.2]⟩, hw.1.2⟩))
    (fun w hw => hΨvis r₁ w (hR1 w ⟨⟨hw.1.1.1, hw.2⟩, hw.1.2⟩))
    (fun w hw => by
      have hwd : w ∈ G.boxSet i (K ∩ {z | c - d ≤ ψ.eval z ∧ ψ.eval z ≤ c + d}) B :=
        ⟨⟨hw.1.1.1, hw.2.1, by linarith [show ψ.eval (G.base w) ≤ c - d / 2 from hw.2.2]⟩, hw.1.2⟩
      exact mem_interior_mt_symm (mem_interior_mt_trans
        (hr₁q ⟨⟨⟨hw.1.1.1, hw.2.1⟩, hw.1.2⟩, show Ψ.eval w ≤ c + d by
          rw [hΨeval]; linarith [show ψ.eval (G.base w) ≤ c - d / 2 from hw.2.2]⟩)
        (hQ2 w hwd (Or.inl hw.2.2))))
  refine ⟨c - d / 2, c + d / 2, r, by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · intro w hw
    by_cases hwc : ψ.eval (G.base w) ≤ c - d / 2
    · exact mem_interior_vis_of_mt hΛi (hrs ⟨hw, hwc⟩) (hs ⟨⟨hw.1.1, show ψ.eval (G.base w) ≤ y
        by linarith⟩, hw.2⟩)
    · exact mem_interior_vis_of_mt hΛi (hrr₁ ⟨hw, show c - d ≤ Ψ.eval w by
        rw [hΨeval]; linarith⟩) (hR1 w ⟨⟨hw.1.1, show c - d ≤ ψ.eval (G.base w) by linarith⟩,
          hw.2⟩)
  · intro w hw
    exact hrs ⟨⟨⟨hw.1.1, hw.1.2.1⟩, hw.2⟩, hw.1.2.2⟩
  · intro w hw
    have hwc : c + d / 2 ≤ ψ.eval (G.base w) := hw.1.2
    exact mem_interior_mt_trans (hrr₁ ⟨⟨⟨hw.1.1, show x ≤ ψ.eval (G.base w) by linarith⟩,
      hw.2⟩, show c - d ≤ Ψ.eval w by rw [hΨeval]; linarith⟩)
      (hr₁t ⟨⟨⟨hw.1.1, show c - d ≤ ψ.eval (G.base w) by linarith⟩, hw.2⟩, hwc⟩)
  · intro w hw
    have hwB := hw.1
    have hxw : x ≤ ψ.eval (G.base w) := hwB.1.2
    have hst' : ψ.eval (G.base w) ≤ y → w ∈ interior (G.Mt s t) := fun hy =>
      hst ⟨⟨⟨hwB.1.1, hxw, hy⟩, hwB.2⟩, hw.2⟩
    by_cases h₁' : c + d / 2 ≤ ψ.eval (G.base w)
    · exact mem_interior_mt_trans (hrr₁ ⟨hwB, show c - d ≤ Ψ.eval w by
        rw [hΨeval]; linarith⟩)
        (hr₁t ⟨⟨⟨hwB.1.1, show c - d ≤ ψ.eval (G.base w) by linarith⟩, hwB.2⟩, h₁'⟩)
    · by_cases h₂' : ψ.eval (G.base w) ≤ c - d / 2
      · exact mem_interior_mt_trans (hrs ⟨hwB, h₂'⟩) (hst' (by linarith))
      · have hwd : w ∈ G.boxSet i (K ∩ {z | c - d ≤ ψ.eval z ∧ ψ.eval z ≤ c + d}) B :=
          ⟨⟨hwB.1.1, by linarith, by linarith⟩, hwB.2⟩
        have hq' : w ∈ interior (G.Mt q s) := hQ2 w hwd (Or.inr ⟨hwd, hw.2⟩)
        refine mem_interior_mt_trans (hrr₁ ⟨hwB, show c - d ≤ Ψ.eval w by
          rw [hΨeval]; linarith⟩) (mem_interior_mt_trans (hr₁q ⟨⟨⟨hwB.1.1,
          show c - d ≤ ψ.eval (G.base w) by linarith⟩, hwB.2⟩, show Ψ.eval w ≤ c + d by
          rw [hΨeval]; linarith⟩) (mem_interior_mt_trans hq' (hst' (by linarith))))

end PatchingSystem

open PatchingSystem

/-- Proposition 10.4.2 holds: for a patching system with P1 and P2, `Sph(i, k + 1)` implies `Hyp(i, k)`. -/
theorem hypersurfaceJoinOfSphereFilling : HypersurfaceJoinOfSphereFilling.{u, v} :=
  fun _ hglue hslice _ _ hS => hypersurfaceJoin_of_sphereFilling hglue hslice hS

end Patching

end Singularity
