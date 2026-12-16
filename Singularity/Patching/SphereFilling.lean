/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Patching.Cutoff
import Singularity.Patching.PointFilling
import Singularity.Patching.Global

/-!
# Point fillings and joins give spheres

This file proves Proposition 10.4.3 of Volume 10 of the handbook: under P1, and P7 on `L_{[i+1]}`, alone, `Pt(i, k)` and `Hyp(i + 1, k)` imply `Sph(i, k)`. Near each level fibre of `K` the filling of `Pt(i, k)` gives a model that is valid over the box and matches `Ξ` on its boundary; a cutoff of the auxiliary function along a collar and P7 supply the boundary model that `Pt(i, k)` needs. Finitely many bumps cover `K`. A second collar, a cutoff and P7 for the whole family give models that see `λ'' = λ + Σ (β_w⁺ + β_w⁻)` on inner boxes and match one model `t₀` near the boundary. The local models are joined one bump at a time by `Hyp(i + 1, k)` and Lemma 10.3.5(a), and a last gluing along the collar by Lemma 10.3.5(b) gives the filling.

## Main results

* `PatchingSystem.familyPrincipalization_finset`: P7 for a family indexed by a finite set.
* `PatchingSystem.exists_bump_of_subset`: a bump at a level fibre whose sublevel set stays inside two given open sets over two compact sets.
* `PatchingSystem.exists_local_fill`: Step 1 of the proof, a valid model near one level fibre.
* `PatchingSystem.exists_join`: Step 4 of the proof, the successive joins.
* `PatchingSystem.sphereFilling_of_pointFilling`: Proposition 10.4.3.
* `Patching.sphereFillingOfPointFilling`: the statement `SphereFillingOfPointFilling` holds.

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

/-- A point where `s` sees `λ_t` and `t` sees `λ_s`, in the interior sense, is in the interior of `Mt(s, t)`. -/
theorem mem_interior_mt_of {s t : G.M S} {z : G.L S} (h₁ : z ∈ interior (G.Vis s (G.logFn t)))
    (h₂ : z ∈ interior (G.Vis t (G.logFn s))) : z ∈ interior (G.Mt s t) := by
  show z ∈ interior (G.Vis s (G.logFn t) ∩ G.Vis t (G.logFn s))
  rw [interior_inter]
  exact ⟨h₁, h₂⟩

/-- (V3) in the interior sense: if `t` sees `λ_s` and `s` sees `f`, then `t` sees `f`. -/
theorem mem_interior_vis_trans {s t : G.M S} {f : G.L S → ℝ} (hf : f ∈ G.Φ S) {z : G.L S}
    (h₁ : z ∈ interior (G.Vis t (G.logFn s))) (h₂ : z ∈ interior (G.Vis s f)) :
    z ∈ interior (G.Vis t f) := by
  have h : z ∈ interior (G.Vis t (G.logFn s) ∩ G.Vis s f) := by
    rw [interior_inter]
    exact ⟨h₁, h₂⟩
  exact interior_mono (G.vis_trans s t hf) h

/-- Seeing the pullback of `λ'` means seeing the pullbacks of `λ` and `ψ`. -/
theorem vis_weight_base (s : G.M S) {lam : G.L ∅ → ℝ} (hlam : lam ∈ G.Φ ∅) (ψ : G.PLFun ∅) :
    G.Vis s (fun z => G.weight lam ψ (G.base z)) =
      G.Vis s (fun z => lam (G.base z)) ∩ G.VisPL s (comp (Finset.empty_subset S) ψ) :=
  vis_weight s (comp_base_mem hlam) (comp (Finset.empty_subset S) ψ)

/-- Seeing the pullback of `λ + Σ_{w ∈ F} (β_w⁺ + β_w⁻)` means seeing the pullback of `λ` and of each `β_w`. -/
theorem vis_lam_sum_subset {ι : Type*} [DecidableEq ι] (s : G.M S) {lam : G.L ∅ → ℝ}
    (hlam : lam ∈ G.Φ ∅) (F : Finset ι) (β : ι → G.PLFun ∅) {z : G.L S}
    (hz : z ∈ G.Vis s (fun z => lam (G.base z) +
      ∑ w ∈ F, ((β w).pos (G.base z) + (β w).neg (G.base z)))) :
    z ∈ G.Vis s (fun z => lam (G.base z)) ∧
      ∀ u ∈ F, z ∈ G.VisPL s (comp (Finset.empty_subset S) (β u)) := by
  have hpn : ∀ u ∈ F, (fun z => (β u).pos (G.base z) + (β u).neg (G.base z)) ∈ G.Φ S :=
    fun u _ => G.add_mem (comp_base_mem (β u).pos_mem) (comp_base_mem (β u).neg_mem)
  obtain ⟨h1, h2⟩ := (vis_add_iff s (comp_base_mem hlam) (sum_mem F hpn)).mp hz
  refine ⟨h1, fun u hu => ?_⟩
  obtain ⟨-, h3⟩ := (vis_sum_iff s F hpn).mp h2
  exact (vis_add_iff s (comp_base_mem (β u).pos_mem) (comp_base_mem (β u).neg_mem)).mp (h3 u hu)

/-- P7 for a family indexed by a finite set `F` instead of `Fin n`. -/
theorem familyPrincipalization_finset {i : ℕ} (hfam : G.FamilyPrincipalizationAt i) {ι : Type*}
    (F : Finset ι)
    (K₀ : Set (G.L (cubeVars i))) (K : ι → Set (G.L (cubeVars i))) (ψ : G.PLFun (cubeVars i))
    {a' a : ℝ} {f : G.L (cubeVars i) → ℝ} (s₀ : G.M (cubeVars i)) (s : ι → G.M (cubeVars i))
    (ha : a' < a) (hf : f ∈ G.Φ (cubeVars i)) (hK₀ : G.IsSaturated K₀)
    (hK : ∀ u ∈ F, G.IsSaturated (K u)) (hs₀ : K₀ ⊆ interior (G.VisPL s₀ ψ))
    (hs : ∀ u ∈ F, K u ⊆ interior (G.VisPL (s u) ψ))
    (hm : ∀ u ∈ F, K u ∩ {z | ψ.eval z ≤ a} ⊆ K₀ ∩ interior (G.Mt (s u) s₀)) :
    ∃ (t₀ : G.M (cubeVars i)) (t : ι → G.M (cubeVars i)),
      (K₀ ⊆ interior (G.Vis t₀ f) ∩ interior (G.Vis t₀ (G.logFn s₀)) ∧
        K₀ ∩ interior (G.Vis s₀ f) ⊆ interior (G.Vis s₀ (G.logFn t₀))) ∧
      ∀ u ∈ F, K u ⊆ interior (G.Vis (t u) f) ∩ interior (G.Vis (t u) (G.logFn (s u))) ∧
        K u ∩ interior (G.Vis (s u) f) ⊆ interior (G.Vis (s u) (G.logFn (t u))) ∧
        K u ∩ {z | ψ.eval z ≤ a'} ⊆ interior (G.Mt (t u) t₀) := by
  classical
  obtain ⟨e⟩ : Nonempty ({x // x ∈ F} ≃ Fin F.card) := ⟨F.equivFin⟩
  obtain ⟨t₀, t, h₀, ht⟩ := hfam F.card K₀ (fun l => K (e.symm l).1) ψ
    a' a f s₀ (fun l => s (e.symm l).1) ha hf hK₀ (fun l => hK _ (e.symm l).2) hs₀
    (fun l => hs _ (e.symm l).2) (fun l => hm _ (e.symm l).2)
  refine ⟨t₀, fun u => if hu : u ∈ F then t (e ⟨u, hu⟩) else t₀, h₀, fun u hu => ?_⟩
  have h := ht (e ⟨u, hu⟩)
  simp only [Equiv.symm_apply_apply] at h
  simp only [hu, ↓reduceDIte]
  exact h

/-- A bump at the level fibre of `w` whose sublevel set `{β ≤ 0}` pulls back into `U₁` over `Q` and into `U₂` over `Q'`, given that the points of `Q` and `Q'` over the fibre lie in `U₁` and `U₂`. -/
theorem exists_bump_of_subset {Q Q' : Set (G.L S)} (hQ : IsCompact Q) (hQ' : IsCompact Q')
    {U₁ U₂ : Set (G.L S)} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (w : G.L ∅)
    (h₁ : ∀ y ∈ Q, G.base y ∈ G.levelFibre w → y ∈ U₁)
    (h₂ : ∀ y ∈ Q', G.base y ∈ G.levelFibre w → y ∈ U₂) :
    ∃ (β : G.PLFun ∅) (c : ℝ), c < 0 ∧ (∀ z ∈ G.levelFibre w, β.eval z < c) ∧
      (∀ y ∈ Q, β.eval (G.base y) ≤ 0 → y ∈ U₁) ∧
      (∀ y ∈ Q', β.eval (G.base y) ≤ 0 → y ∈ U₂) := by
  have hAc : IsClosed (G.base '' (Q \ U₁) ∪ G.base '' (Q' \ U₂)) :=
    ((hQ.diff hU₁).image continuous_base).isClosed.union
      ((hQ'.diff hU₂).image continuous_base).isClosed
  have hwN : G.levelFibre w ⊆ (G.base '' (Q \ U₁) ∪ G.base '' (Q' \ U₂))ᶜ := by
    rintro v hv (⟨y, ⟨hy, hyU⟩, rfl⟩ | ⟨y, ⟨hy, hyU⟩, rfl⟩)
    · exact hyU (h₁ y hy hv)
    · exact hyU (h₂ y hy hv)
  obtain ⟨β, c, hc, hβc, hβN⟩ := exists_bump_lt w hAc.isOpen_compl hwN
  refine ⟨β, c, hc, hβc, fun y hy hβ => ?_, fun y hy hβ => ?_⟩
  · by_contra h
    exact hβN (show G.base y ∈ {v | β.eval v ≤ 0} from hβ) (Or.inl ⟨y, ⟨hy, h⟩, rfl⟩)
  · by_contra h
    exact hβN (show G.base y ∈ {v | β.eval v ≤ 0} from hβ) (Or.inr ⟨y, ⟨hy, h⟩, rfl⟩)

/-- Step 1 of the proof of Proposition 10.4.3: near the level fibre of `w ∈ K` there is a model that is valid on `Box_{i+1}(Fib(w), B)` and matches `Ξ` on its boundary. A cutoff of the function `Ψ` of `Pt(i, k)` along a collar and P7 give a model `t₀` that sees `Ψ` on an inner boundary and matches `Ξ` near the boundary; `Pt(i, k)` fills the inner box, and Lemma 10.3.5(b) glues. -/
theorem exists_local_fill (hglue : G.GluingProperty) {i k : ℕ}
    (hfam : G.FamilyPrincipalizationAt (i + 1)) (hP : G.PointFilling i k)
    {K : Set (G.L ∅)} (hK : G.IsSaturated K) (hKk : G.HasIndepLevels K k) {w : G.L ∅}
    (hw : w ∈ K) (B : Box) (Ξ : G.M (cubeVars (i + 1)))
    (hΞ : G.boxBoundary (i + 1) (G.levelFibre w) B ⊆ interior (G.Val Ξ)) :
    ∃ s : G.M (cubeVars (i + 1)), G.boxSet (i + 1) (G.levelFibre w) B ⊆ interior (G.Val s) ∧
      G.boxBoundary (i + 1) (G.levelFibre w) B ⊆ interior (G.Mt s Ξ) := by
  obtain ⟨Ψ, hΨ, hPt⟩ := hP K hK hKk w hw
  have hFw : G.IsSaturated (G.levelFibre w) := isSaturated_levelFibre w
  have hΨb : (fun z => Ψ (G.base z)) ∈ G.Φ (cubeVars (i + 1)) := comp_base_mem hΨ
  obtain ⟨θ, f, hθ, hf, hθ0, hQN, hBf⟩ := exists_collar i hFw.1 B isOpen_interior hΞ
  obtain ⟨lc, hlc, hcut⟩ := exists_cutoff hθ hΨb (show f / 4 < f / 3 by linarith)
  -- P7 with no family members gives `t₀`
  have hK₀ : G.IsSaturated (G.boxSet (i + 1) (G.levelFibre w) B ∩ {z | θ.eval z ≤ f}) :=
    hFw.boxSet_inter_le (i + 1) B θ f
  have h0 : G.boxSet (i + 1) (G.levelFibre w) B ∩ {z | θ.eval z ≤ f} ⊆
      interior (G.VisPL Ξ (const 0)) :=
    fun z hz => (isUnivSeen_const 0).interior_val_subset Ξ (hQN hz)
  obtain ⟨t₀, -, ⟨h1, h2⟩, -⟩ := hfam 0 _ Fin.elim0 (const 0)
    (-1) 0 lc Ξ Fin.elim0 (by norm_num) hlc hK₀ (fun l => l.elim0) h0 (fun l => l.elim0)
    (fun l => l.elim0)
  -- the inner box at `θ = f / 2`
  obtain ⟨B', hB'⟩ := hBf (f / 2) (by linarith) (by linarith)
  have hB'1 := (hB' (G.levelFibre w)).1
  have hB'2 := (hB' (G.levelFibre w)).2
  have hΨt₀ : G.boxBoundary (i + 1) (G.levelFibre w) B' ⊆
      interior (G.Vis t₀ (fun z => Ψ (G.base z))) ∩
        interior (G.Vis t₀ (fun z => Ψ (G.base z))) := by
    intro z hz
    rw [← hB'2] at hz
    have hθz : θ.eval z = f / 2 := hz.2
    have h := (hcut t₀ z).2 (h1 ⟨hz.1, show θ.eval z ≤ f by linarith⟩).1 (by linarith)
    exact ⟨h, h⟩
  obtain ⟨t, ht1, ht2⟩ := hPt B' t₀ Ψ hΨ hΨt₀
  -- glue `t₀` and `t` along the collar
  obtain ⟨s, hs1, hs2⟩ := glue_collar hglue (isCompact_boxSet G (i + 1) hFw.1 B) hθ
    (show f / 2 < f by linarith) (s := t₀) (t := t)
    (fun z hz => interior_vis_subset_val t₀ hlc (h1 hz).1)
    (fun z hz => interior_vis_subset_val t hΨb
      (ht1 (show z ∈ G.boxSet (i + 1) (G.levelFibre w) B' by rw [← hB'1]; exact hz)))
    (fun z hz => mem_interior_mt_symm
      (ht2 (show z ∈ G.boxBoundary (i + 1) (G.levelFibre w) B' by rw [← hB'2]; exact hz)))
  refine ⟨s, fun z hz => ?_, fun z hz => ?_⟩
  · rcases le_total (θ.eval z) (f / 2) with h | h
    · exact interior_mt_subset_val_left s t₀ (hs1 ⟨hz, h⟩)
    · exact interior_mt_subset_val_left s t (hs2 ⟨hz, h⟩)
  · have hθz := hθ0 _ z hz
    have hz₀ : z ∈ G.boxSet (i + 1) (G.levelFibre w) B ∩ {z | θ.eval z ≤ f} :=
      ⟨hz.1, show θ.eval z ≤ f by linarith⟩
    have hc := (hcut Ξ z).1 (hΞ hz) (by linarith)
    have hm : z ∈ interior (G.Mt t₀ Ξ) := mem_interior_mt_of (h1 hz₀).2 (h2 ⟨hz₀, hc⟩)
    exact mem_interior_mt_trans (hs1 ⟨hz.1, show θ.eval z ≤ f / 2 by linarith⟩) hm

/-- Step 4 of the proof of Proposition 10.4.3, the successive joins. Let `t_u` see `Λ` on the boxes over `K ∩ {β_u ≤ 0}` and match `t₀` on their boundaries, where `Λ` dominates each `β_u`. Then for `F' ⊆ F` and a saturated `K'' ⊆ K` covered by the sets `{β_u < c_u}`, `u ∈ F'`, some model sees `Λ` on the box over `K''` and matches `t₀` on its boundary. -/
theorem exists_join (hglue : G.GluingProperty) {i k : ℕ} (hJ : G.HypersurfaceJoin (i + 1) k)
    {K : Set (G.L ∅)} (hKk : G.HasIndepLevels K k) (B : Box) {Λ : G.L ∅ → ℝ}
    (hΛ : Λ ∈ G.Φ ∅) {ι : Type*} [DecidableEq ι] (F : Finset ι) (β : ι → G.PLFun ∅)
    (c : ι → ℝ) (hc : ∀ u, c u < 0)
    (hΛF : ∀ u ∈ F, ∀ s : G.M (cubeVars (i + 1)),
      G.Vis s (fun z => Λ (G.base z)) ⊆ G.VisPL s (comp (Finset.empty_subset _) (β u)))
    (t₀ : G.M (cubeVars (i + 1))) (t : ι → G.M (cubeVars (i + 1)))
    (ht1 : ∀ u ∈ F, G.boxSet (i + 1) (K ∩ {z | (β u).eval z ≤ 0}) B ⊆
      interior (G.Vis (t u) (fun z => Λ (G.base z))))
    (ht2 : ∀ u ∈ F, G.boxBoundary (i + 1) (K ∩ {z | (β u).eval z ≤ 0}) B ⊆
      interior (G.Mt (t u) t₀)) :
    ∀ F' ⊆ F, ∀ K'' : Set (G.L ∅), G.IsSaturated K'' → K'' ⊆ K →
      (∀ z ∈ K'', ∃ u ∈ F', (β u).eval z < c u) →
      ∃ r : G.M (cubeVars (i + 1)),
        G.boxSet (i + 1) K'' B ⊆ interior (G.Vis r (fun z => Λ (G.base z))) ∧
        G.boxBoundary (i + 1) K'' B ⊆ interior (G.Mt r t₀) := by
  have hΛb : (fun z => Λ (G.base z)) ∈ G.Φ (cubeVars (i + 1)) := comp_base_mem hΛ
  intro F'
  induction F' using Finset.induction_on with
  | empty =>
    intro _ K'' _ _ hcov
    obtain ⟨r⟩ := G.nonempty (cubeVars (i + 1))
    refine ⟨r, fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨u, hu, -⟩ := hcov _ hz.1
      exact absurd hu (Finset.notMem_empty u)
    · obtain ⟨u, hu, -⟩ := hcov _ hz.1.1
      exact absurd hu (Finset.notMem_empty u)
  | insert u F₀ _ ih =>
    intro hF' K'' hK'' hK''K hcov
    have hu : u ∈ F := hF' (Finset.mem_insert_self u F₀)
    have hF₀ : F₀ ⊆ F := (Finset.subset_insert u F₀).trans hF'
    -- the part away from the new bump is joined already
    have hcov₁ : ∀ z ∈ K'' ∩ {z | c u ≤ (β u).eval z}, ∃ w ∈ F₀, (β w).eval z < c w := by
      intro z hz
      obtain ⟨w, hw, hlt⟩ := hcov z hz.1
      rcases Finset.mem_insert.mp hw with h | hw
      · rw [h] at hlt
        exact absurd (show c u ≤ (β u).eval z from hz.2) (not_le.mpr hlt)
      · exact ⟨w, hw, hlt⟩
    obtain ⟨r₁, hr₁1, hr₁2⟩ := ih hF₀ (K'' ∩ {z | c u ≤ (β u).eval z})
      (hK''.inter_ge (β u) (c u)) (inter_subset_left.trans hK''K) hcov₁
    -- the join across `β_u`
    have hW : ∀ s : G.M (cubeVars (i + 1)),
        G.Vis s (fun z => G.weight Λ (β u) (G.base z)) = G.Vis s (fun z => Λ (G.base z)) :=
      fun s => by
        rw [vis_weight_base s hΛ]
        exact inter_eq_left.mpr (hΛF u hu s)
    have hband₁ : K'' ∩ {z | c u ≤ (β u).eval z ∧ (β u).eval z ≤ 0} ⊆
        K ∩ {z | (β u).eval z ≤ 0} := fun v hv => ⟨hK''K hv.1, hv.2.2⟩
    have hband₂ : K'' ∩ {z | c u ≤ (β u).eval z ∧ (β u).eval z ≤ 0} ⊆
        K'' ∩ {z | c u ≤ (β u).eval z} := fun v hv => ⟨hv.1, hv.2.1⟩
    obtain ⟨x', y', r₂, hx', hx'y', hy', hr₂1, hr₂2, -, hr₂4⟩ :=
      hJ K'' hK'' (hKk.mono hK''K) B (β u) (c u) 0 (hc u) Λ hΛ (t u) r₁
        (by
          rw [hW]
          exact (boxSet_mono (inter_subset_inter_left _ hK''K) B).trans (ht1 u hu))
        (by
          rw [hW]
          exact hr₁1)
        (fun z hz => mem_interior_mt_trans
          (ht2 u hu (boxBoundary_mono hband₁ B hz))
          (mem_interior_mt_symm (hr₁2 (boxBoundary_mono hband₂ B hz))))
    have hx'0 : x' < 0 := hx'y'.trans hy'
    have htu : ∀ z ∈ G.boxSet (i + 1) K'' B, (β u).eval (G.base z) ≤ 0 →
        z ∈ interior (G.Vis (t u) (fun z => Λ (G.base z))) :=
      fun z hz h => ht1 u hu ⟨⟨hK''K hz.1, h⟩, hz.2⟩
    have hr₂v : ∀ z ∈ G.boxSet (i + 1) K'' B, c u ≤ (β u).eval (G.base z) →
        z ∈ interior (G.Vis r₂ (fun z => Λ (G.base z))) := fun z hz h => by
      have h' := hr₂1 ⟨⟨hz.1, h⟩, hz.2⟩
      rwa [hW] at h'
    -- glue `t_u` and `r₂` across the band `c_u ≤ β_u ≤ x'`
    obtain ⟨r, hr1, hr2⟩ := glue_interior_of hglue (K := G.boxSet (i + 1) K'' B)
      (comp (Finset.empty_subset _) (β u)) hx' (s := t u) (t := r₂)
      (fun z hz => interior_mono (hΛF u hu (t u))
        (htu z hz.1 (le_trans (show (β u).eval (G.base z) ≤ x' from hz.2) hx'0.le)))
      (fun z hz => interior_mono (hΛF u hu r₂)
        (hr₂v z hz.1 (show c u ≤ (β u).eval (G.base z) from hz.2)))
      (fun z hz => mem_interior_mt_symm (hr₂2 ⟨⟨hz.1.1, hz.2⟩, hz.1.2⟩))
    refine ⟨r, fun z hz => ?_, fun z hz => ?_⟩
    · by_cases h : (β u).eval (G.base z) ≤ x'
      · exact mem_interior_vis_of_mt hΛb (hr1 ⟨hz, h⟩) (htu z hz (h.trans hx'0.le))
      · have h' : c u ≤ (β u).eval (G.base z) := by linarith [not_le.mp h]
        exact mem_interior_vis_of_mt hΛb (hr2 ⟨hz, h'⟩) (hr₂v z hz h')
    · by_cases h : (β u).eval (G.base z) < c u
      · have hm : z ∈ interior (G.Mt (t u) t₀) :=
          ht2 u hu ⟨⟨⟨hK''K hz.1.1, (h.trans (hc u)).le⟩, hz.1.2⟩, hz.2⟩
        exact mem_interior_mt_trans
          (hr1 ⟨hz.1, show (β u).eval (G.base z) ≤ x' from (h.trans hx').le⟩) hm
      · have h' : c u ≤ (β u).eval (G.base z) := not_lt.mp h
        have h₁ := hr₂4 ⟨⟨⟨hz.1.1, h'⟩, hz.1.2⟩, hz.2⟩
        have h₂ := hr₁2 ⟨⟨⟨hz.1.1, h'⟩, hz.1.2⟩, hz.2⟩
        exact mem_interior_mt_trans (hr2 ⟨hz.1, h'⟩) (mem_interior_mt_trans h₁ h₂)

/-- Proposition 10.4.3 (point fillings and joins give spheres). Under P1, and P7 on `L_{[i+1]}`, `Pt(i, k)` and `Hyp(i + 1, k)` imply `Sph(i, k)`. -/
theorem sphereFilling_of_pointFilling (hglue : G.GluingProperty) {i k : ℕ}
    (hfam : G.FamilyPrincipalizationAt (i + 1)) (hP : G.PointFilling i k) (hJ : G.HypersurfaceJoin (i + 1) k) : G.SphereFilling i k := by
  classical
  intro K hK hKk B Ξ lam hlam hΞ
  have hlamb : (fun z => lam (G.base z)) ∈ G.Φ (cubeVars (i + 1)) := comp_base_mem hlam
  have hQc : IsCompact (G.boxSet (i + 1) K B) := isCompact_boxSet G (i + 1) hK.1 B
  have hQ'c : IsCompact (G.boxBoundary (i + 1) K B) :=
    isCompact_boxBoundary (G := G) (i + 1) hK.1 B
  -- Step 1: valid models near each level fibre
  choose sw hsw using fun w : K => exists_local_fill hglue hfam hP hK hKk w.2 B Ξ
    (fun z hz => interior_vis_subset_val Ξ hlamb (hΞ (boxBoundary_mono (hK.2 _ w.2) B hz)))
  -- Step 2: bumps and a finite subcover
  choose β c hc hβc hβs hβb using fun w : K =>
    exists_bump_of_subset hQc hQ'c (U₁ := interior (G.Val (sw w)))
      (U₂ := interior (G.Mt (sw w) Ξ)) isOpen_interior isOpen_interior w.1
      (fun y hy hb => (hsw w).1 (show y ∈ G.boxSet (i + 1) (G.levelFibre w.1) B from ⟨hb, hy.2⟩))
      (fun y hy hb => (hsw w).2
        (show y ∈ G.boxBoundary (i + 1) (G.levelFibre w.1) B from ⟨⟨hb, hy.1.2⟩, hy.2⟩))
  obtain ⟨F, hF⟩ := hK.1.elim_finite_subcover (fun w : K => {v | (β w).eval v < c w})
    (fun w => isOpen_lt (β w).continuous_eval continuous_const)
    (fun v hv => mem_iUnion.mpr ⟨⟨v, hv⟩, hβc ⟨v, hv⟩ v (mem_levelFibre_self v)⟩)
  have hcov : ∀ v ∈ K, ∃ u ∈ F, (β u).eval v < c u := fun v hv => by
    obtain ⟨u, hu, hlt⟩ := mem_iUnion₂.mp (hF hv)
    exact ⟨u, hu, hlt⟩
  -- Step 3: a collar inside the open set `N`
  have hNo : IsOpen (interior (G.Vis Ξ (fun z => lam (G.base z))) ∩
      ⋂ w ∈ F, (interior (G.Mt (sw w) Ξ) ∪ G.base ⁻¹' {v | 0 < (β w).eval v})) :=
    isOpen_interior.inter (isOpen_biInter_finset fun w _ => isOpen_interior.union
      ((isOpen_lt continuous_const (β w).continuous_eval).preimage continuous_base))
  have hKN : G.boxBoundary (i + 1) K B ⊆ interior (G.Vis Ξ (fun z => lam (G.base z))) ∩
      ⋂ w ∈ F, (interior (G.Mt (sw w) Ξ) ∪ G.base ⁻¹' {v | 0 < (β w).eval v}) := by
    intro z hz
    refine ⟨hΞ hz, mem_iInter₂.mpr fun w _ => ?_⟩
    by_cases h : (β w).eval (G.base z) ≤ 0
    · exact Or.inl (hβb w z hz h)
    · exact Or.inr (show 0 < (β w).eval (G.base z) from not_le.mp h)
  obtain ⟨θ, f, hθ, hf, hθ0, hQN, hBf⟩ := exists_collar i hK.1 B hNo hKN
  -- the log function `λ'' = λ + Σ_{w ∈ F} (β_w⁺ + β_w⁻)` and its cutoff
  have hpn : ∀ w ∈ F, (fun v => (β w).pos v + (β w).neg v) ∈ G.Φ ∅ :=
    fun w _ => G.add_mem (β w).pos_mem (β w).neg_mem
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : G.L ∅ → ℝ,
      Λ = fun v => lam v + ∑ w ∈ F, ((β w).pos v + (β w).neg v) := ⟨_, rfl⟩
  have hΛ : Λ ∈ G.Φ ∅ := by
    rw [hΛdef]
    exact G.add_mem hlam (sum_mem F hpn)
  have hΛb : (fun z => Λ (G.base z)) ∈ G.Φ (cubeVars (i + 1)) := comp_base_mem hΛ
  have hΛsub : ∀ (s : G.M (cubeVars (i + 1))) (z : G.L (cubeVars (i + 1))),
      z ∈ G.Vis s (fun z => Λ (G.base z)) → z ∈ G.Vis s (fun z => lam (G.base z)) ∧
        ∀ u ∈ F, z ∈ G.VisPL s (comp (Finset.empty_subset _) (β u)) := by
    intro s z hz
    subst hΛdef
    exact vis_lam_sum_subset s hlam F β hz
  obtain ⟨Λc, hΛc, hcut⟩ := exists_cutoff hθ hΛb (show f / 4 < f / 3 by linarith)
  -- P7 for the family of the bumps
  obtain ⟨t₀, tw, ⟨h1, h2⟩, ht⟩ := familyPrincipalization_finset hfam F
    (G.boxSet (i + 1) K B ∩ {z | θ.eval z ≤ f})
    (fun u => G.boxSet (i + 1) (K ∩ {v | (β u).eval v ≤ 0}) B) θ Ξ sw
    (show f / 2 < f by linarith) hΛc (hK.boxSet_inter_le (i + 1) B θ f)
    (fun u _ => (hK.inter_le (β u) 0).boxSet (i + 1) B)
    (fun z hz => hθ.interior_val_subset Ξ (interior_vis_subset_val Ξ hlamb (hQN hz).1))
    (fun u _ z hz => hθ.interior_val_subset (sw u)
      (hβs u z (boxSet_mono inter_subset_left B hz) hz.1.2))
    (fun u hu z hz => by
      have hz₀ : z ∈ G.boxSet (i + 1) K B ∩ {z | θ.eval z ≤ f} :=
        ⟨boxSet_mono inter_subset_left B hz.1, hz.2⟩
      refine ⟨hz₀, ?_⟩
      exact (mem_iInter₂.mp (hQN hz₀).2 u hu).resolve_right
        (not_lt.mpr (show (β u).eval (G.base z) ≤ 0 from hz.1.1.2)))
  -- the inner box at `θ = f / 2`
  obtain ⟨B', hB'⟩ := hBf (f / 2) (by linarith) (by linarith)
  have ht1 : ∀ u ∈ F, G.boxSet (i + 1) (K ∩ {v | (β u).eval v ≤ 0}) B' ⊆
      interior (G.Vis (tw u) (fun z => Λ (G.base z))) := by
    intro u hu z hz
    rw [← (hB' (K ∩ {v | (β u).eval v ≤ 0})).1] at hz
    have hθz : f / 2 ≤ θ.eval z := hz.2
    exact (hcut (tw u) z).2 ((ht u hu).1 hz.1).1 (by linarith)
  have ht2 : ∀ u ∈ F, G.boxBoundary (i + 1) (K ∩ {v | (β u).eval v ≤ 0}) B' ⊆
      interior (G.Mt (tw u) t₀) := by
    intro u hu z hz
    rw [← (hB' (K ∩ {v | (β u).eval v ≤ 0})).2] at hz
    exact (ht u hu).2.2 ⟨hz.1, (show θ.eval z = f / 2 from hz.2).le⟩
  -- Step 4: the successive joins
  obtain ⟨r, hr1, hr2⟩ := exists_join hglue hJ hKk B' hΛ F β c hc
    (fun u hu s z hz => (hΛsub s z hz).2 u hu) t₀ tw ht1 ht2 F (Finset.Subset.refl F) K hK
    subset_rfl hcov
  -- Step 5: the final gluing along the collar
  obtain ⟨Ξ', hΞ1, hΞ2⟩ := glue_collar hglue hQc hθ (show f / 2 < f by linarith) (s := t₀) (t := r)
    (fun z hz => interior_vis_subset_val t₀ hΛc (h1 hz).1)
    (fun z hz => interior_vis_subset_val r hΛb
      (hr1 (show z ∈ G.boxSet (i + 1) K B' by rw [← (hB' K).1]; exact hz)))
    (fun z hz => mem_interior_mt_symm
      (hr2 (show z ∈ G.boxBoundary (i + 1) K B' by rw [← (hB' K).2]; exact hz)))
  refine ⟨Ξ', fun z hz => ?_, fun z hz => ?_⟩
  · by_cases h : θ.eval z ≤ f / 2
    · have hz₀ : z ∈ G.boxSet (i + 1) K B ∩ {z | θ.eval z ≤ f} :=
        ⟨hz, show θ.eval z ≤ f by linarith⟩
      exact mem_interior_vis_of_mt hlamb (hΞ1 ⟨hz, h⟩)
        (mem_interior_vis_trans hlamb (h1 hz₀).2 (hQN hz₀).1)
    · have h' : f / 2 ≤ θ.eval z := (not_le.mp h).le
      have hrz := hr1 (show z ∈ G.boxSet (i + 1) K B' by rw [← (hB' K).1]; exact ⟨hz, h'⟩)
      exact mem_interior_vis_of_mt hlamb (hΞ2 ⟨hz, h'⟩)
        (interior_mono (fun y hy => (hΛsub r y hy).1) hrz)
  · have hθz := hθ0 K z hz
    have hz₀ : z ∈ G.boxSet (i + 1) K B ∩ {z | θ.eval z ≤ f} :=
      ⟨hz.1, show θ.eval z ≤ f by linarith⟩
    have hc' := (hcut Ξ z).1 (interior_vis_subset_val Ξ hlamb (hΞ hz)) (by linarith)
    have hm : z ∈ interior (G.Mt t₀ Ξ) := mem_interior_mt_of (h1 hz₀).2 (h2 ⟨hz₀, hc'⟩)
    exact mem_interior_mt_trans (hΞ1 ⟨hz.1, show θ.eval z ≤ f / 2 by linarith⟩) hm

end PatchingSystem

open PatchingSystem

/-- Proposition 10.4.3 holds: for a patching system with P1, and P7 on `L_{[i+1]}`, `Pt(i, k)` and `Hyp(i + 1, k)` imply `Sph(i, k)`. -/
theorem sphereFillingOfPointFilling : SphereFillingOfPointFilling.{u, v} :=
  fun _ hglue _ _ hfam hP hJ => sphereFilling_of_pointFilling hglue hfam hP hJ

end Patching

end Singularity
