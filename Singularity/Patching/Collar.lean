/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Patching.Elementary

/-!
# Boxes and collars

This file proves the facts on boxes that the proof uses and Lemma 10.3.4 of Volume 10 of the handbook, the collars of a box.

## Main definitions

* `PatchingSystem.cubeCoordPL i l`: the cube coordinate `ℓ_l` on `L_{[i]}` as a PL function (the constant `0` if `l ≥ i`).
* `PatchingSystem.bandFn i a b l`: the PL function `min(ℓ_l - a, b - ℓ_l)`.
* `PatchingSystem.collarFn i a b n`: the PL function `min_{l ≤ n} min(ℓ_l - a_l, b_l - ℓ_l)`.

## Main results

* `PatchingSystem.isCompact_boxSet`: box sets over compact sets are compact.
* `PatchingSystem.IsSaturated.boxSet`: box sets over saturated sets are saturated.
* `PatchingSystem.exists_collar`: Lemma 10.3.4.
* `PatchingSystem.exists_collarFn`: Lemma 10.3.4 with the collar function written out.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u v

open Set

namespace Singularity

namespace Patching

theorem cube_mem_cubeVars {i l : ℕ} : Var.cube l ∈ cubeVars i ↔ l < i := by
  simp only [cubeVars, Finset.mem_map, Finset.mem_range]
  constructor
  · rintro ⟨a, ha, h⟩
    have hal : a = l := Var.cube.inj h
    omega
  · intro h
    exact ⟨l, h, rfl⟩

theorem aux_not_mem_cubeVars {i j e : ℕ} : Var.aux j e ∉ cubeVars i := by
  simp [cubeVars]

theorem cubeVars_mono {i j : ℕ} (h : i ≤ j) : cubeVars i ⊆ cubeVars j := by
  intro v hv
  simp only [cubeVars, Finset.mem_map, Finset.mem_range] at hv ⊢
  obtain ⟨l, hl, rfl⟩ := hv
  exact ⟨l, by omega, rfl⟩

namespace PatchingSystem

variable {G : PatchingSystem.{u, v}}

open PLFun

/-- The cube coordinate `ℓ_l` on `L_{[i]}` as a PL function, and the constant `0` if `l ≥ i`. -/
noncomputable def cubeCoordPL (i l : ℕ) : G.PLFun (cubeVars i) :=
  if h : l < i then PLFun.coord (Var.cube l) (cube_mem_cubeVars.mpr h) else const 0

theorem eval_cubeCoordPL {i l : ℕ} (h : l < i) (z : G.L (cubeVars i)) :
    (cubeCoordPL i l : G.PLFun (cubeVars i)).eval z = G.coord _ (Var.cube l) z := by
  simp [cubeCoordPL, h]

theorem isUnivSeen_cubeCoordPL (i l : ℕ) : (cubeCoordPL i l : G.PLFun (cubeVars i)).IsUnivSeen := by
  unfold cubeCoordPL
  split_ifs with h
  · exact isUnivSeen_coord _
  · exact isUnivSeen_const 0

/-- The PL function `min(ℓ_l - a, b - ℓ_l)`. -/
noncomputable def bandFn (i : ℕ) (a b : ℕ → ℚ) (l : ℕ) : G.PLFun (cubeVars i) :=
  PLFun.inf (sub (cubeCoordPL i l) (const (a l))) (sub (const (b l)) (cubeCoordPL i l))

theorem eval_bandFn {i l : ℕ} (a b : ℕ → ℚ) (h : l < i) (z : G.L (cubeVars i)) :
    (bandFn i a b l : G.PLFun (cubeVars i)).eval z =
      min (G.coord _ (Var.cube l) z - a l) (b l - G.coord _ (Var.cube l) z) := by
  simp [bandFn, eval_cubeCoordPL h]

theorem isUnivSeen_bandFn (i : ℕ) (a b : ℕ → ℚ) (l : ℕ) :
    (bandFn i a b l : G.PLFun (cubeVars i)).IsUnivSeen :=
  ((isUnivSeen_cubeCoordPL i l).sub (isUnivSeen_const _)).inf
    ((isUnivSeen_const _).sub (isUnivSeen_cubeCoordPL i l))

/-- The PL function `min_{l ≤ n} min(ℓ_l - a_l, b_l - ℓ_l)`. -/
noncomputable def collarFn (i : ℕ) (a b : ℕ → ℚ) : ℕ → G.PLFun (cubeVars i)
  | 0 => bandFn i a b 0
  | n + 1 => PLFun.inf (collarFn i a b n) (bandFn i a b (n + 1))

theorem isUnivSeen_collarFn (i : ℕ) (a b : ℕ → ℚ) (n : ℕ) :
    (collarFn i a b n : G.PLFun (cubeVars i)).IsUnivSeen := by
  induction n with
  | zero => exact isUnivSeen_bandFn i a b 0
  | succ n ih => exact ih.inf (isUnivSeen_bandFn i a b _)

theorem le_collarFn_iff (i : ℕ) (a b : ℕ → ℚ) (n : ℕ) (z : G.L (cubeVars i)) (c : ℝ) :
    c ≤ (collarFn i a b n : G.PLFun (cubeVars i)).eval z ↔
      ∀ l ≤ n, c ≤ (bandFn i a b l : G.PLFun (cubeVars i)).eval z := by
  induction n with
  | zero =>
    simp only [collarFn, Nat.le_zero, forall_eq]
  | succ n ih =>
    simp only [collarFn, eval_inf, le_min_iff, ih]
    constructor
    · rintro ⟨h1, h2⟩ l hl
      rcases Nat.lt_or_ge l (n + 1) with h | h
      · exact h1 l (by omega)
      · rwa [show l = n + 1 by omega]
    · intro h
      exact ⟨fun l hl => h l (by omega), h _ le_rfl⟩

theorem collarFn_le_iff (i : ℕ) (a b : ℕ → ℚ) (n : ℕ) (z : G.L (cubeVars i)) (c : ℝ) :
    (collarFn i a b n : G.PLFun (cubeVars i)).eval z ≤ c ↔
      ∃ l ≤ n, (bandFn i a b l : G.PLFun (cubeVars i)).eval z ≤ c := by
  induction n with
  | zero =>
    simp only [collarFn, Nat.le_zero, exists_eq_left]
  | succ n ih =>
    simp only [collarFn, eval_inf, min_le_iff, ih]
    constructor
    · rintro (⟨l, hl, h⟩ | h)
      · exact ⟨l, by omega, h⟩
      · exact ⟨n + 1, le_rfl, h⟩
    · rintro ⟨l, hl, h⟩
      rcases Nat.lt_or_ge l (n + 1) with h' | h'
      · exact Or.inl ⟨l, by omega, h⟩
      · rw [show l = n + 1 by omega] at h
        exact Or.inr h

variable (G)

theorem isClosed_boxSet (i : ℕ) {K : Set (G.L ∅)} (hK : IsClosed K) (B : Box) :
    IsClosed (G.boxSet i K B) := by
  have e : G.boxSet i K B = G.base ⁻¹' K ∩
      ⋂ l ∈ {l | l < i}, G.coord _ (Var.cube l) ⁻¹' Icc (B.lo l) (B.hi l) := by
    ext z
    simp [boxSet]
  rw [e]
  refine (hK.preimage continuous_base).inter (isClosed_biInter fun l hl => ?_)
  exact isClosed_Icc.preimage (continuous_coord (cube_mem_cubeVars.mpr hl))

theorem isCompact_boxSet (i : ℕ) {K : Set (G.L ∅)} (hK : IsCompact K) (B : Box) :
    IsCompact (G.boxSet i K B) :=
  (G.isClosed_boxSet i hK.isClosed B).isCompact

variable {G}

theorem boxBoundary_subset_boxSet (i : ℕ) (K : Set (G.L ∅)) (B : Box) :
    G.boxBoundary i K B ⊆ G.boxSet i K B :=
  fun _ hz => hz.1

theorem boxSet_mono {i : ℕ} {K K' : Set (G.L ∅)} (h : K ⊆ K') (B : Box) :
    G.boxSet i K B ⊆ G.boxSet i K' B :=
  fun _ hz => ⟨h hz.1, hz.2⟩

theorem boxBoundary_mono {i : ℕ} {K K' : Set (G.L ∅)} (h : K ⊆ K') (B : Box) :
    G.boxBoundary i K B ⊆ G.boxBoundary i K' B :=
  fun _ hz => ⟨boxSet_mono h B hz.1, hz.2⟩

theorem isClosed_boxBoundary (i : ℕ) {K : Set (G.L ∅)} (hK : IsClosed K) (B : Box) :
    IsClosed (G.boxBoundary i K B) := by
  have e : G.boxBoundary i K B = G.boxSet i K B ∩
      ⋃ l ∈ Finset.range i, (G.coord _ (Var.cube l) ⁻¹' {B.lo l} ∪
        G.coord _ (Var.cube l) ⁻¹' {B.hi l}) := by
    ext z
    simp [boxBoundary]
  rw [e]
  refine (G.isClosed_boxSet i hK B).inter (isClosed_biUnion_finset fun l hl => ?_)
  have hl' : l < i := Finset.mem_range.mp hl
  exact (isClosed_singleton.preimage (continuous_coord (cube_mem_cubeVars.mpr hl'))).union
    (isClosed_singleton.preimage (continuous_coord (cube_mem_cubeVars.mpr hl')))

theorem isCompact_boxBoundary (i : ℕ) {K : Set (G.L ∅)} (hK : IsCompact K) (B : Box) :
    IsCompact (G.boxBoundary i K B) :=
  (isClosed_boxBoundary i hK.isClosed B).isCompact

theorem base_mem_levelFibre {S : Finset Var} {z z' : G.L S} (h : z' ∈ G.levelFibre z) :
    G.base z' ∈ G.levelFibre (G.base z) := by
  intro f hf
  exact h _ (G.comp_mem _ hf)

/-- Box sets over saturated sets are saturated. -/
theorem IsSaturated.boxSet {K : Set (G.L ∅)} (hK : G.IsSaturated K) (i : ℕ) (B : Box) :
    G.IsSaturated (G.boxSet i K B) := by
  refine ⟨isCompact_boxSet G i hK.1 B, fun z hz z' hz' => ⟨hK.2 _ hz.1 (base_mem_levelFibre hz'),
    fun l hl => ?_⟩⟩
  rw [hz' _ (G.coord_mem (cube_mem_cubeVars.mpr hl))]
  exact hz.2 l hl

/-- Box sets over saturated sets intersected with a sublevel set of a PL function are saturated. -/
theorem IsSaturated.boxSet_inter_le {K : Set (G.L ∅)} (hK : G.IsSaturated K) (i : ℕ) (B : Box)
    (θ : G.PLFun (cubeVars i)) (f : ℝ) :
    G.IsSaturated (G.boxSet i K B ∩ {z | θ.eval z ≤ f}) :=
  (hK.boxSet i B).inter_le θ f

/-- If finitely many properties each hold for all small positive reals, they hold together for all small positive reals. -/
theorem exists_pos_forall_lt {P : ℕ → ℝ → Prop} (n : ℕ)
    (hP : ∀ l < n, ∃ d > 0, ∀ d', 0 < d' → d' ≤ d → P l d') :
    ∃ d > 0, ∀ d', 0 < d' → d' ≤ d → ∀ l < n, P l d' := by
  induction n with
  | zero => exact ⟨1, one_pos, fun _ _ _ l hl => absurd hl (Nat.not_lt_zero l)⟩
  | succ n ih =>
    obtain ⟨d₁, hd₁, h₁⟩ := ih fun l hl => hP l (by omega)
    obtain ⟨d₂, hd₂, h₂⟩ := hP n (by omega)
    refine ⟨min d₁ d₂, lt_min hd₁ hd₂, fun d' hd' hle l hl => ?_⟩
    rcases Nat.lt_or_ge l n with h | h
    · exact h₁ d' hd' (hle.trans (min_le_left _ _)) l h
    · rw [show l = n by omega]
      exact h₂ d' hd' (hle.trans (min_le_right _ _))

/-- Lemma 10.3.4 with the collar function written out: the function `θ` of `exists_collar` can be taken to be `collarFn (i + 1) a b i` for rational ends `a`, `b` with `lo_l < a_l` and `b_l < hi_l`. -/
theorem exists_collarFn (i : ℕ) {K : Set (G.L ∅)} (hK : IsCompact K) (B : Box)
    {N : Set (G.L (cubeVars (i + 1)))} (hN : IsOpen N) (hKN : G.boxBoundary (i + 1) K B ⊆ N) :
    ∃ (a b : ℕ → ℚ) (f₀ : ℝ), 0 < f₀ ∧ (∀ l, B.lo l < a l ∧ (b l : ℝ) < B.hi l) ∧
      (∀ (K' : Set (G.L ∅)) (z : G.L (cubeVars (i + 1))), z ∈ G.boxBoundary (i + 1) K' B →
        (collarFn (i + 1) a b i : G.PLFun (cubeVars (i + 1))).eval z ≤ 0) ∧
      G.boxSet (i + 1) K B ∩
          {z | (collarFn (i + 1) a b i : G.PLFun (cubeVars (i + 1))).eval z ≤ f₀} ⊆ N ∧
      ∀ f : ℝ, 0 < f → f ≤ f₀ → ∃ Bf : Box, ∀ K' : Set (G.L ∅),
        G.boxSet (i + 1) K' B ∩
            {z | f ≤ (collarFn (i + 1) a b i : G.PLFun (cubeVars (i + 1))).eval z} =
          G.boxSet (i + 1) K' Bf ∧
        G.boxSet (i + 1) K' B ∩
            {z | (collarFn (i + 1) a b i : G.PLFun (cubeVars (i + 1))).eval z = f} =
          G.boxBoundary (i + 1) K' Bf := by
  have hAc : IsCompact (G.boxSet (i + 1) K B) := isCompact_boxSet G (i + 1) hK B
  have hP : ∀ l < i + 1, ∃ d > 0, ∀ d', 0 < d' → d' ≤ d →
      (G.boxSet (i + 1) K B ∩ {z | G.coord _ (Var.cube l) z - B.lo l ≤ d'} ⊆ N ∧
        G.boxSet (i + 1) K B ∩ {z | B.hi l - G.coord _ (Var.cube l) z ≤ d'} ⊆ N ∧
        d' ≤ (B.hi l - B.lo l) / 2) := by
    intro l hl
    have hcont : Continuous (G.coord (cubeVars (i + 1)) (Var.cube l)) :=
      continuous_coord (cube_mem_cubeVars.mpr hl)
    obtain ⟨d₁, hd₁, h₁⟩ := exists_pos_sublevel_subset
      (f := fun z => G.coord _ (Var.cube l) z - B.lo l) hAc hN
      (hcont.sub continuous_const).continuousOn (fun z hz => by
        have h0 : G.coord _ (Var.cube l) z - B.lo l ≤ 0 := hz.2
        exact hKN ⟨hz.1, l, hl, Or.inl (le_antisymm (by linarith) (hz.1.2 l hl).1)⟩)
    obtain ⟨d₂, hd₂, h₂⟩ := exists_pos_sublevel_subset
      (f := fun z => B.hi l - G.coord _ (Var.cube l) z) hAc hN
      (continuous_const.sub hcont).continuousOn (fun z hz => by
        have h0 : B.hi l - G.coord _ (Var.cube l) z ≤ 0 := hz.2
        exact hKN ⟨hz.1, l, hl, Or.inr (le_antisymm (hz.1.2 l hl).2 (by linarith))⟩)
    have hlh := B.lo_lt_hi l
    refine ⟨min (min d₁ d₂) ((B.hi l - B.lo l) / 2), lt_min (lt_min hd₁ hd₂) (by linarith),
      fun d' hd' hle => ⟨fun z hz => ?_, fun z hz => ?_, hle.trans (min_le_right _ _)⟩⟩
    · have h0 : G.coord _ (Var.cube l) z - B.lo l ≤ d' := hz.2
      have h3 : d' ≤ d₁ := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
      exact h₁ ⟨hz.1, show G.coord _ (Var.cube l) z - B.lo l ≤ d₁ by linarith⟩
    · have h0 : B.hi l - G.coord _ (Var.cube l) z ≤ d' := hz.2
      have h3 : d' ≤ d₂ := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
      exact h₂ ⟨hz.1, show B.hi l - G.coord _ (Var.cube l) z ≤ d₂ by linarith⟩
  obtain ⟨d, hd, hdP⟩ := exists_pos_forall_lt (i + 1) hP
  have hP' := hdP d hd le_rfl
  have hlo : ∀ l, ∃ q : ℚ, B.lo l < q ∧ (q : ℝ) < B.lo l + d / 2 :=
    fun l => exists_rat_btwn (by linarith)
  have hhi : ∀ l, ∃ q : ℚ, B.hi l - d / 2 < q ∧ (q : ℝ) < B.hi l :=
    fun l => exists_rat_btwn (by linarith)
  choose a ha₁ ha₂ using hlo
  choose b hb₁ hb₂ using hhi
  refine ⟨a, b, d / 2, half_pos hd, fun l => ⟨ha₁ l, hb₂ l⟩, ?_, ?_, ?_⟩
  · intro K' z hz
    obtain ⟨l, hl, hlz⟩ := hz.2
    rw [collarFn_le_iff]
    refine ⟨l, by omega, ?_⟩
    rw [eval_bandFn a b hl]
    rcases hlz with h | h
    · rw [h]
      exact (min_le_left _ _).trans (by linarith [ha₁ l])
    · rw [h]
      exact (min_le_right _ _).trans (by linarith [hb₂ l])
  · intro z hz
    have hθ : (collarFn (i + 1) a b i : G.PLFun (cubeVars (i + 1))).eval z ≤ d / 2 := hz.2
    rw [collarFn_le_iff] at hθ
    obtain ⟨l, hl, hlz⟩ := hθ
    have hl' : l < i + 1 := by omega
    rw [eval_bandFn a b hl', min_le_iff] at hlz
    obtain ⟨h1, h2, -⟩ := hP' l hl'
    rcases hlz with h | h
    · have := ha₂ l
      exact h1 ⟨hz.1, show G.coord _ (Var.cube l) z - B.lo l ≤ d by linarith⟩
    · have := hb₁ l
      exact h2 ⟨hz.1, show B.hi l - G.coord _ (Var.cube l) z ≤ d by linarith⟩
  · intro f hf hff₀
    have hl2 : ∀ l < i + 1, d ≤ (B.hi l - B.lo l) / 2 := fun l hl => (hP' l hl).2.2
    obtain ⟨Bf, hBflo, hBfhi⟩ : ∃ Bf : Box, (∀ l < i + 1, Bf.lo l = a l + f) ∧
        (∀ l < i + 1, Bf.hi l = b l - f) := by
      refine ⟨{ lo := fun l => if l < i + 1 then (a l : ℝ) + f else B.lo l
                hi := fun l => if l < i + 1 then (b l : ℝ) - f else B.hi l
                neg_one_lt_lo := fun l => ?_
                lo_lt_hi := fun l => ?_
                hi_lt_zero := fun l => ?_ }, fun l hl => by simp [hl], fun l hl => by simp [hl]⟩
      · split_ifs
        · linarith [B.neg_one_lt_lo l, ha₁ l]
        · exact B.neg_one_lt_lo l
      · split_ifs with hl
        · linarith [hl2 l hl, ha₂ l, hb₁ l]
        · exact B.lo_lt_hi l
      · split_ifs
        · linarith [B.hi_lt_zero l, hb₂ l]
        · exact B.hi_lt_zero l
    have hband : ∀ l < i + 1, ∀ z : G.L (cubeVars (i + 1)),
        f ≤ (bandFn (i + 1) a b l : G.PLFun (cubeVars (i + 1))).eval z ↔
          G.coord _ (Var.cube l) z ∈ Icc (Bf.lo l) (Bf.hi l) := by
      intro l hl z
      rw [eval_bandFn a b hl, le_min_iff, hBflo l hl, hBfhi l hl, mem_Icc]
      constructor
      · rintro ⟨h1, h2⟩
        constructor <;> linarith
      · rintro ⟨h1, h2⟩
        constructor <;> linarith
    refine ⟨Bf, fun K' => ?_⟩
    have e1 : G.boxSet (i + 1) K' B ∩
        {z | f ≤ (collarFn (i + 1) a b i : G.PLFun (cubeVars (i + 1))).eval z} =
          G.boxSet (i + 1) K' Bf := by
      ext z
      simp only [mem_inter_iff, mem_ofPred_eq, boxSet, le_collarFn_iff]
      constructor
      · rintro ⟨⟨hK, -⟩, h⟩
        exact ⟨hK, fun l hl => (hband l hl z).mp (h l (by omega))⟩
      · rintro ⟨hK, h⟩
        refine ⟨⟨hK, fun l hl => ?_⟩, fun l hl => (hband l (by omega) z).mpr (h l (by omega))⟩
        have h' := h l hl
        rw [hBflo l hl, hBfhi l hl, mem_Icc] at h'
        rw [mem_Icc]
        constructor <;> linarith [h'.1, h'.2, ha₁ l, hb₂ l]
    refine ⟨e1, ?_⟩
    ext z
    constructor
    · rintro ⟨hz, hθ⟩
      have hθ' : f ≤ (collarFn (i + 1) a b i : G.PLFun (cubeVars (i + 1))).eval z :=
        le_of_eq (Eq.symm hθ)
      have hzf : z ∈ G.boxSet (i + 1) K' Bf := by
        rw [← e1]
        exact ⟨hz, hθ'⟩
      refine ⟨hzf, ?_⟩
      have hθ'' : (collarFn (i + 1) a b i : G.PLFun (cubeVars (i + 1))).eval z ≤ f := le_of_eq hθ
      rw [collarFn_le_iff] at hθ''
      obtain ⟨l, hl, hlz⟩ := hθ''
      have hl' : l < i + 1 := by omega
      refine ⟨l, hl', ?_⟩
      have hin := hzf.2 l hl'
      rw [hBflo l hl', hBfhi l hl', mem_Icc] at hin
      rw [hBflo l hl', hBfhi l hl']
      rw [eval_bandFn a b hl', min_le_iff] at hlz
      rcases hlz with h | h
      · exact Or.inl (le_antisymm (by linarith) hin.1)
      · exact Or.inr (le_antisymm hin.2 (by linarith))
    · rintro ⟨hzf, l, hl, hlz⟩
      have hz : z ∈ G.boxSet (i + 1) K' B ∩
          {z | f ≤ (collarFn (i + 1) a b i : G.PLFun (cubeVars (i + 1))).eval z} := by
        rw [e1]
        exact hzf
      refine ⟨hz.1, le_antisymm ?_ hz.2⟩
      rw [collarFn_le_iff]
      refine ⟨l, by omega, ?_⟩
      rw [eval_bandFn a b hl]
      rw [hBflo l hl, hBfhi l hl] at hlz
      rcases hlz with h | h
      · exact (min_le_left _ _).trans (le_of_eq (by rw [h]; ring))
      · exact (min_le_right _ _).trans (le_of_eq (by rw [h]; ring))

/-- Lemma 10.3.4, collars. Let `K ⊆ L_∅` be compact, `B` a box and `N` an open neighbourhood of `∂Box_{i+1}(K, B)`. There are a universally seen PL function `θ` of the cube coordinates and `f₀ > 0` such that `θ ≤ 0` on `∂Box_{i+1}(K', B)` for every `K'`, `Box_{i+1}(K, B) ∩ {θ ≤ f₀} ⊆ N`, and for `0 < f ≤ f₀` there is a box `B_f` with `Box_{i+1}(K', B) ∩ {θ ≥ f} = Box_{i+1}(K', B_f)` and `Box_{i+1}(K', B) ∩ {θ = f} = ∂Box_{i+1}(K', B_f)` for every `K'`. -/
theorem exists_collar (i : ℕ) {K : Set (G.L ∅)} (hK : IsCompact K) (B : Box)
    {N : Set (G.L (cubeVars (i + 1)))} (hN : IsOpen N) (hKN : G.boxBoundary (i + 1) K B ⊆ N) :
    ∃ (θ : G.PLFun (cubeVars (i + 1))) (f₀ : ℝ), θ.IsUnivSeen ∧ 0 < f₀ ∧
      (∀ (K' : Set (G.L ∅)) (z : G.L (cubeVars (i + 1))), z ∈ G.boxBoundary (i + 1) K' B →
        θ.eval z ≤ 0) ∧
      G.boxSet (i + 1) K B ∩ {z | θ.eval z ≤ f₀} ⊆ N ∧
      ∀ f : ℝ, 0 < f → f ≤ f₀ → ∃ Bf : Box, ∀ K' : Set (G.L ∅),
        G.boxSet (i + 1) K' B ∩ {z | f ≤ θ.eval z} = G.boxSet (i + 1) K' Bf ∧
        G.boxSet (i + 1) K' B ∩ {z | θ.eval z = f} = G.boxBoundary (i + 1) K' Bf := by
  obtain ⟨a, b, f₀, hf₀, -, h₁, h₂, h₃⟩ := exists_collarFn i hK B hN hKN
  exact ⟨_, f₀, isUnivSeen_collarFn _ _ _ _, hf₀, h₁, h₂, h₃⟩

end PatchingSystem

end Patching

end Singularity
