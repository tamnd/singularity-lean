/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Patching.Collar
import Singularity.Patching.Slice
import Singularity.Patching.Four

/-!
# Filling near a level fibre

This file proves Proposition 10.4.4 of Volume 10 of the handbook: under P1, P2, P4, P5 and P6 alone, `Pt(i, k)` holds whenever `i + 1 ≤ k`. Near the boundary of the box over a level fibre `Fib(w)` the given model is joined to the local chart of P4 through the homotopy of P5, sliced back by Lemma 10.3.6 and glued with P1. This gives a model on `L_{[i+1] ∪ U}` that sees the target over the box at the frozen values `c` of the auxiliary variables `U`. While the values of the log functions at `w` and the frozen values are linearly dependent over `ℚ`, one auxiliary variable is a rational combination of the others on the slice, and slicing along it removes it. Once they are independent, P6 thickens the model, and slicing at rational values near `c` gives the filling.

## Main definitions

* `PatchingSystem.PLFun.qsmul`: a rational multiple of a PL function.
* `PatchingSystem.PLFun.psum`: a finite sum of PL functions.
* `PatchingSystem.FillInv`: the state of the filling after freezing the auxiliary variables `V` at `c`.

## Main results

* `PatchingSystem.exists_fillInv_start`: Steps 1 to 5 of the proof, the model over the box at the frozen values.
* `PatchingSystem.fillInv_erase`: Step 6, removing an auxiliary variable that is a rational combination of the others.
* `PatchingSystem.exists_fill_of_fillInv`: Steps 7 and 8, thickening and slicing at rational values.
* `PatchingSystem.pointFilling`: Proposition 10.4.4.
* `Patching.pointFillingHolds`: the statement `PointFillingHolds` holds.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u v

open Set

namespace Singularity

namespace Patching

theorem not_mem_cubeVars_of_isAux {u : Var} (hu : u.IsAux) (i : ℕ) : u ∉ cubeVars i := by
  cases u with
  | cube l => exact (hu : False).elim
  | aux j e => exact aux_not_mem_cubeVars

namespace PatchingSystem

variable {G : PatchingSystem.{u, v}} {S T : Finset Var}

open PLFun

/-- A finite sum of log functions is a log function. -/
theorem sum_mem {ι : Type*} [DecidableEq ι] (F : Finset ι) {f : ι → G.L S → ℝ}
    (hf : ∀ j ∈ F, f j ∈ G.Φ S) : (fun z => ∑ j ∈ F, f j z) ∈ G.Φ S := by
  revert hf
  refine Finset.induction_on F ?_ ?_
  · intro _
    simpa using G.zero_mem S
  · intro a F ha ih hf
    simp only [Finset.sum_insert ha]
    exact G.add_mem (hf a (Finset.mem_insert_self a F))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Seeing a finite sum of log functions means being valid and seeing each summand. -/
theorem vis_sum_iff (s : G.M S) {ι : Type*} [DecidableEq ι] (F : Finset ι)
    {f : ι → G.L S → ℝ} (hf : ∀ j ∈ F, f j ∈ G.Φ S) {z : G.L S} :
    z ∈ G.Vis s (fun z => ∑ j ∈ F, f j z) ↔ z ∈ G.Val s ∧ ∀ j ∈ F, z ∈ G.Vis s (f j) := by
  revert hf
  refine Finset.induction_on F ?_ ?_
  · intro _
    simp [Val]
  · intro a F ha ih hf
    have hfa := hf a (Finset.mem_insert_self a F)
    have hfF : ∀ j ∈ F, f j ∈ G.Φ S := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert ha]
    rw [vis_add_iff s hfa (sum_mem F hfF), ih hfF, Finset.forall_mem_insert]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h2, h1, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h2, h1, h3⟩

theorem comp_base_mem {F : G.L ∅ → ℝ} (hF : F ∈ G.Φ ∅) : (fun z => F (G.base z)) ∈ G.Φ S :=
  G.comp_mem _ hF

theorem fun_base_proj (h : S ⊆ T) (F : G.L ∅ → ℝ) :
    (fun z => F (G.base (G.proj h z))) = fun z => F (G.base z) :=
  funext fun z => by rw [base_proj]

/-- A restriction sees a pulled back log function of `L_∅` over each point where the model sees it. -/
theorem vis_res_base (h : S ⊆ T) (s : G.M S) {F : G.L ∅ → ℝ} (hF : F ∈ G.Φ ∅) {z : G.L T}
    (hz : G.proj h z ∈ G.Vis s (fun z => F (G.base z))) :
    z ∈ G.Vis (G.res h s) (fun z => F (G.base z)) := by
  have := G.vis_res' h s (f := fun z => F (G.base z)) (comp_base_mem hF) hz
  rwa [fun_base_proj] at this

namespace PLFun

/-- A rational multiple of a PL function. -/
noncomputable def qsmul (q : ℚ) (ψ : G.PLFun S) : G.PLFun S :=
  if hq : 0 < q then smul q hq ψ
  else if hq' : q < 0 then negate (smul (-q) (neg_pos.mpr hq') ψ) else const 0

@[simp] theorem eval_qsmul (q : ℚ) (ψ : G.PLFun S) (z : G.L S) :
    (qsmul q ψ).eval z = q * ψ.eval z := by
  unfold qsmul
  split_ifs with h1 h2
  · exact eval_smul _ _ _ _
  · rw [eval_negate, eval_smul]
    push_cast
    ring
  · have : q = 0 := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
    subst this
    simp

theorem IsDominated.qsmul {ψ : G.PLFun S} {lam : G.L S → ℝ} (hlam : lam ∈ G.Φ S)
    (hψ : ψ.IsDominated lam) (q : ℚ) : (PLFun.qsmul q ψ).IsDominated lam := by
  unfold PLFun.qsmul
  split_ifs
  · exact hψ.smul _ _
  · exact (hψ.smul _ _).negate
  · exact (isUnivSeen_const 0).isDominated hlam

/-- A finite sum of PL functions, with the sums of the parts as presentation. -/
def psum {ι : Type*} [DecidableEq ι] (F : Finset ι) (φ : ι → G.PLFun S) : G.PLFun S :=
  ⟨fun z => ∑ j ∈ F, (φ j).pos z, fun z => ∑ j ∈ F, (φ j).neg z,
    sum_mem F fun j _ => (φ j).pos_mem, sum_mem F fun j _ => (φ j).neg_mem⟩

@[simp] theorem eval_psum {ι : Type*} [DecidableEq ι] (F : Finset ι) (φ : ι → G.PLFun S)
    (z : G.L S) : (psum F φ).eval z = ∑ j ∈ F, (φ j).eval z := by
  simp only [psum, eval, Finset.sum_sub_distrib]

theorem IsDominated.psum {ι : Type*} [DecidableEq ι] {lam : G.L S → ℝ} (hlam : lam ∈ G.Φ S)
    (F : Finset ι) {φ : ι → G.PLFun S} (hφ : ∀ j ∈ F, (φ j).IsDominated lam) :
    (PLFun.psum F φ).IsDominated lam := by
  intro T h s z hz
  have hval := G.vis_subset_val s (G.comp_mem h hlam) hz
  refine ⟨(vis_sum_iff s F (f := fun j z => (φ j).pos (G.proj h z))
    (fun j _ => G.comp_mem h (φ j).pos_mem)).2 ⟨hval, fun j hj => (hφ j hj T h s hz).1⟩,
    (vis_sum_iff s F (f := fun j z => (φ j).neg (G.proj h z))
    (fun j _ => G.comp_mem h (φ j).neg_mem)).2 ⟨hval, fun j hj => (hφ j hj T h s hz).2⟩⟩

/-- The coordinate `ℓ_y` as a PL function, and the constant `0` if `y ∉ S`. -/
noncomputable def coordPL (S : Finset Var) (y : Var) : G.PLFun S :=
  if h : y ∈ S then PLFun.coord y h else const 0

theorem eval_coordPL {y : Var} (hy : y ∈ S) (z : G.L S) :
    (coordPL S y : G.PLFun S).eval z = G.coord S y z := by
  simp [coordPL, hy]

theorem isUnivSeen_coordPL (S : Finset Var) (y : Var) : (coordPL S y : G.PLFun S).IsUnivSeen := by
  unfold coordPL
  split_ifs
  · exact isUnivSeen_coord _
  · exact isUnivSeen_const 0

end PLFun

/-- A log function `λ_l` is dominated by `λ₀ + Σ_j λ_j`. -/
theorem isDominated_ofLog_sum {n : ℕ} {lam₀ : G.L S → ℝ} (hlam₀ : lam₀ ∈ G.Φ S)
    {lam : Fin n → G.L S → ℝ} (hlam : ∀ l, lam l ∈ G.Φ S) (l : Fin n) :
    (ofLog (lam l) (hlam l)).IsDominated (fun z => lam₀ z + ∑ j, lam j z) := by
  intro T h s z hz
  have hz' := (vis_add_iff s (G.comp_mem h hlam₀)
    (sum_mem (f := fun j z => lam j (G.proj h z)) Finset.univ
      fun j _ => G.comp_mem h (hlam j))).1 hz
  obtain ⟨hval, hj⟩ := (vis_sum_iff s Finset.univ (f := fun j z => lam j (G.proj h z))
    fun j _ => G.comp_mem h (hlam j)).1 hz'.2
  exact ⟨hj l (Finset.mem_univ l), hval⟩

/-- The state of the filling. With `R` the cube variables, `A` the box and `A'` its boundary, a model `Z` on `L_{R ∪ V}` sees `F` on the points over `A` where `ℓ_y = c_y` for `y ∈ V`, and an open set `O` that contains the points over `A'` where `ℓ_y = c_y` lies over `N` and inside `Mt(Z, Ξ|_{R ∪ V})`. -/
def FillInv (R : Finset Var) (A A' N : Set (G.L R)) (Ξ : G.M R) (F : G.L ∅ → ℝ)
    (V : Finset Var) (c : Var → ℝ) : Prop :=
  ∃ (Z : G.M (R ∪ V)) (O : Set (G.L (R ∪ V))), IsOpen O ∧
    (∀ z, G.proj Finset.subset_union_left z ∈ A → (∀ y ∈ V, G.coord _ y z = c y) →
      z ∈ G.Vis Z (fun z => F (G.base z))) ∧
    (∀ z ∈ O, z ∈ G.Mt Z (G.res Finset.subset_union_left Ξ) ∧
      G.proj Finset.subset_union_left z ∈ N) ∧
    (∀ z, G.proj Finset.subset_union_left z ∈ A' → (∀ y ∈ V, G.coord _ y z = c y) → z ∈ O)

/-- Steps 1 to 5 of the proof of Proposition 10.4.4. If `Ξ` sees `F` near the boundary of the box over `Fib(w)`, there are auxiliary variables `U` with values `c` and a model on `L_{[i+1] ∪ U}` in the state `FillInv`. -/
theorem exists_fillInv_start (hG : G.PointFillingHypotheses) {i : ℕ} {w : G.L ∅} (B : Box)
    (Ξ : G.M (cubeVars (i + 1))) {F : G.L ∅ → ℝ} (hF : F ∈ G.Φ ∅)
    (hΞ : G.boxBoundary (i + 1) (G.levelFibre w) B ⊆
      interior (G.Vis Ξ (fun z => F (G.base z)))) :
    ∃ (U : Finset Var) (c : Var → ℝ), (∀ u ∈ U, u.IsAux) ∧
      (∀ u ∈ U, -u.bound < c u ∧ c u < 0) ∧
      G.FillInv (cubeVars (i + 1)) (G.boxSet (i + 1) (G.levelFibre w) B)
        (G.boxBoundary (i + 1) (G.levelFibre w) B)
        (interior (G.Vis Ξ (fun z => F (G.base z)))) Ξ F U c := by
  have hFR : (fun z => F (G.base z)) ∈ G.Φ (cubeVars (i + 1)) := comp_base_mem hF
  -- Step 1: the collar.
  obtain ⟨a, b, f₀, hf₀, hab, hθ0, hθN, -⟩ := exists_collarFn i (isClosed_levelFibre w).isCompact
    B isOpen_interior hΞ
  obtain ⟨θ, hθdef⟩ : ∃ θ : G.PLFun (cubeVars (i + 1)), θ = collarFn (i + 1) a b i := ⟨_, rfl⟩
  rw [← hθdef] at hθ0 hθN
  have hθu : θ.IsUnivSeen := by
    rw [hθdef]
    exact isUnivSeen_collarFn _ _ _ _
  obtain ⟨e, he0, he⟩ : ∃ e : ℚ, (0 : ℝ) < e ∧ (e : ℝ) < f₀ / 3 :=
    exists_rat_btwn (by linarith)
  have he0' : 0 < e := by exact_mod_cast he0
  have hband : ∀ z : G.L (cubeVars (i + 1)), θ.eval z ≤ 3 * e ↔ ∃ l : Fin (i + 1),
      min (G.coord _ (Var.cube l) z - a l) (b l - G.coord _ (Var.cube l) z) ≤ 3 * e := by
    intro z
    rw [hθdef, collarFn_le_iff]
    constructor
    · rintro ⟨l, hl, h⟩
      refine ⟨⟨l, by omega⟩, ?_⟩
      rwa [eval_bandFn a b (by omega)] at h
    · rintro ⟨l, h⟩
      refine ⟨l, Nat.lt_succ_iff.1 l.2, ?_⟩
      rwa [eval_bandFn a b l.2]
  -- Step 2: the local chart of P4 over the collar.
  set A := G.boxSet (i + 1) (G.levelFibre w) B with hA
  set N := interior (G.Vis Ξ (fun z => F (G.base z))) with hN
  have hAN : ∀ z ∈ A, θ.eval z ≤ 3 * e → z ∈ N := fun z hz hθ =>
    hθN ⟨hz, show θ.eval z ≤ f₀ by linarith⟩
  set Q : Set (Fin (i + 1) → ℝ) := (⋂ l : Fin (i + 1), {r | r l ∈ Icc (B.lo l) (B.hi l)}) ∩
    ⋃ l : Fin (i + 1), {r | min (r l - a l) (b l - r l) ≤ 3 * e} with hQ
  have hQcl : IsClosed Q := by
    refine (isClosed_iInter fun l => isClosed_Icc.preimage (continuous_apply l)).inter
      (isClosed_iUnion_of_finite fun l => isClosed_le ?_ continuous_const)
    exact ((continuous_apply l).sub continuous_const).min
      (continuous_const.sub (continuous_apply l))
  have hQc : IsCompact Q :=
    (isCompact_univ_pi fun l => isCompact_Icc).of_isClosed_subset hQcl
      fun r hr => Set.mem_univ_pi.2 fun l => Set.mem_iInter.1 hr.1 l
  have hQne : Q.Nonempty := by
    refine ⟨fun l => B.lo l, Set.mem_iInter.2 fun l => ⟨le_rfl, (B.lo_lt_hi l).le⟩,
      Set.mem_iUnion.2 ⟨0, ?_⟩⟩
    have := (hab ((0 : Fin (i + 1)) : ℕ)).1
    show min (B.lo ((0 : Fin (i + 1)) : ℕ) - a ((0 : Fin (i + 1)) : ℕ))
      (b ((0 : Fin (i + 1)) : ℕ) - B.lo ((0 : Fin (i + 1)) : ℕ)) ≤ 3 * e
    exact (min_le_left _ _).trans (by linarith)
  have hQb : ∀ r ∈ Q, ∀ l, -1 < r l ∧ r l < 0 := by
    intro r hr l
    have h := Set.mem_iInter.1 hr.1 l
    exact ⟨by linarith [B.neg_one_lt_lo l, h.1], by linarith [B.hi_lt_zero l, h.2]⟩
  have hAQ : ∀ z ∈ A, θ.eval z ≤ 3 * e → G.cubeCoords (i + 1) z ∈ Q := fun z hz hθ =>
    ⟨Set.mem_iInter.2 fun l => hz.2 l l.2, Set.mem_iUnion.2 ((hband z).1 hθ)⟩
  have hQA : ∀ z : G.L (cubeVars (i + 1)), G.base z ∈ G.levelFibre w →
      G.cubeCoords (i + 1) z ∈ Q → z ∈ A ∧ θ.eval z ≤ 3 * e := fun z hb hq =>
    ⟨⟨hb, fun l hl => Set.mem_iInter.1 hq.1 ⟨l, hl⟩⟩, (hband z).2 (by
      obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hq.2
      exact ⟨l, hl⟩)⟩
  have hQΞ : ∀ z : G.L (cubeVars (i + 1)), G.base z ∈ G.levelFibre w →
      G.cubeCoords (i + 1) z ∈ Q → z ∈ N := fun z hb hq =>
    hAN z (hQA z hb hq).1 (hQA z hb hq).2
  obtain ⟨U, c, W, hUaux, hcU, hW⟩ := hG.localBox (i + 1) w Ξ F hF Q B hQc hQne hQb hQΞ
  have hRU : cubeVars (i + 1) ⊆ cubeVars (i + 1) ∪ U := Finset.subset_union_left
  have hFS : (fun z => F (G.base z)) ∈ G.Φ (cubeVars (i + 1) ∪ U) := comp_base_mem hF
  have hcube : ∀ (z : G.L (cubeVars (i + 1) ∪ U)) (l : ℕ), l < i + 1 →
      G.coord _ (Var.cube l) (G.proj hRU z) = G.coord _ (Var.cube l) z :=
    fun z l hl => G.coord_proj hRU (cube_mem_cubeVars.mpr hl) z
  have hWz : ∀ z : G.L (cubeVars (i + 1) ∪ U), G.proj hRU z ∈ A →
      (∀ u ∈ U, G.coord _ u z = c u) →
      z ∈ G.Vis W (fun z => F (G.base z)) ∧
        (θ.eval (G.proj hRU z) ≤ 3 * e → G.radius (G.res hRU Ξ) W z) := by
    intro z hzA hzc
    have hb : G.base z ∈ G.levelFibre w := by
      rw [← base_proj hRU]
      exact hzA.1
    obtain ⟨h1, h2⟩ := hW z hb hzc fun l hl => by
      rw [← hcube z l hl]
      exact hzA.2 l hl
    refine ⟨h1, fun hθ => h2 ?_⟩
    have hc := hAQ _ hzA hθ
    have e1 : G.cubeCoords (i + 1) (G.proj hRU z) = G.cubeCoords (i + 1) z :=
      funext fun l => hcube z l l.2
    rwa [e1] at hc
  -- Step 3: the homotopy of P5 from `Ξ` to `W`.
  set t := G.res hRU Ξ with ht
  set K₀ : Set (G.L (cubeVars (i + 1) ∪ U)) := {z | G.proj hRU z ∈ A ∧
    (∀ u ∈ U, G.coord _ u z = c u) ∧ θ.eval (G.proj hRU z) ≤ 3 * e} with hK₀
  have hNt : ∀ z : G.L (cubeVars (i + 1) ∪ U), G.proj hRU z ∈ N →
      z ∈ G.Vis t (fun z => F (G.base z)) := fun z hz =>
    vis_res_base hRU Ξ hF (interior_subset hz)
  have hNv : ∀ z : G.L (cubeVars (i + 1) ∪ U), G.proj hRU z ∈ N → z ∈ G.Val t := fun z hz =>
    G.vis_subset_val t hFS (hNt z hz)
  obtain ⟨v, hv, l₀, l₁, X, hl₀, hl₀₁, hl₁, hX⟩ := hG.extension t W K₀
    (fun z hz => hNv z (hAN _ hz.1 hz.2.2)) fun z hz => (hWz z hz.1 hz.2.1).2 hz.2.2
  -- Step 4: slicing `X` along a PL function of the collar.
  obtain ⟨a', ha'₀, ha'₁⟩ := exists_rat_btwn hl₀₁
  have ha'1 : (a' : ℝ) < -1 := ha'₁.trans hl₁
  obtain ⟨κ, hκ⟩ : ∃ κ : ℚ, κ = -(a' + 1 / 2) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    have : a' < -1 := by exact_mod_cast ha'1
    rw [hκ]
    linarith
  have hκ' : (κ : ℝ) = -(a' + 1 / 2) := by
    rw [hκ]
    push_cast
    ring
  obtain ⟨m, hmu, hm⟩ : ∃ m : G.PLFun (cubeVars (i + 1) ∪ U), m.IsUnivSeen ∧
      ∀ z, m.eval z = max (a' : ℝ) (min (-1 / 2)
        ((κ : ℝ) - 1 / 2 - (κ : ℝ) / e * θ.eval (G.proj hRU z))) := by
    refine ⟨sup (const a') (inf (const (-1 / 2)) (sub (const (κ - 1 / 2))
      (smul (κ / e) (div_pos hκ0 he0') (comp hRU θ)))), ?_, fun z => ?_⟩
    · exact (isUnivSeen_const _).sup ((isUnivSeen_const _).inf
        ((isUnivSeen_const _).sub ((hθu.comp hRU).smul _ _)))
    · simp only [eval_sup, eval_inf, eval_const, eval_sub, eval_smul, eval_comp]
      push_cast
      ring_nf
  have hse : (κ : ℝ) / e * e = κ := div_mul_cancel₀ _ (ne_of_gt he0)
  have hκpos : (0 : ℝ) < κ := by exact_mod_cast hκ0
  have hs0 : (0 : ℝ) ≤ (κ : ℝ) / e := (div_pos hκpos he0).le
  have hm1 : ∀ z, (a' : ℝ) ≤ m.eval z ∧ m.eval z ≤ -1 / 2 := fun z => by
    rw [hm]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hm2 : ∀ z, θ.eval (G.proj hRU z) ≤ e → m.eval z = -1 / 2 := fun z hz => by
    rw [hm]
    have h1 := mul_le_mul_of_nonneg_left hz hs0
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  have hm3 : ∀ z, 2 * (e : ℝ) ≤ θ.eval (G.proj hRU z) → m.eval z = a' := fun z hz => by
    rw [hm]
    have h1 := mul_le_mul_of_nonneg_left hz hs0
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have hmb : ∀ z, -v.bound < m.eval z ∧ m.eval z < 0 := fun z =>
    ⟨by linarith [(hm1 z).1], by linarith [(hm1 z).2]⟩
  obtain ⟨W₁, hW₁, -⟩ := slice_one hG.sliceGluing hv (Finset.subset_insert v _) rfl (G.logFn_mem t) m
    (hmu.isDominated (G.logFn_mem t)) X t W
  have hsl : ∀ w' u, u ∈ G.sliceSet (Finset.subset_insert v _) {v} (fun _ => m.eval) w' →
      G.proj (Finset.subset_insert v _) u = w' ∧ G.coord _ v u = m.eval w' :=
    fun w' u hu => ⟨hu.1, hu.2 v (Finset.mem_singleton_self v)⟩
  have hk1 : ∀ w' ∈ K₀, w' ∈ G.Vis W₁ (G.logFn t) ∧
      (2 * (e : ℝ) ≤ θ.eval (G.proj hRU w') → w' ∈ G.Mt W₁ W) := by
    intro w' hw'
    have hX1 : G.sliceSet (Finset.subset_insert v _) {v} (fun _ => m.eval) w' ⊆
        G.Vis X (fun z => G.logFn t (G.proj (Finset.subset_insert v _) z)) := fun u hu =>
      (hX u).1 (by rw [(hsl w' u hu).1]; exact hw') (by
        rw [(hsl w' u hu).2]
        linarith [(hm1 w').1])
    refine ⟨(hW₁ w' (hmb w').1 (hmb w').2 hX1).1, fun hθ => ?_⟩
    refine (hW₁ w' (hmb w').1 (hmb w').2 hX1).2 W (by simp)
      (hmu.val_subset W (G.vis_subset_val W hFS (hWz w' hw'.1 hw'.2.1).1)) fun u hu => ?_
    have h3 := hm3 w' hθ
    exact (hX u).2.2 (by rw [(hsl w' u hu).1]; exact hw')
      (by rw [(hsl w' u hu).2, h3]; exact ha'₀.le) (by rw [(hsl w' u hu).2, h3]; exact ha'₁.le)
  set O₁ : Set (G.L (cubeVars (i + 1) ∪ U)) :=
    G.proj hRU ⁻¹' N ∩ {z | θ.eval (G.proj hRU z) < e} with hO₁
  have hk2 : ∀ w' ∈ O₁, w' ∈ G.Vis W₁ (G.logFn t) ∧ w' ∈ G.Mt W₁ t := by
    intro w' hw'
    have hvt := hNv w' hw'.1
    have hXt : G.sliceSet (Finset.subset_insert v _) {v} (fun _ => m.eval) w' ⊆
        G.Mt X (G.res (Finset.subset_insert v _) t) := fun u hu =>
      (hX u).2.1 (by rw [(hsl w' u hu).1]; exact hvt) (by
        rw [(hsl w' u hu).2, hm2 w' hw'.2.le]
        norm_num)
    have hX1 : G.sliceSet (Finset.subset_insert v _) {v} (fun _ => m.eval) w' ⊆
        G.Vis X (fun z => G.logFn t (G.proj (Finset.subset_insert v _) z)) := fun u hu => by
      have := (hXt hu).1
      rwa [logFn_res'] at this
    exact ⟨(hW₁ w' (hmb w').1 (hmb w').2 hX1).1, (hW₁ w' (hmb w').1 (hmb w').2 hX1).2 t
      (Set.mem_insert t _) (hmu.val_subset t hvt) hXt⟩
  have hW₁F : ∀ w', w' ∈ G.Vis W₁ (G.logFn t) → G.proj hRU w' ∈ N →
      w' ∈ G.Vis W₁ (fun z => F (G.base z)) := fun w' h1 h2 =>
    G.vis_trans t W₁ hFS ⟨h1, hNt w' h2⟩
  -- Step 5: gluing with `W`.
  set C : Set (G.L (cubeVars (i + 1) ∪ U)) :=
    {z | G.proj hRU z ∈ A ∧ ∀ u ∈ U, G.coord _ u z = c u} ∪ O₁ with hC
  obtain ⟨Z₀, hZ₁, hZ₂⟩ := hG.gluing C (comp hRU θ) (2 * e) (3 * e) W₁ W (by linarith)
    (by
      rintro z ⟨hzC | hzO, hz⟩
      · exact (hθu.comp hRU).val_subset W₁
          (G.vis_subset_val W₁ (G.logFn_mem t) (hk1 z ⟨hzC.1, hzC.2, hz⟩).1)
      · exact (hθu.comp hRU).val_subset W₁ (G.vis_subset_val W₁ (G.logFn_mem t) (hk2 z hzO).1))
    (by
      rintro z ⟨hzC | hzO, hz⟩
      · exact (hθu.comp hRU).val_subset W (G.vis_subset_val W hFS (hWz z hzC.1 hzC.2).1)
      · have h1 : 2 * (e : ℝ) ≤ θ.eval (G.proj hRU z) := hz
        have h2 : θ.eval (G.proj hRU z) < e := hzO.2
        exact absurd h1 (by linarith))
    (by
      rintro z ⟨hzC | hzO, hz1, hz2⟩
      · exact (hk1 z ⟨hzC.1, hzC.2, hz2⟩).2 hz1
      · have h1 : 2 * (e : ℝ) ≤ θ.eval (G.proj hRU z) := hz1
        have h2 : θ.eval (G.proj hRU z) < e := hzO.2
        exact absurd h1 (by linarith))
  refine ⟨U, c, hUaux, hcU, Z₀, O₁, ?_, fun z hzA hzc => ?_, fun z hz => ?_, fun z hzA' _ => ?_⟩
  · exact (isOpen_interior.preimage (G.continuous_proj hRU)).inter
      (isOpen_lt (θ.continuous_eval.comp (G.continuous_proj hRU)) continuous_const)
  · by_cases hθ : θ.eval (G.proj hRU z) ≤ 3 * e
    · exact G.vis_of_mt Z₀ W₁ hFS ⟨hZ₁ ⟨Or.inl ⟨hzA, hzc⟩, hθ⟩,
        hW₁F z (hk1 z ⟨hzA, hzc, hθ⟩).1 (hAN _ hzA hθ)⟩
    · exact G.vis_of_mt Z₀ W hFS ⟨hZ₂ ⟨Or.inl ⟨hzA, hzc⟩,
        show 2 * (e : ℝ) ≤ θ.eval (G.proj hRU z) by linarith⟩, (hWz z hzA hzc).1⟩
  · have h1 : θ.eval (G.proj hRU z) < e := hz.2
    exact ⟨mem_mt_trans (hZ₁ ⟨Or.inr hz, show θ.eval (G.proj hRU z) ≤ 3 * e by linarith⟩)
      (hk2 z hz).2, hz.1⟩
  · refine ⟨hΞ hzA', ?_⟩
    show θ.eval (G.proj hRU z) < e
    linarith [hθ0 _ _ hzA']

/-- Step 6 of the proof of Proposition 10.4.4. If on the points over `A` with `ℓ_y = c_y` for `y ∈ V \ {u}` a PL function `m` dominated by `F` takes the value `c_u`, slicing along `ℓ_u = m` removes `u` from `V`. -/
theorem fillInv_erase (hG : G.PointFillingHypotheses) {R : Finset Var} {A A' N : Set (G.L R)} {Ξ : G.M R}
    {F : G.L ∅ → ℝ} (hF : F ∈ G.Φ ∅) (hNo : IsOpen N)
    (hN : N ⊆ interior (G.Vis Ξ (fun z => F (G.base z)))) (hA'A : A' ⊆ A) (hA'N : A' ⊆ N)
    {V : Finset Var} {c : Var → ℝ} {u : Var} (hu : u ∈ V) (huR : u ∉ R)
    (hcu : -u.bound < c u ∧ c u < 0) (m : G.PLFun (R ∪ V.erase u))
    (hm : m.IsDominated (fun z => F (G.base z)))
    (hmc : ∀ z : G.L (R ∪ V.erase u), G.proj Finset.subset_union_left z ∈ A →
      (∀ y ∈ V.erase u, G.coord _ y z = c y) → m.eval z = c u)
    (hinv : G.FillInv R A A' N Ξ F V c) : G.FillInv R A A' N Ξ F (V.erase u) c := by
  obtain ⟨Z, O, hO, ha, hb, hc⟩ := hinv
  have hST : R ∪ V.erase u ⊆ R ∪ V :=
    Finset.union_subset_union (Finset.Subset.refl R) (Finset.erase_subset u V)
  have hT : insert u (R ∪ V.erase u) = R ∪ V := by
    rw [← Finset.union_insert, Finset.insert_erase hu]
  have huS : u ∉ R ∪ V.erase u := fun h =>
    (Finset.mem_union.1 h).elim huR (Finset.notMem_erase u V)
  have hFS : (fun z => F (G.base z)) ∈ G.Φ (R ∪ V.erase u) := comp_base_mem hF
  have hFT : (fun z => F (G.base z)) ∈ G.Φ (R ∪ V) := comp_base_mem hF
  obtain ⟨W', hW', -⟩ := slice_one hG.sliceGluing huS hST hT hFS m hm Z
    (G.res Finset.subset_union_left Ξ) (G.res Finset.subset_union_left Ξ)
  have hsl : ∀ w' z, z ∈ G.sliceSet hST {u} (fun _ => m.eval) w' →
      G.proj Finset.subset_union_left z = G.proj Finset.subset_union_left w' ∧
      ((∀ y ∈ V.erase u, G.coord _ y w' = c y) → m.eval w' = c u →
        ∀ y ∈ V, G.coord _ y z = c y) := by
    intro w' z hz
    obtain ⟨hz1, hz2⟩ := hz
    refine ⟨by rw [← hz1, G.proj_proj], fun hc' hmu y hy => ?_⟩
    by_cases hyu : y = u
    · rw [hyu]
      exact (hz2 u (Finset.mem_singleton_self u)).trans hmu
    · have hy' : y ∈ V.erase u := Finset.mem_erase.2 ⟨hyu, hy⟩
      rw [← G.coord_proj hST (Finset.mem_union_right _ hy') z, hz1, hc' y hy']
  have hu' : ({u} : Finset Var) ⊆ R ∪ V :=
    Finset.singleton_subset_iff.2 (Finset.mem_union_right _ hu)
  refine ⟨W', {w' | -u.bound < m.eval w'} ∩ {w' | m.eval w' < 0} ∩
    {w' | G.sliceSet hST {u} (fun _ => m.eval) w' ⊆ O} ∩
    G.proj Finset.subset_union_left ⁻¹' N, ?_, fun w' hw'A hw'c => ?_, fun w' hw' => ?_,
    fun w' hw'A' hw'c => ?_⟩
  · exact (((isOpen_lt continuous_const m.continuous_eval).inter
      (isOpen_lt m.continuous_eval continuous_const)).inter
      (G.isOpen_sliceSet_subset hST hu' (fun _ => m.eval) (fun _ _ => m.continuous_eval) hO)).inter
      (hNo.preimage (G.continuous_proj _))
  · have hmu := hmc w' hw'A hw'c
    refine (hW' w' (by rw [hmu]; exact hcu.1) (by rw [hmu]; exact hcu.2) fun z hz => ?_).1
    show z ∈ G.Vis Z (fun z => F (G.base (G.proj hST z)))
    rw [fun_base_proj]
    exact ha z (by rw [(hsl w' z hz).1]; exact hw'A) ((hsl w' z hz).2 hw'c hmu)
  · obtain ⟨⟨⟨hb1, hb2⟩, hsO⟩, hNw⟩ := hw'
    refine ⟨?_, hNw⟩
    have hslZ : G.sliceSet hST {u} (fun _ => m.eval) w' ⊆
        G.Vis Z (fun z => F (G.base (G.proj hST z))) := fun z hz => by
      rw [fun_base_proj]
      exact G.vis_of_mt Z _ hFT ⟨(hb z (hsO hz)).1,
        vis_res_base _ Ξ hF (interior_subset (hN (hb z (hsO hz)).2))⟩
    refine (hW' w' hb1 hb2 hslZ).2 (G.res Finset.subset_union_left Ξ) (Set.mem_insert _ _)
      (hm.vis_subset _ (vis_res_base _ Ξ hF (interior_subset (hN hNw)))) fun z hz => ?_
    have hzO := hb z (hsO hz)
    exact mem_mt_trans hzO.1 (mem_mt_res_res Finset.subset_union_left hST
      Finset.subset_union_left Ξ (G.vis_subset_val Ξ (comp_base_mem hF)
        (interior_subset (hN hzO.2))))
  · have hmu := hmc w' (hA'A hw'A') hw'c
    refine ⟨⟨⟨show -u.bound < m.eval w' by rw [hmu]; exact hcu.1,
      show m.eval w' < 0 by rw [hmu]; exact hcu.2⟩, fun z hz => ?_⟩, hA'N hw'A'⟩
    exact hc z (by rw [(hsl w' z hz).1]; exact hw'A') ((hsl w' z hz).2 hw'c hmu)

/-- If the values at `w` of the log functions `λ_l` and the frozen values `c_y`, `y ∈ V`, are linearly dependent over `ℚ`, then some `c_u` is a rational combination of the others, and a PL function dominated by `F` takes the value `c_u` on the points over `Fib(w)` with `ℓ_y = c_y` for the other `y`. -/
theorem exists_reduction {R : Finset Var} {A : Set (G.L R)} {w : G.L ∅}
    (hAw : ∀ z ∈ A, G.base z ∈ G.levelFibre w) {n : ℕ} {lam : Fin n → G.L ∅ → ℝ}
    (hlam : ∀ l, lam l ∈ G.Φ ∅) (hli : LinearIndependent ℚ (fun l => lam l w))
    {F : G.L ∅ → ℝ} (hF : F ∈ G.Φ ∅) (hFd : ∀ l, (ofLog (lam l) (hlam l)).IsDominated F)
    {V : Finset Var} {c : Var → ℝ}
    (hnot : ¬LinearIndependent ℚ (Sum.elim (fun l => lam l w) (fun y : V => c y))) :
    ∃ u ∈ V, ∃ m : G.PLFun (R ∪ V.erase u), m.IsDominated (fun z => F (G.base z)) ∧
      ∀ z : G.L (R ∪ V.erase u), G.proj Finset.subset_union_left z ∈ A →
        (∀ y ∈ V.erase u, G.coord _ y z = c y) → m.eval z = c u := by
  classical
  obtain ⟨g, hg, a, ha⟩ := Fintype.not_linearIndependent_iff.1 hnot
  rw [Fintype.sum_sum_type] at hg
  simp only [Sum.elim_inl, Sum.elim_inr] at hg
  obtain ⟨⟨u, hu⟩, hgu⟩ : ∃ y : V, g (Sum.inr y) ≠ 0 := by
    by_contra hall
    push Not at hall
    simp only [hall, zero_smul, Finset.sum_const_zero, add_zero] at hg
    have h0 := Fintype.linearIndependent_iff.1 hli (fun l => g (Sum.inl l)) hg
    rcases a with l | y
    · exact ha (h0 l)
    · exact ha (hall y)
  obtain ⟨h, hh⟩ : ∃ h : Var → ℚ, ∀ y : V, h y = g (Sum.inr y) :=
    ⟨fun y => if hy : y ∈ V then g (Sum.inr ⟨y, hy⟩) else 0, fun y => dite_eq_left y.2⟩
  have hhu : h u ≠ 0 := by
    rw [hh ⟨u, hu⟩]
    exact hgu
  have hsum : ∑ y : V, g (Sum.inr y) • c y = h u • c u + ∑ y ∈ V.erase u, h y • c y := by
    rw [Finset.add_sum_erase V (fun y => h y • c y) hu, ← Finset.sum_coe_sort V]
    exact Finset.sum_congr rfl fun y _ => by rw [hh y]
  rw [hsum] at hg
  simp only [Rat.smul_def] at hg
  have hFS : (fun z => F (G.base z)) ∈ G.Φ (R ∪ V.erase u) := comp_base_mem hF
  refine ⟨u, hu, add (psum Finset.univ fun l => qsmul (-(g (Sum.inl l)) / h u)
    (comp (Finset.empty_subset _) (ofLog (lam l) (hlam l))))
    (psum (V.erase u) fun y => qsmul (-(h y) / h u) (coordPL _ y)), ?_, fun z hzA hzc => ?_⟩
  · exact (IsDominated.psum hFS _ fun l _ => ((hFd l).comp (Finset.empty_subset _)).qsmul hFS _).add
      (IsDominated.psum hFS _ fun y _ => ((isUnivSeen_coordPL _ y).isDominated hFS).qsmul hFS _)
  · have hb : G.base z ∈ G.levelFibre w := by
      have := hAw _ hzA
      rwa [base_proj] at this
    have hhu' : (h u : ℝ) ≠ 0 := Rat.cast_ne_zero.2 hhu
    have h1 : ∑ l, ((-(g (Sum.inl l)) / h u : ℚ) : ℝ) *
        (comp (Finset.empty_subset _) (ofLog (lam l) (hlam l)) : G.PLFun (R ∪ V.erase u)).eval z =
        (-1 / (h u : ℝ)) * ∑ l, (g (Sum.inl l) : ℝ) * lam l w := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [eval_comp, eval_ofLog, show lam l (G.proj (Finset.empty_subset _) z) = lam l w from
        hb _ (hlam l)]
      push_cast
      ring
    have h2 : ∑ y ∈ V.erase u, ((-(h y) / h u : ℚ) : ℝ) *
        (coordPL (R ∪ V.erase u) y : G.PLFun (R ∪ V.erase u)).eval z =
        (-1 / (h u : ℝ)) * ∑ y ∈ V.erase u, (h y : ℝ) * c y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [eval_coordPL (Finset.mem_union_right _ hy), hzc y hy]
      push_cast
      ring
    rw [eval_add, eval_psum, eval_psum]
    simp only [eval_qsmul]
    rw [h1, h2]
    have hS : ∑ l, (g (Sum.inl l) : ℝ) * lam l w + ∑ y ∈ V.erase u, (h y : ℝ) * c y =
        -((h u : ℝ) * c u) := by linarith
    rw [← mul_add, hS, neg_div, neg_mul_neg, one_div, ← mul_assoc, inv_mul_cancel₀ hhu', one_mul]

/-- Steps 7 and 8 of the proof of Proposition 10.4.4. If the values at `w` of the `|R| + 1` log functions `λ_l` and the frozen values `c_y`, `y ∈ V`, are linearly independent over `ℚ`, P6 thickens the model of the state `FillInv`, and slicing at rational values near `c` gives a model on `L_R` that sees `F` on `A` and matches `Ξ` on `A'`. -/
theorem exists_fill_of_fillInv (hG : G.PointFillingHypotheses) {R : Finset Var} {A A' N : Set (G.L R)}
    {Ξ : G.M R} {F : G.L ∅ → ℝ} (hF : F ∈ G.Φ ∅) (hA : IsCompact A) (hA' : IsCompact A')
    (hN : N ⊆ interior (G.Vis Ξ (fun z => F (G.base z)))) (hA'A : A' ⊆ A) (hA'N : A' ⊆ N)
    {w : G.L ∅} (hAw : ∀ z ∈ A, G.base z ∈ G.levelFibre w) {n : ℕ} {lam : Fin n → G.L ∅ → ℝ}
    (hlam : ∀ l, lam l ∈ G.Φ ∅) (hFd : ∀ l, (ofLog (lam l) (hlam l)).IsDominated F)
    (hRn : R.card + 1 = n) {V : Finset Var} (hRV : Disjoint R V) {c : Var → ℝ}
    (hc : ∀ y ∈ V, -y.bound < c y ∧ c y < 0)
    (hli : LinearIndependent ℚ (Sum.elim (fun l => lam l w) (fun y : V => c y)))
    (hinv : G.FillInv R A A' N Ξ F V c) :
    ∃ Ξ' : G.M R, A ⊆ interior (G.Vis Ξ' (fun z => F (G.base z))) ∧
      A' ⊆ interior (G.Mt Ξ' Ξ) := by
  classical
  obtain ⟨Z, O, hO, ha, hb, hc'⟩ := hinv
  have hRV' : R ⊆ R ∪ V := Finset.subset_union_left
  have hψ : (fun z => F (G.base z)) ∈ G.Φ (R ∪ V) := comp_base_mem hF
  have hcard : Fintype.card (Fin n ⊕ V) = (R ∪ V).card + 1 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, Finset.card_union_of_disjoint hRV]
    omega
  set e : Fin ((R ∪ V).card + 1) ≃ Fin n ⊕ V := (Fintype.equivFinOfCardEq hcard).symm
  set f : Fin n ⊕ V → G.L (R ∪ V) → ℝ :=
    Sum.elim (fun l z => lam l (G.base z)) (fun y z => G.coord _ y z) with hf
  have hfmem : ∀ a, f a ∈ G.Φ (R ∪ V) := by
    rintro (l | y)
    · exact comp_base_mem (hlam l)
    · exact G.coord_mem (Finset.mem_union_right _ y.2)
  have hfvis : ∀ z ∈ G.Vis Z (fun z => F (G.base z)), ∀ a, z ∈ G.Vis Z (f a) := by
    intro z hz a
    rcases a with l | y
    · exact ((hFd l) _ (Finset.empty_subset _) Z hz).1
    · exact G.val_subset_coord Z (Finset.mem_union_right _ y.2) (G.vis_subset_val Z hψ hz)
  -- Step 7: thickening by P6.
  obtain ⟨Z₂, hZ₂, hZZ₂⟩ := hG.thickening Z (fun z => F (G.base z)) hψ
    {z | G.proj hRV' z ∈ A ∧ ∀ y ∈ V, G.coord _ y z = c y} (fun z hz => ha z hz.1 hz.2)
    fun z hz => ⟨fun j => f (e j), fun j => hfmem _, fun j => hfvis z (ha z hz.1 hz.2) _, by
      have hbw : G.base z ∈ G.levelFibre w := by
        have := hAw _ hz.1
        rwa [base_proj] at this
      convert hli.comp e e.injective using 1
      funext j
      simp only [Function.comp]
      generalize e j = a
      rcases a with l | y
      · exact hbw _ (hlam l)
      · exact hz.2 y y.2⟩
  have hOZ₂ : O ⊆ interior (G.Mt Z₂ (G.res hRV' Ξ)) := interior_maximal (fun z hz =>
    mem_mt_trans (hZZ₂ (G.vis_of_mt Z _ hψ ⟨(hb z hz).1,
      vis_res_base _ Ξ hF (interior_subset (hN (hb z hz).2))⟩)) (hb z hz).1) hO
  -- Step 8: slicing at rational values near `c`.
  set g : G.L (R ∪ V) → ℝ := fun z => ∑ y ∈ V, |G.coord _ y z - c y| with hg
  have hgc : Continuous g := continuous_finsetSum _ fun y hy =>
    ((continuous_coord (Finset.mem_union_right _ hy)).sub continuous_const).abs
  have hzero : ∀ z, g z ≤ 0 → ∀ y ∈ V, G.coord _ y z = c y := by
    intro z hz y hy
    have h1 := Finset.single_le_sum (f := fun y => |G.coord (R ∪ V) y z - c y|)
      (fun y _ => abs_nonneg _) hy
    have h2 : |G.coord (R ∪ V) y z - c y| = 0 := le_antisymm (h1.trans hz) (abs_nonneg _)
    exact sub_eq_zero.1 (abs_eq_zero.1 h2)
  have hcomp : ∀ {K : Set (G.L R)}, IsCompact K → IsCompact (G.proj hRV' ⁻¹' K) := fun hK =>
    (hK.isClosed.preimage (G.continuous_proj hRV')).isCompact
  obtain ⟨d₁, hd₁, hd₁'⟩ := exists_pos_sublevel_subset (hcomp hA) isOpen_interior
    hgc.continuousOn fun z hz => hZ₂ ⟨hz.1, hzero z hz.2⟩
  obtain ⟨d₂, hd₂, hd₂'⟩ := exists_pos_sublevel_subset (hcomp hA') isOpen_interior
    hgc.continuousOn fun z hz => hOZ₂ (hc' z hz.1 (hzero z hz.2))
  have hd : 0 < min d₁ d₂ := lt_min hd₁ hd₂
  have hδ : 0 < min d₁ d₂ / (V.card + 1) := by positivity
  have hq : ∀ y : Var, ∃ q : ℚ, y ∈ V → c y < q ∧ (q : ℝ) < min 0 (c y + min d₁ d₂ / (V.card + 1)) := by
    intro y
    by_cases hy : y ∈ V
    · obtain ⟨q, h1, h2⟩ := exists_rat_btwn (lt_min (hc y hy).2
        (show c y < c y + min d₁ d₂ / (V.card + 1) by linarith))
      exact ⟨q, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose q hq using hq
  have hgq : ∀ z, (∀ y ∈ V, G.coord _ y z = q y) → g z ≤ min d₁ d₂ := by
    intro z hz
    calc g z ≤ ∑ y ∈ V, min d₁ d₂ / (V.card + 1) := Finset.sum_le_sum fun y hy => by
          rw [hz y hy, abs_of_pos (sub_pos.2 (hq y hy).1)]
          linarith [(hq y hy).2, min_le_right (0 : ℝ) (c y + min d₁ d₂ / (V.card + 1))]
      _ = V.card * (min d₁ d₂ / (V.card + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ min d₁ d₂ := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  have hslq : ∀ w' z, z ∈ G.sliceSet hRV' ((R ∪ V) \ R)
      (fun u => (const (q u) : G.PLFun R).eval) w' →
      G.proj hRV' z = w' ∧ ∀ y ∈ V, G.coord _ y z = q y := fun w' z hz =>
    ⟨hz.1, fun y hy => by
      rw [hz.2 y (Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ hy, Finset.disjoint_right.1 hRV hy⟩)]
      simp only [eval_const]⟩
  obtain ⟨Ξ', h1, h2⟩ := slice_interior hG.sliceGluing hRV' (comp_base_mem hF) (fun y => const (q y))
    (fun y _ => (isUnivSeen_const _).isDominated (comp_base_mem hF)) Z₂ Ξ hA'A
    (fun w' _ y hy => by
      have hyV : y ∈ V := (Finset.mem_union.1 (Finset.mem_sdiff.1 hy).1).resolve_left
        (Finset.mem_sdiff.1 hy).2
      rw [eval_const]
      exact ⟨by linarith [(hc y hyV).1, (hq y hyV).1],
        lt_of_lt_of_le (hq y hyV).2 (min_le_left _ _)⟩)
    (fun w' hw' z hz => by
      show z ∈ interior (G.Vis Z₂ (fun z => F (G.base (G.proj hRV' z))))
      rw [fun_base_proj]
      exact hd₁' ⟨show G.proj hRV' z ∈ A by rw [(hslq w' z hz).1]; exact hw',
        (hgq z (hslq w' z hz).2).trans (min_le_left _ _)⟩)
    (fun z hz => hN (hA'N hz))
    (fun w' hw' z hz => hd₂' ⟨show G.proj hRV' z ∈ A' by rw [(hslq w' z hz).1]; exact hw',
        (hgq z (hslq w' z hz).2).trans (min_le_right _ _)⟩)
  exact ⟨Ξ', h1, h2⟩

/-- Proposition 10.4.4: under P1, P2, P4, P5 and P6 alone, `Pt(i, k)` holds whenever `i + 1 ≤ k`. -/
theorem pointFilling (hG : G.PointFillingHypotheses) {i k : ℕ} (hik : i + 1 ≤ k) : G.PointFilling i k := by
  intro K _ hKk w hw
  obtain ⟨lamk, hlamk, hlik⟩ := exists_indep_values hKk hw
  obtain ⟨lam, hlam, hli⟩ : ∃ lam : Fin (i + 2) → G.L ∅ → ℝ, (∀ l, lam l ∈ G.Φ ∅) ∧
      LinearIndependent ℚ (fun l => lam l w) :=
    ⟨fun l => lamk (Fin.castLE (show i + 2 ≤ k + 1 by omega) l), fun l => hlamk _,
      hlik.comp _ (Fin.castLE_injective (show i + 2 ≤ k + 1 by omega))⟩
  have hΨ : (fun z => ∑ l, lam l z) ∈ G.Φ ∅ := sum_mem _ fun l _ => hlam l
  refine ⟨fun z => ∑ l, lam l z, hΨ, fun B Ξ lam₀ hlam₀ hΞ => ?_⟩
  obtain ⟨F, hFdef⟩ : ∃ F : G.L ∅ → ℝ, F = fun z => lam₀ z + ∑ l, lam l z := ⟨_, rfl⟩
  have hF : F ∈ G.Φ ∅ := by
    rw [hFdef]
    exact G.add_mem hlam₀ hΨ
  have hFd : ∀ l, (ofLog (lam l) (hlam l)).IsDominated F := by
    rw [hFdef]
    exact isDominated_ofLog_sum hlam₀ hlam
  have hFint : interior (G.Vis Ξ (fun z => F (G.base z))) =
      interior (G.Vis Ξ (fun z => lam₀ (G.base z))) ∩
        interior (G.Vis Ξ (fun z => ∑ l, lam l (G.base z))) := by
    rw [hFdef]
    exact interior_vis_add Ξ (comp_base_mem hlam₀) (comp_base_mem hΨ)
  have hΞF : G.boxBoundary (i + 1) (G.levelFibre w) B ⊆
      interior (G.Vis Ξ (fun z => F (G.base z))) := by
    rw [hFint]
    exact hΞ
  obtain ⟨U, c, hUaux, hcU, hstart⟩ := exists_fillInv_start hG B Ξ hF hΞF
  have hRn : (cubeVars (i + 1)).card + 1 = i + 2 := by simp [cubeVars]
  have hAc := isCompact_boxSet G (i + 1) (isClosed_levelFibre w).isCompact B
  have hA'c := isCompact_boxBoundary (G := G) (i + 1) (isClosed_levelFibre w).isCompact B
  have hA'A := boxBoundary_subset_boxSet (G := G) (i + 1) (G.levelFibre w) B
  have hAw : ∀ z ∈ G.boxSet (i + 1) (G.levelFibre w) B, G.base z ∈ G.levelFibre w :=
    fun z hz => hz.1
  suffices key : ∀ n, ∀ V ⊆ U, V.card = n →
      G.FillInv (cubeVars (i + 1)) (G.boxSet (i + 1) (G.levelFibre w) B)
        (G.boxBoundary (i + 1) (G.levelFibre w) B)
        (interior (G.Vis Ξ (fun z => F (G.base z)))) Ξ F V c →
      ∃ Ξ' : G.M (cubeVars (i + 1)),
        G.boxSet (i + 1) (G.levelFibre w) B ⊆ interior (G.Vis Ξ' (fun z => F (G.base z))) ∧
        G.boxBoundary (i + 1) (G.levelFibre w) B ⊆ interior (G.Mt Ξ' Ξ) by
    obtain ⟨Ξ', h1, h2⟩ := key _ U (Finset.Subset.refl U) rfl hstart
    refine ⟨Ξ', fun z hz => ?_, h2⟩
    have := h1 hz
    rw [hFdef] at this
    rw [interior_vis_add Ξ' (comp_base_mem hlam₀) (comp_base_mem hΨ)] at this
    exact this.1
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V hVU hcard hinv
    by_cases hli' : LinearIndependent ℚ (Sum.elim (fun l => lam l w) (fun y : V => c y))
    · exact exists_fill_of_fillInv hG hF hAc hA'c (Subset.refl _) hA'A hΞF hAw hlam hFd hRn
        (Finset.disjoint_left.2 fun y hyR hyV =>
          not_mem_cubeVars_of_isAux (hUaux y (hVU hyV)) _ hyR)
        (fun y hy => hcU y (hVU hy)) hli' hinv
    · obtain ⟨u, hu, m, hm, hmc⟩ := exists_reduction hAw hlam hli hF hFd hli'
      exact ih _ (by rw [← hcard]; exact Finset.card_erase_lt_of_mem hu) (V.erase u)
        ((Finset.erase_subset u V).trans hVU) rfl
        (fillInv_erase hG hF isOpen_interior (Subset.refl _) hA'A hΞF hu
          (not_mem_cubeVars_of_isAux (hUaux u (hVU hu)) _) (hcU u (hVU hu)) m hm hmc hinv)

end PatchingSystem

open PatchingSystem

/-- Proposition 10.4.4 holds: for a patching system with P1, P2, P4, P5 and P6, `Pt(i, k)` holds whenever `i + 1 ≤ k`. -/
theorem pointFillingHolds : PointFillingHolds.{u, v} :=
  fun _ hG _ _ hik => pointFilling hG hik

end Patching

end Singularity
