/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Patching.Basic

/-!
# PL functions, universally seen and dominated functions

This file develops the PL functions of a patching system (Definition 10.1.4 of Volume 10 of the handbook): the operations on presentations, the models that see the results, and the two classes of PL functions used in the proof, the universally seen ones and the ones dominated by a log function.

## Main definitions

* `PLFun.ofLog`, `PLFun.const`, `PLFun.coord`, `PLFun.add`, `PLFun.neg`, `PLFun.sub`, `PLFun.smul`, `PLFun.max`, `PLFun.min`, `PLFun.comp`: operations on presentations.
* `PatchingSystem.weight`: the log function `λ' = λ + ψ⁺ + ψ⁻`.
* `PLFun.IsUnivSeen`: every model on every larger set of variables sees the pullback on its valid locus.
* `PLFun.IsDominated`: every model on every larger set of variables sees the pullback wherever it sees the pullback of the given log function.

## Main results

* `PatchingSystem.visPL_add`, `PatchingSystem.visPL_sub`, `PatchingSystem.visPL_negate`, `PatchingSystem.visPL_smul`, `PatchingSystem.visPL_sup`, `PatchingSystem.visPL_inf`, `PatchingSystem.val_subset_visPL_const`: a model sees the presentations produced by the operations (Lemma 10.1.5).
* `PatchingSystem.plSubmodule`, `PatchingSystem.max_mem_plSubmodule`, `PatchingSystem.min_mem_plSubmodule`, `PatchingSystem.const_mem_plSubmodule`, `PatchingSystem.continuous_of_mem_plSubmodule`: the functions defined by PL functions form a `ℚ`-vector lattice of continuous functions that contains the rational constants (Lemma 10.1.5).
* `PatchingSystem.vis_weight_iff`: seeing `λ'` means seeing `λ` and `ψ`.
* `PLFun.eval_const_on_levelFibre`: PL functions are constant on level fibres.
* The closure properties of universally seen and dominated functions.
-/

universe u v

open Set

namespace Singularity

namespace Patching

namespace PatchingSystem

variable {G : PatchingSystem.{u, v}} {S T : Finset Var}

namespace PLFun

/-- A log function as a PL function, with presentation `f - 0`. -/
def ofLog (f : G.L S → ℝ) (hf : f ∈ G.Φ S) : G.PLFun S :=
  ⟨f, fun _ => 0, hf, G.zero_mem S⟩

/-- The rational constant `q`, with presentation `min(q, 0) - min(-q, 0)`. -/
def const (q : ℚ) : G.PLFun S :=
  ⟨fun _ => ((min q 0 : ℚ) : ℝ), fun _ => ((min (-q) 0 : ℚ) : ℝ), const_mem _ (min_le_right _ _),
    const_mem _ (min_le_right _ _)⟩

/-- The coordinate `ℓ_v` as a PL function. -/
def coord (v : Var) (hv : v ∈ S) : G.PLFun S :=
  ofLog (G.coord S v) (G.coord_mem hv)

/-- The sum of two PL functions. -/
def add (ψ φ : G.PLFun S) : G.PLFun S :=
  ⟨fun z => ψ.pos z + φ.pos z, fun z => ψ.neg z + φ.neg z, G.add_mem ψ.pos_mem φ.pos_mem,
    G.add_mem ψ.neg_mem φ.neg_mem⟩

/-- The negative of a PL function: the parts of the presentation are swapped. -/
def negate (ψ : G.PLFun S) : G.PLFun S :=
  ⟨ψ.neg, ψ.pos, ψ.neg_mem, ψ.pos_mem⟩

/-- The difference of two PL functions. -/
def sub (ψ φ : G.PLFun S) : G.PLFun S :=
  add ψ (negate φ)

/-- A positive rational multiple of a PL function. -/
def smul (q : ℚ) (hq : 0 < q) (ψ : G.PLFun S) : G.PLFun S :=
  ⟨fun z => (q : ℝ) * ψ.pos z, fun z => (q : ℝ) * ψ.neg z, G.smul_mem q hq ψ.pos_mem,
    G.smul_mem q hq ψ.neg_mem⟩

/-- The maximum, with presentation `max(α + β', α' + β) - (β + β')`. -/
def sup (ψ φ : G.PLFun S) : G.PLFun S :=
  ⟨fun z => Max.max (ψ.pos z + φ.neg z) (φ.pos z + ψ.neg z), fun z => ψ.neg z + φ.neg z,
    G.max_mem (G.add_mem ψ.pos_mem φ.neg_mem) (G.add_mem φ.pos_mem ψ.neg_mem),
    G.add_mem ψ.neg_mem φ.neg_mem⟩

/-- The minimum, `min(ψ, φ) = -max(-ψ, -φ)`. -/
def inf (ψ φ : G.PLFun S) : G.PLFun S :=
  negate (sup (negate ψ) (negate φ))

/-- The pullback of a PL function along a projection. -/
def comp (h : S ⊆ T) (ψ : G.PLFun S) : G.PLFun T :=
  ⟨fun z => ψ.pos (G.proj h z), fun z => ψ.neg (G.proj h z), G.comp_mem h ψ.pos_mem,
    G.comp_mem h ψ.neg_mem⟩

@[simp] theorem eval_ofLog (f : G.L S → ℝ) (hf : f ∈ G.Φ S) (z : G.L S) :
    (ofLog f hf).eval z = f z := by
  simp [ofLog, eval]

@[simp] theorem eval_const (q : ℚ) (z : G.L S) : (const q : G.PLFun S).eval z = q := by
  simp only [const, eval]
  rcases le_total q 0 with h | h
  · rw [min_eq_left h, min_eq_right (by linarith)]
    simp
  · rw [min_eq_right h, min_eq_left (by linarith)]
    push_cast
    ring

@[simp] theorem eval_coord (v : Var) (hv : v ∈ S) (z : G.L S) :
    (coord v hv : G.PLFun S).eval z = G.coord S v z := by
  simp [coord]

@[simp] theorem eval_add (ψ φ : G.PLFun S) (z : G.L S) :
    (add ψ φ).eval z = ψ.eval z + φ.eval z := by
  simp only [add, eval]
  ring

@[simp] theorem eval_negate (ψ : G.PLFun S) (z : G.L S) : (negate ψ).eval z = -ψ.eval z := by
  simp only [negate, eval]
  ring

@[simp] theorem eval_sub (ψ φ : G.PLFun S) (z : G.L S) :
    (sub ψ φ).eval z = ψ.eval z - φ.eval z := by
  simp only [sub, eval_add, eval_negate]
  ring

@[simp] theorem eval_smul (q : ℚ) (hq : 0 < q) (ψ : G.PLFun S) (z : G.L S) :
    (smul q hq ψ).eval z = q * ψ.eval z := by
  simp only [smul, eval]
  ring

@[simp] theorem eval_sup (ψ φ : G.PLFun S) (z : G.L S) :
    (sup ψ φ).eval z = Max.max (ψ.eval z) (φ.eval z) := by
  simp only [sup, eval]
  rw [← max_sub_sub_right]
  congr 1 <;> ring

@[simp] theorem eval_inf (ψ φ : G.PLFun S) (z : G.L S) :
    (inf ψ φ).eval z = Min.min (ψ.eval z) (φ.eval z) := by
  simp only [inf, eval_negate, eval_sup]
  rw [max_neg_neg, neg_neg]

@[simp] theorem eval_comp (h : S ⊆ T) (ψ : G.PLFun S) (z : G.L T) :
    (comp h ψ).eval z = ψ.eval (G.proj h z) := rfl

theorem continuous_eval (ψ : G.PLFun S) : Continuous ψ.eval :=
  (G.continuous_of_mem ψ.pos_mem).sub (G.continuous_of_mem ψ.neg_mem)

/-- PL functions are constant on level fibres. -/
theorem eval_eq_of_mem_levelFibre (ψ : G.PLFun S) {z z' : G.L S} (h : z' ∈ G.levelFibre z) :
    ψ.eval z' = ψ.eval z := by
  simp only [eval, h _ ψ.pos_mem, h _ ψ.neg_mem]

theorem comp_comp {R : Finset Var} (h₁ : R ⊆ S) (h₂ : S ⊆ T) (ψ : G.PLFun R) :
    comp h₂ (comp h₁ ψ) = comp (h₁.trans h₂) ψ := by
  simp only [comp, G.proj_proj]

theorem comp_self (h : S ⊆ S) (ψ : G.PLFun S) : comp h ψ = ψ := by
  cases ψ
  simp only [comp, G.proj_self]

/-- A PL function is universally seen if for every `T ⊇ S` every model in `M_T` sees its pullback on its valid locus. -/
def IsUnivSeen (ψ : G.PLFun S) : Prop :=
  ∀ (T : Finset Var) (h : S ⊆ T) (s : G.M T), G.Val s ⊆ G.VisPL s (comp h ψ)

/-- A PL function is dominated by `λ ∈ Φ_S` if for every `T ⊇ S` every model in `M_T` sees its pullback wherever it sees the pullback of `λ`. -/
def IsDominated (ψ : G.PLFun S) (lam : G.L S → ℝ) : Prop :=
  ∀ (T : Finset Var) (h : S ⊆ T) (s : G.M T),
    G.Vis s (fun z => lam (G.proj h z)) ⊆ G.VisPL s (comp h ψ)

end PLFun

open PLFun

/-- A model sees the presentation of a sum where it sees both summands. -/
theorem visPL_add (s : G.M S) (ψ φ : G.PLFun S) :
    G.VisPL s (add ψ φ) = G.VisPL s ψ ∩ G.VisPL s φ := by
  ext z
  simp only [VisPL, add, mem_inter_iff, G.vis_add s ψ.pos_mem φ.pos_mem,
    G.vis_add s ψ.neg_mem φ.neg_mem]
  tauto

@[simp] theorem visPL_negate (s : G.M S) (ψ : G.PLFun S) : G.VisPL s (negate ψ) = G.VisPL s ψ := by
  simp only [VisPL, negate, inter_comm]

@[simp] theorem visPL_smul (s : G.M S) (q : ℚ) (hq : 0 < q) (ψ : G.PLFun S) :
    G.VisPL s (smul q hq ψ) = G.VisPL s ψ := by
  simp only [VisPL, smul, G.vis_smul s q hq ψ.pos_mem, G.vis_smul s q hq ψ.neg_mem]

theorem visPL_sup (s : G.M S) (ψ φ : G.PLFun S) :
    G.VisPL s ψ ∩ G.VisPL s φ ⊆ G.VisPL s (PLFun.sup ψ φ) := by
  rintro z ⟨⟨h1, h2⟩, h3, h4⟩
  refine ⟨G.vis_max s (G.add_mem ψ.pos_mem φ.neg_mem) (G.add_mem φ.pos_mem ψ.neg_mem) ⟨?_, ?_⟩, ?_⟩
  · rw [G.vis_add s ψ.pos_mem φ.neg_mem]
    exact ⟨h1, h4⟩
  · rw [G.vis_add s φ.pos_mem ψ.neg_mem]
    exact ⟨h3, h2⟩
  · show z ∈ G.Vis s (fun z => ψ.neg z + φ.neg z)
    rw [G.vis_add s ψ.neg_mem φ.neg_mem]
    exact ⟨h2, h4⟩

theorem val_subset_visPL_const (s : G.M S) (q : ℚ) : G.Val s ⊆ G.VisPL s (const q) :=
  fun _ hz => ⟨G.val_subset_const s _ (min_le_right _ _) hz,
    G.val_subset_const s _ (min_le_right _ _) hz⟩

/-- A model sees the presentation of a difference exactly where it sees both functions. -/
theorem visPL_sub (s : G.M S) (ψ φ : G.PLFun S) :
    G.VisPL s (PLFun.sub ψ φ) = G.VisPL s ψ ∩ G.VisPL s φ := by
  rw [PLFun.sub, visPL_add, visPL_negate]

/-- A model sees the presentation of a minimum where it sees both arguments. -/
theorem visPL_inf (s : G.M S) (ψ φ : G.PLFun S) :
    G.VisPL s ψ ∩ G.VisPL s φ ⊆ G.VisPL s (PLFun.inf ψ φ) := by
  intro z hz
  show z ∈ G.VisPL s (negate (PLFun.sup (negate ψ) (negate φ)))
  rw [visPL_negate]
  exact visPL_sup s _ _ (by rwa [visPL_negate, visPL_negate])

variable (G S) in
/-- The functions on `L_S` defined by PL functions, a `ℚ`-subspace of the real functions (Lemma 10.1.5). -/
def plSubmodule : Submodule ℚ (G.L S → ℝ) where
  carrier := Set.range fun ψ : G.PLFun S => ψ.eval
  add_mem' := by
    rintro _ _ ⟨ψ, rfl⟩ ⟨φ, rfl⟩
    exact ⟨add ψ φ, funext (eval_add ψ φ)⟩
  zero_mem' := ⟨const 0, funext fun z => by simp⟩
  smul_mem' := by
    rintro q _ ⟨ψ, rfl⟩
    rcases lt_trichotomy q 0 with hq | rfl | hq
    · exact ⟨negate (smul (-q) (neg_pos.mpr hq) ψ), funext fun z => by simp [Rat.smul_def]⟩
    · exact ⟨const 0, funext fun z => by simp⟩
    · exact ⟨smul q hq ψ, funext fun z => by simp [Rat.smul_def]⟩

theorem mem_plSubmodule {f : G.L S → ℝ} : f ∈ G.plSubmodule S ↔ ∃ ψ : G.PLFun S, ψ.eval = f :=
  Iff.rfl

/-- The PL functions are closed under maxima, through the presentation `PLFun.sup`. -/
theorem max_mem_plSubmodule {f g : G.L S → ℝ} (hf : f ∈ G.plSubmodule S)
    (hg : g ∈ G.plSubmodule S) : (fun z => max (f z) (g z)) ∈ G.plSubmodule S := by
  obtain ⟨ψ, rfl⟩ := hf
  obtain ⟨φ, rfl⟩ := hg
  exact ⟨PLFun.sup ψ φ, funext (eval_sup ψ φ)⟩

/-- The PL functions are closed under minima, through the presentation `PLFun.inf`. -/
theorem min_mem_plSubmodule {f g : G.L S → ℝ} (hf : f ∈ G.plSubmodule S)
    (hg : g ∈ G.plSubmodule S) : (fun z => min (f z) (g z)) ∈ G.plSubmodule S := by
  obtain ⟨ψ, rfl⟩ := hf
  obtain ⟨φ, rfl⟩ := hg
  exact ⟨PLFun.inf ψ φ, funext (eval_inf ψ φ)⟩

/-- The rational constants are PL functions. -/
theorem const_mem_plSubmodule (q : ℚ) : (fun _ => (q : ℝ)) ∈ G.plSubmodule S :=
  ⟨const q, funext (eval_const q)⟩

/-- The functions defined by PL functions are continuous. -/
theorem continuous_of_mem_plSubmodule {f : G.L S → ℝ} (hf : f ∈ G.plSubmodule S) :
    Continuous f := by
  obtain ⟨ψ, rfl⟩ := hf
  exact ψ.continuous_eval

/-- The log function `λ' = λ + ψ⁺ + ψ⁻` of Section 10.4. -/
def weight (lam : G.L S → ℝ) (ψ : G.PLFun S) : G.L S → ℝ :=
  fun z => lam z + (ψ.pos z + ψ.neg z)

theorem weight_mem {lam : G.L S → ℝ} (hlam : lam ∈ G.Φ S) (ψ : G.PLFun S) :
    G.weight lam ψ ∈ G.Φ S :=
  G.add_mem hlam (G.add_mem ψ.pos_mem ψ.neg_mem)

/-- Seeing `λ'` means seeing `λ` and `ψ`. -/
theorem vis_weight (s : G.M S) {lam : G.L S → ℝ} (hlam : lam ∈ G.Φ S) (ψ : G.PLFun S) :
    G.Vis s (G.weight lam ψ) = G.Vis s lam ∩ G.VisPL s ψ := by
  unfold weight VisPL
  rw [G.vis_add s hlam (G.add_mem ψ.pos_mem ψ.neg_mem), G.vis_add s ψ.pos_mem ψ.neg_mem]

theorem interior_vis_weight (s : G.M S) {lam : G.L S → ℝ} (hlam : lam ∈ G.Φ S)
    (ψ : G.PLFun S) :
    interior (G.Vis s (G.weight lam ψ)) = interior (G.Vis s lam) ∩ interior (G.VisPL s ψ) := by
  rw [vis_weight s hlam, interior_inter]

theorem interior_visPL (s : G.M S) (ψ : G.PLFun S) :
    interior (G.VisPL s ψ) = interior (G.Vis s ψ.pos) ∩ interior (G.Vis s ψ.neg) := by
  rw [VisPL, interior_inter]

/-- A model that matches `t` and is valid sees what `t` sees, for PL functions. -/
theorem visPL_of_mt (s t : G.M S) (ψ : G.PLFun S) :
    G.Mt s t ∩ G.VisPL t ψ ⊆ G.VisPL s ψ :=
  fun _ hz => ⟨G.vis_of_mt s t ψ.pos_mem ⟨hz.1, hz.2.1⟩, G.vis_of_mt s t ψ.neg_mem ⟨hz.1, hz.2.2⟩⟩

namespace PLFun

theorem IsUnivSeen.val_subset {ψ : G.PLFun S} (hψ : ψ.IsUnivSeen) (s : G.M S) :
    G.Val s ⊆ G.VisPL s ψ := by
  have := hψ S (Finset.Subset.refl S) s
  rwa [comp_self] at this

theorem IsUnivSeen.interior_val_subset {ψ : G.PLFun S} (hψ : ψ.IsUnivSeen) (s : G.M S) :
    interior (G.Val s) ⊆ interior (G.VisPL s ψ) :=
  interior_mono (hψ.val_subset s)

theorem isUnivSeen_const (q : ℚ) : (const q : G.PLFun S).IsUnivSeen :=
  fun _ _ s => val_subset_visPL_const s q

theorem isUnivSeen_coord {v : Var} (hv : v ∈ S) : (coord v hv : G.PLFun S).IsUnivSeen := by
  intro T h s z hz
  have e : (fun z => G.coord S v (G.proj h z)) = G.coord T v := funext (G.coord_proj h hv)
  refine ⟨?_, ?_⟩
  · show z ∈ G.Vis s (fun z => G.coord S v (G.proj h z))
    rw [e]
    exact G.val_subset_coord s (h hv) hz
  · exact hz

theorem IsUnivSeen.add {ψ φ : G.PLFun S} (hψ : ψ.IsUnivSeen) (hφ : φ.IsUnivSeen) :
    (PLFun.add ψ φ).IsUnivSeen := by
  intro T h s z hz
  have e : PLFun.comp h (PLFun.add ψ φ) = PLFun.add (PLFun.comp h ψ) (PLFun.comp h φ) := rfl
  rw [e, visPL_add]
  exact ⟨hψ T h s hz, hφ T h s hz⟩

theorem IsUnivSeen.negate {ψ : G.PLFun S} (hψ : ψ.IsUnivSeen) : (PLFun.negate ψ).IsUnivSeen := by
  intro T h s z hz
  have e : PLFun.comp h (PLFun.negate ψ) = PLFun.negate (PLFun.comp h ψ) := rfl
  rw [e, visPL_negate]
  exact hψ T h s hz

theorem IsUnivSeen.sub {ψ φ : G.PLFun S} (hψ : ψ.IsUnivSeen) (hφ : φ.IsUnivSeen) :
    (PLFun.sub ψ φ).IsUnivSeen :=
  hψ.add hφ.negate

theorem IsUnivSeen.smul {ψ : G.PLFun S} (hψ : ψ.IsUnivSeen) (q : ℚ) (hq : 0 < q) :
    (PLFun.smul q hq ψ).IsUnivSeen := by
  intro T h s z hz
  have e : PLFun.comp h (PLFun.smul q hq ψ) = PLFun.smul q hq (PLFun.comp h ψ) := rfl
  rw [e, visPL_smul]
  exact hψ T h s hz

theorem IsUnivSeen.sup {ψ φ : G.PLFun S} (hψ : ψ.IsUnivSeen) (hφ : φ.IsUnivSeen) :
    (PLFun.sup ψ φ).IsUnivSeen := by
  intro T h s z hz
  have e : PLFun.comp h (PLFun.sup ψ φ) = PLFun.sup (PLFun.comp h ψ) (PLFun.comp h φ) := rfl
  rw [e]
  exact visPL_sup s _ _ ⟨hψ T h s hz, hφ T h s hz⟩

theorem IsUnivSeen.inf {ψ φ : G.PLFun S} (hψ : ψ.IsUnivSeen) (hφ : φ.IsUnivSeen) :
    (PLFun.inf ψ φ).IsUnivSeen :=
  (hψ.negate.sup hφ.negate).negate

theorem IsUnivSeen.comp {ψ : G.PLFun S} (hψ : ψ.IsUnivSeen) (h : S ⊆ T) :
    (PLFun.comp h ψ).IsUnivSeen := by
  intro R h' s
  rw [comp_comp]
  exact hψ R _ s

theorem IsDominated.vis_subset {ψ : G.PLFun S} {lam : G.L S → ℝ} (hψ : ψ.IsDominated lam)
    (s : G.M S) : G.Vis s lam ⊆ G.VisPL s ψ := by
  have := hψ S (Finset.Subset.refl S) s
  rwa [comp_self, show (fun z => lam (G.proj (Finset.Subset.refl S) z)) = lam from
    funext fun z => by rw [G.proj_self]] at this

theorem IsUnivSeen.isDominated {ψ : G.PLFun S} (hψ : ψ.IsUnivSeen) {lam : G.L S → ℝ}
    (hlam : lam ∈ G.Φ S) : ψ.IsDominated lam :=
  fun T h s _ hz => hψ T h s (G.vis_subset_val s (G.comp_mem h hlam) hz)

theorem isDominated_weight {lam : G.L S → ℝ} (hlam : lam ∈ G.Φ S) (ψ : G.PLFun S) :
    ψ.IsDominated (G.weight lam ψ) := by
  intro T h s z hz
  have e : (fun z => G.weight lam ψ (G.proj h z)) =
      G.weight (fun z => lam (G.proj h z)) (comp h ψ) := rfl
  rw [e, vis_weight s (G.comp_mem h hlam)] at hz
  exact hz.2

theorem IsDominated.add {ψ φ : G.PLFun S} {lam : G.L S → ℝ} (hψ : ψ.IsDominated lam)
    (hφ : φ.IsDominated lam) : (PLFun.add ψ φ).IsDominated lam := by
  intro T h s z hz
  have e : PLFun.comp h (PLFun.add ψ φ) = PLFun.add (PLFun.comp h ψ) (PLFun.comp h φ) := rfl
  rw [e, visPL_add]
  exact ⟨hψ T h s hz, hφ T h s hz⟩

theorem IsDominated.negate {ψ : G.PLFun S} {lam : G.L S → ℝ} (hψ : ψ.IsDominated lam) :
    (PLFun.negate ψ).IsDominated lam := by
  intro T h s z hz
  have e : PLFun.comp h (PLFun.negate ψ) = PLFun.negate (PLFun.comp h ψ) := rfl
  rw [e, visPL_negate]
  exact hψ T h s hz

theorem IsDominated.smul {ψ : G.PLFun S} {lam : G.L S → ℝ} (hψ : ψ.IsDominated lam) (q : ℚ)
    (hq : 0 < q) : (PLFun.smul q hq ψ).IsDominated lam := by
  intro T h s z hz
  have e : PLFun.comp h (PLFun.smul q hq ψ) = PLFun.smul q hq (PLFun.comp h ψ) := rfl
  rw [e, visPL_smul]
  exact hψ T h s hz

theorem IsDominated.sup {ψ φ : G.PLFun S} {lam : G.L S → ℝ} (hψ : ψ.IsDominated lam)
    (hφ : φ.IsDominated lam) : (PLFun.sup ψ φ).IsDominated lam := by
  intro T h s z hz
  have e : PLFun.comp h (PLFun.sup ψ φ) = PLFun.sup (PLFun.comp h ψ) (PLFun.comp h φ) := rfl
  rw [e]
  exact visPL_sup s _ _ ⟨hψ T h s hz, hφ T h s hz⟩

theorem IsDominated.inf {ψ φ : G.PLFun S} {lam : G.L S → ℝ} (hψ : ψ.IsDominated lam)
    (hφ : φ.IsDominated lam) : (PLFun.inf ψ φ).IsDominated lam :=
  (hψ.negate.sup hφ.negate).negate

theorem IsDominated.comp {ψ : G.PLFun S} {lam : G.L S → ℝ} (hψ : ψ.IsDominated lam)
    (h : S ⊆ T) : (PLFun.comp h ψ).IsDominated (fun z => lam (G.proj h z)) := by
  intro R h' s z hz
  rw [comp_comp]
  apply hψ R (h.trans h') s
  simpa only [G.proj_proj] using hz

end PLFun

end PatchingSystem

end Patching

end Singularity
