/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Patching.PL

/-!
# Slicing

This file proves Lemma 10.3.6 of Volume 10 of the handbook, the slicing lemma. A model on `L_T`, `S ⊆ T`, gives a model on `L_S` by restricting it to the slices where the coordinates `ℓ_u`, `u ∈ T \ S`, take the values of PL functions `m_u` on `L_S`. For one variable this is the slice gluing hypothesis P2; several variables are sliced one at a time.

## Main definitions

* `PatchingSystem.sliceSet`: the slice over a point `w ∈ L_S`, the points of `L_T` over `w` where the coordinates `ℓ_u`, `u ∈ V`, take prescribed values.

* `PatchingSystem.SliceGluingProperty`: the slice gluing hypothesis P2 on its own.

## Main results

* `PatchingSystem.isOpen_sliceSet_subset`: Lemma 10.3.6(a), the points whose slices lie in an open set form an open set.
* `PatchingSystem.slice_one`: the case of one variable, with two models.
* `PatchingSystem.slice`: the general case, with one model.
* `PatchingSystem.slice_interior`: Lemma 10.3.6(b), the interior form.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u v

open Set

namespace Singularity

namespace Patching

namespace PatchingSystem

variable {G : PatchingSystem.{u, v}} {S T : Finset Var}

open PLFun

variable (G) in
/-- The slice gluing hypothesis P2 on its own: a model on `L_{S ⊔ {v}}` gives a model on `L_S` along the slices `ℓ_v = α - β`. It is the field `sliceGluing` of `Hypotheses`. -/
def SliceGluingProperty : Prop :=
  ∀ {S : Finset Var} (v : Var), v ∉ S → ∀ (α β f : G.L S → ℝ), α ∈ G.Φ S →
    β ∈ G.Φ S → f ∈ G.Φ S → ∀ (Ξ : G.M (insert v S)) (s₁ s₂ : G.M S),
    ∃ r : G.M S, ∀ w : G.L S, -v.bound < α w - β w → α w - β w < 0 →
      {u | G.proj (Finset.subset_insert v S) u = w ∧
          G.coord (insert v S) v u = α w - β w} ⊆
        G.Vis Ξ (fun u => α (G.proj (Finset.subset_insert v S) u)) ∩
          G.Vis Ξ (fun u => β (G.proj (Finset.subset_insert v S) u)) ∩
          G.Vis Ξ (fun u => f (G.proj (Finset.subset_insert v S) u)) →
      w ∈ G.Vis r f ∧ ∀ s ∈ ({s₁, s₂} : Set (G.M S)), w ∈ G.Vis s α → w ∈ G.Vis s β →
        {u | G.proj (Finset.subset_insert v S) u = w ∧
            G.coord (insert v S) v u = α w - β w} ⊆
          G.Mt Ξ (G.res (Finset.subset_insert v S) s) →
        w ∈ G.Mt r s

/-- The slice over `w ∈ L_S`: the points `z ∈ L_T` over `w` with `ℓ_y(z) = g y w` for `y ∈ V`. -/
def sliceSet (h : S ⊆ T) (V : Finset Var) (g : Var → G.L S → ℝ) (w : G.L S) : Set (G.L T) :=
  {z | G.proj h z = w ∧ ∀ y ∈ V, G.coord T y z = g y w}

/-- Two models with the same log function match where both are valid. -/
theorem mem_mt_of_logFn_eq {s t : G.M S} (e : G.logFn s = G.logFn t) {z : G.L S}
    (hs : z ∈ G.Val s) (ht : z ∈ G.Val t) : z ∈ G.Mt s t := by
  refine ⟨?_, ?_⟩
  · rw [← e]
    exact G.val_subset_logFn s hs
  · rw [e]
    exact G.val_subset_logFn t ht

/-- A restriction in two steps matches the restriction in one step over the valid locus. -/
theorem mem_mt_res_res {R : Finset Var} (h₁ : R ⊆ S) (h₂ : S ⊆ T) (h₃ : R ⊆ T) (s : G.M R)
    {z : G.L T} (hz : G.proj h₃ z ∈ G.Val s) :
    z ∈ G.Mt (G.res h₃ s) (G.res h₂ (G.res h₁ s)) := by
  refine mem_mt_of_logFn_eq ?_ (val_res hz) (val_res (val_res ?_))
  · funext z
    simp only [G.logFn_res, G.proj_proj]
  · rwa [G.proj_proj]

/-- A restriction along `S ⊆ S` matches the model over its valid locus. -/
theorem mem_mt_res_self (h : S ⊆ S) (s : G.M S) {z : G.L S} (hz : z ∈ G.Val s) :
    z ∈ G.Mt (G.res h s) s := by
  refine mem_mt_of_logFn_eq ?_ (val_res (by rwa [G.proj_self])) hz
  funext z
  rw [G.logFn_res, G.proj_self]

/-- Lemma 10.3.6(a): for continuous `g_y`, `y ∈ V`, and an open set `N ⊆ L_T`, the points of `L_S` whose slices lie in `N` form an open set. -/
theorem isOpen_sliceSet_subset (h : S ⊆ T) {V : Finset Var} (hV : V ⊆ T)
    (g : Var → G.L S → ℝ) (hg : ∀ y ∈ V, Continuous (g y)) {N : Set (G.L T)} (hN : IsOpen N) :
    IsOpen {w | G.sliceSet h V g w ⊆ N} := by
  set E : Set (G.L T) := {z | ∀ y ∈ V, G.coord T y z = g y (G.proj h z)} ∩ Nᶜ with hE
  have hEc : IsClosed E := by
    refine IsClosed.inter ?_ hN.isClosed_compl
    simp only [ofPred_forall]
    exact isClosed_biInter fun y hy =>
      isClosed_eq (continuous_coord (hV hy)) ((hg y hy).comp (G.continuous_proj h))
  have hc : IsClosed (G.proj h '' E) := (hEc.isCompact.image (G.continuous_proj h)).isClosed
  rw [← isClosed_compl_iff]
  convert hc using 1
  ext w
  constructor
  · intro hw
    by_contra hw'
    exact hw fun z hz => by_contra fun hzN =>
      hw' ⟨z, ⟨fun y hy => by rw [hz.1]; exact hz.2 y hy, hzN⟩, hz.1⟩
  · rintro ⟨z, ⟨hz, hzN⟩, rfl⟩ hw
    exact hzN (hw ⟨rfl, hz⟩)

/-- The points where the PL functions `m_u`, `u ∈ V`, lie strictly between `-N_u` and `0` form an open set. -/
theorem isOpen_bounds (V : Finset Var) (m : Var → G.PLFun S) :
    IsOpen {w | ∀ u ∈ V, -u.bound < (m u).eval w ∧ (m u).eval w < 0} := by
  simp only [ofPred_forall]
  exact isOpen_biInter_finset fun u _ =>
    (isOpen_lt continuous_const (m u).continuous_eval).inter
      (isOpen_lt (m u).continuous_eval continuous_const)

/-- Lemma 10.3.6 for one variable `v`, `T = S ∪ {v}`, with two models `s₁`, `s₂`. Slicing `Ξ` along `ℓ_v = m`, with `m` dominated by `λ`, gives `r` that sees `λ` at each `w` with `-N_v < m(w) < 0` whose slice `Ξ` sees `λ` on, and matches each `s_j` that sees `m` at `w` if `Ξ` matches `s_j` on the slice. The second part is the same statement for interiors. -/
theorem slice_one (hslice : G.SliceGluingProperty) {v : Var} (hv : v ∉ S) (h : S ⊆ T) (hT : insert v S = T)
    {lam : G.L S → ℝ} (hlam : lam ∈ G.Φ S) (m : G.PLFun S) (hm : m.IsDominated lam)
    (Ξ : G.M T) (s₁ s₂ : G.M S) :
    ∃ r : G.M S,
      (∀ w, -v.bound < m.eval w → m.eval w < 0 →
        G.sliceSet h {v} (fun _ => m.eval) w ⊆ G.Vis Ξ (fun z => lam (G.proj h z)) →
        w ∈ G.Vis r lam ∧ ∀ s ∈ ({s₁, s₂} : Set (G.M S)), w ∈ G.VisPL s m →
          G.sliceSet h {v} (fun _ => m.eval) w ⊆ G.Mt Ξ (G.res h s) → w ∈ G.Mt r s) ∧
      (∀ w, -v.bound < m.eval w → m.eval w < 0 →
        G.sliceSet h {v} (fun _ => m.eval) w ⊆ interior (G.Vis Ξ (fun z => lam (G.proj h z))) →
        w ∈ interior (G.Vis r lam) ∧ ∀ s ∈ ({s₁, s₂} : Set (G.M S)),
          w ∈ interior (G.VisPL s m) →
          G.sliceSet h {v} (fun _ => m.eval) w ⊆ interior (G.Mt Ξ (G.res h s)) →
          w ∈ interior (G.Mt r s)) := by
  obtain ⟨r, hr⟩ : ∃ r : G.M S, ∀ w, -v.bound < m.eval w → m.eval w < 0 →
      G.sliceSet h {v} (fun _ => m.eval) w ⊆ G.Vis Ξ (fun z => lam (G.proj h z)) →
      w ∈ G.Vis r lam ∧ ∀ s ∈ ({s₁, s₂} : Set (G.M S)), w ∈ G.VisPL s m →
        G.sliceSet h {v} (fun _ => m.eval) w ⊆ G.Mt Ξ (G.res h s) → w ∈ G.Mt r s := by
    subst hT
    obtain ⟨r, hr⟩ := hslice v hv m.pos m.neg lam m.pos_mem m.neg_mem hlam Ξ s₁ s₂
    refine ⟨r, fun w hw₁ hw₂ hΓ => ?_⟩
    have hsub : ∀ z, G.proj (Finset.subset_insert v S) z = w →
        G.coord (insert v S) v z = m.pos w - m.neg w →
        z ∈ G.sliceSet h {v} (fun _ => m.eval) w :=
      fun z hz₁ hz₂ => ⟨hz₁, fun y hy => by rw [Finset.mem_singleton.1 hy]; exact hz₂⟩
    obtain ⟨h₁, h₂⟩ := hr w hw₁ hw₂ (fun z hz => by
      have hzv := hΓ (hsub z hz.1 hz.2)
      have hd := hm _ h Ξ hzv
      exact ⟨⟨hd.1, hd.2⟩, hzv⟩)
    exact ⟨h₁, fun s hs hsm hsl => h₂ s hs hsm.1 hsm.2 (fun z hz => hsl (hsub z hz.1 hz.2))⟩
  refine ⟨r, hr, fun w hw₁ hw₂ hΓ => ?_⟩
  have hvT : ({v} : Finset Var) ⊆ T := by
    rw [← hT]
    exact Finset.singleton_subset_iff.2 (Finset.mem_insert_self v S)
  have hO₃ := G.isOpen_sliceSet_subset h hvT (fun _ => m.eval) (fun _ _ => m.continuous_eval)
    (isOpen_interior : IsOpen (interior (G.Vis Ξ (fun z => lam (G.proj h z)))))
  have hO : IsOpen ({w' | -v.bound < m.eval w'} ∩ {w' | m.eval w' < 0} ∩
      {w' | G.sliceSet h {v} (fun _ => m.eval) w' ⊆
        interior (G.Vis Ξ (fun z => lam (G.proj h z)))}) :=
    ((isOpen_lt continuous_const m.continuous_eval).inter
      (isOpen_lt m.continuous_eval continuous_const)).inter hO₃
  refine ⟨interior_maximal (fun w' hw' => (hr w' hw'.1.1 hw'.1.2
    (hw'.2.trans interior_subset)).1) hO ⟨⟨hw₁, hw₂⟩, hΓ⟩, fun s hs hsm hsl => ?_⟩
  have hO₄ := G.isOpen_sliceSet_subset h hvT (fun _ => m.eval) (fun _ _ => m.continuous_eval)
    (isOpen_interior : IsOpen (interior (G.Mt Ξ (G.res h s))))
  exact interior_maximal (fun w' hw' => (hr w' hw'.1.1.1.1 hw'.1.1.1.2
    (hw'.1.1.2.trans interior_subset)).2 s hs (interior_subset hw'.1.2)
    (hw'.2.trans interior_subset)) ((hO.inter isOpen_interior).inter hO₄) ⟨⟨⟨⟨hw₁, hw₂⟩, hΓ⟩,
    hsm⟩, hsl⟩

/-- The plain part of Lemma 10.3.6, by induction on the number `n` of variables in `T \ S`. -/
theorem slice_aux (hslice : G.SliceGluingProperty) {lam : G.L S → ℝ} (hlam : lam ∈ G.Φ S)
    (m : Var → G.PLFun S) (s : G.M S) :
    ∀ (n : ℕ) (T : Finset Var) (h : S ⊆ T), (T \ S).card = n →
      (∀ u ∈ T \ S, (m u).IsDominated lam) → ∀ Z₀ : G.M T,
      ∃ Z : G.M S, ∀ w, (∀ u ∈ T \ S, -u.bound < (m u).eval w ∧ (m u).eval w < 0) →
        G.sliceSet h (T \ S) (fun u => (m u).eval) w ⊆ G.Vis Z₀ (fun z => lam (G.proj h z)) →
        w ∈ G.Vis Z lam ∧ (w ∈ G.Vis s lam →
          G.sliceSet h (T \ S) (fun u => (m u).eval) w ⊆ G.Mt Z₀ (G.res h s) →
          w ∈ G.Mt Z s) := by
  intro n
  induction n with
  | zero =>
    intro T h hn _ Z₀
    have hTS : T = S :=
      Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hn)) h
    subst hTS
    refine ⟨Z₀, fun w _ hΓ => ?_⟩
    have hw : w ∈ G.sliceSet h (T \ T) (fun u => (m u).eval) w :=
      ⟨G.proj_self h w, fun y hy => absurd hy (by simp)⟩
    have e : (fun z => lam (G.proj h z)) = lam := funext fun z => by rw [G.proj_self]
    have hw' := hΓ hw
    rw [e] at hw'
    refine ⟨hw', fun hs hΓs => mem_mt_trans (hΓs hw)
      (mem_mt_res_self h s (G.vis_subset_val s hlam hs))⟩
  | succ n ih =>
    intro T h hn hm Z₀
    obtain ⟨v, hv⟩ : (T \ S).Nonempty := Finset.card_pos.1 (by omega)
    have hv' := Finset.mem_sdiff.1 hv
    have h' : S ⊆ T.erase v := fun x hx =>
      Finset.mem_erase.2 ⟨fun e => hv'.2 (e ▸ hx), h hx⟩
    have h₁ : T.erase v ⊆ T := Finset.erase_subset v T
    have hsd : T.erase v \ S = (T \ S).erase v := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase]
      tauto
    have hn' : (T.erase v \ S).card = n := by
      rw [hsd, Finset.card_erase_of_mem hv, hn]
      rfl
    have hsub' : T.erase v \ S ⊆ T \ S := by
      rw [hsd]
      exact Finset.erase_subset v _
    obtain ⟨Z₁, hZ₁, -⟩ := slice_one hslice (Finset.notMem_erase v T) h₁ (Finset.insert_erase hv'.1)
      (G.comp_mem h' hlam) (PLFun.comp h' (m v)) ((hm v hv).comp h') Z₀ (G.res h' s)
      (G.res h' s)
    obtain ⟨Z, hZ⟩ := ih (T.erase v) h' hn' (fun u hu => hm u (hsub' hu)) Z₁
    refine ⟨Z, fun w hb hΓ => ?_⟩
    have hb' : ∀ u ∈ T.erase v \ S, -u.bound < (m u).eval w ∧ (m u).eval w < 0 :=
      fun u hu => hb u (hsub' hu)
    have key : ∀ z ∈ G.sliceSet h' (T.erase v \ S) (fun u => (m u).eval) w,
        G.sliceSet h₁ {v} (fun _ => (PLFun.comp h' (m v)).eval) z ⊆
          G.sliceSet h (T \ S) (fun u => (m u).eval) w := by
      rintro z ⟨hz₁, hz₂⟩ x ⟨hx₁, hx₂⟩
      refine ⟨?_, fun y hy => ?_⟩
      · rw [← hz₁, ← hx₁, G.proj_proj]
      · by_cases hyv : y = v
        · subst hyv
          rw [hx₂ y (Finset.mem_singleton_self y)]
          show (PLFun.comp h' (m y)).eval z = (m y).eval w
          rw [PLFun.eval_comp, hz₁]
        · have hy' : y ∈ T.erase v \ S := by
            rw [hsd]
            exact Finset.mem_erase.2 ⟨hyv, hy⟩
          rw [← G.coord_proj h₁ (Finset.mem_sdiff.1 hy').1 x, hx₁, hz₂ y hy']
    have hbz : ∀ z ∈ G.sliceSet h' (T.erase v \ S) (fun u => (m u).eval) w,
        -v.bound < (PLFun.comp h' (m v)).eval z ∧ (PLFun.comp h' (m v)).eval z < 0 := by
      rintro z ⟨hz₁, -⟩
      rw [PLFun.eval_comp, hz₁]
      exact hb v hv
    have hlamfun : (fun x => lam (G.proj h' (G.proj h₁ x))) = fun x => lam (G.proj h x) :=
      funext fun x => by rw [G.proj_proj]
    have hvis : ∀ z ∈ G.sliceSet h' (T.erase v \ S) (fun u => (m u).eval) w,
        G.sliceSet h₁ {v} (fun _ => (PLFun.comp h' (m v)).eval) z ⊆
          G.Vis Z₀ (fun x => lam (G.proj h' (G.proj h₁ x))) := by
      intro z hz
      rw [hlamfun]
      exact (key z hz).trans hΓ
    have hVis : G.sliceSet h' (T.erase v \ S) (fun u => (m u).eval) w ⊆
        G.Vis Z₁ (fun z => lam (G.proj h' z)) :=
      fun z hz => (hZ₁ z (hbz z hz).1 (hbz z hz).2 (hvis z hz)).1
    refine ⟨(hZ w hb' hVis).1, fun hs hΓs => (hZ w hb' hVis).2 hs ?_⟩
    intro z hz
    have hzs : z ∈ G.VisPL (G.res h' s) (PLFun.comp h' (m v)) := by
      have := (hm v hv) (T.erase v) h' (G.res h' s)
        (G.vis_res' h' s hlam (by rw [hz.1]; exact hs))
      exact this
    refine (hZ₁ z (hbz z hz).1 (hbz z hz).2 (hvis z hz)).2 (G.res h' s) (by simp) hzs ?_
    intro x hx
    have hx' := key z hz hx
    exact mem_mt_trans (hΓs hx') (mem_mt_res_res h' h₁ h s
      (by rw [hx'.1]; exact G.vis_subset_val s hlam hs))

/-- Lemma 10.3.6, slicing. Let `S ⊆ T`, `λ ∈ Φ_S`, `m_u` PL functions on `L_S` dominated by `λ` for `u ∈ T \ S`, `Z₀ ∈ M_T` and `s ∈ M_S`. There is `Z ∈ M_S` such that, at each `w` with `-N_u < m_u(w) < 0` for all `u ∈ T \ S`: if `Z₀` sees `λ` on the slice `Γ_w` over `w` where `ℓ_u = m_u(w)`, then `Z` sees `λ` at `w`; if moreover `s` sees `λ` at `w` and `Z₀` matches `s` on `Γ_w`, then `Z` matches `s` at `w`. The second part is the same statement for interiors. -/
theorem slice (hslice : G.SliceGluingProperty) (h : S ⊆ T) {lam : G.L S → ℝ} (hlam : lam ∈ G.Φ S)
    (m : Var → G.PLFun S) (hm : ∀ u ∈ T \ S, (m u).IsDominated lam) (Z₀ : G.M T) (s : G.M S) :
    ∃ Z : G.M S,
      (∀ w, (∀ u ∈ T \ S, -u.bound < (m u).eval w ∧ (m u).eval w < 0) →
        G.sliceSet h (T \ S) (fun u => (m u).eval) w ⊆ G.Vis Z₀ (fun z => lam (G.proj h z)) →
        w ∈ G.Vis Z lam ∧ (w ∈ G.Vis s lam →
          G.sliceSet h (T \ S) (fun u => (m u).eval) w ⊆ G.Mt Z₀ (G.res h s) →
          w ∈ G.Mt Z s)) ∧
      (∀ w, (∀ u ∈ T \ S, -u.bound < (m u).eval w ∧ (m u).eval w < 0) →
        G.sliceSet h (T \ S) (fun u => (m u).eval) w ⊆
          interior (G.Vis Z₀ (fun z => lam (G.proj h z))) →
        w ∈ interior (G.Vis Z lam) ∧ (w ∈ interior (G.Vis s lam) →
          G.sliceSet h (T \ S) (fun u => (m u).eval) w ⊆ interior (G.Mt Z₀ (G.res h s)) →
          w ∈ interior (G.Mt Z s))) := by
  obtain ⟨Z, hZ⟩ := slice_aux hslice hlam m s _ T h rfl hm Z₀
  refine ⟨Z, hZ, fun w hb hΓ => ?_⟩
  have hV : T \ S ⊆ T := Finset.sdiff_subset
  have hg : ∀ y ∈ T \ S, Continuous ((fun u => (m u).eval) y) :=
    fun y _ => (m y).continuous_eval
  have hO := (isOpen_bounds (T \ S) m).inter (G.isOpen_sliceSet_subset h hV _ hg
    (isOpen_interior : IsOpen (interior (G.Vis Z₀ (fun z => lam (G.proj h z))))))
  refine ⟨interior_maximal (fun w' hw' => (hZ w' hw'.1 (hw'.2.trans interior_subset)).1) hO
    ⟨hb, hΓ⟩, fun hs hΓs => ?_⟩
  have hO₄ := G.isOpen_sliceSet_subset h hV _ hg
    (isOpen_interior : IsOpen (interior (G.Mt Z₀ (G.res h s))))
  exact interior_maximal (fun w' hw' => (hZ w' hw'.1.1.1 (hw'.1.1.2.trans interior_subset)).2
    (interior_subset hw'.1.2) (hw'.2.trans interior_subset)) ((hO.inter isOpen_interior).inter hO₄)
    ⟨⟨⟨hb, hΓ⟩, hs⟩, hΓs⟩

/-- Lemma 10.3.6(b), the interior form of slicing. Let `K ⊆ L_S` be a set where `-N_u < m_u < 0` for `u ∈ T \ S` and whose slices lie in the interior of `Vis_{Z₀}(λ)`, and let `C ⊆ K` be a set inside the interior of `Vis_s(λ)` whose slices lie in the interior of `Mt(Z₀, s|_T)`. Then some `Z ∈ M_S` sees `λ` on a neighbourhood of `K` and matches `s` on a neighbourhood of `C`. -/
theorem slice_interior (hslice : G.SliceGluingProperty) (h : S ⊆ T) {lam : G.L S → ℝ}
    (hlam : lam ∈ G.Φ S) (m : Var → G.PLFun S) (hm : ∀ u ∈ T \ S, (m u).IsDominated lam)
    (Z₀ : G.M T) (s : G.M S) {K C : Set (G.L S)} (hCK : C ⊆ K)
    (hK : ∀ w ∈ K, ∀ u ∈ T \ S, -u.bound < (m u).eval w ∧ (m u).eval w < 0)
    (hKΓ : ∀ w ∈ K, G.sliceSet h (T \ S) (fun u => (m u).eval) w ⊆
      interior (G.Vis Z₀ (fun z => lam (G.proj h z))))
    (hC : C ⊆ interior (G.Vis s lam))
    (hCΓ : ∀ w ∈ C, G.sliceSet h (T \ S) (fun u => (m u).eval) w ⊆
      interior (G.Mt Z₀ (G.res h s))) :
    ∃ Z : G.M S, K ⊆ interior (G.Vis Z lam) ∧ C ⊆ interior (G.Mt Z s) := by
  obtain ⟨Z, -, hZ⟩ := slice hslice h hlam m hm Z₀ s
  exact ⟨Z, fun w hw => (hZ w (hK w hw) (hKΓ w hw)).1,
    fun w hw => (hZ w (hK w (hCK hw)) (hKΓ w (hCK hw))).2 (hC hw) (hCΓ w hw)⟩

end PatchingSystem

end Patching

end Singularity
