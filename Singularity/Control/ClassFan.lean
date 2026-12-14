/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.ToricNormalFan

/-!
# The free coordinates of the blowup along the class ideals

This file proves the toric part (DS.1) of item (DS) of the plan for P2 (`LinkFrame.CubeSliceGluing`,
item PC.5c.2 of issue #1432). At the centre of a slice, the completed local ring is a monoid ring
`κ[[Q]]`, `Q = S_σ`, graded by a class map `χ : M → ℤ/e`, and some coordinates `z_k` (`k ∈ F`)
are free: `σ` is a product of its part in `{u_k = 0}` and the rays `ℝ_{≥0} e_k`. Let `I^{(c)}` be the
ideal of the monomials of class `c` and `𝓘 = ∏_{c ≠ 0} I^{(c)}`. Its normalized blowup is toric,
with fan the normal fan of the exponents `q_j = ∑_{c ≠ 0} g_c`, `g_c` running over generators of
class `c`. The claim is that on each cone `τ_j` the free rays `e_k ∈ τ_j` split off, with new free
coordinates `z'_k` of class `0`. This is the "one step" part of (DS).

## The setting

* `IsFreeFactor σ F`: for `k ∈ F`, every `u ∈ σ` has `u_k ≥ 0`, and `u + s e_k ∈ σ` whenever
  `u_k + s ≥ 0`.
* `IsClassGenerators σ χ G`: each `G c` is a finite set of elements of `S_σ` of class `c`, and every
  `m ∈ S_σ` of class `c` lies in `g + S_σ` for some `g ∈ G c`.
* `t ∈ S_σ` is a monomial of class `1` with `t_k = 0` for `k ∈ F`.

## Main results

* `Singularity.Toric.exists_classZero_split`: for each cone `τ_j` of the normal fan of `𝓘` there
  are `z'_k ∈ M` for `k ∈ F` with `e_k ∈ τ_j`, of class `0`, with `⟨z'_k, e_l⟩ = δ_{kl}`,
  nonnegative on `τ_j`, and such that `u - ∑_l ⟨z'_l, u⟩ e_l ∈ τ_j` for `u ∈ τ_j`. So `τ_j` is the
  product of `τ_j ∩ {z'_l = 0}` and the free rays, and `τ_j^∨ ∩ M` is the boundary monoid times
  `ℕ^{free}` with free coordinates of class `0`.

## The proof

Write `q_j = ∑_{c ≠ 0} g_c` and `φ_c(u) = ⟨g_c, u⟩`, with `g_0 = 0`. Since the `q_i` run over all
choices of generators, each `g_c` is minimal on `τ_j`: `φ_c(u) ≤ ⟨m, u⟩` for every `m ∈ S_σ` of
class `c` (`ClassFan.pair_classPart_le`). Put `z'_k = e_k^* - g_{c_k}` with `c_k = χ(e_k^*)`. Then
`χ(z'_k) = 0`; `φ_c(e_l) = 0` for free `e_l ∈ τ_j`, because `t^c` has class `c` and vanishes at
`e_l`; and `⟨z'_k, u⟩ ≥ 0` on `τ_j` because `e_k^*` has class `c_k`. For the splitting it is enough
to move one free coordinate: for `u ∈ τ_j` and `s = ⟨z'_l, u⟩`, the point `v = u - s e_l` lies in
`σ`, and for `q_i = ∑_c h_c` one has `⟨h_c, v⟩ = ⟨h_c - n e_l^* + n g_{c_l}, u⟩` with `n = (h_c)_l`.
The element `h_c - n e_l^* + n g_{c_l}` lies in `S_σ` because `e_l` is free, and has class `c`, so
the minimality of `q_j` gives `⟨q_j, v⟩ ≤ ⟨q_j, u⟩ ≤ ⟨q_i, v⟩`. Moving one coordinate does not change
`⟨z'_k, ·⟩` for the other free `k`, so the free coordinates can be moved one at a time.
-/

open scoped Matrix

namespace Singularity

namespace Toric

variable {r : ℕ}

/-- The coordinates `k ∈ F` are free for `σ`: every `u ∈ σ` has `u_k ≥ 0`, and `u + s e_k ∈ σ`
whenever `u_k + s ≥ 0`. So `σ` is the product of its part in `{u_k = 0}` and the ray of `e_k`. -/
def IsFreeFactor (σ : PointedCone ℝ (Fin r → ℝ)) (F : Finset (Fin r)) : Prop :=
  ∀ u ∈ σ, ∀ k ∈ F, 0 ≤ u k ∧ ∀ s : ℝ, 0 ≤ u k + s → u + s • Pi.single k 1 ∈ σ

/-- `G c` is a finite set of generators of the ideal of the monomials of class `c` of `S_σ`: its
elements lie in `S_σ` and have class `c`, and every `m ∈ S_σ` of class `c` is in `g + S_σ` for some
`g ∈ G c`. -/
def IsClassGenerators {e : ℕ} (σ : PointedCone ℝ (Fin r → ℝ)) (χ : (Fin r → ℤ) →+ ZMod e)
    (G : ZMod e → Finset (Fin r → ℤ)) : Prop :=
  ∀ c, (∀ g ∈ G c, g ∈ monoid σ ∧ χ g = c) ∧
    ∀ m ∈ monoid σ, χ m = c → ∃ g ∈ G c, m - g ∈ monoid σ

namespace ClassFan

/-- The pairing `m ↦ ⟨m, u⟩` of `ℤ^r` with a point `u` of `ℝ^r`, as an additive map. -/
noncomputable def pair (u : Fin r → ℝ) : (Fin r → ℤ) →+ ℝ where
  toFun m := toReal m ⬝ᵥ u
  map_zero' := by simp [toReal, dotProduct]
  map_add' a b := by simp [toReal, dotProduct, add_mul, Finset.sum_add_distrib]

theorem pair_apply (u : Fin r → ℝ) (m : Fin r → ℤ) : pair u m = toReal m ⬝ᵥ u := rfl

theorem toReal_dotProduct_single (m : Fin r → ℤ) (k : Fin r) (a : ℝ) :
    toReal m ⬝ᵥ Pi.single k a = m k * a := by
  simp [toReal, dotProduct_single]

theorem pair_single_left (m : Fin r → ℤ) (k : Fin r) : pair (Pi.single k 1) m = m k := by
  rw [pair_apply, toReal_dotProduct_single, mul_one]

theorem pair_single (u : Fin r → ℝ) (k : Fin r) : pair u (Pi.single k 1) = u k := by
  have h : toReal (Pi.single k (1 : ℤ)) = Pi.single k 1 := by
    funext i
    by_cases hi : i = k
    · subst hi
      simp [toReal]
    · simp [toReal, hi]
  rw [pair_apply, h, single_dotProduct, one_mul]

theorem pair_add_smul_single (u : Fin r → ℝ) (a : ℝ) (k : Fin r) (m : Fin r → ℤ) :
    pair (u + a • Pi.single k 1) m = pair u m + a * m k := by
  rw [pair_apply, pair_apply, dotProduct_add, dotProduct_smul, toReal_dotProduct_single,
    smul_eq_mul, mul_one, mul_comm]

theorem mem_monoid_iff {σ : PointedCone ℝ (Fin r → ℝ)} {m : Fin r → ℤ} :
    m ∈ monoid σ ↔ ∀ u ∈ σ, 0 ≤ pair u m :=
  Iff.rfl

variable {σ : PointedCone ℝ (Fin r → ℝ)} {F : Finset (Fin r)}

/-- A free coordinate `e_k^*` lies in `S_σ`. -/
theorem single_mem_monoid (hF : IsFreeFactor σ F) {k : Fin r} (hk : k ∈ F) :
    (Pi.single k 1 : Fin r → ℤ) ∈ monoid σ :=
  mem_monoid_iff.mpr fun u hu => by
    rw [pair_single]
    exact (hF u hu k hk).1

/-- For a free coordinate `k`, removing the `e_k^*` part of `h ∈ S_σ` stays in `S_σ`. -/
theorem sub_single_mem_monoid (hF : IsFreeFactor σ F) {k : Fin r} (hk : k ∈ F)
    {h : Fin r → ℤ} (hh : h ∈ monoid σ) : h - h k • Pi.single k 1 ∈ monoid σ := by
  refine mem_monoid_iff.mpr fun u hu => ?_
  have hu' := (hF u hu k hk).2 (-u k) (by linarith)
  have h1 := mem_monoid_iff.mp hh _ hu'
  rw [pair_add_smul_single] at h1
  rw [map_sub, map_zsmul, pair_single, zsmul_eq_mul]
  linarith

variable {e : ℕ} [NeZero e] {χ : (Fin r → ℤ) →+ ZMod e} {G : ZMod e → Finset (Fin r → ℤ)}
  {n : ℕ} {q : Fin n → Fin r → ℤ} {j : Fin n}

/-- The exponent `q_j` is minimal on `τ_j` against every sum `∑_{c ≠ 0} m_c` with `m_c ∈ S_σ` of
class `c`. -/
theorem pair_le_pair_sum (hG : IsClassGenerators σ χ G)
    (hq : Set.range q = {m | ∃ g : ZMod e → Fin r → ℤ, (∀ c, c ≠ 0 → g c ∈ G c) ∧
      m = ∑ c ∈ Finset.univ.erase 0, g c})
    {u : Fin r → ℝ} (hu : u ∈ normalCone σ q j) {m : ZMod e → Fin r → ℤ}
    (hm : ∀ c, c ≠ 0 → m c ∈ monoid σ ∧ χ (m c) = c) :
    pair u (q j) ≤ pair u (∑ c ∈ Finset.univ.erase 0, m c) := by
  have hex : ∀ c, ∃ g : Fin r → ℤ, c ≠ 0 → g ∈ G c ∧ m c - g ∈ monoid σ := by
    intro c
    by_cases hc : c = 0
    · exact ⟨0, fun h => (h hc).elim⟩
    · obtain ⟨g, hg, hmg⟩ := (hG c).2 (m c) (hm c hc).1 (hm c hc).2
      exact ⟨g, fun _ => ⟨hg, hmg⟩⟩
  choose g hg using hex
  have hmem : (∑ c ∈ Finset.univ.erase 0, g c) ∈ Set.range q := by
    rw [hq]
    exact ⟨g, fun c hc => (hg c hc).1, rfl⟩
  obtain ⟨i, hi⟩ := hmem
  have h1 : pair u (q j) ≤ pair u (q i) := (mem_normalCone.mp hu).2 i
  have h2 : (∑ c ∈ Finset.univ.erase 0, m c) - ∑ c ∈ Finset.univ.erase 0, g c ∈ monoid σ := by
    rw [← Finset.sum_sub_distrib]
    exact sum_mem fun c hc => (hg c (Finset.ne_of_mem_erase hc)).2
  have h3 := mem_monoid_iff.mp h2 u (normalCone_le j hu)
  rw [map_sub, ← hi] at h3
  linarith

/-- The class `c` part `g_c` of the exponent `q_j = ∑_{c ≠ 0} g_c`, with `g_0 = 0`. -/
def classPart (g : ZMod e → Fin r → ℤ) (c : ZMod e) : Fin r → ℤ :=
  if c = 0 then 0 else g c

/-- The free coordinate `z'_k = e_k^* - g_{c_k}` of class `0`, with `c_k = χ(e_k^*)`. -/
def classCoord (χ : (Fin r → ℤ) →+ ZMod e) (g : ZMod e → Fin r → ℤ) (k : Fin r) : Fin r → ℤ :=
  Pi.single k 1 - classPart g (χ (Pi.single k 1))

variable {g : ZMod e → Fin r → ℤ}

omit [NeZero e] in
theorem classPart_mem (hG : IsClassGenerators σ χ G) (hg : ∀ c, c ≠ 0 → g c ∈ G c)
    (c : ZMod e) : classPart g c ∈ monoid σ ∧ χ (classPart g c) = c := by
  unfold classPart
  split_ifs with hc
  · exact ⟨zero_mem _, by rw [map_zero, hc]⟩
  · exact (hG c).1 _ (hg c hc)

/-- **Minimality of the class parts.** On `τ_j`, the class `c` part of `q_j` is minimal among the
elements of `S_σ` of class `c`. -/
theorem pair_classPart_le (hG : IsClassGenerators σ χ G)
    (hq : Set.range q = {m | ∃ g : ZMod e → Fin r → ℤ, (∀ c, c ≠ 0 → g c ∈ G c) ∧
      m = ∑ c ∈ Finset.univ.erase 0, g c})
    (hg : ∀ c, c ≠ 0 → g c ∈ G c) (hqj : q j = ∑ c ∈ Finset.univ.erase 0, g c)
    {u : Fin r → ℝ} (hu : u ∈ normalCone σ q j) {c : ZMod e} {m : Fin r → ℤ}
    (hm : m ∈ monoid σ) (hmc : χ m = c) : pair u (classPart g c) ≤ pair u m := by
  unfold classPart
  split_ifs with hc
  · rw [map_zero]
    exact mem_monoid_iff.mp hm u (normalCone_le j hu)
  · have hm' : ∀ c', c' ≠ 0 → Function.update g c m c' ∈ monoid σ ∧
        χ (Function.update g c m c') = c' := by
      intro c' hc'
      by_cases h : c' = c
      · subst h
        rw [Function.update_self]
        exact ⟨hm, hmc⟩
      · rw [Function.update_of_ne h]
        exact (hG c').1 _ (hg c' hc')
    have h1 := pair_le_pair_sum hG hq hu hm'
    have hc' : c ∈ Finset.univ.erase 0 := Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩
    rw [Finset.sum_update_of_mem hc', hqj, ← Finset.add_sum_erase (Finset.univ.erase 0) g hc',
      Finset.sdiff_singleton_eq_erase, map_add, map_add] at h1
    linarith

/-- The class parts of `q_j` vanish at the free rays `e_l` of `τ_j`, because `t^c` has class `c`
and vanishes there. -/
theorem classPart_apply_eq_zero (hG : IsClassGenerators σ χ G)
    (hq : Set.range q = {m | ∃ g : ZMod e → Fin r → ℤ, (∀ c, c ≠ 0 → g c ∈ G c) ∧
      m = ∑ c ∈ Finset.univ.erase 0, g c})
    (hg : ∀ c, c ≠ 0 → g c ∈ G c) (hqj : q j = ∑ c ∈ Finset.univ.erase 0, g c)
    {t : Fin r → ℤ} (ht : t ∈ monoid σ) (hχt : χ t = 1) {l : Fin r} (htl : t l = 0)
    (hlj : (Pi.single l 1 : Fin r → ℝ) ∈ normalCone σ q j) (c : ZMod e) :
    classPart g c l = 0 := by
  have h1 := pair_classPart_le hG hq hg hqj hlj (nsmul_mem ht c.val)
    (by rw [map_nsmul, hχt, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val])
  have h2 := mem_monoid_iff.mp (classPart_mem hG hg c).1 _ (normalCone_le j hlj)
  rw [pair_single_left, pair_single_left, Pi.smul_apply, htl, smul_zero] at h1
  rw [pair_single_left] at h2
  exact_mod_cast le_antisymm h1 (by exact_mod_cast h2)

variable (hF : IsFreeFactor σ F) (hG : IsClassGenerators σ χ G)
  (hq : Set.range q = {m | ∃ g : ZMod e → Fin r → ℤ, (∀ c, c ≠ 0 → g c ∈ G c) ∧
    m = ∑ c ∈ Finset.univ.erase 0, g c})
  (hg : ∀ c, c ≠ 0 → g c ∈ G c) (hqj : q j = ∑ c ∈ Finset.univ.erase 0, g c)
  {t : Fin r → ℤ} (ht : t ∈ monoid σ) (htF : ∀ k ∈ F, t k = 0) (hχt : χ t = 1)

omit [NeZero e] in
include hG hg in
theorem map_classCoord (k : Fin r) : χ (classCoord χ g k) = 0 := by
  rw [classCoord, map_sub, (classPart_mem hG hg _).2, sub_self]

include hG hq hg hqj ht htF hχt in
theorem classCoord_apply (k : Fin r) {l : Fin r} (hl : l ∈ F)
    (hlj : (Pi.single l 1 : Fin r → ℝ) ∈ normalCone σ q j) :
    classCoord χ g k l = if k = l then 1 else 0 := by
  rw [classCoord, Pi.sub_apply, classPart_apply_eq_zero hG hq hg hqj ht hχt (htF l hl) hlj,
    sub_zero, Pi.single_apply]
  by_cases h : k = l
  · simp [h]
  · simp [h, Ne.symm h]

include hF hG hq hg hqj in
theorem pair_classCoord_nonneg {k : Fin r} (hk : k ∈ F) {u : Fin r → ℝ}
    (hu : u ∈ normalCone σ q j) : 0 ≤ pair u (classCoord χ g k) := by
  have h := pair_classPart_le hG hq hg hqj hu (single_mem_monoid hF hk) rfl
  rw [classCoord, map_sub]
  linarith

include hF hG hq hg hqj in
/-- **One free coordinate at a time.** For a free ray `e_l` of `τ_j` and `u ∈ τ_j`, the point
`u - ⟨z'_l, u⟩ e_l` lies in `τ_j`. -/
theorem sub_smul_single_mem {l : Fin r} (hl : l ∈ F)
    (hlj : (Pi.single l 1 : Fin r → ℝ) ∈ normalCone σ q j) {u : Fin r → ℝ}
    (hu : u ∈ normalCone σ q j) :
    u - pair u (classCoord χ g l) • Pi.single l 1 ∈ normalCone σ q j := by
  set cl := χ (Pi.single l 1)
  set s := pair u (classCoord χ g l)
  have hs : 0 ≤ s := pair_classCoord_nonneg hF hG hq hg hqj hl hu
  have hus : s = u l - pair u (classPart g cl) := by
    rw [show s = pair u (classCoord χ g l) from rfl, classCoord, map_sub, pair_single]
  have hσ : u ∈ σ := normalCone_le j hu
  have hgl : classPart g cl ∈ monoid σ := (classPart_mem hG hg cl).1
  have hv : u - s • Pi.single l 1 = u + (-s) • Pi.single l 1 := by
    rw [neg_smul, sub_eq_add_neg]
  rw [hv]
  refine mem_normalCone.mpr ⟨(hF u hσ l hl).2 (-s) ?_, fun i => ?_⟩
  · have := mem_monoid_iff.mp hgl u hσ
    linarith
  -- `⟨q_j, v⟩ ≤ ⟨q_j, u⟩`.
  have hqjm : q j ∈ monoid σ := by
    rw [hqj]
    exact sum_mem fun c hc => ((hG c).1 _ (hg c (Finset.ne_of_mem_erase hc))).1
  have hqjl : 0 ≤ (q j l : ℝ) := by
    have := mem_monoid_iff.mp hqjm _ (normalCone_le j hlj)
    rwa [pair_single_left] at this
  have h1 : pair (u + (-s) • Pi.single l 1) (q j) ≤ pair u (q j) := by
    rw [pair_add_smul_single]
    nlinarith
  -- `⟨q_i, v⟩ = ⟨∑_c m_c, u⟩` with `m_c ∈ S_σ` of class `c`.
  obtain ⟨h, hh, hqi⟩ : q i ∈ {m | ∃ g : ZMod e → Fin r → ℤ, (∀ c, c ≠ 0 → g c ∈ G c) ∧
      m = ∑ c ∈ Finset.univ.erase 0, g c} := hq ▸ Set.mem_range_self i
  set m : ZMod e → Fin r → ℤ := fun c =>
    h c - h c l • Pi.single l 1 + (h c l).toNat • classPart g cl with hm
  have hmem : ∀ c, c ≠ 0 → m c ∈ monoid σ ∧ χ (m c) = c := by
    intro c hc
    have hhc := (hG c).1 _ (hh c hc)
    refine ⟨add_mem (sub_single_mem_monoid hF hl hhc.1) (nsmul_mem hgl _), ?_⟩
    have hnn : 0 ≤ h c l := by
      have := mem_monoid_iff.mp hhc.1 _ (normalCone_le j hlj)
      rw [pair_single_left] at this
      exact_mod_cast this
    simp only [hm, map_add, map_sub, map_zsmul, map_nsmul, hhc.2, (classPart_mem hG hg cl).2]
    rw [← natCast_zsmul, Int.toNat_of_nonneg hnn, sub_add_cancel]
  have h2 := pair_le_pair_sum hG hq hu hmem
  have h3 : pair (u + (-s) • Pi.single l 1) (q i) = pair u (∑ c ∈ Finset.univ.erase 0, m c) := by
    rw [hqi, map_sum, map_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hnn : 0 ≤ h c l := by
      have := mem_monoid_iff.mp ((hG c).1 _ (hh c (Finset.ne_of_mem_erase hc))).1 _
        (normalCone_le j hlj)
      rw [pair_single_left] at this
      exact_mod_cast this
    rw [pair_add_smul_single, hm, map_add, map_sub, map_zsmul, map_nsmul, pair_single,
      zsmul_eq_mul, nsmul_eq_mul, hus]
    have : (((h c l).toNat : ℕ) : ℝ) = (h c l : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnn
    rw [this]
    ring
  change pair (u + (-s) • Pi.single l 1) (q j) ≤ pair (u + (-s) • Pi.single l 1) (q i)
  rw [h3]
  linarith

include hF hG hq hg hqj ht htF hχt in
/-- Moving the free coordinates of a set `A` of free rays of `τ_j` keeps a point of `τ_j` in
`τ_j`. -/
theorem sub_sum_smul_single_mem (A : Finset (Fin r))
    (hA : ∀ l ∈ A, l ∈ F ∧ (Pi.single l 1 : Fin r → ℝ) ∈ normalCone σ q j) {u : Fin r → ℝ}
    (hu : u ∈ normalCone σ q j) :
    u - ∑ l ∈ A, pair u (classCoord χ g l) • Pi.single l 1 ∈ normalCone σ q j := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using hu
  | insert a A ha ih =>
    rw [Finset.sum_insert ha, sub_add_eq_sub_sub_swap]
    have h1 := ih fun l hl => hA l (Finset.mem_insert_of_mem hl)
    have haF := hA a (Finset.mem_insert_self a A)
    have heq : pair (u - ∑ l ∈ A, pair u (classCoord χ g l) • Pi.single l 1)
        (classCoord χ g a) = pair u (classCoord χ g a) := by
      rw [pair_apply, pair_apply, dotProduct_sub, dotProduct_sum, sub_eq_self]
      refine Finset.sum_eq_zero fun l hl => ?_
      have hlA := hA l (Finset.mem_insert_of_mem hl)
      have hal : a ≠ l := fun h => ha (h ▸ hl)
      rw [dotProduct_smul, toReal_dotProduct_single,
        classCoord_apply hG hq hg hqj ht htF hχt a hlA.1 hlA.2]
      simp [hal]
    have h2 := sub_smul_single_mem hF hG hq hg hqj haF.1 haF.2 h1
    rwa [heq] at h2

end ClassFan

open ClassFan in
open Classical in
/-- **(DS.1), the toric split.** Let `F` be free coordinates of `σ`, `χ` a class map to `ℤ/e`,
`t ∈ S_σ` of class `1` with `t_k = 0` on `F`, `G` generators of the class ideals, and `q` the
exponents `∑_{c ≠ 0} g_c` of `𝓘 = ∏_{c ≠ 0} I^{(c)}`. On each cone `τ_j` of the normal fan of `𝓘`
there are `z'_k`, for the free rays `e_k ∈ τ_j`, of class `0`, dual to the free rays, nonnegative
on `τ_j`, and with `u - ∑_l ⟨z'_l, u⟩ e_l ∈ τ_j` for `u ∈ τ_j`. -/
theorem exists_classZero_split {e : ℕ} [NeZero e] {σ : PointedCone ℝ (Fin r → ℝ)}
    {F : Finset (Fin r)} (hF : IsFreeFactor σ F) (χ : (Fin r → ℤ) →+ ZMod e) {t : Fin r → ℤ}
    (ht : t ∈ monoid σ) (htF : ∀ k ∈ F, t k = 0) (hχt : χ t = 1)
    (G : ZMod e → Finset (Fin r → ℤ)) (hG : IsClassGenerators σ χ G) {n : ℕ}
    (q : Fin n → Fin r → ℤ)
    (hq : Set.range q = {m | ∃ g : ZMod e → Fin r → ℤ, (∀ c, c ≠ 0 → g c ∈ G c) ∧
      m = ∑ c ∈ Finset.univ.erase 0, g c})
    (j : Fin n) :
    ∃ z : Fin r → Fin r → ℤ, ∀ k ∈ F, (Pi.single k 1 : Fin r → ℝ) ∈ normalCone σ q j →
      χ (z k) = 0 ∧
      (∀ l ∈ F, (Pi.single l 1 : Fin r → ℝ) ∈ normalCone σ q j →
        z k ⬝ᵥ Pi.single l 1 = if k = l then 1 else 0) ∧
      ∀ u ∈ normalCone σ q j, 0 ≤ toReal (z k) ⬝ᵥ u ∧
        u - ∑ l ∈ F with (Pi.single l 1 : Fin r → ℝ) ∈ normalCone σ q j,
          (toReal (z l) ⬝ᵥ u) • Pi.single l 1 ∈ normalCone σ q j := by
  obtain ⟨g, hg, hqj⟩ : q j ∈ {m | ∃ g : ZMod e → Fin r → ℤ, (∀ c, c ≠ 0 → g c ∈ G c) ∧
      m = ∑ c ∈ Finset.univ.erase 0, g c} := hq ▸ Set.mem_range_self j
  refine ⟨classCoord χ g, fun k hk _ => ⟨map_classCoord hG hg k, fun l hl hlj => ?_,
    fun u hu => ⟨pair_classCoord_nonneg hF hG hq hg hqj hk hu, ?_⟩⟩⟩
  · rw [dotProduct_single, mul_one, classCoord_apply hG hq hg hqj ht htF hχt k hl hlj]
  · exact sub_sum_smul_single_mem hF hG hq hg hqj ht htF hχt _
      (fun l hl => (Finset.mem_filter.mp hl)) hu

end Toric

end Singularity
