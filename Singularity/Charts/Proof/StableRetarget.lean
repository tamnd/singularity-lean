/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.BallLifting
import Singularity.Charts.Proof.DescentChart
import Singularity.Charts.Proof.PushHenselization

/-!
# Moving and composing stable torus flows

Let `a` be a Gauss tuple of radius `1` over a subfield `F` that contains the ring and the
monomial coordinates of a chart `C`. A flow `θ` stable at `(C, a)` that multiplies some `t ∈ F`
by `1 + a_m` can be moved to one that multiplies `t` by `1 + a_l`, for any index `l`, and flows of
this kind, one for each entry of a tuple `T`, compose to a single stable flow. This is how a
torus move, which multiplies each `T_i` by a unit `1 + a_l` of its own choosing, is built from
the single-variable flows that a recursion provides.

## Main results

* `Charts.IsStableAt.refl`: the identity is stable.
* `Charts.IsStableAt.conj_range`: conjugating a stable flow by an isometry that permutes the
  entries of the tuple keeps it stable.
* `Charts.exists_isIsometric_perm`: over a Gauss tuple of radius `1`, every permutation of the
  entries is realized by an isometry that fixes the ground field.
* `Charts.exists_isStableAt_retarget`: a stable flow with `t ↦ t (1 + a_m)` becomes one with
  `t ↦ t (1 + a_l)`.
* `Charts.exists_isStableAt_of_forall_flow`: stable flows, one for each entry of a tuple,
  compose to a stable flow that moves every entry as prescribed.
* `Charts.image_adjoinTuple_of_isTorusMove`: a torus move maps `L₀(T)(a)` onto itself.

## The proof

By largeness, the transposition of the indices `m` and `l` is realized by an isometry `j` that
fixes `F`, since `a` and its permuted copy are Gauss of the same radii over `F`. It fixes the
ring and the coordinates of `C`, and it permutes `a`, which leaves `H(C, a)` unchanged, so
`j θ j⁻¹` is stable when `θ` is. It sends `t` to `j(t (1 + a_m)) = t (1 + a_l)`. The composition
is an induction over the entries of `T`: each new flow fixes `a` and the other entries, so it
keeps the moves already made.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-- The identity is stable at every chart. -/
theorem IsStableAt.refl {C : Chart k κ} {N : ℕ} {a : Fin N → Ω} :
    IsStableAt C a (RingEquiv.refl Ω) := by
  refine ⟨by simp, fun i => ?_⟩
  rw [RingEquiv.refl_apply]
  rcases eq_or_ne (C.z i) 0 with hz | hz
  · rw [hz, div_zero]
    exact (chartHenselSubring C a).zero_mem
  · rw [div_self hz]
    exact (chartHenselSubring C a).one_mem

/-- An isometric automorphism `j` of `Ω` that permutes the entries of `a` maps `H(C, a)` onto
`H(C', a)` when it maps the ring of `C` onto the ring of `C'`. -/
theorem chartHensel_eq_image_of_range {j : Ω ≃+* Ω} (hj : IsIsometric j) {C C' : Chart k κ}
    (hC : (C'.ring : Set Ω) = j '' C.ring) {N : ℕ} {a : Fin N → Ω}
    (ha : j '' Set.range a = Set.range a) :
    chartHensel C' a = j '' chartHensel C a := by
  have hra : (j : Ω →+* Ω) '' Set.range a = Set.range a := ha
  have e := map_hensClosure hj (Subring.closure ((C.ring : Set Ω) ∪ Set.range a))
  rw [RingHom.map_closure, Set.image_union, hra] at e
  unfold chartHensel
  rw [hC]
  exact (congrArg SetLike.coe e).symm

/-- The conjugate `j g j⁻¹` of a flow `g` stable at `C` by an isometric automorphism `j` that
permutes the entries of `a` is stable at `C'`, when `j` maps the ring of `C` onto the ring of
`C'` and the monomial coordinates of `C` to those of `C'`. -/
theorem IsStableAt.conj_range {N : ℕ} {a : Fin N → Ω} {g j : Ω ≃+* Ω} (hj : IsIsometric j)
    {C C' : Chart k κ} (hC : (C'.ring : Set Ω) = j '' C.ring)
    (hz : ∀ i, ∃ i', C'.z i = j (C.z i')) (ha : j '' Set.range a = Set.range a)
    (h : IsStableAt C a g) : IsStableAt C' a (j.symm.trans (g.trans j)) := by
  rw [IsStableAt, chartHensel_eq_image_of_range hj hC ha]
  refine ⟨?_, fun i => ?_⟩
  · rw [Set.image_image]
    simp only [RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
    rw [← Set.image_image (f := g) (g := j), h.1]
  · obtain ⟨i', hi'⟩ := hz i
    rw [hi', RingEquiv.trans_apply, RingEquiv.trans_apply, RingEquiv.symm_apply_apply,
      ← map_div₀]
    exact ⟨_, h.2 i', rfl⟩

/-- **Permuting a Gauss tuple.** If `Ω` is large and `a` is a Gauss tuple of radius `1` over a
subfield `F` with `trdeg_k F ≤ ℵ₀`, then every permutation `π` of the entries of `a` is induced
by an isometric automorphism of `Ω` that fixes `F`. -/
theorem exists_isIsometric_perm (hk : IsLarge k κ) {F : IntermediateField k Ω}
    (hF : Algebra.trdeg k F ≤ Cardinal.aleph0) {n : ℕ} {a : Fin n → Ω}
    (ha : IsGaussTuple F a fun _ => 1) (π : Equiv.Perm (Fin n)) :
    ∃ j : Ω ≃+* Ω, IsIsometric j ∧ (∀ x ∈ F, j x = x) ∧ ∀ i, j (a i) = a (π i) := by
  obtain ⟨j, hj, hjF, hja⟩ := hk.exists_isIsometric_of_isGaussTuple hF
    (σ := algebraMap F Ω) (a' := a ∘ π) ha (fun _ => one_pos) fun P => by
      rw [← MvPolynomial.aeval_def]
      exact ha.comp π.injective P
  exact ⟨j, hj, fun x hx => hjF ⟨x, hx⟩, hja⟩

/-- **Moving a flow to another index.** Let `a` be Gauss of radius `1` over `F`, with the ring
and the monomial coordinates of `C` in `F`, and let `θ` be an isometric flow stable at `(C, a)`
that fixes `a` and sends `t ∈ F` to `t (1 + a_m)`. Then for every index `l` there is an
isometric flow `ψ` stable at `(C, a)` that fixes `a` and every element of `F` fixed by `θ`, and
sends `t` to `t (1 + a_l)`. -/
theorem exists_isStableAt_retarget (hk : IsLarge k κ) {F : IntermediateField k Ω}
    (hF : Algebra.trdeg k F ≤ Cardinal.aleph0) {n : ℕ} {a : Fin n → Ω}
    (ha : IsGaussTuple F a fun _ => 1) {C : Chart k κ} (hCF : ∀ x ∈ C.ring, x ∈ F)
    (hzF : ∀ i, C.z i ∈ F) {θ : Ω ≃+* Ω} (hθ : IsIsometric θ) (hθC : IsStableAt C a θ)
    (hθa : ∀ i, θ (a i) = a i) {t : Ω} (ht : t ∈ F) {m : Fin n}
    (htm : θ t = t * (1 + a m)) (l : Fin n) :
    ∃ ψ : Ω ≃+* Ω, IsIsometric ψ ∧ IsStableAt C a ψ ∧ (∀ i, ψ (a i) = a i) ∧
      (∀ x ∈ F, θ x = x → ψ x = x) ∧ ψ t = t * (1 + a l) := by
  obtain ⟨j, hj, hjF, hja⟩ := exists_isIsometric_perm hk hF ha (Equiv.swap m l)
  have hjs : ∀ x ∈ F, j.symm x = x := fun x hx =>
    (RingEquiv.symm_apply_eq j).2 (hjF x hx).symm
  have hjsa : ∀ i, j.symm (a i) = a (Equiv.swap m l i) := fun i =>
    (RingEquiv.symm_apply_eq j).2 (by rw [hja, Equiv.swap_apply_self])
  have hR : (C.ring : Set Ω) = j '' C.ring :=
    (Set.EqOn.image_eq_self (f := j) (s := C.ring) fun x hx => hjF x (hCF x hx)).symm
  have hra : j '' Set.range a = Set.range a := by
    rw [← Set.range_comp, show ⇑j ∘ a = a ∘ ⇑(Equiv.swap m l) from funext hja,
      (Equiv.swap m l).surjective.range_comp]
  refine ⟨j.symm.trans (θ.trans j), fun x => ?_,
    hθC.conj_range hj hR (fun i => ⟨i, (hjF _ (hzF i)).symm⟩) hra, fun i => ?_,
    fun x hx hθx => ?_, ?_⟩
  · rw [RingEquiv.trans_apply, RingEquiv.trans_apply, hj, hθ, hj.symm]
  · rw [RingEquiv.trans_apply, RingEquiv.trans_apply, hjsa, hθa, hja, Equiv.swap_apply_self]
  · rw [RingEquiv.trans_apply, RingEquiv.trans_apply, hjs x hx, hθx, hjF x hx]
  · rw [RingEquiv.trans_apply, RingEquiv.trans_apply, hjs t ht, htm, map_mul, map_add, map_one,
      hjF t ht, hja, Equiv.swap_apply_left]

/-- **Composing flows along a tuple.** Let `g` move each `T_i` to `T_i` or to `T_i (1 + a_l)`.
If for each `i` an isometric flow stable at `(C, a)` fixes `L₀`, `a` and the other entries of
`T`, and moves `T_i` as `g` does, then one isometric flow stable at `(C, a)` fixes `L₀` and `a`
and moves every `T_i` as `g` does. -/
theorem exists_isStableAt_of_forall_flow {C : Chart k κ} {n : ℕ} {a : Fin n → Ω}
    {L₀ : IntermediateField k Ω} {r : ℕ} {T : Fin r → Ω} {g : Ω ≃+* Ω}
    (hg : ∀ i, g (T i) = T i ∨ ∃ l, g (T i) = T i * (1 + a l))
    (hφ : ∀ i, ∃ φ : Ω ≃+* Ω, IsIsometric φ ∧ IsStableAt C a φ ∧ (∀ x ∈ L₀, φ x = x) ∧
      (∀ l, φ (a l) = a l) ∧ (∀ i', i' ≠ i → φ (T i') = T i') ∧ φ (T i) = g (T i)) :
    ∃ ψ : Ω ≃+* Ω, IsIsometric ψ ∧ IsStableAt C a ψ ∧ (∀ x ∈ L₀, ψ x = x) ∧
      (∀ l, ψ (a l) = a l) ∧ ∀ i, ψ (T i) = g (T i) := by
  have key : ∀ s ≤ r, ∃ ψ : Ω ≃+* Ω, IsIsometric ψ ∧ IsStableAt C a ψ ∧
      (∀ x ∈ L₀, ψ x = x) ∧ (∀ l, ψ (a l) = a l) ∧
      ∀ i : Fin r, ψ (T i) = if (i : ℕ) < s then g (T i) else T i := by
    intro s
    induction s with
    | zero =>
      intro _
      exact ⟨RingEquiv.refl Ω, fun _ => rfl, IsStableAt.refl, fun _ _ => rfl, fun _ => rfl,
        fun i => by simp⟩
    | succ s ih =>
      intro hs
      obtain ⟨ψ, hψ, hψC, hψL, hψa, hψT⟩ := ih (Nat.le_of_succ_le hs)
      obtain ⟨φ, hφi, hφC, hφL, hφa, hφT, hφs⟩ := hφ ⟨s, hs⟩
      refine ⟨ψ.trans φ, fun x => (hφi _).trans (hψ x), hψC.trans hφC, fun x hx => ?_,
        fun l => ?_, fun i => ?_⟩
      · rw [RingEquiv.trans_apply, hψL x hx, hφL x hx]
      · rw [RingEquiv.trans_apply, hψa, hφa]
      · have hne : (i : ℕ) ≠ s → i ≠ ⟨s, hs⟩ := fun h e => h (congrArg Fin.val e)
        rw [RingEquiv.trans_apply, hψT]
        rcases lt_trichotomy (i : ℕ) s with h | h | h
        · rw [ite_eq_left h, ite_eq_left (Nat.lt_succ_of_lt h)]
          rcases hg i with e | ⟨l, e⟩
          · rw [e, hφT i (hne h.ne)]
          · rw [e, map_mul, map_add, map_one, hφT i (hne h.ne), hφa]
        · have h₁ : ¬(i : ℕ) < s := by omega
          have h₂ : (i : ℕ) < s + 1 := by omega
          rw [ite_eq_right h₁, ite_eq_left h₂, show i = ⟨s, hs⟩ from Fin.ext h, hφs]
        · have h₁ : ¬(i : ℕ) < s := by omega
          have h₂ : ¬(i : ℕ) < s + 1 := by omega
          rw [ite_eq_right h₁, ite_eq_right h₂, hφT i (hne h.ne')]
  obtain ⟨ψ, hψ, hψC, hψL, hψa, hψT⟩ := key r le_rfl
  exact ⟨ψ, hψ, hψC, hψL, hψa, fun i => by rw [hψT, ite_eq_left i.2]⟩

/-- An automorphism of `Ω` that fixes `L₀` and `a` and sends each `T_i` into `L₀(T)(a)` maps
`L₀(T)(a)` into itself. -/
theorem map_mem_adjoinTuple_of_fixes {L₀ : IntermediateField k Ω} {r N : ℕ} {T : Fin r → Ω}
    {a : Fin N → Ω} {h : Ω ≃+* Ω} (hL : ∀ x ∈ L₀, h x = x) (ha : ∀ l, h (a l) = a l)
    (hT : ∀ i, h (T i) ∈ adjoinTuple (adjoinTuple L₀ T) a) {x : Ω}
    (hx : x ∈ adjoinTuple (adjoinTuple L₀ T) a) : h x ∈ adjoinTuple (adjoinTuple L₀ T) a := by
  have hle : (adjoinTuple (adjoinTuple L₀ T) a).map
      (algEquivOfFixes L₀ h hL : Ω →ₐ[k] Ω) ≤ adjoinTuple (adjoinTuple L₀ T) a := by
    rw [map_adjoinTuple, map_adjoinTuple, map_eq_self_of_fixes _
      fun x hx => (algEquivOfFixes_apply hL x).trans (hL x hx)]
    refine adjoinTuple_le_of (adjoinTuple_le_of
      ((le_adjoinTuple L₀ T).trans (le_adjoinTuple _ a)) hT) fun l => ?_
    show h (a l) ∈ _
    rw [ha]
    exact mem_adjoinTuple _ a l
  exact hle ((IntermediateField.mem_map _).2 ⟨x, hx, rfl⟩)

/-- **A torus move maps `L₀(T)(a)` onto itself**, when every `1 + a_l` is nonzero. -/
theorem image_adjoinTuple_of_isTorusMove {L₀ : IntermediateField k Ω} {r N : ℕ}
    {T : Fin r → Ω} {a : Fin N → Ω} {g : Ω ≃+* Ω} (ha : ∀ l, 1 + a l ≠ 0)
    (hg : Descent.IsTorusMove L₀ T a g) :
    g '' (adjoinTuple (adjoinTuple L₀ T) a : Set Ω) = adjoinTuple (adjoinTuple L₀ T) a := by
  obtain ⟨-, hga, hgL, hgT⟩ := hg
  have hE : ∀ i, T i ∈ adjoinTuple (adjoinTuple L₀ T) a := fun i =>
    le_adjoinTuple _ a (mem_adjoinTuple L₀ T i)
  have haE : ∀ l, 1 + a l ∈ adjoinTuple (adjoinTuple L₀ T) a := fun l =>
    add_mem (one_mem _) (mem_adjoinTuple _ a l)
  have hgs : ∀ x, g x = x → g.symm x = x := fun x hx => (RingEquiv.symm_apply_eq g).2 hx.symm
  refine Set.Subset.antisymm (Set.image_subset_iff.2 fun x hx =>
    map_mem_adjoinTuple_of_fixes hgL hga (fun i => ?_) hx) fun x hx =>
    ⟨g.symm x, map_mem_adjoinTuple_of_fixes (fun y hy => hgs y (hgL y hy))
      (fun l => hgs _ (hga l)) (fun i => ?_) hx, g.apply_symm_apply x⟩
  · rcases hgT i with e | ⟨l, e⟩
    · rw [e]
      exact hE i
    · rw [e]
      exact mul_mem (hE i) (haE l)
  · rcases hgT i with e | ⟨l, e⟩
    · rw [hgs _ e]
      exact hE i
    · have hs : g.symm (T i) = T i / (1 + a l) := by
        rw [RingEquiv.symm_apply_eq, map_div₀, e, map_add, map_one, hga,
          mul_div_cancel_right₀ _ (ha l)]
      rw [hs]
      exact div_mem (hE i) (haE l)

end

end Singularity.Charts
