/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Additive.Invariant
import Singularity.Charts.Letter.Additive.VectorZeroLocus

/-!
# Membership in closures, characters of images of small dimension and relations

Statement C, issue #1435 (R1 block B3.3). Over an algebraically closed field `κ` of infinite rank
over `L`, an element that every automorphism fixing a flat `B` of finite rank moves only by
algebraic amounts lies in `B`. So if an additive map `Θ` with algebraic kernel, which commutes with
the automorphisms, takes at `z` a value fixed by the automorphisms fixing `B`, the coordinates of
`z` lie in `B`. A root of a nonzero polynomial with coefficients in a flat lies in the flat.

A subgroup of vectors whose coordinates lie in the closure of a flat of finite rank and `n` further
elements has dimension at most `n`. If a homomorphism into the vectors on `σ` commutes with the
automorphisms fixing a set of finite rank and a connected subgroup `C` has dimension below the
number of indices of `σ`, some nonzero character vanishes on the image of `C`, since otherwise the
image would be the whole vector group, of dimension that number. The characters vanishing on the
image are mapped into themselves by the automorphisms that fix `B` and keep `C`.

If an additive map `g` on `κ` and an additive map `Θ` with algebraic kernel, both commuting with
the automorphisms fixing a flat `B` of finite rank, satisfy `g s = Θ z` with `s` outside `B`, every
character `χ` over `B` satisfies a relation `a(s) + b(χ(z)) ∈ B` over `B` with `b ≠ 0`: the pairs
`(s, χ(y))` with `g s = Θ y` form a group of dimension at most one, and `b = 0` would put `s` in `B`.

* `mem_of_eval_eq_zero` and `mem_of_additivePolyEval_mem`: roots over a flat.
* `mem_of_forall_isAlgebraic_sub` and `mem_of_smul_eq`: membership in a flat.
* `dim_le_card_of_forall_mem_closure`: a bound on the dimension.
* `map_mem_charAnnihilator_image` and `charAnnihilator_image_ne_bot`: characters of the image.
* `exists_additivePolyEval_add_mem`: relations with `b ≠ 0`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Charts.Letter

open Set Polynomial Dimension

universe u v w w'

section Closure

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ]

/-- A root of a nonzero polynomial with coefficients in a flat lies in the flat. -/
theorem mem_of_eval_eq_zero {B : Set κ} (hB : (AlgebraicIndependent.matroid L κ).IsFlat B)
    {P : κ[X]} (hP : P ≠ 0) (hc : ∀ n, P.coeff n ∈ B) {s : κ} (hs : P.eval s = 0) : s ∈ B := by
  rw [← hB.closure, mem_closure_algebraicMatroid_iff]
  obtain ⟨Q, hQ⟩ := (mem_lifts P).1 ((lifts_iff_coeff_lifts (f := algebraMap
    (Algebra.adjoin L B) κ) P).2 fun n => ⟨⟨_, Algebra.subset_adjoin (hc n)⟩, rfl⟩)
  refine ⟨Q, fun h => hP (by rw [← hQ, h, Polynomial.map_zero]), ?_⟩
  rw [aeval_def, eval₂_eq_eval_map, hQ, hs]

/-- If the value at `s` of a nonzero p-polynomial with coefficients in a flat lies in the flat,
so does `s`. -/
theorem mem_of_additivePolyEval_mem (p : ℕ) [hp : Fact p.Prime] {B : Set κ}
    (hB : (AlgebraicIndependent.matroid L κ).IsFlat B) {a : κ[X]} (ha : a ≠ 0)
    (hc : CoeffsMem B a) {s : κ} (hs : additivePolyEval p a s ∈ B) : s ∈ B := by
  have h0 : (0 : κ) ∈ B := by
    rw [← hB.closure, ← coe_closureField (κ₀ := L)]
    exact zero_mem _
  refine mem_of_eval_eq_zero hB (P := additivePolyToPoly p a - C (additivePolyEval p a s))
    (fun h => ha (leadingCoeff_eq_zero.1 ?_)) (fun n => ?_) ?_
  · rw [leadingCoeff]
    have := congrArg (fun q => q.coeff (p ^ a.natDegree)) h
    simpa only [coeff_sub, coeff_additivePolyToPoly_pow, coeff_C_of_ne_zero
      (pow_ne_zero _ hp.out.ne_zero), sub_zero, coeff_zero] using this
  · have hsub : ∀ x ∈ B, ∀ y ∈ B, x - y ∈ B := fun x hx y hy => by
      rw [← hB.closure, ← coe_closureField (κ₀ := L)] at hx hy ⊢
      exact sub_mem hx hy
    rw [coeff_sub, coeff_additivePolyToPoly, coeff_C]
    refine hsub _ ?_ _ (by split_ifs; exacts [hs, h0])
    rw [← hB.closure, ← coe_closureField (κ₀ := L)]
    exact Subalgebra.sum_mem _ fun k _ => by
      split_ifs
      · exact (show a.coeff k ∈ (closureField L B : Set κ) by
          rw [coe_closureField, hB.closure]; exact hc k)
      · exact zero_mem _
  · rw [eval_sub, eval_C, eval_additivePolyToPoly, sub_self]

variable [IsAlgClosed κ] (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
include hinf

/-- An element that every automorphism fixing a flat `B` of finite rank moves by an algebraic
amount lies in `B`. -/
theorem mem_of_forall_isAlgebraic_sub {B : Set κ}
    (hB : IsFinFlat (AlgebraicIndependent.matroid L κ) B) {x : κ}
    (h : ∀ τ ∈ fixingSubgroup (κ ≃ₐ[L] κ) B, IsAlgebraic L (τ x - x)) : x ∈ B := by
  by_contra hx
  have hxB : x ∉ (AlgebraicIndependent.matroid L κ).closure B := by rwa [hB.1.closure]
  obtain ⟨y, hy⟩ : ∃ y, y ∉ (AlgebraicIndependent.matroid L κ).closure (insert x B) := by
    by_contra hall
    push Not at hall
    exact hinf ((hB.2.insert x).closure.subset fun y _ => hall y)
  have hxy : x ∉ (AlgebraicIndependent.matroid L κ).closure (insert y B) := fun h =>
    hy ((AlgebraicIndependent.matroid L κ).mem_closure_insert hxB h)
  obtain ⟨τ, hτ, e⟩ := exists_algEquiv_apply_eq_add
    ((AlgebraicIndependent.matroid L κ).mem_closure_of_mem (mem_insert y B) (subset_univ _)) hxy
  have halg := h τ (mem_fixingSubgroup_of_subset hτ ((subset_insert y B).trans
    ((AlgebraicIndependent.matroid L κ).subset_closure _ (subset_univ _))))
  rw [e, add_sub_cancel_left] at halg
  exact hy (mem_closure_algebraicMatroid_iff.2 (halg.extendScalars (algebraMap L _).injective))

/-- If an additive map `Θ` with algebraic kernel that commutes with the automorphisms takes at `z`
a value fixed by every automorphism fixing a flat `B` of finite rank, the coordinates of `z` lie
in `B`. -/
theorem mem_of_smul_eq {G : Type w'} [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G] {ι : Type w}
    (Θ : (ι → κ) → G) (hΘ : ∀ (σ : κ ≃ₐ[L] κ) s, σ • Θ s = Θ fun l => σ (s l))
    (hadd : ∀ s t, Θ (s + t) = Θ s * Θ t) (halg : ∀ s, Θ s = 1 → ∀ l, IsAlgebraic L (s l))
    {B : Set κ} (hB : IsFinFlat (AlgebraicIndependent.matroid L κ) B) {z : ι → κ}
    (hz : ∀ τ ∈ fixingSubgroup (κ ≃ₐ[L] κ) B, τ • Θ z = Θ z) (l : ι) : z l ∈ B := by
  refine mem_of_forall_isAlgebraic_sub hinf hB fun τ hτ => halg (fun l => τ (z l) - z l) ?_ l
  have e := hadd (fun l => τ (z l) - z l) z
  rw [show ((fun l => τ (z l) - z l) + z) = fun l => τ (z l) by funext l; simp, ← hΘ,
    hz τ hτ] at e
  exact mul_eq_right.1 e.symm

/-- A subgroup of vectors whose coordinates lie in the closure of a flat `A` of finite rank and
the values of a vector on `σ` has dimension at most the number of indices of `σ`. -/
theorem dim_le_card_of_forall_mem_closure {ι : Type w} [Fintype ι] {σ : Type w'} [Fintype σ]
    {H : Subgroup (Multiplicative (ι → κ))} {A : Set κ}
    (hA : IsFinFlat (AlgebraicIndependent.matroid L κ) A)
    (h : ∀ z ∈ H, ∃ s : σ → κ, ∀ i, Multiplicative.toAdd z i ∈
      (AlgebraicIndependent.matroid L κ).closure (A ∪ range s)) :
    dim (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) H ≤ Fintype.card σ := by
  unfold dim
  refine iInf₂_le_of_le A hA (iSup₂_le fun z hz => ?_)
  obtain ⟨s, hs⟩ := h z hz
  rw [relRank_pi_eq hinf, tsub_le_iff_left]
  refine ((AlgebraicIndependent.matroid L κ).eRk_mono (union_subset (range_subset_iff.2 hs)
    (subset_union_left.trans ((AlgebraicIndependent.matroid L κ).subset_closure _
      (subset_univ _))))).trans ?_
  rw [Matroid.eRk_closure_eq]
  exact ((AlgebraicIndependent.matroid L κ).eRk_union_le_eRk_add_eRk _ _).trans
    (add_le_add le_rfl (eRk_range_le_card _ s))

end Closure

section Image

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] (p : ℕ) {ι : Type w}
  {σ : Type w'} [Fintype σ]

/-- The characters vanishing on the image of a set `C` under a homomorphism `f` that commutes with
the automorphisms fixing `B` are mapped into themselves by those automorphisms, if they keep `C`. -/
theorem map_mem_charAnnihilator_image {C : Set (Multiplicative (ι → κ))} {B : Set κ}
    (f : Multiplicative (ι → κ) →* Multiplicative (σ → κ))
    (hf : ∀ τ ∈ fixingSubgroup (κ ≃ₐ[L] κ) B, ∀ x, f (τ • x) = τ • f x)
    (hC : ∀ τ ∈ fixingSubgroup (κ ≃ₐ[L] κ) B, ∀ c ∈ C, τ • c ∈ C) :
    ∀ τ ∈ fixingSubgroup (κ ≃ₐ[L] κ) B,
      ∀ χ ∈ charAnnihilator p ((fun c => Multiplicative.toAdd (f c)) '' C),
        (fun j => (χ j).map (τ : κ →+* κ)) ∈
          charAnnihilator p ((fun c => Multiplicative.toAdd (f c)) '' C) := by
  rintro τ hτ χ hχ _ ⟨c, hc, rfl⟩
  have h := hχ _ ⟨τ⁻¹ • c, hC _ (inv_mem hτ) c hc, rfl⟩
  have e : characterEval p (fun j => (χ j).map (τ : κ →+* κ))
      (fun j => (τ : κ →+* κ) (Multiplicative.toAdd (f (τ⁻¹ • c)) j)) =
        (τ : κ →+* κ) (characterEval p χ (Multiplicative.toAdd (f (τ⁻¹ • c)))) := by
    simp only [characterEval, additivePolyEval_map, map_sum]
  rw [h, map_zero, hf _ (inv_mem hτ)] at e
  refine (congrArg _ (funext fun j => ?_)).trans e
  exact (τ.apply_symm_apply _).symm

variable [IsAlgClosed κ] [Fact p.Prime] [CharP κ p] [Fintype ι] [DecidableEq σ]
  (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
include hinf

/-- If a homomorphism into the vectors on `σ` commutes with the automorphisms fixing a set of
finite rank and a connected subgroup `C` has dimension below the number of indices of `σ`, a
nonzero character vanishes on the image of `C`. -/
theorem charAnnihilator_image_ne_bot {C : Subgroup (Multiplicative (ι → κ))}
    (hC : IsConnectedSubgroup (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C) {S : Set κ}
    (hS : (AlgebraicIndependent.matroid L κ).IsRkFinite S)
    (f : Multiplicative (ι → κ) →* Multiplicative (σ → κ))
    (hf : ∀ τ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S, ∀ x, f (τ • x) = τ • f x)
    (hd : dim (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C < Fintype.card σ) :
    charAnnihilator p ((fun c => Multiplicative.toAdd (f c)) '' (C : Set _)) ≠ ⊥ := by
  intro hbot
  have hG := isHomogeneousAction_algebraicMatroid hinf
  have htop : C.map f = ⊤ := by
    refine eq_top_iff.2 fun z _ => (mem_iff_forall_characterEval_eq_zero p hinf
      (isConnectedSubgroup_map hG hasBoundedSupport_pi hC hS f hf) z).2 fun χ hχ => ?_
    have hmem : χ ∈ charAnnihilator p ((fun c => Multiplicative.toAdd (f c)) '' (C : Set _)) := by
      rintro _ ⟨c, hc, rfl⟩
      exact hχ (f c) (Subgroup.mem_map_of_mem f hc)
    rw [hbot, Submodule.mem_bot] at hmem
    rw [hmem]
    exact characterEval_zero_left p _
  have h1 := dim_map_le hG hasBoundedSupport_pi hasBoundedSupport_pi hC hS f hf
  rw [htop, dim_top_pi hinf] at h1
  exact absurd hd (not_lt.2 h1)

end Image

section Relation

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ] (p : ℕ)
  [Fact p.Prime] [CharP κ p] (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
include hinf

/-- If an additive map `g`, commuting with the automorphisms fixing a flat `B` of finite rank,
and an additive cover map `Θ` with algebraic kernel agree at `s` and `z` with `s` outside `B`, then
every character `χ` over `B` satisfies a relation `a(s) + b(χ(z)) ∈ B` over `B` with `b ≠ 0`. -/
theorem exists_additivePolyEval_add_mem {G : Type w'} [Group G]
    [MulDistribMulAction (κ ≃ₐ[L] κ) G] {ι : Type w} [Fintype ι] (g : κ → G) (Θ : (ι → κ) → G)
    {B : Set κ} (hB : IsFinFlat (AlgebraicIndependent.matroid L κ) B)
    (hg : ∀ τ ∈ fixingSubgroup (κ ≃ₐ[L] κ) B, ∀ s, τ • g s = g (τ s))
    (hgadd : ∀ s t, g (s + t) = g s * g t)
    (hΘ : ∀ (σ : κ ≃ₐ[L] κ) s, σ • Θ s = Θ fun l => σ (s l))
    (hadd : ∀ s t, Θ (s + t) = Θ s * Θ t) (halg : ∀ s, Θ s = 1 → ∀ l, IsAlgebraic L (s l))
    {χ : ι → κ[X]} (hχ : ∀ l, CoeffsMem B (χ l)) {s : κ} {z : ι → κ} (hsz : g s = Θ z)
    (hs : s ∉ B) : ∃ a b : κ[X], CoeffsMem B a ∧ CoeffsMem B b ∧ b ≠ 0 ∧
      additivePolyEval p a s + additivePolyEval p b (characterEval p χ z) ∈ B := by
  have hG := isHomogeneousAction_algebraicMatroid hinf
  let Φ₁ : Multiplicative (Option ι → κ) →* G := MonoidHom.mk'
    (fun u => g (Multiplicative.toAdd u none)) fun u v =>
      hgadd (Multiplicative.toAdd u none) (Multiplicative.toAdd v none)
  let Φ₂ : Multiplicative (Option ι → κ) →* G := MonoidHom.mk'
    (fun u => Θ fun l => Multiplicative.toAdd u (some l)) fun u v =>
      hadd (fun l => Multiplicative.toAdd u (some l)) (fun l => Multiplicative.toAdd v (some l))
  let f : Multiplicative (Option ι → κ) →* Multiplicative (Option Unit → κ) := MonoidHom.mk'
    (fun u => Multiplicative.ofAdd fun o => o.elim (Multiplicative.toAdd u none) fun _ =>
      characterEval p χ fun l => Multiplicative.toAdd u (some l)) fun u v =>
      Multiplicative.toAdd.injective (funext fun o => by
        cases o with
        | none => rfl
        | some _ => exact characterEval_add_right p χ _ _)
  have hf : ∀ τ ∈ fixingSubgroup (κ ≃ₐ[L] κ) B, ∀ x, f (τ • x) = τ • f x := fun τ hτ x =>
    Multiplicative.toAdd.injective (funext fun o => by
      cases o with
      | none => rfl
      | some _ => exact (map_characterEval_of_coeffsMem p hχ hτ _).symm)
  have hU : ∀ τ ∈ fixingSubgroup (κ ≃ₐ[L] κ) B, ∀ x ∈ Φ₁.eqLocus Φ₂, τ • x ∈ Φ₁.eqLocus Φ₂ :=
    fun τ hτ x hx => by
      change g (Multiplicative.toAdd x none) = Θ fun l => Multiplicative.toAdd x (some l) at hx
      change g (τ (Multiplicative.toAdd x none)) = Θ fun l => τ (Multiplicative.toAdd x (some l))
      rw [← hg τ hτ, ← hΘ, hx]
  set T := identityComponent (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) (Φ₁.eqLocus Φ₂)
  have hT := isConnectedSubgroup_identityComponent hG hasBoundedSupport_pi (Φ₁.eqLocus Φ₂)
  have hdim : dim (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) T ≤ Fintype.card Unit := by
    refine dim_le_card_of_forall_mem_closure hinf hB fun x hx =>
      ⟨fun _ => Multiplicative.toAdd x none, fun o => ?_⟩
    have hxU := identityComponent_le _ hx
    change g (Multiplicative.toAdd x none) = Θ fun l => Multiplicative.toAdd x (some l) at hxU
    have hsub : B ∪ range (fun _ : Unit => Multiplicative.toAdd x none) ⊆
        (AlgebraicIndependent.matroid L κ).closure
          (B ∪ range fun _ : Unit => Multiplicative.toAdd x none) :=
      (AlgebraicIndependent.matroid L κ).subset_closure _ (subset_univ _)
    cases o with
    | none => exact hsub (Or.inr ⟨(), rfl⟩)
    | some l =>
      refine mem_of_smul_eq hinf Θ hΘ hadd halg (z := fun l => Multiplicative.toAdd x (some l))
        (isFinFlat_closure (hB.2.union
        ((AlgebraicIndependent.matroid L κ).isRkFinite_of_finite (finite_range _))))
        (fun τ hτ => ?_) l
      have hfix : τ (Multiplicative.toAdd x none) = Multiplicative.toAdd x none :=
        (mem_fixingSubgroup_iff _).1 hτ _ (hsub (Or.inr ⟨(), rfl⟩))
      rw [← hxU, hg τ (mem_fixingSubgroup_of_subset hτ (subset_union_left.trans hsub)), hfix]
  have hd : dim (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) T < Fintype.card (Option Unit) :=
    hdim.trans_lt (by rw [Fintype.card_option]; exact_mod_cast Nat.lt_succ_self _)
  obtain ⟨χ', hχ'N, hχ'0, hχ'B⟩ := exists_ne_zero_coeffsMem_of_isFlat hB.1 _
    (map_mem_charAnnihilator_image p f hf fun τ hτ x hx =>
      smul_mem_identityComponent hG hasBoundedSupport_pi (hU τ hτ) hx)
    (charAnnihilator_image_ne_bot p hinf hT hB.2 f hf hd)
  have hval : ∀ u, characterEval p χ' (Multiplicative.toAdd (f u)) =
      additivePolyEval p (χ' none) (Multiplicative.toAdd u none) +
        additivePolyEval p (χ' (some ()))
          (characterEval p χ fun l => Multiplicative.toAdd u (some l)) := fun u => by
    rw [characterEval, Fintype.sum_option, Fintype.sum_unique]
    rfl
  let u₀ : Multiplicative (Option ι → κ) := Multiplicative.ofAdd fun o => o.elim s z
  have hu₀ : u₀ ∈ Φ₁.eqLocus Φ₂ := hsz
  have hmem : additivePolyEval p (χ' none) s +
      additivePolyEval p (χ' (some ())) (characterEval p χ z) ∈ B := by
    rw [show additivePolyEval p (χ' none) s + additivePolyEval p (χ' (some ()))
      (characterEval p χ z) = characterEval p χ' (Multiplicative.toAdd (f u₀)) from (hval u₀).symm]
    refine (mem_iff_forall_fixingSubgroup_of_isFlat hB.1).2 fun τ hτ => ?_
    have h0 := hχ'N _ ⟨_, smul_mul_inv_mem_identityComponent hB hU hu₀ hτ, rfl⟩
    beta_reduce at h0
    rw [map_mul, map_inv, hf τ hτ, toAdd_mul, toAdd_inv, characterEval_add_right,
      characterEval_neg_right, ← sub_eq_add_neg, sub_eq_zero] at h0
    rw [map_characterEval_of_coeffsMem p hχ'B hτ]
    exact h0
  refine ⟨χ' none, χ' (some ()), hχ'B none, hχ'B (some ()), fun hb0 => ?_, hmem⟩
  have ha0 : χ' none ≠ 0 := fun ha0 => hχ'0 (funext fun o => by
    cases o with
    | none => exact ha0
    | some _ => exact hb0)
  rw [hb0, additivePolyEval_zero_left, add_zero] at hmem
  exact hs (mem_of_additivePolyEval_mem p hB.1 ha0 (hχ'B none) hmem)

end Relation

end Singularity.Charts.Letter
