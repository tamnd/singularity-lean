/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Ascent
import Singularity.Charts.Translation

/-!
# The type criterion for a moved point

Criterion R of the proof of Statement C (Volume 10, Section 21.3, item SC-R of the plan of #1435). Let `F ≤ L = F(x)` be subfields of `Ω`, `Q : L → Ω` a `k`-algebra map fixing `F`, and `g` a ring automorphism of `Ω` with `g(F) ⊆ F` and `g(L) ⊆ L`. Put `z = Q(x)` and `z' = Q(g x)`. Then `|Q(g f)| = |Q(f)|` for all `f ∈ L` if and only if `|p^g(z')| = |p(z)|` for every polynomial `p` over `F`, where `p^g` applies `g` to the coefficients. When `Q` is the push of a Taylor cover with `Q(x) = x + P` and `g x = G(x)`, the point `z'` is `G(x + P)`, so `v_c ∘ g = v_c` says exactly that `G(x + P)` has the valuative type of `x + P` over `F`.

**The proof.** For a polynomial `p` over `F` and a tuple `y` in `L`, the value `p(y)` lies in `L` and `Q(p(y)) = p(Q y)`, since `Q` is a ring map fixing `F` (`Charts.push_eval_of_coeff_mem`). With `f = p(x)` this gives `Q f = p(z)` and `Q(g f) = p^g(z')`, which is the direction from left to right. Conversely every `f ∈ F(x)` is `p(x) / q(x)` with `q(x) ≠ 0` (`Charts.exists_eq_div_of_mem_adjoinTuple`), and `f ↦ Q(g f)` and `Q` are ring maps of the field `L`, so both sides of the claimed equality are quotients of the values at `p` and `q`. The absolute value is multiplicative.

## Main results

* `Charts.absVal_push_comp_iff_sameType`: Criterion R, with the coefficients twisted by `g`.
* `Charts.absVal_push_comp_iff_sameType_of_fixes`: Criterion R when `g` fixes `F` pointwise.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- A polynomial `p` over `F ≤ L` evaluated at a tuple `y` of elements of `L` lies in `L`, and a `k`-algebra map `Q : L → Ω` fixing `F` sends it to `p` evaluated at `Q y`. -/
theorem push_eval_of_coeff_mem {F L : IntermediateField k (HahnSeries ℝ κ)} (hFL : F ≤ L)
    (Q : L →ₐ[k] HahnSeries ℝ κ) (hQ : ∀ f : L, (f : HahnSeries ℝ κ) ∈ F → Q f = f) {ι : Type*}
    [Fintype ι] (p : MvPolynomial ι (HahnSeries ℝ κ)) (hp : ∀ d, p.coeff d ∈ F)
    (y : ι → HahnSeries ℝ κ) (hy : ∀ i, y i ∈ L) :
    MvPolynomial.eval y p ∈ L ∧ Q (ofAmbient L (MvPolynomial.eval y p)) =
      MvPolynomial.eval (fun i => (Q (ofAmbient L (y i)) : HahnSeries ℝ κ)) p := by
  let s : L := ∑ d ∈ p.support, (⟨p.coeff d, hFL (hp d)⟩ : L) * ∏ i, (⟨y i, hy i⟩ : L) ^ d i
  have hs : (s : HahnSeries ℝ κ) = MvPolynomial.eval y p := by
    simp [s, MvPolynomial.eval_eq']
  refine ⟨hs ▸ s.2, ?_⟩
  rw [← hs, ofAmbient_coe, MvPolynomial.eval_eq']
  simp only [s, map_sum, map_mul, map_prod, map_pow]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [hQ _ (hp d)]
  simp only [ofAmbient_of_mem (hy _)]

/-- **SC-R (Criterion R).** Let `F ≤ L = F(x)` be subfields of `Ω`, `Q : L → Ω` a `k`-algebra map fixing `F` (for instance the push `Q_P` of the Taylor cover in `x`, so that `Q(x) = x + P`), and `g` a ring automorphism of `Ω` with `g(F) ⊆ F` and `g(L) ⊆ L`. Put `z = Q(x)` and `z' = Q(g x)` (the point `G(x + P)`). Then `|Q(g f)| = |Q(f)|` for all `f ∈ L` iff `|p^g(z')| = |p(z)|` for every polynomial `p` with coefficients in `F`, where `p^g` applies `g` to the coefficients. -/
theorem absVal_push_comp_iff_sameType {F L : IntermediateField k (HahnSeries ℝ κ)} {e : ℕ}
    {x : Fin e → HahnSeries ℝ κ} (hL : L = adjoinTuple F x)
    (Q : L →ₐ[k] HahnSeries ℝ κ) (hQ : ∀ f : L, (f : HahnSeries ℝ κ) ∈ F → Q f = f)
    (g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) (hgF : ∀ f ∈ F, g f ∈ F) (hgL : ∀ f ∈ L, g f ∈ L) :
    (∀ f : L, absVal (Q (ofAmbient L (g f))) = absVal (Q f)) ↔
      ∀ p : MvPolynomial (Fin e) (HahnSeries ℝ κ), (∀ d, p.coeff d ∈ F) →
        absVal (MvPolynomial.eval (fun i : Fin e => (Q (ofAmbient L (g (x i))) : HahnSeries ℝ κ))
            (p.map (g : HahnSeries ℝ κ →+* HahnSeries ℝ κ))) =
          absVal (MvPolynomial.eval (fun i : Fin e => (Q (ofAmbient L (x i)) : HahnSeries ℝ κ)) p) := by
  subst hL
  have hFL : F ≤ adjoinTuple F x := le_adjoinTuple F x
  have hx : ∀ i, x i ∈ adjoinTuple F x := mem_adjoinTuple F x
  -- `f ↦ g f` as a ring map of `L`.
  let gL : adjoinTuple F x →+* adjoinTuple F x :=
    { toFun := fun f => ⟨g f, hgL _ f.2⟩
      map_one' := Subtype.ext (map_one g)
      map_mul' := fun a b => Subtype.ext (map_mul g _ _)
      map_zero' := Subtype.ext (map_zero g)
      map_add' := fun a b => Subtype.ext (map_add g _ _) }
  have hgL' : ∀ f : adjoinTuple F x, ofAmbient (adjoinTuple F x) (g f) = gL f :=
    fun f => ofAmbient_of_mem _
  -- The values at a polynomial `p` over `F`, at `x` and at `g x`.
  have key : ∀ p : MvPolynomial (Fin e) (HahnSeries ℝ κ), (∀ d, p.coeff d ∈ F) →
      Q (ofAmbient _ (MvPolynomial.eval x p)) =
          MvPolynomial.eval (fun i => (Q (ofAmbient _ (x i)) : HahnSeries ℝ κ)) p ∧
        Q (ofAmbient _ (g (ofAmbient (adjoinTuple F x) (MvPolynomial.eval x p)))) =
          MvPolynomial.eval (fun i => (Q (ofAmbient _ (g (x i))) : HahnSeries ℝ κ))
            (p.map (g : HahnSeries ℝ κ →+* HahnSeries ℝ κ)) := by
    intro p hp
    obtain ⟨hmem, hQp⟩ := push_eval_of_coeff_mem hFL Q hQ p hp x hx
    refine ⟨hQp, ?_⟩
    have hpg : ∀ d, (p.map (g : HahnSeries ℝ κ →+* HahnSeries ℝ κ)).coeff d ∈ F := fun d => by
      rw [MvPolynomial.coeff_map]
      exact hgF _ (hp d)
    have hg : g (MvPolynomial.eval x p) = MvPolynomial.eval (fun i => g (x i))
        (p.map (g : HahnSeries ℝ κ →+* HahnSeries ℝ κ)) := by
      rw [MvPolynomial.eval_map, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom]
      exact MvPolynomial.eval₂_comp_left (g : HahnSeries ℝ κ →+* HahnSeries ℝ κ) _ x p
    rw [ofAmbient_of_mem hmem]
    change Q (ofAmbient _ (g (MvPolynomial.eval x p))) = _
    rw [hg, (push_eval_of_coeff_mem hFL Q hQ _ hpg (fun i => g (x i)) fun i => hgL _ (hx i)).2]
  constructor
  · intro h p hp
    obtain ⟨h1, h2⟩ := key p hp
    rw [← h1, ← h2]
    exact h _
  · intro h f
    obtain ⟨P, R, hR, hf⟩ := exists_eq_div_of_mem_adjoinTuple f.2
    have hcoe : ∀ S : MvPolynomial (Fin e) F,
        MvPolynomial.aeval x S = MvPolynomial.eval x (S.map F.val.toRingHom) := fun S => by
      rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
      rfl
    have hcF : ∀ (S : MvPolynomial (Fin e) F) d, (S.map F.val.toRingHom).coeff d ∈ F :=
      fun S d => by
        rw [MvPolynomial.coeff_map]
        exact (S.coeff d).2
    rw [hcoe, hcoe] at hf
    rw [hcoe] at hR
    set p := P.map F.val.toRingHom
    set r := R.map F.val.toRingHom
    obtain ⟨hp1, hp2⟩ := key p (hcF P)
    obtain ⟨hr1, hr2⟩ := key r (hcF R)
    have hpm := (push_eval_of_coeff_mem hFL Q hQ p (hcF P) x hx).1
    have hrm := (push_eval_of_coeff_mem hFL Q hQ r (hcF R) x hx).1
    have hfq : f = ofAmbient _ (MvPolynomial.eval x p) / ofAmbient _ (MvPolynomial.eval x r) := by
      apply Subtype.ext
      rw [IntermediateField.coe_div, ofAmbient_of_mem hpm, ofAmbient_of_mem hrm]
      exact hf
    rw [hgL'] at hp2 hr2 ⊢
    rw [hfq, map_div₀, map_div₀, map_div₀, map_div₀, map_div₀, hp2, hr2, hp1, hr1, h p (hcF P),
      h r (hcF R)]

/-- **SC-R, ground-fixing form.** If `g` fixes `F` pointwise, `v_c ∘ g = v_c` on `L` iff `z' = G(z)` has the type of `z` over `F`. -/
theorem absVal_push_comp_iff_sameType_of_fixes {F L : IntermediateField k (HahnSeries ℝ κ)}
    {e : ℕ} {x : Fin e → HahnSeries ℝ κ} (hL : L = adjoinTuple F x)
    (Q : L →ₐ[k] HahnSeries ℝ κ) (hQ : ∀ f : L, (f : HahnSeries ℝ κ) ∈ F → Q f = f)
    (g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) (hgF : ∀ f ∈ F, g f = f) (hgL : ∀ f ∈ L, g f ∈ L) :
    (∀ f : L, absVal (Q (ofAmbient L (g f))) = absVal (Q f)) ↔
      ∀ p : MvPolynomial (Fin e) (HahnSeries ℝ κ), (∀ d, p.coeff d ∈ F) →
        absVal (MvPolynomial.eval (fun i : Fin e => (Q (ofAmbient L (g (x i))) : HahnSeries ℝ κ)) p) =
          absVal (MvPolynomial.eval (fun i : Fin e => (Q (ofAmbient L (x i)) : HahnSeries ℝ κ)) p) := by
  rw [absVal_push_comp_iff_sameType hL Q hQ g (fun f hf => (hgF f hf).symm ▸ hf) hgL]
  refine forall_congr' fun p => forall_congr' fun hp => ?_
  have hmap : p.map (g : HahnSeries ℝ κ →+* HahnSeries ℝ κ) = p := by
    refine MvPolynomial.ext _ _ fun d => ?_
    rw [MvPolynomial.coeff_map]
    exact hgF _ (hp d)
  rw [hmap]

end Singularity.Charts
