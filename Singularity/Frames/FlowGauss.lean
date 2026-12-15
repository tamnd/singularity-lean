/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.StableMonomial
import Singularity.Frames.TorusReduction

/-!
# The Gauss point of a point of the link along one flow of the chain

This file starts item PC.8 of the route change for Statement P (issue #1432): P8, charts near the level fibre, at every point of the link. Let `A` be a link frame, `w` a point of its link `L(A)` and `θ_i` a flow of its chain with radius `Λ_i`. For a germ `g` at the centre of `w` put `|g|_(w,i) = sup_m |θ_{i,m}(g)|_w Λ_i^m`. Then:

1. `|·|_(w,i)` is a multiplicative seminorm bounded by `1`, at least `|·|_w`;
2. `|J|_(w,i) = |J|_w` for every stable ideal `J`, so `|π|_(w,i) = e⁻¹`;
3. the point `w_i` of `X^beth` that it defines is a point of the link, and it lies in the level fibre `Fib(w)`.

So every point of the link has a Gauss point along each flow in its level fibre, as it has along the torus (Lemma 8.4.4, `LinkFrame.torusLink`). Clause (R1) of property (R) at `w` depends on `w` only through `Fib(w)`, so these points can replace `w` in the proof of P8.

## The choices

The coefficients `θ_{i,m}(g)` are rational functions. They are measured at `w` through `BethPoint.ratSeminorm`, the extension of `|·|_w` to the quotients `a / b` with `|b|_w > 0`. Condition (C2), `|θ_{i,m}(g)|_w Λ_i^m ≤ 1` (`LinkFrame.flow_bounded`), says that each coefficient is such a quotient and bounds the supremum by `1`. The flow is read along the chain at the centre (`LinkFrame.chainAt`), which is `θ_i` where `θ_i` is read and the constant embedding elsewhere (`LinkFrame.chainAt_bounded`). Off the domain of `θ_i` the Gauss point is `w` itself.

As for the torus (`LinkFrame.torusPoint`), the point `w_i` is built by `BethPoint.ofSeminorm` from the seminorm on the sections over the torus stable affine open set `U_x` of the centre `x` of `w`. Its centre is the prime `{f | |f|_(w,i) < 1}` of these sections, which can differ from `x`.

## The proof

The seminorm axioms hold coefficientwise, because `θ_i` is a ring map and the constant coefficient of `θ_i(g)` is `g`. The supremum is at most `|f|_(w,i) |g|_(w,i)` at `f g`, since the coefficient of `f g` of degree `n` is `∑_{a + b = n} θ_{i,a}(f) θ_{i,b}(g)` and the seminorm is non-archimedean. It is at least that product by the Gauss lemma in bounded form (`seminorm_mul_le_of_sum_antidiagonal`), with bound `1` from (C2).

For a stable ideal `J` and a section `f` of `J`, stability gives `|θ_{i,m}(f)|_w Λ_i^m ≤ |J|_w` for every `m > 0` (`LinkFrame.IsStable.chainAt_bound`), so `|J|_(w,i) ≤ |J|_w`. The constant coefficient gives the other inequality. The norms of `J` at both points are suprema over the sections of `J` on `U_x` (`seminormIdeal_map_eq`), as in Lemma 8.4.4.

## Main definitions

* `LinkFrame.flowRatCoeff w i g m`: the coefficient `θ_{i,m}(g)` as an element of `BethPoint.ratSubring w`.
* `LinkFrame.flowGaussValue w i g`: `sup_m |θ_{i,m}(g)|_w Λ_i^m`.
* `LinkFrame.flowStalkSeminorm w i`, `LinkFrame.flowSeminorm w i`: the seminorm `|·|_(w,i)` on the local ring at the centre of `w` and on the sections over `U_x`.
* `LinkFrame.flowPoint w i`, `LinkFrame.flowGaussLink w i`: the Gauss point `w_i`, as a point of `X^beth` and of the link.

## Main results

* `LinkFrame.flowSeminorm_le_one`, `LinkFrame.sectionSeminorm_le_flowSeminorm`: `|·|_w ≤ |·|_(w,i) ≤ 1`.
* `LinkFrame.idealNorm_flowPoint`: `|J|_(w,i) = |J|_w` for every stable `J`.
* `LinkFrame.flowGaussLink_mem_levelFibre`: the Gauss point along `θ_i` lies in the level fibre of `w`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry PowerSeries

universe u

namespace Singularity

/-- A finite sum has value times `r` at most `C` for a non-archimedean seminorm, if every term does and `0 ≤ C`, `0 ≤ r`. -/
theorem seminorm_sum_mul_le_of_le {R : Type*} [CommRing R] (v : MulRingSeminorm R)
    (hv : ∀ x y, v (x + y) ≤ max (v x) (v y)) {ι : Type*} (s : Finset ι) (f : ι → R) {r C : ℝ}
    (hr : 0 ≤ r) (hC : 0 ≤ C) (h : ∀ x ∈ s, v (f x) * r ≤ C) : v (∑ x ∈ s, f x) * r ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    calc v (f a + ∑ x ∈ s, f x) * r ≤ max (v (f a)) (v (∑ x ∈ s, f x)) * r :=
          mul_le_mul_of_nonneg_right (hv _ _) hr
      _ = max (v (f a) * r) (v (∑ x ∈ s, f x) * r) := max_mul_of_nonneg _ _ hr
      _ ≤ C := max_le (h a (Finset.mem_insert_self a s))
          (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} (w : A.Link) (i : Fin A.chainLength)

/-- The coefficient `θ_{i,m}(g)` of a germ `g` at the centre of `w`, read along the chain at the centre (`LinkFrame.chainAt`), is a quotient `a / b` with `|b|_w > 0`, by (C2) (`LinkFrame.chainAt_bounded`). -/
theorem coeff_flow_mem_ratSubring (g : A.X.presheaf.stalk w.centre) (m : ℕ) :
    coeff m (A.chainAt w.centre i (algebraMap _ A.X.functionField g)) ∈
      w.toBethPoint.ratSubring :=
  ((w.toBethPoint.normLE_iff_ratSeminorm).1 (A.chainAt_bounded i w g m)).1

/-- The coefficient `θ_{i,m}(g)` as an element of `BethPoint.ratSubring w`. -/
noncomputable def flowRatCoeff (g : A.X.presheaf.stalk w.centre) (m : ℕ) : w.toBethPoint.ratSubring :=
  ⟨_, coeff_flow_mem_ratSubring w i g m⟩

theorem flowRatCoeff_add (f g : A.X.presheaf.stalk w.centre) (m : ℕ) :
    flowRatCoeff w i (f + g) m = flowRatCoeff w i f m + flowRatCoeff w i g m :=
  Subtype.ext (by simp [flowRatCoeff])

theorem flowRatCoeff_neg (f : A.X.presheaf.stalk w.centre) (m : ℕ) :
    flowRatCoeff w i (-f) m = -flowRatCoeff w i f m :=
  Subtype.ext (by simp [flowRatCoeff])

theorem flowRatCoeff_zero (m : ℕ) : flowRatCoeff w i 0 m = 0 :=
  Subtype.ext (by simp [flowRatCoeff])

theorem flowRatCoeff_one (m : ℕ) : flowRatCoeff w i 1 m = if m = 0 then 1 else 0 :=
  Subtype.ext (by split_ifs with h <;> simp [flowRatCoeff, coeff_one, h])

/-- The coefficient of degree `n` of `θ_i(f g)` is `∑_{a + b = n} θ_{i,a}(f) θ_{i,b}(g)`. -/
theorem flowRatCoeff_mul (f g : A.X.presheaf.stalk w.centre) (n : ℕ) :
    flowRatCoeff w i (f * g) n =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, flowRatCoeff w i f x.1 * flowRatCoeff w i g x.2 :=
  Subtype.ext (by simp [flowRatCoeff, coeff_mul])

/-- The constant coefficient: `|θ_{i,0}(g)|_w = |g|_w`. -/
theorem ratSeminorm_flowRatCoeff_zero (g : A.X.presheaf.stalk w.centre) :
    w.toBethPoint.ratSeminorm (flowRatCoeff w i g 0) = w.seminorm g := by
  change w.toBethPoint.ratValue _ = _
  rw [w.toBethPoint.ratValue_eq (a := g) (b := 1) (by simp) (by
    simp [flowRatCoeff, coeff_zero_eq_constantCoeff_apply, A.constantCoeff_chainAt])]
  simp

/-- Condition (C2): `|θ_{i,m}(g)|_w Λ_i^m ≤ 1`. -/
theorem ratSeminorm_flowRatCoeff_mul_le_one (g : A.X.presheaf.stalk w.centre) (m : ℕ) :
    w.toBethPoint.ratSeminorm (flowRatCoeff w i g m) * A.radius i ^ m ≤ 1 := by
  obtain ⟨_, hle⟩ := (w.toBethPoint.normLE_iff_ratSeminorm).1 (A.chainAt_bounded i w g m)
  have hΛ := pow_pos (A.radius_pos i) m
  calc _ ≤ 1 / A.radius i ^ m * A.radius i ^ m := mul_le_mul_of_nonneg_right hle hΛ.le
    _ = 1 := by field_simp

/-- Where `θ_i` is not read at the centre of `w`, `|θ_{i,m}(g)|_w Λ_i^m ≤ |g|_w`: the chain read there is the constant embedding, so the only nonzero coefficient is `g` in degree `0`. -/
theorem ratSeminorm_flowRatCoeff_mul_le_of_not_mem (hd : w.centre ∉ A.Dom i)
    (g : A.X.presheaf.stalk w.centre) (m : ℕ) :
    w.toBethPoint.ratSeminorm (flowRatCoeff w i g m) * A.radius i ^ m ≤ w.seminorm g := by
  rcases m.eq_zero_or_pos with rfl | hm
  · rw [ratSeminorm_flowRatCoeff_zero, pow_zero, mul_one]
  have h0 : flowRatCoeff w i g m = 0 := Subtype.ext (by
    change coeff m (A.chainAt w.centre i _) = 0
    rw [chainAt_apply_of_not_inDom fun h => hd (mem_dom_iff.2 h), coeff_C, ite_eq_right hm.ne'])
  rw [h0, map_zero, zero_mul]
  exact apply_nonneg _ _

/-- The Gauss value `sup_m |θ_{i,m}(g)|_w Λ_i^m` of a germ `g` at the centre of `w`. -/
noncomputable def flowGaussValue (g : A.X.presheaf.stalk w.centre) : ℝ :=
  ⨆ m, w.toBethPoint.ratSeminorm (flowRatCoeff w i g m) * A.radius i ^ m

theorem bddAbove_flowGaussValue (g : A.X.presheaf.stalk w.centre) :
    BddAbove (Set.range fun m => w.toBethPoint.ratSeminorm (flowRatCoeff w i g m) * A.radius i ^ m) :=
  ⟨1, by rintro _ ⟨m, rfl⟩; exact ratSeminorm_flowRatCoeff_mul_le_one w i g m⟩

theorem le_flowGaussValue (g : A.X.presheaf.stalk w.centre) (m : ℕ) :
    w.toBethPoint.ratSeminorm (flowRatCoeff w i g m) * A.radius i ^ m ≤ flowGaussValue w i g :=
  le_ciSup (bddAbove_flowGaussValue w i g) m

theorem flowGaussValue_le {g : A.X.presheaf.stalk w.centre} {c : ℝ}
    (h : ∀ m, w.toBethPoint.ratSeminorm (flowRatCoeff w i g m) * A.radius i ^ m ≤ c) :
    flowGaussValue w i g ≤ c :=
  ciSup_le h

theorem flowGaussValue_nonneg (g : A.X.presheaf.stalk w.centre) : 0 ≤ flowGaussValue w i g :=
  (mul_nonneg (apply_nonneg _ _) (pow_nonneg (A.radius_pos i).le 0)).trans
    (le_flowGaussValue w i g 0)

theorem seminorm_le_flowGaussValue (g : A.X.presheaf.stalk w.centre) :
    w.seminorm g ≤ flowGaussValue w i g := by
  simpa [ratSeminorm_flowRatCoeff_zero] using le_flowGaussValue w i g 0

theorem flowGaussValue_mul_le (f g : A.X.presheaf.stalk w.centre) :
    flowGaussValue w i (f * g) ≤ flowGaussValue w i f * flowGaussValue w i g := by
  refine flowGaussValue_le w i fun n => ?_
  rw [flowRatCoeff_mul]
  refine seminorm_sum_mul_le_of_le _ w.toBethPoint.ratSeminorm_add_le_max _ _
    (pow_nonneg (A.radius_pos i).le n)
    (mul_nonneg (flowGaussValue_nonneg w i f) (flowGaussValue_nonneg w i g)) fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [map_mul, ← hx, pow_add]
  calc _ = w.toBethPoint.ratSeminorm (flowRatCoeff w i f x.1) * A.radius i ^ x.1 *
        (w.toBethPoint.ratSeminorm (flowRatCoeff w i g x.2) * A.radius i ^ x.2) := by ring
    _ ≤ _ := mul_le_mul (le_flowGaussValue w i f x.1) (le_flowGaussValue w i g x.2)
        (mul_nonneg (apply_nonneg _ _) (pow_nonneg (A.radius_pos i).le _))
        (flowGaussValue_nonneg w i f)

theorem le_flowGaussValue_mul (f g : A.X.presheaf.stalk w.centre) :
    flowGaussValue w i f * flowGaussValue w i g ≤ flowGaussValue w i (f * g) := by
  have key := seminorm_mul_le_of_sum_antidiagonal w.toBethPoint.ratSeminorm
    w.toBethPoint.ratSeminorm_add_le_max (A.radius_pos i) (flowRatCoeff w i f) (flowRatCoeff w i g)
    (ratSeminorm_flowRatCoeff_mul_le_one w i f) (ratSeminorm_flowRatCoeff_mul_le_one w i g)
    (c := flowGaussValue w i (f * g)) fun n => by
      rw [← flowRatCoeff_mul]
      exact le_flowGaussValue w i (f * g) n
  rw [flowGaussValue, Real.iSup_mul_of_nonneg (flowGaussValue_nonneg w i g)]
  refine ciSup_le fun a => ?_
  rw [flowGaussValue, Real.mul_iSup_of_nonneg
    (mul_nonneg (apply_nonneg _ _) (pow_nonneg (A.radius_pos i).le _))]
  exact ciSup_le fun b => key a b

/-- The seminorm `|·|_(w,i)` on the local ring at the centre of `w`. -/
noncomputable def flowStalkSeminorm : MulRingSeminorm (A.X.presheaf.stalk w.centre) where
  toFun := flowGaussValue w i
  map_zero' := le_antisymm (flowGaussValue_le w i fun m => by simp [flowRatCoeff_zero])
    (flowGaussValue_nonneg w i 0)
  add_le' f g := flowGaussValue_le w i fun m => by
    rw [flowRatCoeff_add]
    calc _ ≤ (w.toBethPoint.ratSeminorm (flowRatCoeff w i f m) +
          w.toBethPoint.ratSeminorm (flowRatCoeff w i g m)) * A.radius i ^ m :=
        mul_le_mul_of_nonneg_right (map_add_le_add _ _ _) (pow_nonneg (A.radius_pos i).le m)
      _ ≤ _ := by
        rw [add_mul]
        exact add_le_add (le_flowGaussValue w i f m) (le_flowGaussValue w i g m)
  neg' f := by simp only [flowGaussValue, flowRatCoeff_neg, map_neg_eq_map]
  map_one' := le_antisymm
    (flowGaussValue_le w i fun m => by
      rw [flowRatCoeff_one]
      split_ifs with h
      · simp [h]
      · simp)
    (by simpa [flowRatCoeff_one] using le_flowGaussValue w i 1 0)
  map_mul' f g := le_antisymm (flowGaussValue_mul_le w i f g) (le_flowGaussValue_mul w i f g)

theorem flowStalkSeminorm_apply (g : A.X.presheaf.stalk w.centre) :
    flowStalkSeminorm w i g = flowGaussValue w i g :=
  rfl

/-- The seminorm `|·|_(w,i)` on the sections over the torus stable affine open set `U_x` of the centre `x` of `w`. -/
noncomputable def flowSeminorm : MulRingSeminorm Γ(A.X, A.stableOpen w.centre) :=
  comapSeminorm (flowStalkSeminorm w i)
    (A.X.presheaf.germ _ w.centre (A.mem_stableOpen w.centre)).hom

theorem flowSeminorm_apply (f : Γ(A.X, A.stableOpen w.centre)) :
    flowSeminorm w i f =
      flowGaussValue w i (A.X.presheaf.germ _ w.centre (A.mem_stableOpen w.centre) f) :=
  rfl

theorem flowSeminorm_le_one (f : Γ(A.X, A.stableOpen w.centre)) : flowSeminorm w i f ≤ 1 :=
  flowGaussValue_le w i fun m => ratSeminorm_flowRatCoeff_mul_le_one w i _ m

/-- `|f|_w ≤ |f|_(w,i)`, by the constant coefficient. -/
theorem sectionSeminorm_le_flowSeminorm (f : Γ(A.X, A.stableOpen w.centre)) :
    A.sectionSeminorm w.toBethPoint f ≤ flowSeminorm w i f :=
  seminorm_le_flowGaussValue w i _

/-- The Gauss point `w_i` of `w` along the flow `θ_i`, as a point of `X^beth` (`BethPoint.ofSeminorm`). -/
noncomputable def flowPoint : BethPoint A.X :=
  BethPoint.ofSeminorm (A.stableOpen w.centre).2 (flowSeminorm w i) (flowSeminorm_le_one w i)

/-- `|J|_(w,i) = |J|_w` for every stable ideal `J`: at most by the stability inequality, at least by the constant coefficient. -/
theorem idealNorm_flowPoint {J : A.X.IdealSheafData} (hJ : A.IsStable J) :
    (flowPoint w i).idealNorm J = w.idealNorm J := by
  have hc : (flowPoint w i).centre ∈ (A.stableOpen w.centre : A.X.Opens) :=
    BethPoint.ofSeminorm_centre_mem _ _ _
  have hx := A.mem_stableOpen w.centre
  have hsec : w.idealNorm J = seminormIdeal (A.sectionSeminorm w.toBethPoint)
      (J.ideal (A.stableOpen w.centre)) := by
    simp only [BethPoint.idealNorm, BethPoint.norm]
    rw [stalkIdeal_eq_map_germ J (A.stableOpen w.centre) hx]
    exact seminormIdeal_map_eq w.le_one (fun _ => rfl) _
  have hpt : (flowPoint w i).idealNorm J = seminormIdeal (flowSeminorm w i)
      (J.ideal (A.stableOpen w.centre)) := by
    simp only [BethPoint.idealNorm, BethPoint.norm]
    rw [stalkIdeal_eq_map_germ J (A.stableOpen w.centre) hc]
    exact seminormIdeal_map_eq (flowPoint w i).le_one
      (BethPoint.ofSeminorm_germ (A.stableOpen w.centre).2 (flowSeminorm w i) _ hc) _
  rw [hpt]
  refine le_antisymm (seminormIdeal_le fun f hf => ?_) ?_
  · have hg : A.X.presheaf.germ _ w.centre hx f ∈ stalkIdeal J w.centre := by
      rw [stalkIdeal_eq_map_germ J (A.stableOpen w.centre) hx]
      exact Ideal.mem_map_of_mem _ hf
    refine flowGaussValue_le w i fun m => ?_
    rcases m.eq_zero_or_pos with rfl | hm
    · rw [ratSeminorm_flowRatCoeff_zero, pow_zero, mul_one]
      exact w.toBethPoint.seminorm_le_idealNorm hg
    obtain ⟨_, hle⟩ := (w.toBethPoint.normLE_iff_ratSeminorm).1 (hJ.chainAt_bound i w hg hm)
    have hΛ := pow_pos (A.radius_pos i) m
    calc _ ≤ w.idealNorm J / A.radius i ^ m * A.radius i ^ m :=
          mul_le_mul_of_nonneg_right hle hΛ.le
      _ = w.idealNorm J := by field_simp
  · rw [hsec]
    exact seminormIdeal_le fun f hf => (sectionSeminorm_le_flowSeminorm w i f).trans
      (le_seminormIdeal (flowSeminorm_le_one w i) hf)

/-- The Gauss point `w_i` of `w` along the flow `θ_i`, as a point of the link: `|π|_(w,i) = |π|_w = e⁻¹`, since `π` is stable. -/
noncomputable def flowGaussLink : A.Link where
  toBethPoint := flowPoint w i
  idealNorm_boundary := (idealNorm_flowPoint w i A.isStable_boundary).trans w.idealNorm_boundary

theorem flowGaussLink_toBethPoint : (flowGaussLink w i).toBethPoint = flowPoint w i :=
  rfl

/-- The Gauss point along `θ_i` lies in the level fibre `Fib(w)`. -/
theorem flowGaussLink_mem_levelFibre : flowGaussLink w i ∈ A.levelFibre w :=
  fun _ hJ => idealNorm_flowPoint w i hJ

end LinkFrame

end Singularity
