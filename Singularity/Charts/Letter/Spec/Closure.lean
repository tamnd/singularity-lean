/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.OrthonormalLocalization
import Singularity.Flows.Proof.Action.TransportClosure
import Singularity.Flows.Proof.Large.Hahn

/-!
# Extension by continuity of a ratio of evaluations

Part D2a of block B3.4b (the Henselian specialization of a letter) in the proof of Statement C
(issue #1435). Let `φ φ' : A → Ω` be two ring maps from a commutative ring `A` into
`Ω = κ((t^ℝ))` such that `|φ'(a)| ≤ |φ(a)|` for every `a` (`AbsDominates φ φ'`). Then `φ' ∘ φ⁻¹`
is a well defined ring map on the image of `φ` that does not increase absolute values, and it
extends by continuity to the closure of that image. This extension is the evaluation map of a
transport: `φ` is the evaluation at a Gauss point and `φ'` the evaluation at another admissible
point.

## Main results

* `Singularity.Charts.Letter.AbsDominates.closureEval`: the extension, a ring map from the closure
  of the image of `φ` to `Ω`.
* `Singularity.Charts.Letter.AbsDominates.closureEval_apply`: it extends `φ' ∘ φ⁻¹`.
* `Singularity.Charts.Letter.AbsDominates.absVal_closureEval_sub_le`: `|F(y) - φ'(a)| ≤ |y - φ(a)|`.
* `Singularity.Charts.Letter.AbsDominates.closureEval_eq_of_forall_le`: that bound characterizes
  `F(y)`.
* `Singularity.Charts.Letter.AbsDominates.closureEval_closureEval` and `closureEval_refl`: the
  extensions compose, and the extension for `φ' = φ` is the identity.

## The proof

The kernel of `φ` lies in that of `φ'`, so `φ'` factors through the image of `φ`. Main's extension
by continuity on a sequentially complete field (`Singularity.Arc.exists_ringHom_of_le_valuedClosure`)
applies, since `Ω` is spherically complete. The bound `|F(y) - φ'(a)| = |F(y - φ(a))| ≤ |y - φ(a)|`
comes from the bound `|F(z)| ≤ |z|`, and since `y` is a limit of values `φ(a)`, it determines
`F(y)`.

## The choices

The closure is main's `Singularity.Polydisc.valuedClosure` for `absVal`, as a subring
(`Singularity.Arc.valuedClosureSubring`), so `Ω` needs no topology. The extension is chosen once,
and every later fact about it goes through the characterization
`closureEval_eq_of_forall_le`. So a transport can be stated by the bound alone, with no proof of
domination inside a definition.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Singularity.Polydisc

namespace Singularity.Charts.Letter

variable {κ : Type*} [Field κ] {A : Type*} [CommRing A]
  {φ φ' φ'' : A →+* HahnSeries ℝ κ}

/-- The ring map `φ'` is dominated by `φ`: `|φ'(a)| ≤ |φ(a)|` for every `a`. For ring maps this
says that `φ' ∘ φ⁻¹` does not increase absolute values. -/
def AbsDominates (φ φ' : A →+* HahnSeries ℝ κ) : Prop :=
  ∀ a, absVal (φ' a) ≤ absVal (φ a)

namespace AbsDominates

/-- Every ring map dominates itself. -/
theorem refl (φ : A →+* HahnSeries ℝ κ) : AbsDominates φ φ := fun _ => le_rfl

/-- Domination is transitive. -/
theorem trans (hφ : AbsDominates φ φ') (hφ' : AbsDominates φ' φ'') : AbsDominates φ φ'' :=
  fun a => (hφ' a).trans (hφ a)

/-- A dominated map vanishes on the kernel of the dominating one. -/
theorem ker_le (hφ : AbsDominates φ φ') : RingHom.ker φ ≤ RingHom.ker φ' := by
  intro a ha
  rw [RingHom.mem_ker] at ha ⊢
  have h := hφ a
  rw [ha, map_zero] at h
  exact (Valuation.zero_iff _).1 (nonpos_iff_eq_zero.1 h)

/-- The ring map `φ' ∘ φ⁻¹` on the image of `φ`. -/
noncomputable def rangeLift (hφ : AbsDominates φ φ') : φ.range →+* HahnSeries ℝ κ :=
  (Ideal.Quotient.lift (RingHom.ker φ.rangeRestrict) φ' fun a ha => by
      rw [RingHom.ker_rangeRestrict] at ha
      exact (RingHom.mem_ker).1 (hφ.ker_le ha)).comp
    (RingHom.quotientKerEquivOfSurjective φ.rangeRestrict_surjective).symm.toRingHom

theorem rangeLift_rangeRestrict (hφ : AbsDominates φ φ') (a : A) :
    hφ.rangeLift (φ.rangeRestrict a) = φ' a := by
  simp [rangeLift]

theorem absVal_rangeLift_le (hφ : AbsDominates φ φ') (y : φ.range) :
    absVal (hφ.rangeLift y) ≤ absVal (y : HahnSeries ℝ κ) := by
  obtain ⟨a, rfl⟩ := φ.rangeRestrict_surjective y
  rw [hφ.rangeLift_rangeRestrict]
  exact hφ a

/-- **Extension by continuity.** The map `φ' ∘ φ⁻¹` extends to a ring map on the closure of the
image of `φ` that does not increase absolute values. -/
theorem exists_closureEval (hφ : AbsDominates φ φ') :
    ∃ F : Arc.valuedClosureSubring absVal φ.range →+* HahnSeries ℝ κ,
      (∀ y, absVal (F y) ≤ absVal (y : HahnSeries ℝ κ)) ∧
        ∀ y : φ.range, F ⟨y, subset_valuedClosure _ y.2⟩ = hφ.rangeLift y :=
  Arc.exists_ringHom_of_le_valuedClosure
    (Arc.isSequentiallyComplete_of_isSphericallyComplete isSphericallyComplete_absVal)
    hφ.rangeLift hφ.absVal_rangeLift_le (fun _ hy => subset_valuedClosure _ hy) fun y => y.2

/-- The extension of `φ' ∘ φ⁻¹` to the closure of the image of `φ`, chosen once. -/
noncomputable def closureEval (hφ : AbsDominates φ φ') :
    Arc.valuedClosureSubring absVal φ.range →+* HahnSeries ℝ κ :=
  hφ.exists_closureEval.choose

theorem absVal_closureEval_le (hφ : AbsDominates φ φ') (y : Arc.valuedClosureSubring absVal φ.range) :
    absVal (hφ.closureEval y) ≤ absVal (y : HahnSeries ℝ κ) :=
  hφ.exists_closureEval.choose_spec.1 y

/-- The value `φ(a)` lies in the closure of the image of `φ`. -/
theorem apply_mem (φ : A →+* HahnSeries ℝ κ) (a : A) :
    φ a ∈ Arc.valuedClosureSubring absVal φ.range :=
  subset_valuedClosure _ (RingHom.mem_range_self φ a)

/-- The extension sends `φ(a)` to `φ'(a)`. -/
theorem closureEval_apply (hφ : AbsDominates φ φ') (a : A)
    (h : φ a ∈ Arc.valuedClosureSubring absVal φ.range) :
    hφ.closureEval ⟨φ a, h⟩ = φ' a := by
  rw [← hφ.rangeLift_rangeRestrict]
  exact hφ.exists_closureEval.choose_spec.2 (φ.rangeRestrict a)

/-- The extension is `1`-Lipschitz. -/
theorem absVal_closureEval_sub_closureEval_le (hφ : AbsDominates φ φ')
    (y y' : Arc.valuedClosureSubring absVal φ.range) :
    absVal (hφ.closureEval y - hφ.closureEval y') ≤
      absVal ((y : HahnSeries ℝ κ) - (y' : HahnSeries ℝ κ)) := by
  rw [← map_sub]
  exact hφ.absVal_closureEval_le (y - y')

/-- **The approximation bound.** `|F(y) - φ'(a)| ≤ |y - φ(a)|` for every `a`. -/
theorem absVal_closureEval_sub_le (hφ : AbsDominates φ φ')
    (y : Arc.valuedClosureSubring absVal φ.range) (a : A) :
    absVal (hφ.closureEval y - φ' a) ≤ absVal ((y : HahnSeries ℝ κ) - φ a) := by
  rw [← hφ.closureEval_apply a (apply_mem φ a)]
  exact hφ.absVal_closureEval_sub_closureEval_le y ⟨φ a, apply_mem φ a⟩

/-- **The approximation bound characterizes the extension.** If `|z - φ'(a)| ≤ |y - φ(a)|` for
every `a`, then `F(y) = z`. -/
theorem closureEval_eq_of_forall_le (hφ : AbsDominates φ φ')
    (y : Arc.valuedClosureSubring absVal φ.range) {z : HahnSeries ℝ κ}
    (h : ∀ a, absVal (z - φ' a) ≤ absVal ((y : HahnSeries ℝ κ) - φ a)) :
    hφ.closureEval y = z := by
  by_contra hne
  have hpos : 0 < absVal (hφ.closureEval y - z) := by
    rw [pos_iff_ne_zero, Ne, Valuation.zero_iff, sub_eq_zero]
    exact hne
  obtain ⟨_, ⟨a, rfl⟩, hya⟩ := y.2 _ hpos
  have e : hφ.closureEval y - z = (hφ.closureEval y - φ' a) - (z - φ' a) := by ring
  have h1 := (absVal.map_sub _ _).trans_lt
    (max_lt ((hφ.absVal_closureEval_sub_le y a).trans_lt hya) ((h a).trans_lt hya))
  rw [← e] at h1
  exact lt_irrefl _ h1

/-- The value of the extension lies in the closure of the image of `φ'`. -/
theorem closureEval_mem (hφ : AbsDominates φ φ') (y : Arc.valuedClosureSubring absVal φ.range) :
    hφ.closureEval y ∈ Arc.valuedClosureSubring absVal φ'.range := by
  intro ε hε
  obtain ⟨_, ⟨a, rfl⟩, hya⟩ := y.2 ε hε
  exact ⟨φ' a, RingHom.mem_range_self φ' a, (hφ.absVal_closureEval_sub_le y a).trans_lt hya⟩

/-- **The extensions compose.** Extending `φ' ∘ φ⁻¹` and then `φ'' ∘ φ'⁻¹` is extending
`φ'' ∘ φ⁻¹`. -/
theorem closureEval_closureEval (hφ : AbsDominates φ φ') (hφ' : AbsDominates φ' φ'')
    (y : Arc.valuedClosureSubring absVal φ.range) :
    hφ'.closureEval ⟨hφ.closureEval y, hφ.closureEval_mem y⟩ = (hφ.trans hφ').closureEval y :=
  ((hφ.trans hφ').closureEval_eq_of_forall_le y fun a =>
    (hφ'.absVal_closureEval_sub_le _ a).trans (hφ.absVal_closureEval_sub_le y a)).symm

/-- The extension of `φ ∘ φ⁻¹` is the identity of the closure. -/
theorem closureEval_refl (y : Arc.valuedClosureSubring absVal φ.range) :
    (AbsDominates.refl φ).closureEval y = y :=
  (AbsDominates.refl φ).closureEval_eq_of_forall_le y fun _ => le_rfl

end AbsDominates

end Singularity.Charts.Letter
