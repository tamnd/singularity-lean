/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.AffineScheme
import Singularity.Link.Analytification

/-!
# Proposition 7.1.3(4): the topology of `(Spec A)^an`

Proposition 7.1.3(4) of Volume 10: the topology of `X^an` for `X = Spec A` is the topology of
pointwise convergence, the coarsest topology for which `w ↦ |f|_w` is continuous for every
`f ∈ A`. In Lean: the topology of `AnPoint (Spec R)` is induced by the map sending `w` to the
function `f ↦ |f|_w` in `ℝ^R`.

The proof is the one of the book. Every `w ↦ |f|_w` with `f` global is continuous for the topology of
`X^an`. Conversely `D(h)^an = {w : |h|_w ≠ 0}`, the open sets `D(h)` form a basis of `Spec A`, and
on `D(h)` a section is `a / h^n`, so `|f|_w = |a|_w / |h|_w^n` there.

## Main results

* `Singularity.AnPoint.topology_eq_induced`: Proposition 7.1.3(4).
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Singularity

namespace AnPoint

/-- Evaluation at a point commutes with restriction of sections. -/
theorem evaluation_map_apply (X : Scheme.{u}) {U V : X.Opens} (i : U ⟶ V) (x : X) (hx : x ∈ U)
    (s : Γ(X, V)) :
    (X.evaluation U x hx).hom ((X.presheaf.map i.op).hom s) = (X.evaluation V x (i.le hx)).hom s := by
  simp only [← Scheme.germ_residue, CommRingCat.hom_comp, RingHom.comp_apply]
  congr 1
  exact X.presheaf.germ_res_apply i x hx s

variable (R : CommRingCat.{u})

attribute [local instance] specIsPrime

theorem toSeminorm_apply' (w : AnPoint (Spec R)) (f : R) :
    w.toSeminorm R f = w.absValue (specResidue R w.point f) := rfl

theorem mem_basicOpen_iff (w : AnPoint (Spec R)) (h : R) :
    w.point ∈ PrimeSpectrum.basicOpen h ↔ w.toSeminorm R h ≠ 0 := by
  change h ∉ w.point.asIdeal ↔ _
  rw [toSeminorm_apply', Ne, AbsoluteValue.eq_zero, specResidue_eq_zero_iff]

set_option backward.isDefEq.respectTransparency.types false in
/-- On `D(h)`, a section `s` is `a / h^n`: `|s|_w |h|_w^n = |a|_w` for all `w` over `D(h)`. -/
theorem exists_value_mul_pow_eq {U : (Spec R).Opens} (s : Γ(Spec R, U)) {h : R}
    (hle : PrimeSpectrum.basicOpen h ≤ U) :
    ∃ (n : ℕ) (a : R), ∀ (w : AnPoint (Spec R)) (hw : w.point ∈ PrimeSpectrum.basicOpen h),
      w.absValue (((Spec R).evaluation U w.point (hle hw)).hom s) * w.toSeminorm R h ^ n =
        w.toSeminorm R a := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (S := Γ(Spec R, PrimeSpectrum.basicOpen h)) h
    (((Spec R).presheaf.map (homOfLE hle).op).hom s)
  refine ⟨n, a, fun w hw => ?_⟩
  have key := congrArg ((Spec R).evaluation (PrimeSpectrum.basicOpen h) w.point hw).hom ha
  have hr : ∀ b : R, ((Spec R).evaluation (PrimeSpectrum.basicOpen h) w.point hw).hom
      (algebraMap R Γ(Spec R, PrimeSpectrum.basicOpen h) b) = specResidue R w.point b := by
    intro b
    rw [specResidue_apply]
    exact evaluation_map_apply (Spec R) (homOfLE le_top) w.point hw ((Scheme.ΓSpecIso R).inv.hom b)
  rw [map_mul, map_pow, hr, hr] at key
  rw [toSeminorm_apply', toSeminorm_apply', ← AbsoluteValue.map_pow, ← AbsoluteValue.map_mul,
    ← key]
  exact congrArg (fun z => w.absValue (z * specResidue R w.point h ^ n))
    (evaluation_map_apply (Spec R) (homOfLE hle) w.point hw s).symm

/-- **Proposition 7.1.3(4)** of Volume 10: the topology of `(Spec R)^an` is the topology of
pointwise convergence, induced by the map sending `w` to `f ↦ |f|_w`. -/
theorem topology_eq_induced :
    (inferInstance : TopologicalSpace (AnPoint (Spec R))) =
      TopologicalSpace.induced (fun w (f : R) => w.toSeminorm R f) inferInstance := by
  apply le_antisymm
  · rw [← continuous_iff_le_induced]
    refine continuous_pi fun f => continuous_def.2 fun V hV => ?_
    apply TopologicalSpace.isOpen_generateFrom_of_mem
    refine Or.inr ⟨⊤, (Scheme.ΓSpecIso R).inv.hom f, V, hV, ?_⟩
    ext w
    change w.toSeminorm R f ∈ V ↔ ∃ h : w.point ∈ (⊤ : (Spec R).Opens), _
    rw [toSeminorm_apply', specResidue_apply]
    exact ⟨fun hw => ⟨trivial, hw⟩, fun ⟨_, hw⟩ => hw⟩
  refine le_generateFrom fun S hS => ?_
  rw [@isOpen_iff_forall_mem_open]
  rcases hS with ⟨U, rfl⟩ | ⟨U, s, V, hV, rfl⟩
  · intro w hw
    obtain ⟨_, ⟨h, rfl⟩, hwh, hle⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hw U.2
    refine ⟨(fun w (f : R) => w.toSeminorm R f) ⁻¹' {g | g h ≠ 0}, fun w' hw' => ?_,
      isOpen_induced (isOpen_ne_fun (continuous_apply h) continuous_const), ?_⟩
    · exact hle ((mem_basicOpen_iff R w' h).2 hw')
    · exact (mem_basicOpen_iff R w h).1 hwh
  · rintro w ⟨hw, hwV⟩
    obtain ⟨_, ⟨h, rfl⟩, hwh, hle⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hw U.2
    obtain ⟨n, a, hna⟩ := exists_value_mul_pow_eq R s (h := h) hle
    have hval : ∀ (w' : AnPoint (Spec R)) (hw' : w'.point ∈ PrimeSpectrum.basicOpen h),
        w'.absValue (((Spec R).evaluation U w'.point (hle hw')).hom s) =
          w'.toSeminorm R a / w'.toSeminorm R h ^ n := fun w' hw' =>
      eq_div_of_mul_eq (pow_ne_zero n ((mem_basicOpen_iff R w' h).1 hw')) (hna w' hw')
    refine ⟨(fun w (f : R) => w.toSeminorm R f) ⁻¹'
      ({g | g h ≠ 0} ∩ (fun g : R → ℝ => g a / g h ^ n) ⁻¹' V), fun w' hw' => ?_,
      isOpen_induced ?_, ?_⟩
    · have hw'h := (mem_basicOpen_iff R w' h).2 hw'.1
      exact ⟨hle hw'h, by rw [hval w' hw'h]; exact hw'.2⟩
    · exact ((continuous_apply a).continuousOn.div ((continuous_apply h).pow n).continuousOn
        fun g hg => pow_ne_zero n hg).isOpen_inter_preimage
          (isOpen_ne_fun (continuous_apply h) continuous_const) hV
    · refine ⟨(mem_basicOpen_iff R w h).1 hwh, ?_⟩
      change w.toSeminorm R a / w.toSeminorm R h ^ n ∈ V
      rw [← hval w hwh]
      exact hwV

end AnPoint

end Singularity
