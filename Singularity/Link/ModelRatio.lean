/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeRestrict
import Singularity.Frames.NonValuativePatching
import Singularity.Scheme.NormalizedBlowupIso
import Singularity.Scheme.Reduction

/-!
# Germs on a model as ratios of germs on the base

Let `f : Y ⟶ X` be an isomorphism over an open set `U`, with `Y` integral, and let `v` be a point of `Y^beth` whose restriction `w = v ∘ f` has its kernel point `ξ_w` in `U`. Then every germ `g` at the centre `y` of `v` is a ratio `ι(a)/ι(b)` of germs at `x = f(y)`, with `ι = f^# : 𝒪_{X,x} → 𝒪_{Y,y}` and `|b|_w ≠ 0` (`BethPoint.exists_mul_stalkMap_eq`). The point `v` need not be valuative.

## The proof

The kernel point `ξ_v` of `v` specializes to `y`, and `f(ξ_v) = ξ_w` (`BethPoint.LiesOver.map_kernelPoint`), which lies in `U`. So `f^#` is an isomorphism `𝒪_{X,ξ_w} → 𝒪_{Y,ξ_v}`. Take an affine open set `V` around `x`. Then `𝒪_{X,ξ_w}` is the localization of `Γ(X, V)` at the prime of `ξ_w`, so the image of `g` in `𝒪_{Y,ξ_v}` is `ι(a)/ι(b)` with `a, b ∈ Γ(X, V)` and `ξ_w` in the basic open set of `b`, which says `|b|_w ≠ 0` (`BethPoint.kernelPoint_mem_basicOpen_iff`). The germ `g ι(b) - ι(a)` at `y` vanishes at `ξ_v`. Since `Y` is integral, it is zero.

For a normalized blowup `f` along `I`, the map is an isomorphism off the support of `I` (`IsNormalizedBlowup.isIso_restrict_supportCompl`), which gives `BethPoint.exists_mul_stalkMap_eq_of_isNormalizedBlowup`.

## Example

Let `k = F_p`, `X = A^3` with coordinates `x, y, z`, and let `f` be the blowup of `J = (x, z)`. Let `w` be centred at the origin, the monomial norm of `h(x, 0, z)` with `|x| = |z| = e^-1`, so the kernel of `w` is `(y)` and `ξ_w` is off `V(J)`. Let `v` be the point over `w` on the chart with coordinates `x, z' = z/x, y`. Then `z' = z/x` with `b = x`, and `1/(z' - 1) = x/(z - x)` with `b = z - x`, and `|x|_w = |z - x|_w = e^-1`.
-/

open AlgebraicGeometry CategoryTheory Topology

universe u

namespace Singularity

namespace BethPoint

variable {X Y : Scheme.{u}}

/-- The kernel point of `w` specializes to the centre: every affine open set around the centre contains it. -/
theorem kernelPoint_specializes (w : BethPoint X) : w.kernelPoint ⤳ w.centre := by
  refine specializes_iff_forall_open.2 fun O hO hcO => ?_
  obtain ⟨_, ⟨V, hV, rfl⟩, hcV, hle⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hcO hO
  exact hle (w.kernelPoint_mem hV hcV)

/-- Let `f : Y ⟶ X` be an isomorphism over `U` with `Y` integral, and let the kernel point of `v ∘ f` lie in `U`. Then every germ `g` at the centre of `v` satisfies `g ι(b) = ι(a)` for germs `a, b` at `f(centre)` with `|b|_{v ∘ f} ≠ 0`, where `ι = f^#`. -/
theorem exists_mul_stalkMap_eq [IsIntegral Y] (f : Y ⟶ X) {U : X.Opens} [IsIso (f ∣_ U)]
    (v : BethPoint Y) (hξ : (v.comap f).kernelPoint ∈ U) (g : Y.presheaf.stalk v.centre) :
    ∃ a b : X.presheaf.stalk (f v.centre), (v.comap f).seminorm b ≠ 0 ∧
      g * (f.stalkMap v.centre).hom b = (f.stalkMap v.centre).hom a := by
  set w := v.comap f
  have hfξ : f v.kernelPoint = w.kernelPoint := (liesOver_comap f v).map_kernelPoint
  have hsp := v.kernelPoint_specializes
  obtain ⟨V, hxV⟩ := exists_affineOpens_mem (f v.centre)
  have hV : IsAffineOpen (V : X.Opens) := V.2
  have hξV : f v.kernelPoint ∈ (V : X.Opens) := hfξ ▸ w.kernelPoint_mem hV hxV
  have := Reduction.isIso_stalkMap_of_isIso_restrict f U v.kernelPoint (hfξ ▸ hξ)
  let _ : Algebra Γ(X, V) (X.presheaf.stalk (f v.kernelPoint)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨f v.kernelPoint, hξV⟩
  have := hV.isLocalization_stalk ⟨f v.kernelPoint, hξV⟩
  -- The image of `g` at `ξ_v`, pulled back to `𝒪_{X, f ξ_v}`, as a fraction `a₀ / b₀`.
  obtain ⟨t, ht⟩ : ∃ t, f.stalkMap v.kernelPoint t = Y.presheaf.stalkSpecializes hsp g :=
    ⟨_, IsIso.inv_hom_id_apply (f.stalkMap v.kernelPoint) _⟩
  obtain ⟨⟨a₀, b₀, hb₀⟩, he⟩ := IsLocalization.mk'_surjective
    (hV.primeIdealOf ⟨f v.kernelPoint, hξV⟩).asIdeal.primeCompl t
  have hspec : t * X.presheaf.germ V _ hξV b₀ = X.presheaf.germ V _ hξV a₀ := by
    rw [← he]
    exact IsLocalization.mk'_spec (X.presheaf.stalk (f v.kernelPoint)) a₀ ⟨b₀, hb₀⟩
  refine ⟨X.presheaf.germ V _ hxV a₀, X.presheaf.germ V _ hxV b₀, ?_, ?_⟩
  · have hP : hV.fromSpec (hV.primeIdealOf ⟨f v.kernelPoint, hξV⟩) = f v.kernelPoint :=
      hV.fromSpec_primeIdealOf _
    change w.seminorm (X.presheaf.germ V w.centre hxV b₀) ≠ 0
    rw [← w.kernelPoint_mem_basicOpen_iff hV hxV, ← hfξ, ← hP]
    have hm : hV.primeIdealOf ⟨f v.kernelPoint, hξV⟩ ∈ hV.fromSpec ⁻¹ᵁ X.basicOpen b₀ := by
      rw [hV.fromSpec_preimage_basicOpen]
      exact hb₀
    exact hm
  -- The difference vanishes at `ξ_v`, hence at the centre since `Y` is integral.
  rw [← sub_eq_zero]
  obtain ⟨W, hyW, s, hs⟩ := Y.presheaf.exists_germ_eq
    (g * (f.stalkMap v.centre).hom (X.presheaf.germ V _ hxV b₀) -
      (f.stalkMap v.centre).hom (X.presheaf.germ V _ hxV a₀))
  rw [← hs]
  suffices h : Y.presheaf.germ W _ (hsp.mem_open W.isOpen hyW) s = 0 by
    have hs0 : s = 0 := germ_injective_of_isIntegral Y (U := W) v.kernelPoint
      (hsp.mem_open W.isOpen hyW) (by rw [h, map_zero])
    rw [hs0, map_zero]
  rw [← TopCat.Presheaf.germ_stalkSpecializes_apply Y.presheaf hyW hsp, hs, map_sub, map_mul]
  erw [← Scheme.Hom.stalkSpecializes_stalkMap_apply, ← Scheme.Hom.stalkSpecializes_stalkMap_apply,
    TopCat.Presheaf.germ_stalkSpecializes_apply, TopCat.Presheaf.germ_stalkSpecializes_apply,
    ← ht, ← map_mul, ← map_sub, hspec, sub_self, map_zero]

/-- `BethPoint.exists_mul_stalkMap_eq` for a normalized blowup `f` along `I` of an integral locally Noetherian scheme with integrally closed local rings, when the kernel point of `v ∘ f` is off the support of `I`. -/
theorem exists_mul_stalkMap_eq_of_isNormalizedBlowup [IsLocallyNoetherian X] [IsIntegral X]
    [IsIntegral Y] (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {f : Y ⟶ X}
    {I : X.IdealSheafData} (hf : IsNormalizedBlowup f I) (v : BethPoint Y)
    (hξ : (v.comap f).kernelPoint ∉ (I.support : Set X)) (g : Y.presheaf.stalk v.centre) :
    ∃ a b : X.presheaf.stalk (f v.centre), (v.comap f).seminorm b ≠ 0 ∧
      g * (f.stalkMap v.centre).hom b = (f.stalkMap v.centre).hom a :=
  have := hf.isIso_restrict_supportCompl hX
  exists_mul_stalkMap_eq f (U := supportCompl I) v hξ g

end BethPoint

end Singularity
