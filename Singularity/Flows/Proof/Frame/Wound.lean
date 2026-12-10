/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Wound spaces of polynomials

This file starts part G (frames) of the proof of Statement F by a descent through a tower of levels. It sets up the wound spaces of polynomials, the residue condition on the relations of an orthonormal flag frame that the descent tracks.

Let `κ` be a field and `J` a set of polynomials in `m` variables over `κ`. A lower unitriangular matrix `g` over a commutative `κ`-algebra `L` acts on `L[X_0, ..., X_{m-1}]` by the linear substitution `X_a ↦ ∑_l g_{al} X_l`, and stabilizes `J` when it maps the `L`-span of `J` into itself. A polynomial curve of lower unitriangular matrices is a lower unitriangular matrix `γ(t)` over `L[t]`. The space `J` is wound over `L` when every such curve with `γ(0) = 1` that stabilizes `J` is the constant curve `1`, and wound when it is wound over the separable closure of `κ`. This is a form of Tits' wound unipotent groups: the stabilizer of `J` in the lower unitriangular group contains no nonconstant curve through `1`.

The main result is that a wound space spanned by finitely many polynomials admits only constant stabilizing curves (`Singularity.Wound.IsWoundOver.eq_map_C`): every lower unitriangular curve `γ(t)` that stabilizes `J` equals `γ(0)`. Since `J` is finite dimensional, `γ(0)⁻¹` stabilizes `J` too, and `γ(t) γ(0)⁻¹` is a stabilizing curve through `1`.

The other results say that woundness depends only on the `κ`-span of `J`, holds for `m ≤ 1`, descends along injective maps of algebras, so that a wound space is wound over every separable algebraic extension of `κ`, and is invariant under lower unitriangular changes of coordinates over `κ`.

## Main definitions

* `Singularity.Wound.IsLowerUnitriangular`: a lower triangular matrix with ones on the diagonal.
* `Singularity.Wound.linearSubst`: the linear substitution `X_a ↦ ∑_l g_{al} X_l`.
* `Singularity.Wound.spanMap`: the `L`-span of the image of `J` under a ring map `κ → L`.
* `Singularity.Wound.Stabilizes`: the linear substitution of `g` maps this span into itself.
* `Singularity.Wound.IsWoundOver`: every stabilizing lower unitriangular curve over `L[t]` through `1` is `1`.
* `Singularity.Wound.IsWound`: wound over the separable closure of `κ`.

## Main results

* `Singularity.Wound.IsWoundOver.eq_map_C`: stabilizing curves of a finite wound set are constant.
* `Singularity.Wound.IsWoundOver.eq_map_C_of_fg`: the same for a finite dimensional span.
* `Singularity.Wound.Stabilizes.inv_of_finite`: the stabilizer of a finite set over a field is closed under inverses.
* `Singularity.Wound.isWoundOver_congr_span`: woundness depends only on the `κ`-span.
* `Singularity.Wound.isWoundOver_of_le_one`: every set is wound in at most one variable.
* `Singularity.Wound.IsWoundOver.of_injective`: woundness descends along injective maps of algebras.
* `Singularity.Wound.IsWound.isWoundOver`: a wound set is wound over every separable algebraic extension.
* `Singularity.Wound.isWoundOver_image_linearSubst_iff`: invariance under unitriangular changes of coordinates.
-/

open MvPolynomial

namespace Singularity

namespace Wound

variable {m : ℕ}

section Unitriangular

variable {R : Type*} [CommRing R]

/-- A square matrix is lower unitriangular if it is lower triangular with ones on the diagonal. -/
def IsLowerUnitriangular (g : Matrix (Fin m) (Fin m) R) : Prop :=
  g.IsLowerTriangular ∧ ∀ a, g a a = 1

theorem IsLowerUnitriangular.apply_eq_zero {g : Matrix (Fin m) (Fin m) R}
    (hg : IsLowerUnitriangular g) {a l : Fin m} (h : a < l) : g a l = 0 :=
  hg.1 (OrderDual.toDual_lt_toDual.mpr h)

theorem isLowerUnitriangular_one : IsLowerUnitriangular (1 : Matrix (Fin m) (Fin m) R) :=
  ⟨Matrix.blockTriangular_one, fun a => Matrix.one_apply_eq a⟩

/-- The diagonal of a product of lower triangular matrices is the product of the diagonals. -/
theorem mul_apply_self_of_isLowerTriangular {g h : Matrix (Fin m) (Fin m) R}
    (hg : g.IsLowerTriangular) (hh : h.IsLowerTriangular) (a : Fin m) :
    (g * h) a a = g a a * h a a := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hj | hj
    · rw [hh (OrderDual.toDual_lt_toDual.mpr hj), mul_zero]
    · rw [hg (OrderDual.toDual_lt_toDual.mpr hj), zero_mul]
  · simp

theorem IsLowerUnitriangular.mul {g h : Matrix (Fin m) (Fin m) R} (hg : IsLowerUnitriangular g)
    (hh : IsLowerUnitriangular h) : IsLowerUnitriangular (g * h) :=
  ⟨hg.1.mul hh.1, fun a => by rw [mul_apply_self_of_isLowerTriangular hg.1 hh.1, hg.2, hh.2,
    one_mul]⟩

theorem IsLowerUnitriangular.map {S : Type*} [CommRing S] (f : R →+* S)
    {g : Matrix (Fin m) (Fin m) R} (hg : IsLowerUnitriangular g) :
    IsLowerUnitriangular (g.map f) :=
  ⟨fun a l h => by simp [hg.1 h], fun a => by simp [hg.2 a]⟩

theorem IsLowerUnitriangular.det_eq_one {g : Matrix (Fin m) (Fin m) R}
    (hg : IsLowerUnitriangular g) : g.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular g hg.1]
  simp [hg.2]

theorem IsLowerUnitriangular.mul_inv {g : Matrix (Fin m) (Fin m) R}
    (hg : IsLowerUnitriangular g) : g * g⁻¹ = 1 :=
  Matrix.mul_nonsing_inv g (by rw [hg.det_eq_one]; exact isUnit_one)

theorem IsLowerUnitriangular.inv_mul {g : Matrix (Fin m) (Fin m) R}
    (hg : IsLowerUnitriangular g) : g⁻¹ * g = 1 :=
  Matrix.nonsing_inv_mul g (by rw [hg.det_eq_one]; exact isUnit_one)

/-- The inverse of a lower unitriangular matrix is lower unitriangular. -/
theorem IsLowerUnitriangular.inv {g : Matrix (Fin m) (Fin m) R}
    (hg : IsLowerUnitriangular g) : IsLowerUnitriangular g⁻¹ := by
  have : Invertible g := g.invertibleOfIsUnitDet (by rw [hg.det_eq_one]; exact isUnit_one)
  have ht : g⁻¹.IsLowerTriangular := Matrix.blockTriangular_inv_of_blockTriangular hg.1
  refine ⟨ht, fun a => ?_⟩
  have h1 := congrFun (congrFun hg.inv_mul a) a
  rwa [mul_apply_self_of_isLowerTriangular ht hg.1, hg.2, mul_one, Matrix.one_apply_eq] at h1

/-- In at most one variable the only lower unitriangular matrix is `1`. -/
theorem IsLowerUnitriangular.eq_one_of_le_one (hm : m ≤ 1) {g : Matrix (Fin m) (Fin m) R}
    (hg : IsLowerUnitriangular g) : g = 1 := by
  ext a l
  have : a = l := Fin.ext (by omega)
  subst this
  rw [hg.2, Matrix.one_apply_eq]

end Unitriangular

section Subst

variable {R : Type*} [CommRing R]

/-- The linear substitution `X_a ↦ ∑_l g_{al} X_l` of a square matrix `g`. -/
noncomputable def linearSubst (g : Matrix (Fin m) (Fin m) R) :
    MvPolynomial (Fin m) R →ₐ[R] MvPolynomial (Fin m) R :=
  aeval fun a => ∑ l, C (g a l) * X l

@[simp]
theorem linearSubst_X (g : Matrix (Fin m) (Fin m) R) (a : Fin m) :
    linearSubst g (X a) = ∑ l, C (g a l) * X l :=
  aeval_X _ _

@[simp]
theorem linearSubst_C (g : Matrix (Fin m) (Fin m) R) (r : R) : linearSubst g (C r) = C r :=
  aeval_C _ _

theorem linearSubst_one : linearSubst (1 : Matrix (Fin m) (Fin m) R) = AlgHom.id R _ := by
  apply MvPolynomial.algHom_ext
  intro a
  rw [linearSubst_X, Finset.sum_eq_single a]
  · simp
  · intro l _ hl
    rw [Matrix.one_apply_ne' hl, map_zero, zero_mul]
  · simp

/-- Substituting `g * h` is substituting `g` and then `h`. -/
theorem linearSubst_mul (g h : Matrix (Fin m) (Fin m) R) :
    linearSubst (g * h) = (linearSubst h).comp (linearSubst g) := by
  apply MvPolynomial.algHom_ext
  intro a
  simp only [AlgHom.comp_apply, linearSubst_X, map_sum, map_mul, linearSubst_C, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem linearSubst_mul_apply (g h : Matrix (Fin m) (Fin m) R) (G : MvPolynomial (Fin m) R) :
    linearSubst (g * h) G = linearSubst h (linearSubst g G) := by
  rw [linearSubst_mul]
  rfl

theorem IsLowerUnitriangular.linearSubst_inv_apply {g : Matrix (Fin m) (Fin m) R}
    (hg : IsLowerUnitriangular g) (G : MvPolynomial (Fin m) R) :
    linearSubst g⁻¹ (linearSubst g G) = G := by
  rw [← linearSubst_mul_apply, hg.mul_inv, linearSubst_one]
  rfl

theorem IsLowerUnitriangular.linearSubst_apply_inv {g : Matrix (Fin m) (Fin m) R}
    (hg : IsLowerUnitriangular g) (G : MvPolynomial (Fin m) R) :
    linearSubst g (linearSubst g⁻¹ G) = G := by
  rw [← linearSubst_mul_apply, hg.inv_mul, linearSubst_one]
  rfl

/-- The linear substitution commutes with a change of coefficients. -/
theorem map_linearSubst {S : Type*} [CommRing S] (f : R →+* S) (g : Matrix (Fin m) (Fin m) R)
    (G : MvPolynomial (Fin m) R) :
    MvPolynomial.map f (linearSubst g G) = linearSubst (g.map f) (MvPolynomial.map f G) := by
  induction G using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p a hp => simp [hp, map_sum]

end Subst

section Span

variable {κ R S : Type*} [CommRing κ] [CommRing R] [CommRing S]

/-- The `R`-span of the image of `J` under the ring map `φ : κ → R`, applied to coefficients. -/
noncomputable def spanMap (φ : κ →+* R) (J : Set (MvPolynomial (Fin m) κ)) :
    Submodule R (MvPolynomial (Fin m) R) :=
  Submodule.span R (MvPolynomial.map φ '' J)

/-- A change of coefficients maps the span of `J` into the span of the image of `J`. -/
theorem map_mem_span_image (ψ : R →+* S) {J : Set (MvPolynomial (Fin m) R)}
    {G : MvPolynomial (Fin m) R} (hG : G ∈ Submodule.span R J) :
    MvPolynomial.map ψ G ∈ Submodule.span S (MvPolynomial.map ψ '' J) := by
  induction hG using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx =>
    rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ hx

theorem map_mem_spanMap (φ : κ →+* R) (ψ : R →+* S) {J : Set (MvPolynomial (Fin m) κ)}
    {G : MvPolynomial (Fin m) R} (hG : G ∈ spanMap φ J) :
    MvPolynomial.map ψ G ∈ spanMap (ψ.comp φ) J := by
  have := map_mem_span_image ψ hG
  rwa [Set.image_image, show (fun F => MvPolynomial.map ψ (MvPolynomial.map φ F)) =
    MvPolynomial.map (ψ.comp φ) from funext fun F => map_map φ ψ F] at this

/-- The span of the image of `J` depends only on the `κ`-span of `J`. -/
theorem spanMap_span (φ : κ →+* R) (J : Set (MvPolynomial (Fin m) κ)) :
    spanMap φ (Submodule.span κ J : Set (MvPolynomial (Fin m) κ)) = spanMap φ J := by
  apply le_antisymm
  · rw [spanMap, Submodule.span_le]
    rintro _ ⟨F, hF, rfl⟩
    exact map_mem_span_image φ hF
  · exact Submodule.span_mono (Set.image_mono Submodule.subset_span)

theorem spanMap_congr_span (φ : κ →+* R) {J₁ J₂ : Set (MvPolynomial (Fin m) κ)}
    (h : Submodule.span κ J₁ = Submodule.span κ J₂) : spanMap φ J₁ = spanMap φ J₂ := by
  rw [← spanMap_span φ J₁, h, spanMap_span]

/-- The linear substitution of `g` maps the span of the image of `J` into itself. -/
def Stabilizes (φ : κ →+* R) (J : Set (MvPolynomial (Fin m) κ)) (g : Matrix (Fin m) (Fin m) R) :
    Prop :=
  ∀ G ∈ spanMap φ J, linearSubst g G ∈ spanMap φ J

theorem stabilizes_iff {φ : κ →+* R} {J : Set (MvPolynomial (Fin m) κ)}
    {g : Matrix (Fin m) (Fin m) R} :
    Stabilizes φ J g ↔ ∀ F ∈ J, linearSubst g (MvPolynomial.map φ F) ∈ spanMap φ J := by
  refine ⟨fun h F hF => h _ (Submodule.subset_span ⟨F, hF, rfl⟩), fun h G hG => ?_⟩
  have : spanMap φ J ≤ (spanMap φ J).comap (linearSubst g).toLinearMap := by
    rw [spanMap, Submodule.span_le]
    rintro _ ⟨F, hF, rfl⟩
    exact h F hF
  exact this hG

theorem stabilizes_congr_span {φ : κ →+* R} {J₁ J₂ : Set (MvPolynomial (Fin m) κ)}
    (h : Submodule.span κ J₁ = Submodule.span κ J₂) {g : Matrix (Fin m) (Fin m) R} :
    Stabilizes φ J₁ g ↔ Stabilizes φ J₂ g := by
  simp only [Stabilizes, spanMap_congr_span φ h]

theorem stabilizes_one (φ : κ →+* R) (J : Set (MvPolynomial (Fin m) κ)) : Stabilizes φ J 1 := by
  intro G hG
  rwa [linearSubst_one]

theorem Stabilizes.mul {φ : κ →+* R} {J : Set (MvPolynomial (Fin m) κ)}
    {g h : Matrix (Fin m) (Fin m) R} (hg : Stabilizes φ J g) (hh : Stabilizes φ J h) :
    Stabilizes φ J (g * h) := fun G hG => by
  rw [linearSubst_mul_apply]
  exact hh _ (hg G hG)

/-- A change of coefficients preserves stabilization. -/
theorem Stabilizes.map {φ : κ →+* R} {J : Set (MvPolynomial (Fin m) κ)}
    {g : Matrix (Fin m) (Fin m) R} (hg : Stabilizes φ J g) (ψ : R →+* S) :
    Stabilizes (ψ.comp φ) J (g.map ψ) := by
  rw [stabilizes_iff] at hg ⊢
  intro F hF
  have := map_mem_spanMap φ ψ (hg F hF)
  rwa [map_linearSubst, map_map] at this

end Span

section Inverse

variable {κ L : Type*} [CommRing κ] [Field L]

/-- Over a field, the stabilizer of a finite set in the lower unitriangular group is closed under
inverses, since the span of the set is finite dimensional. -/
theorem Stabilizes.inv_of_finite {φ : κ →+* L} {J : Set (MvPolynomial (Fin m) κ)}
    (hJ : J.Finite) {g : Matrix (Fin m) (Fin m) L} (hg : IsLowerUnitriangular g)
    (hs : Stabilizes φ J g) : Stabilizes φ J g⁻¹ := by
  have : FiniteDimensional L (spanMap φ J) :=
    FiniteDimensional.span_of_finite L (hJ.image _)
  let f : spanMap φ J →ₗ[L] spanMap φ J := (linearSubst g).toLinearMap.restrict hs
  have hinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    have h' : linearSubst g (x : MvPolynomial (Fin m) L) = linearSubst g y :=
      congrArg Subtype.val hxy
    have := congrArg (linearSubst g⁻¹) h'
    rwa [hg.linearSubst_inv_apply, hg.linearSubst_inv_apply] at this
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  intro G hG
  obtain ⟨⟨H, hH⟩, hfH⟩ := hsurj ⟨G, hG⟩
  have hGH : linearSubst g H = G := congrArg Subtype.val hfH
  rw [← hGH, hg.linearSubst_inv_apply]
  exact hH

end Inverse

section Wound

variable {κ : Type*} [Field κ]

variable (L : Type*) [CommRing L] [Algebra κ L]

/-- A set `J` of polynomials over `κ` is wound over the `κ`-algebra `L` if every lower unitriangular
matrix `γ(t)` over `L[t]` with `γ(0) = 1` that stabilizes the span of `J` is `1`: the stabilizer of
`J` in the lower unitriangular group over `L` contains no nonconstant polynomial curve through `1`. -/
def IsWoundOver (J : Set (MvPolynomial (Fin m) κ)) : Prop :=
  ∀ γ : Matrix (Fin m) (Fin m) (Polynomial L), IsLowerUnitriangular γ →
    Stabilizes (Polynomial.C.comp (algebraMap κ L)) J γ →
    γ.map Polynomial.constantCoeff = 1 → γ = 1

/-- A set `J` of polynomials over `κ` is wound if it is wound over the separable closure of `κ`. -/
def IsWound (J : Set (MvPolynomial (Fin m) κ)) : Prop :=
  IsWoundOver (SeparableClosure κ) J

variable {L}

/-- Woundness depends only on the `κ`-span. -/
theorem isWoundOver_congr_span {J₁ J₂ : Set (MvPolynomial (Fin m) κ)}
    (h : Submodule.span κ J₁ = Submodule.span κ J₂) : IsWoundOver L J₁ ↔ IsWoundOver L J₂ := by
  simp only [IsWoundOver, stabilizes_congr_span h]

/-- In at most one variable every set is wound. -/
theorem isWoundOver_of_le_one (hm : m ≤ 1) (J : Set (MvPolynomial (Fin m) κ)) :
    IsWoundOver L J :=
  fun _ hγ _ _ => hγ.eq_one_of_le_one hm

/-- Woundness descends along an injective map of `κ`-algebras. -/
theorem IsWoundOver.of_injective {L' : Type*} [CommRing L'] [Algebra κ L']
    {J : Set (MvPolynomial (Fin m) κ)} (hW : IsWoundOver L' J) (f : L →ₐ[κ] L')
    (hf : Function.Injective f) : IsWoundOver L J := by
  intro γ hγ hs h0
  let ψ : Polynomial L →+* Polynomial L' := Polynomial.mapRingHom (f : L →+* L')
  have hψ : ψ.comp (Polynomial.C.comp (algebraMap κ L)) = Polynomial.C.comp (algebraMap κ L') := by
    ext x
    simp [ψ]
  have hs' := hs.map ψ
  rw [hψ] at hs'
  have h0' : (γ.map ψ).map Polynomial.constantCoeff = 1 := by
    rw [Matrix.map_map]
    have : (Polynomial.constantCoeff : Polynomial L' →+* L') ∘ ψ =
        f ∘ (Polynomial.constantCoeff : Polynomial L →+* L) := by
      funext q
      simp [ψ, Polynomial.constantCoeff_apply, Polynomial.coeff_map]
    rw [this, ← Matrix.map_map, h0]
    exact Matrix.map_one _ (map_zero f) (map_one f)
  have h1 := hW _ (hγ.map ψ) hs' h0'
  refine Matrix.ext fun a l => ?_
  have := congrFun (congrFun h1 a) l
  rw [Matrix.map_apply] at this
  apply Polynomial.map_injective (f : L →+* L') hf
  change ψ (γ a l) = ψ ((1 : Matrix (Fin m) (Fin m) (Polynomial L)) a l)
  rw [this]
  by_cases hal : a = l
  · subst hal
    simp
  · simp [Matrix.one_apply_ne hal]

/-- A wound set is wound over every separable algebraic extension of `κ`, in particular over
`κ` itself. -/
theorem IsWound.isWoundOver {J : Set (MvPolynomial (Fin m) κ)} (hW : IsWound J) (L : Type*)
    [Field L] [Algebra κ L] [Algebra.IsSeparable κ L] : IsWoundOver L J :=
  hW.of_injective (IsSepClosed.lift : L →ₐ[κ] SeparableClosure κ) (RingHom.injective _)

theorem IsWound.isWoundOver_self {J : Set (MvPolynomial (Fin m) κ)} (hW : IsWound J) :
    IsWoundOver κ J :=
  hW.isWoundOver κ

end Wound

section Constant

variable {κ : Type*} [Field κ] {L : Type*} [Field L] [Algebra κ L]

/-- **Stabilizing curves of a wound space are constant.** If `J` is a finite set wound over the
field `L`, every lower unitriangular curve `γ(t)` over `L[t]` that stabilizes `J` is the constant
curve `γ(0)`. -/
theorem IsWoundOver.eq_map_C {J : Set (MvPolynomial (Fin m) κ)} (hJ : J.Finite)
    (hW : IsWoundOver L J) {γ : Matrix (Fin m) (Fin m) (Polynomial L)}
    (hγ : IsLowerUnitriangular γ) (hs : Stabilizes (Polynomial.C.comp (algebraMap κ L)) J γ) :
    γ = (γ.map Polynomial.constantCoeff).map Polynomial.C := by
  set g₀ := γ.map Polynomial.constantCoeff with hg₀def
  have hg₀ : IsLowerUnitriangular g₀ := hγ.map _
  have hs₀ : Stabilizes (algebraMap κ L) J g₀ := by
    have := hs.map Polynomial.constantCoeff
    rwa [show Polynomial.constantCoeff.comp (Polynomial.C.comp (algebraMap κ L)) =
      algebraMap κ L from by ext x; simp] at this
  have hsinv : Stabilizes (Polynomial.C.comp (algebraMap κ L)) J (g₀⁻¹.map Polynomial.C) :=
    (Stabilizes.inv_of_finite hJ hg₀ hs₀).map Polynomial.C
  let C' : Matrix (Fin m) (Fin m) L →+* Matrix (Fin m) (Fin m) (Polynomial L) :=
    (Polynomial.C : L →+* Polynomial L).mapMatrix
  let ev : Matrix (Fin m) (Fin m) (Polynomial L) →+* Matrix (Fin m) (Fin m) L :=
    (Polynomial.constantCoeff : Polynomial L →+* L).mapMatrix
  have hevC : ∀ M, ev (C' M) = M := fun M => by
    ext a l
    simp [ev, C']
  have hδ := hW (γ * C' g₀⁻¹) (hγ.mul (hg₀.inv.map _)) (hs.mul hsinv) (by
    change ev (γ * C' g₀⁻¹) = 1
    rw [map_mul, hevC]
    exact hg₀.mul_inv)
  calc γ = γ * C' (g₀⁻¹ * g₀) := by rw [hg₀.inv_mul, map_one, mul_one]
    _ = (γ * C' g₀⁻¹) * C' g₀ := by rw [map_mul, mul_assoc]
    _ = C' g₀ := by rw [hδ, one_mul]

/-- Stabilizing curves of a wound space with a finite dimensional span are constant. -/
theorem IsWoundOver.eq_map_C_of_fg {J : Set (MvPolynomial (Fin m) κ)}
    (hJ : (Submodule.span κ J).FG) (hW : IsWoundOver L J)
    {γ : Matrix (Fin m) (Fin m) (Polynomial L)} (hγ : IsLowerUnitriangular γ)
    (hs : Stabilizes (Polynomial.C.comp (algebraMap κ L)) J γ) :
    γ = (γ.map Polynomial.constantCoeff).map Polynomial.C := by
  obtain ⟨s, hspan⟩ := hJ
  have h : Submodule.span κ (s : Set (MvPolynomial (Fin m) κ)) = Submodule.span κ J := hspan
  exact ((isWoundOver_congr_span h).mpr hW).eq_map_C s.finite_toSet hγ
    ((stabilizes_congr_span h).mpr hs)

end Constant

section Coordinates

variable {κ : Type*} [Field κ] {L : Type*} [CommRing L] [Algebra κ L]

omit [Algebra κ L] in
/-- The span of the image of `J` under a substitution `h` over `κ` is the image of the span. -/
theorem spanMap_image_linearSubst (φ : κ →+* L) (h : Matrix (Fin m) (Fin m) κ)
    (J : Set (MvPolynomial (Fin m) κ)) :
    spanMap φ (linearSubst h '' J) = (spanMap φ J).map (linearSubst (h.map φ)).toLinearMap := by
  rw [spanMap, spanMap, Submodule.map_span, Set.image_image, Set.image_image]
  congr 1
  refine Set.image_congr fun F _ => ?_
  exact map_linearSubst φ h F

/-- A wound set stays wound after a lower unitriangular change of coordinates over `κ`. -/
theorem IsWoundOver.image_linearSubst {J : Set (MvPolynomial (Fin m) κ)} (hW : IsWoundOver L J)
    {h : Matrix (Fin m) (Fin m) κ} (hh : IsLowerUnitriangular h) :
    IsWoundOver L (linearSubst h '' J) := by
  intro γ hγ hs h0
  set φ := Polynomial.C.comp (algebraMap κ L)
  let H := h.map φ
  let H' := h⁻¹.map φ
  have hHH' : H * H' = 1 := by
    rw [← Matrix.map_mul, hh.mul_inv]
    exact Matrix.map_one _ (map_zero φ) (map_one φ)
  have hH'H : H' * H = 1 := by
    rw [← Matrix.map_mul, hh.inv_mul]
    exact Matrix.map_one _ (map_zero φ) (map_one φ)
  have hδs : Stabilizes φ J (H * γ * H') := by
    intro G hG
    have hmem : linearSubst H G ∈ spanMap φ (linearSubst h '' J) := by
      rw [spanMap_image_linearSubst]
      exact Submodule.mem_map_of_mem hG
    have := hs _ hmem
    rw [spanMap_image_linearSubst] at this
    obtain ⟨G', hG', hGG'⟩ := this
    have hGG'' : linearSubst H G' = linearSubst (H * γ) G := by
      rw [linearSubst_mul_apply]
      exact hGG'
    rw [linearSubst_mul_apply, ← hGG'', ← linearSubst_mul_apply, hHH', linearSubst_one]
    exact hG'
  have hδ : IsLowerUnitriangular (H * γ * H') :=
    ((hh.map φ).mul hγ).mul (hh.inv.map φ)
  have hδ0 : (H * γ * H').map Polynomial.constantCoeff = 1 := by
    rw [Matrix.map_mul, Matrix.map_mul, h0, mul_one, ← Matrix.map_mul, hHH']
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have h1 := hW _ hδ hδs hδ0
  calc γ = H' * (H * γ * H') * H := by
        simp only [← mul_assoc, hH'H, one_mul]
        rw [mul_assoc, hH'H, mul_one]
    _ = 1 := by rw [h1, mul_one, hH'H]

/-- Woundness is invariant under lower unitriangular changes of coordinates over `κ`. -/
theorem isWoundOver_image_linearSubst_iff {J : Set (MvPolynomial (Fin m) κ)}
    {h : Matrix (Fin m) (Fin m) κ} (hh : IsLowerUnitriangular h) :
    IsWoundOver L (linearSubst h '' J) ↔ IsWoundOver L J := by
  refine ⟨fun hW => ?_, fun hW => hW.image_linearSubst hh⟩
  have := hW.image_linearSubst hh.inv
  rwa [Set.image_image, Set.image_congr (fun F _ => hh.linearSubst_inv_apply F),
    Set.image_id'] at this

end Coordinates

end Wound

end Singularity
