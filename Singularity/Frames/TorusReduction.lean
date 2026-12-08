/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Group.Equiv
import Mathlib.Data.Finsupp.Lex
import Mathlib.RingTheory.GradedAlgebra.Basic
import Singularity.Control.GaussChoice
import Singularity.Frames.GradedPair

/-!
# Torus reduction

This file proves Lemma 8.4.4 of Volume 10 (torus reduction). Let `A` be a link frame with torus `T`, let `w` be a point of the link and let `U = Spec B` be a torus stable affine open set containing the centre of `w`, with grading `B = ⨁ B_ℓ`. For `f = Σ f_ℓ` in `B` put `|f|_{w^T} = max_ℓ |f_ℓ|_w`. Then:

1. `w^T` is a multiplicative seminorm on `B` bounded by `1`, and a norm when `w` is valuative;
2. `|J|_{w^T} = |J|_w` for every torus invariant ideal sheaf `J`, and `|π|_{w^T} = e⁻¹`;
3. `w^T` is a point of the link, valuative when `w` is, and it lies in the level fibre `Fib(w)`;
4. for valuative `w`, the extension of `w^T` to `K` is the Gauss norm over the restriction of `w` to `K^T`, with radii `|t_i|_w` for nonzero `t_i ∈ K_{ℓ_i}` and linearly independent weights `ℓ_i`.

The file also proves part 5 of Lemma 11.1.2, which part 4 uses.

## The choices

The torus stable affine open sets of a frame are the sets `U_x` (`LinkFrame.stableOpen`), and the file takes `U = U_x` for the centre `x` of `w`. The grading of `B = Γ(X, U_x)` is `B_ℓ = B ∩ K_ℓ`, through the injective map `B → K` (`LinkFrame.sectionWeight`). The frame says that the image of `B` in `K` is the sum of its intersections with the `K_ℓ`, and that the `K_ℓ` are independent, so `B` is the internal direct sum of the `B_ℓ` (`LinkFrame.isInternal_sectionWeight`), and this gives the decomposition `f = Σ f_ℓ`.

The point `w^T` of `X^beth` is the point given by the seminorm `|·|_{w^T}` on `B` (Proposition 7.1.5(4), `BethPoint.ofSeminorm`). Its centre is the prime `{f | |f|_{w^T} < 1}` of `B`, which can differ from the centre of `w`. A seminorm bounded by `1` on a ring containing `k` is trivial on `k`, so the triviality on `k` asked in part 1 needs no proof.

A valuative point `w` gives a valuation of `K`, the extension of `|·|_w` from the local ring at the centre to its fraction field `K` (`BethPoint.functionFieldValuation`). Part 4 is stated for this valuation of `w^T`, on the elements `Σ_i g_i` of `K` with `g_i ∈ K_{ℓ_i}` for distinct `ℓ_i`. These are the elements `Σ_e c_e t^e` of `K^T[t^{±1}]`, and they determine the valuation on `K`, which is the fraction field of the sections over `U_x`.

## The proof

The seminorm part is algebra on a graded ring `R = ⨁ R_ℓ` with a multiplicative seminorm `v ≤ 1` (`gradedValue`). The bound by `1`, the ultrametric inequality and `v(f) ≤ |f|_{w^T}` hold componentwise. For multiplicativity, fix an injective additive map `o` from the weights to a linearly ordered cancellative monoid; for `ℤ^r` this is the lexicographic order. For nonzero `|f|_{w^T}` and `|g|_{w^T}` let `λ₀` be the largest weight with `|f_{λ₀}| = |f|_{w^T}` and `μ₀` the largest weight with `|g_{μ₀}| = |g|_{w^T}`. In the component `(fg)_{λ₀+μ₀} = Σ_{λ+μ=λ₀+μ₀} f_λ g_μ`, every term other than `f_{λ₀} g_{μ₀}` has `λ > λ₀` or `μ > μ₀`, so it has norm less than `|f|_{w^T} |g|_{w^T}`. The term `f_{λ₀} g_{μ₀}` has norm exactly that, so the component has it too (`gradedValue_mul`).

For part 2, the sections of an invariant ideal sheaf `J` on `U_x` form an ideal of `B` that contains the homogeneous components of its elements (`LinkFrame.decompose_mem_of_isGradedBy`). The norm of `J` at either point is the supremum over the sections of `J` on `U_x` (`seminormIdeal_map_eq`), and the two suprema agree: each `|f|_{w^T}` is some `|f_ℓ|_w` with `f_ℓ` in `J`, and `|f|_w ≤ |f|_{w^T}`. The boundary `π` is invariant (`LinkFrame.boundary_graded`). Part 3 follows from parts 1 and 2, since every stable ideal is invariant.

For part 4, the valuations of `w^T` and `w` agree on homogeneous sections, and so on each `K_ℓ`, because every element of `K_ℓ` is a quotient of homogeneous sections (Lemma 11.1.2(5), `LinkFrame.exists_mul_eq_of_mem_weight`). This gives `|Σ_i g_i|_{w^T} ≤ max_i |g_i|_w`. For the converse, the product `d` of homogeneous denominators of the `g_i` has some weight `ν`, and each `g_i d` is a section of weight `ℓ_i + ν`. These weights are distinct, so the `g_i d` are the homogeneous components of the section `(Σ_i g_i) d`, and `|Σ_i g_i|_{w^T} |d|_w = max_i |g_i|_w |d|_w`. For `t_i ∈ K_{ℓ_i}` with linearly independent `ℓ_i`, distinct exponents `e ∈ ℤ^m` give distinct weights `Σ_i e_i ℓ_i`, and this is the Gauss form.

## Main definitions

* `gradedValue 𝒜 v f`: `max_ℓ v(f_ℓ)` for a graded ring `R = ⨁ 𝒜 ℓ` and a seminorm `v` on `R`.
* `gradedSeminorm`: `gradedValue` as a multiplicative seminorm.
* `LinkFrame.sectionWeight A x ℓ`: the sections of weight `ℓ` on `U_x`.
* `LinkFrame.torusSeminorm A w`: the seminorm `|·|_{w^T}` on the sections over `U_x`, for the centre `x` of `w`.
* `LinkFrame.torusPoint A w`: the point `w^T` of `X^beth`.
* `LinkFrame.torusLink A w`: the point `w^T` of the link `L(A)`.
* `BethPoint.functionFieldValuation w hw`: the valuation of `K` given by a valuative point `w`.

## Main results

* `gradedValue_mul`: Lemma 8.4.4(1), multiplicativity.
* `LinkFrame.isInternal_sectionWeight`: the ring of sections on `U_x` is graded by the `B_ℓ`.
* `LinkFrame.exists_mul_eq_of_mem_weight`: Lemma 11.1.2(5), every `f ∈ K_ℓ` is a quotient `a / b` of homogeneous sections over `U_x`.
* `LinkFrame.torusSeminorm_le_one`, `LinkFrame.eq_zero_of_torusSeminorm_eq_zero`: Lemma 8.4.4(1), the bound by `1` and, for valuative `w`, the norm property.
* `LinkFrame.idealNorm_torusPoint`: Lemma 8.4.4(2), `|J|_{w^T} = |J|_w` for invariant `J`.
* `LinkFrame.isValuative_torusLink`, `LinkFrame.torusLink_mem_levelFibre`: Lemma 8.4.4(3).
* `LinkFrame.torusValuation_of_mem`, `LinkFrame.torusValuation_sum`, `LinkFrame.torusValuation_gauss`: Lemma 8.4.4(4), the valuation of `w^T` on `K` agrees with that of `w` on each `K_ℓ`, is `max_i |g_i|_w` at `Σ_i g_i` with `g_i ∈ K_{ℓ_i}`, and is the Gauss norm `max_e |c_e|_w |t|_w^e` at `Σ_e c_e t^e`.
-/

open AlgebraicGeometry DirectSum

open scoped NNReal

universe u

namespace Singularity

section GradedValue

variable {ι R : Type*} [DecidableEq ι] [AddCommMonoid ι] [CommRing R] (𝒜 : ι → AddSubgroup R)
  [GradedRing 𝒜] (v : MulRingSeminorm R)

/-- The graded value `max_ℓ v(f_ℓ)` of `f`: the maximum of `v` on the homogeneous components of
`f`. -/
noncomputable def gradedValue (f : R) : ℝ :=
  ⨆ i, v (decompose 𝒜 f i : R)

variable {𝒜 v}

theorem le_gradedValue (hv : ∀ f, v f ≤ 1) (f : R) (i : ι) :
    v (decompose 𝒜 f i : R) ≤ gradedValue 𝒜 v f :=
  le_ciSup (f := fun i => v (decompose 𝒜 f i : R)) ⟨1, by rintro _ ⟨j, rfl⟩; exact hv _⟩ i

theorem gradedValue_le {f : R} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, v (decompose 𝒜 f i : R) ≤ c) :
    gradedValue 𝒜 v f ≤ c :=
  Real.iSup_le h hc

theorem gradedValue_nonneg (f : R) : 0 ≤ gradedValue 𝒜 v f :=
  Real.iSup_nonneg fun _ => apply_nonneg v _

theorem gradedValue_le_one (hv : ∀ f, v f ≤ 1) (f : R) : gradedValue 𝒜 v f ≤ 1 :=
  gradedValue_le zero_le_one fun _ => hv _

/-- A weight with a component of positive value is in the support of the decomposition. -/
theorem mem_support_decompose [∀ i (x : 𝒜 i), Decidable (x ≠ 0)] {f : R} {i : ι}
    (h : 0 < v (decompose 𝒜 f i : R)) : i ∈ (decompose 𝒜 f).support :=
  DFinsupp.mem_support_iff.2 fun h0 => by
    rw [h0, ZeroMemClass.coe_zero, map_zero] at h
    exact lt_irrefl _ h

/-- The graded value is the value of some component. -/
theorem exists_gradedValue_eq (hv : ∀ f, v f ≤ 1) (f : R) :
    ∃ i, v (decompose 𝒜 f i : R) = gradedValue 𝒜 v f := by
  classical
  obtain ⟨i, -, hi⟩ := (insert 0 (decompose 𝒜 f).support).exists_max_image
    (fun i => v (decompose 𝒜 f i : R)) (Finset.insert_nonempty _ _)
  refine ⟨i, le_antisymm (le_gradedValue hv f i) (gradedValue_le (apply_nonneg v _) fun j => ?_)⟩
  by_cases hj : j ∈ (decompose 𝒜 f).support
  · exact hi j (Finset.mem_insert_of_mem hj)
  · rw [DFinsupp.notMem_support_iff.1 hj, ZeroMemClass.coe_zero, map_zero]
    exact apply_nonneg v _

/-- If the graded value of `f` is positive, then among the weights of the components of maximal
value there is a largest one for any order `o` on the weights. -/
theorem exists_gradedValue_eq_max (hv : ∀ f, v f ≤ 1) {Λ : Type*} [LinearOrder Λ] (o : ι → Λ)
    {f : R} (hf : 0 < gradedValue 𝒜 v f) :
    ∃ i, v (decompose 𝒜 f i : R) = gradedValue 𝒜 v f ∧
      ∀ j, v (decompose 𝒜 f j : R) = gradedValue 𝒜 v f → o j ≤ o i := by
  classical
  have hsupp : ∀ j, v (decompose 𝒜 f j : R) = gradedValue 𝒜 v f →
      j ∈ (decompose 𝒜 f).support := fun j hj => mem_support_decompose (hj ▸ hf)
  obtain ⟨i, hi⟩ := exists_gradedValue_eq (𝒜 := 𝒜) hv f
  obtain ⟨i₀, hi₀, hmax⟩ := ((decompose 𝒜 f).support.filter fun j =>
    v (decompose 𝒜 f j : R) = gradedValue 𝒜 v f).exists_max_image o
      ⟨i, Finset.mem_filter.2 ⟨hsupp i hi, hi⟩⟩
  exact ⟨i₀, (Finset.mem_filter.1 hi₀).2, fun j hj => hmax j (Finset.mem_filter.2 ⟨hsupp j hj, hj⟩)⟩

/-- The value of a homogeneous element is its graded value. -/
theorem gradedValue_of_mem (hv : ∀ f, v f ≤ 1) {f : R} {i : ι} (hf : f ∈ 𝒜 i) :
    gradedValue 𝒜 v f = v f := by
  refine le_antisymm (gradedValue_le (apply_nonneg v f) fun j => ?_) ?_
  · by_cases hij : i = j
    · rw [← hij, decompose_of_mem_same 𝒜 hf]
    · rw [decompose_of_mem_ne 𝒜 hf hij, map_zero]
      exact apply_nonneg v f
  · have h := le_gradedValue (𝒜 := 𝒜) hv f i
    rwa [decompose_of_mem_same 𝒜 hf] at h

/-- `v(f) ≤ max_ℓ v(f_ℓ)`, since `v` is ultrametric. -/
theorem le_gradedValue_self (hv : ∀ f, v f ≤ 1) (f : R) : v f ≤ gradedValue 𝒜 v f := by
  classical
  conv_lhs => rw [← sum_support_decompose 𝒜 f]
  exact seminorm_sum_le hv _ _ (gradedValue_nonneg f) fun i _ => le_gradedValue hv f i

/-- Lemma 8.4.4(1): the graded value is multiplicative. The order `o` on the weights is used to
pick the largest weights `λ₀` and `μ₀` at which `f` and `g` reach their graded values; the
component of `fg` of weight `λ₀ + μ₀` then has value `|f| |g|`. -/
theorem gradedValue_mul (hv : ∀ f, v f ≤ 1) {Λ : Type*} [AddCommMonoid Λ] [LinearOrder Λ]
    [IsOrderedCancelAddMonoid Λ] (o : ι →+ Λ) (ho : Function.Injective o) (f g : R) :
    gradedValue 𝒜 v (f * g) = gradedValue 𝒜 v f * gradedValue 𝒜 v g := by
  classical
  have hF0 := gradedValue_nonneg (𝒜 := 𝒜) (v := v) f
  have hG0 := gradedValue_nonneg (𝒜 := 𝒜) (v := v) g
  have hcomp : ∀ n, (decompose 𝒜 (f * g) n : R) =
      ∑ ij ∈ (decompose 𝒜 f).support ×ˢ (decompose 𝒜 g).support with ij.1 + ij.2 = n,
        (decompose 𝒜 f ij.1 : R) * decompose 𝒜 g ij.2 := fun n => by
    rw [decompose_mul, coe_mul_apply]
  refine le_antisymm (gradedValue_le (mul_nonneg hF0 hG0) fun n => ?_) ?_
  · rw [hcomp]
    refine seminorm_sum_le hv _ _ (mul_nonneg hF0 hG0) fun ij _ => ?_
    rw [map_mul]
    exact mul_le_mul (le_gradedValue hv f _) (le_gradedValue hv g _) (apply_nonneg v _) hF0
  rcases (mul_nonneg hF0 hG0).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact gradedValue_nonneg _
  have hF := hF0.lt_of_ne fun h => by rw [← h, zero_mul] at hpos; exact lt_irrefl _ hpos
  have hG := hG0.lt_of_ne fun h => by rw [← h, mul_zero] at hpos; exact lt_irrefl _ hpos
  obtain ⟨i₀, hi₀, hmaxi⟩ := exists_gradedValue_eq_max hv o hF
  obtain ⟨j₀, hj₀, hmaxj⟩ := exists_gradedValue_eq_max hv o hG
  -- The component of weight `i₀ + j₀` is a sum over a set `S` of pairs of weights.
  obtain ⟨S, hc, hmem, hSsum⟩ : ∃ S : Finset (ι × ι), (decompose 𝒜 (f * g) (i₀ + j₀) : R) =
      ∑ ij ∈ S, (decompose 𝒜 f ij.1 : R) * decompose 𝒜 g ij.2 ∧ (i₀, j₀) ∈ S ∧
        ∀ ij ∈ S, ij.1 + ij.2 = i₀ + j₀ :=
    ⟨_, hcomp _, Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨mem_support_decompose
      (by rw [hi₀]; exact hF), mem_support_decompose (by rw [hj₀]; exact hG)⟩, rfl⟩,
      fun ij hij => (Finset.mem_filter.1 hij).2⟩
  -- Every term other than the one of `(i₀, j₀)` has value less than `|f| |g|`.
  have hlt : ∀ ij ∈ S.erase (i₀, j₀), v ((decompose 𝒜 f ij.1 : R) * decompose 𝒜 g ij.2) <
      gradedValue 𝒜 v f * gradedValue 𝒜 v g := by
    intro ij hij
    rw [map_mul]
    by_contra hge
    have hi : v (decompose 𝒜 f ij.1 : R) = gradedValue 𝒜 v f := by
      by_contra hne
      exact hge ((mul_le_mul_of_nonneg_left (le_gradedValue hv g ij.2) (apply_nonneg v _)).trans_lt
        (mul_lt_mul_of_pos_right ((le_gradedValue hv f ij.1).lt_of_ne hne) hG))
    have hj : v (decompose 𝒜 g ij.2 : R) = gradedValue 𝒜 v g := by
      by_contra hne
      exact hge ((mul_le_mul_of_nonneg_right (le_gradedValue hv f ij.1) (apply_nonneg v _)).trans_lt
        (mul_lt_mul_of_pos_left ((le_gradedValue hv g ij.2).lt_of_ne hne) hF))
    have hle₁ := hmaxi _ hi
    have hle₂ := hmaxj _ hj
    have hadd : o ij.1 + o ij.2 = o i₀ + o j₀ := by
      rw [← map_add, ← map_add, hSsum ij (Finset.mem_of_mem_erase hij)]
    have h₁ : o ij.1 = o i₀ :=
      hle₁.antisymm (not_lt.1 fun h => (add_lt_add_of_lt_of_le h hle₂).ne hadd)
    have h₂ : o ij.2 = o j₀ := by
      rw [h₁] at hadd
      exact add_left_cancel hadd
    exact Finset.ne_of_mem_erase hij (Prod.ext (ho h₁) (ho h₂))
  have hr := seminorm_sum_lt hv _ _ hpos hlt
  have heq : (decompose 𝒜 f i₀ : R) * decompose 𝒜 g j₀ = (decompose 𝒜 (f * g) (i₀ + j₀) : R) +
      -∑ ij ∈ S.erase (i₀, j₀), (decompose 𝒜 f ij.1 : R) * decompose 𝒜 g ij.2 := by
    rw [hc, ← Finset.add_sum_erase _ _ hmem, add_neg_cancel_right]
  have hle := seminorm_add_le_max v hv (decompose 𝒜 (f * g) (i₀ + j₀) : R)
    (-∑ ij ∈ S.erase (i₀, j₀), (decompose 𝒜 f ij.1 : R) * decompose 𝒜 g ij.2)
  rw [← heq, map_mul, hi₀, hj₀, map_neg_eq_map] at hle
  exact ((le_max_iff.1 hle).resolve_right (not_le.2 hr)).trans (le_gradedValue hv _ _)

/-- The graded value `f ↦ max_ℓ v(f_ℓ)` as a multiplicative seminorm, for an injective additive
map `o` from the weights to a linearly ordered cancellative monoid. -/
noncomputable def gradedSeminorm (hv : ∀ f, v f ≤ 1) {Λ : Type*} [AddCommMonoid Λ] [LinearOrder Λ]
    [IsOrderedCancelAddMonoid Λ] (o : ι →+ Λ) (ho : Function.Injective o) : MulRingSeminorm R where
  toFun := gradedValue 𝒜 v
  map_zero' := by rw [gradedValue_of_mem hv (zero_mem (𝒜 0)), map_zero]
  add_le' f g := gradedValue_le (add_nonneg (gradedValue_nonneg f) (gradedValue_nonneg g)) fun i => by
    rw [decompose_add, DirectSum.add_apply, AddMemClass.coe_add]
    exact (map_add_le_add v _ _).trans (add_le_add (le_gradedValue hv f i) (le_gradedValue hv g i))
  neg' f := by
    simp only [gradedValue, decompose_neg]
    congr 1
    funext i
    exact map_neg_eq_map v (decompose 𝒜 f i : R)
  map_one' := by rw [gradedValue_of_mem hv SetLike.GradedOne.one_mem, map_one]
  map_mul' := gradedValue_mul hv o ho

/-- If the ideal `I` contains the homogeneous components of its elements, then its norm for the
graded seminorm is its norm for `v`. -/
theorem seminormIdeal_gradedSeminorm (hv : ∀ f, v f ≤ 1) {Λ : Type*} [AddCommMonoid Λ]
    [LinearOrder Λ] [IsOrderedCancelAddMonoid Λ] (o : ι →+ Λ) (ho : Function.Injective o)
    {I : Ideal R} (hI : ∀ f ∈ I, ∀ i, (decompose 𝒜 f i : R) ∈ I) :
    seminormIdeal (gradedSeminorm (𝒜 := 𝒜) hv o ho) I = seminormIdeal v I := by
  refine le_antisymm (seminormIdeal_le fun f hf => ?_) (seminormIdeal_le fun f hf => ?_)
  · obtain ⟨i, hi⟩ := exists_gradedValue_eq (𝒜 := 𝒜) hv f
    show gradedValue 𝒜 v f ≤ _
    rw [← hi]
    exact le_seminormIdeal hv (hI f hf i)
  · exact (le_gradedValue_self (𝒜 := 𝒜) hv f).trans
      (le_seminormIdeal (v := gradedSeminorm hv o ho) (gradedValue_le_one (𝒜 := 𝒜) hv) hf)

end GradedValue

namespace BethPoint

section FunctionFieldValuation

variable {X : Scheme.{u}} [IsIntegral X] (w : BethPoint X) (hw : w.IsValuative)

/-- The valuation of the function field `K` given by a valuative point `w`: it is `|a|_w / |s|_w`
at `a / s`, for `a` and `s ≠ 0` in the local ring at the centre. -/
noncomputable def functionFieldValuation : Valuation X.functionField ℝ≥0 :=
  w.stalkValuation.extendToLocalization (S := nonZeroDivisors (X.presheaf.stalk w.centre))
    (show _ ≤ w.stalkValuation.supp.primeCompl from fun s hs h => nonZeroDivisors.ne_zero hs
      (hw s (by rw [← coe_stalkValuation, show w.stalkValuation s = 0 from h, NNReal.coe_zero])))
    X.functionField

theorem functionFieldValuation_algebraMap (a : X.presheaf.stalk w.centre) :
    (w.functionFieldValuation hw (algebraMap _ X.functionField a) : ℝ) = w.seminorm a := by
  rw [functionFieldValuation, Valuation.extendToLocalization_apply_map_apply, coe_stalkValuation]

/-- The valuation of `w` at the image in `K` of a section over an open set containing the centre
is the seminorm of its germ. -/
theorem functionFieldValuation_sectionsToFunctionField {U : X.Opens} {x : X} (hx : x ∈ U)
    (hc : w.centre ∈ U) (a : Γ(X, U)) :
    (w.functionFieldValuation hw (sectionsToFunctionField U x hx a) : ℝ) =
      w.seminorm (X.presheaf.germ U w.centre hc a) := by
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  rw [sectionsToFunctionField_apply, ← sectionsToFunctionField_apply U w.centre hc]
  exact w.functionFieldValuation_algebraMap hw _

end FunctionFieldValuation

variable {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (v : MulRingSeminorm Γ(X, U))
  (hv : ∀ f, v f ≤ 1)

/-- The point `ofSeminorm v` is valuative if `v` is a norm: its seminorm is `v(a) / v(s) = v(a)`
at `a / s`. -/
theorem isValuative_ofSeminorm (h : ∀ f, v f = 0 → f = 0) : (ofSeminorm hU v hv).IsValuative := by
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨_, fromSpec_centrePoint_mem hU v hv⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk (hU.fromSpec (centrePoint v hv)))
      (centreIdeal v hv) :=
    hU.isLocalization_stalk' _ (fromSpec_centrePoint_mem hU v hv)
  show ∀ y : X.presheaf.stalk (hU.fromSpec (centrePoint v hv)), extendAtCentre v hv _ y = 0 → y = 0
  intro y hy
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (centreIdeal v hv).primeCompl y
  have ha : v a = 0 :=
    (extendAtCentre_eq v hv _ (IsLocalization.mk'_spec _ a s)).symm.trans hy
  show IsLocalization.mk' _ a s = 0
  rw [h a ha, IsLocalization.mk'_zero]

end BethPoint

namespace LinkFrame

variable {k : Type u} [Field k] (A : LinkFrame.{u} k)

section Grading

variable (x : A.X)

/-- The map from the sections over the torus stable affine open set `U_x` to the function field. -/
noncomputable abbrev stableSectionsMap : Γ(A.X, A.stableOpen x) →+* A.X.functionField :=
  sectionsToFunctionField (A.stableOpen x : A.X.Opens) x (A.mem_stableOpen x)

theorem stableSectionsMap_injective : Function.Injective (A.stableSectionsMap x) :=
  (IsFractionRing.injective (A.X.presheaf.stalk x) A.X.functionField).comp
    (germ_injective_of_isIntegral A.X x (A.mem_stableOpen x))

/-- The sections of weight `ℓ` over `U_x`: the sections whose image in the function field lies in
`K_ℓ`. -/
noncomputable def sectionWeight (ℓ : Fin A.rank → ℤ) : AddSubgroup Γ(A.X, A.stableOpen x) :=
  (A.weight ℓ).comap (A.stableSectionsMap x).toAddMonoidHom

instance : SetLike.GradedMonoid (A.sectionWeight x) where
  one_mem := by
    show A.stableSectionsMap x 1 ∈ A.weight 0
    rw [map_one]
    exact A.one_mem_weight
  mul_mem := by
    intro i j a b ha hb
    show A.stableSectionsMap x (a * b) ∈ A.weight (i + j)
    rw [map_mul]
    exact A.mul_mem_weight i j _ _ ha hb

/-- The sections over `U_x` are the internal direct sum of the sections of weight `ℓ`: the image of
`B` in `K` is the sum of its intersections with the `K_ℓ`, and the `K_ℓ` are independent. -/
theorem isInternal_sectionWeight : DirectSum.IsInternal (A.sectionWeight x) := by
  classical
  refine ⟨(injective_iff_map_eq_zero _).2 fun s hs => ?_, fun f => ?_⟩
  · rw [coeAddMonoidHom_eq_dfinsuppSum] at hs
    have hsum := congrArg (A.stableSectionsMap x) hs
    rw [DFinsupp.sum, map_sum, map_zero] at hsum
    refine DFinsupp.ext fun i => ?_
    by_cases hi : i ∈ s.support
    · have h := iSupIndep.eq_zero_of_sum_eq_zero A.independent (f := id) (Set.injOn_id _)
        (v := fun i => A.stableSectionsMap x (s i)) (fun i _ => (s i).2) hsum hi
      exact Subtype.ext ((map_eq_zero_iff _ (A.stableSectionsMap_injective x)).1 h)
    · exact DFinsupp.notMem_support_iff.1 hi
  · have hf : A.stableSectionsMap x f ∈ (A.stableSectionsMap x).range.toAddSubgroup := ⟨f, rfl⟩
    rw [A.graded x] at hf
    obtain ⟨s, hs⟩ : ∃ s : ⨁ ℓ, A.sectionWeight x ℓ,
        A.stableSectionsMap x (DirectSum.coeAddMonoidHom _ s) = A.stableSectionsMap x f := by
      refine AddSubgroup.iSup_induction _ hf (C := fun y => ∃ s : ⨁ ℓ, A.sectionWeight x ℓ,
        A.stableSectionsMap x (DirectSum.coeAddMonoidHom _ s) = y) (fun ℓ y hy => ?_) ⟨0, by simp⟩ ?_
      · obtain ⟨ha', ha⟩ := AddSubgroup.mem_inf.1 hy
        obtain ⟨a, rfl⟩ := RingHom.mem_range.1 ha'
        exact ⟨DirectSum.of _ ℓ ⟨a, ha⟩, by rw [coeAddMonoidHom_of]⟩
      · rintro _ _ ⟨s, rfl⟩ ⟨s', rfl⟩
        exact ⟨s + s', by simp only [map_add]⟩
    exact ⟨s, A.stableSectionsMap_injective x hs⟩

noncomputable instance : GradedRing (A.sectionWeight x) where
  __ := (A.isInternal_sectionWeight x).chooseDecomposition

/-- An additive subgroup of the sections over `U_x` whose image in `K` is graded contains the
homogeneous components of its elements. -/
theorem decompose_mem_of_isGradedBy {S : AddSubgroup Γ(A.X, A.stableOpen x)}
    (hS : IsGradedBy A.weight (S.map (A.stableSectionsMap x).toAddMonoidHom))
    {f : Γ(A.X, A.stableOpen x)} (hf : f ∈ S) (ℓ : Fin A.rank → ℤ) :
    (decompose (A.sectionWeight x) f ℓ : Γ(A.X, A.stableOpen x)) ∈ S := by
  have hφ : A.stableSectionsMap x f ∈ S.map (A.stableSectionsMap x).toAddMonoidHom := ⟨f, hf, rfl⟩
  rw [hS] at hφ
  obtain ⟨g, hg, hgS⟩ : ∃ g, A.stableSectionsMap x g = A.stableSectionsMap x f ∧
      ∀ m, (decompose (A.sectionWeight x) g m : Γ(A.X, A.stableOpen x)) ∈ S := by
    refine AddSubgroup.iSup_induction _ hφ (C := fun y => ∃ g, A.stableSectionsMap x g = y ∧
      ∀ m, (decompose (A.sectionWeight x) g m : Γ(A.X, A.stableOpen x)) ∈ S)
      (fun m y hy => ?_) ⟨0, map_zero _, fun m => by simp⟩ ?_
    · obtain ⟨ha', ham⟩ := AddSubgroup.mem_inf.1 hy
      obtain ⟨a, ha, rfl⟩ := AddSubgroup.mem_map.1 ha'
      have ham' : a ∈ A.sectionWeight x m := ham
      refine ⟨a, rfl, fun n => ?_⟩
      by_cases h : m = n
      · rw [← h, decompose_of_mem_same _ ham']
        exact ha
      · rw [decompose_of_mem_ne _ ham' h]
        exact S.zero_mem
    · rintro _ _ ⟨g, rfl, hgS⟩ ⟨g', rfl, hgS'⟩
      refine ⟨g + g', map_add _ _ _, fun m => ?_⟩
      rw [decompose_add, DirectSum.add_apply, AddMemClass.coe_add]
      exact S.add_mem (hgS m) (hgS' m)
  rw [A.stableSectionsMap_injective x hg] at hgS
  exact hgS ℓ

/-- Lemma 11.1.2(5): every `f ∈ K_ℓ` is a quotient `a / b` of sections `a ∈ B_{ℓ+ν}` and `b ∈ B_ν`
over `U_x`, with `b ≠ 0`. Write `f = a / b` with `a, b ∈ B`. The sum of the `K_ℓ` is direct, so
the components of `f b` and of `a` agree weight by weight: `f b_ν = a_{ℓ+ν}` for every `ν`. Take `ν`
with `b_ν ≠ 0`. -/
theorem exists_mul_eq_of_mem_weight {ℓ : Fin A.rank → ℤ} {f : A.X.functionField}
    (hf : f ∈ A.weight ℓ) : ∃ ν, ∃ a ∈ A.sectionWeight x (ℓ + ν), ∃ b ∈ A.sectionWeight x ν,
      b ≠ 0 ∧ f * A.stableSectionsMap x b = A.stableSectionsMap x a := by
  classical
  have : Nonempty (A.stableOpen x : A.X.Opens) := ⟨⟨x, A.mem_stableOpen x⟩⟩
  have : IsFractionRing Γ(A.X, A.stableOpen x) A.X.functionField :=
    functionField_isFractionRing_of_isAffineOpen A.X _ (A.stableOpen x).2
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective Γ(A.X, A.stableOpen x) f
  have heq : f * A.stableSectionsMap x b = A.stableSectionsMap x a := by
    show f * sectionsToFunctionField _ x _ b = sectionsToFunctionField _ x _ a
    rw [sectionsToFunctionField_apply, sectionsToFunctionField_apply, ← hab,
      div_mul_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb)]
  obtain ⟨T, hbT, haT⟩ : ∃ T : Finset (Fin A.rank → ℤ),
      (decompose (A.sectionWeight x) b).support ⊆ T ∧
        ∀ μ ∈ (decompose (A.sectionWeight x) a).support, μ - ℓ ∈ T :=
    ⟨(decompose (A.sectionWeight x) b).support ∪
      (decompose (A.sectionWeight x) a).support.image (· - ℓ), Finset.subset_union_left,
      fun μ hμ => Finset.mem_union_right _ (Finset.mem_image_of_mem (· - ℓ) hμ)⟩
  have hb_sum : ∑ ν ∈ T, (decompose (A.sectionWeight x) b ν : Γ(A.X, A.stableOpen x)) = b :=
    (Finset.sum_subset hbT fun ν _ hν =>
      ZeroMemClass.coe_eq_zero.2 (DFinsupp.notMem_support_iff.1 hν)).symm.trans
      (DirectSum.sum_support_decompose _ b)
  have ha_sum :
      ∑ ν ∈ T, (decompose (A.sectionWeight x) a (ℓ + ν) : Γ(A.X, A.stableOpen x)) = a := by
    refine (Finset.sum_image (s := T) (g := (ℓ + ·)) (f := fun μ =>
      (decompose (A.sectionWeight x) a μ : Γ(A.X, A.stableOpen x)))
      fun _ _ _ _ h => add_left_cancel h).symm.trans ?_
    refine (Finset.sum_subset (fun μ hμ => Finset.mem_image.2 ⟨μ - ℓ, haT μ hμ, by simp⟩)
      fun μ _ hμ => ZeroMemClass.coe_eq_zero.2 (DFinsupp.notMem_support_iff.1 hμ)).symm.trans
      (DirectSum.sum_support_decompose _ a)
  have hsum : ∑ ν ∈ T, (f * A.stableSectionsMap x (decompose (A.sectionWeight x) b ν) -
      A.stableSectionsMap x (decompose (A.sectionWeight x) a (ℓ + ν))) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← map_sum, ← map_sum, hb_sum, ha_sum, heq,
      sub_self]
  obtain ⟨ν, hν⟩ : (decompose (A.sectionWeight x) b).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    refine nonZeroDivisors.ne_zero hb ?_
    rw [← DirectSum.sum_support_decompose (A.sectionWeight x) b, h, Finset.sum_empty]
  refine ⟨ν, _, (decompose (A.sectionWeight x) a (ℓ + ν)).2, _,
    (decompose (A.sectionWeight x) b ν).2,
    fun h => DFinsupp.mem_support_iff.1 hν (Subtype.ext h), sub_eq_zero.1 ?_⟩
  exact iSupIndep.eq_zero_of_sum_eq_zero A.independent (f := (ℓ + ·))
    (fun _ _ _ _ h => add_left_cancel h)
    (v := fun ν => f * A.stableSectionsMap x (decompose (A.sectionWeight x) b ν) -
      A.stableSectionsMap x (decompose (A.sectionWeight x) a (ℓ + ν)))
    (fun ν _ => sub_mem (A.mul_mem_weight _ _ _ _ hf (decompose (A.sectionWeight x) b ν).2)
      (decompose (A.sectionWeight x) a (ℓ + ν)).2) hsum (hbT hν)

end Grading

/-- The lexicographic order on the weights `ℤ^r`, through `Lex (Fin r →₀ ℤ)`. -/
noncomputable def weightLex (r : ℕ) : (Fin r → ℤ) ≃+ Lex (Fin r →₀ ℤ) :=
  (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r)).symm.toAddEquiv.trans (toLexAddEquiv _)

/-- The seminorm `f ↦ |f|_w` on the sections over `U_x`, for the centre `x` of `w`. -/
noncomputable def sectionSeminorm (w : BethPoint A.X) :
    MulRingSeminorm Γ(A.X, A.stableOpen w.centre) :=
  comapSeminorm w.seminorm (A.X.presheaf.germ _ w.centre (A.mem_stableOpen w.centre)).hom

variable {A} in
theorem sectionSeminorm_le_one (w : BethPoint A.X) (f : Γ(A.X, A.stableOpen w.centre)) :
    A.sectionSeminorm w f ≤ 1 :=
  w.le_one _

/-- The seminorm `|f|_{w^T} = max_ℓ |f_ℓ|_w` of Lemma 8.4.4 on the sections over `U_x`, for the
centre `x` of `w`. The weights `ℤ^r` are ordered lexicographically. -/
noncomputable def torusSeminorm (w : BethPoint A.X) :
    MulRingSeminorm Γ(A.X, A.stableOpen w.centre) :=
  gradedSeminorm (𝒜 := A.sectionWeight w.centre) (sectionSeminorm_le_one w)
    (weightLex A.rank).toAddMonoidHom (weightLex A.rank).injective

variable {A}

/-- `|f|_{w^T} = max_ℓ |f_ℓ|_w`. -/
theorem torusSeminorm_apply (w : BethPoint A.X) (f : Γ(A.X, A.stableOpen w.centre)) :
    A.torusSeminorm w f = gradedValue (A.sectionWeight w.centre) (A.sectionSeminorm w) f :=
  rfl

/-- Lemma 8.4.4(1): `w^T` is bounded by `1`. -/
theorem torusSeminorm_le_one (w : BethPoint A.X) (f : Γ(A.X, A.stableOpen w.centre)) :
    A.torusSeminorm w f ≤ 1 := by
  rw [torusSeminorm_apply]
  exact gradedValue_le_one (sectionSeminorm_le_one w) f

/-- `w^T` agrees with `w` on homogeneous sections. -/
theorem torusSeminorm_of_mem (w : BethPoint A.X) {f : Γ(A.X, A.stableOpen w.centre)}
    {ℓ : Fin A.rank → ℤ} (hf : f ∈ A.sectionWeight w.centre ℓ) :
    A.torusSeminorm w f =
      w.seminorm (A.X.presheaf.germ _ w.centre (A.mem_stableOpen w.centre) f) := by
  rw [torusSeminorm_apply]
  exact gradedValue_of_mem (sectionSeminorm_le_one w) hf

/-- Lemma 8.4.4(1): `w^T` is a norm when `w` is valuative. -/
theorem eq_zero_of_torusSeminorm_eq_zero {w : BethPoint A.X} (hw : w.IsValuative)
    {f : Γ(A.X, A.stableOpen w.centre)} (hf : A.torusSeminorm w f = 0) : f = 0 := by
  rw [torusSeminorm_apply] at hf
  have h : w.seminorm (A.X.presheaf.germ _ w.centre (A.mem_stableOpen w.centre) f) = 0 :=
    le_antisymm ((le_gradedValue_self (sectionSeminorm_le_one w) f).trans hf.le) (apply_nonneg _ _)
  exact germ_injective_of_isIntegral A.X w.centre (A.mem_stableOpen w.centre)
    ((hw _ h).trans (map_zero _).symm)

/-- The point `w^T` of `X^beth` of Lemma 8.4.4, given by the seminorm `|·|_{w^T}` on the sections
over `U_x` for the centre `x` of `w` (Proposition 7.1.5(4)). -/
noncomputable def torusPoint (w : BethPoint A.X) : BethPoint A.X :=
  BethPoint.ofSeminorm (A.stableOpen w.centre).2 (A.torusSeminorm w) (torusSeminorm_le_one w)

/-- Lemma 8.4.4(2): `|J|_{w^T} = |J|_w` for every torus invariant ideal sheaf `J`. -/
theorem idealNorm_torusPoint (w : BethPoint A.X) {J : A.X.IdealSheafData} (hJ : A.IsInvariant J) :
    (torusPoint w).idealNorm J = w.idealNorm J := by
  have hc : (torusPoint w).centre ∈ (A.stableOpen w.centre : A.X.Opens) :=
    BethPoint.ofSeminorm_centre_mem _ _ _
  simp only [BethPoint.idealNorm, BethPoint.norm]
  rw [stalkIdeal_eq_map_germ J (A.stableOpen w.centre) hc,
    stalkIdeal_eq_map_germ J (A.stableOpen w.centre) (A.mem_stableOpen w.centre)]
  refine (seminormIdeal_map_eq (torusPoint w).le_one
    (BethPoint.ofSeminorm_germ (A.stableOpen w.centre).2 (A.torusSeminorm w) _ hc) _).trans
    (Eq.trans ?_ (seminormIdeal_map_eq (v := A.sectionSeminorm w) w.le_one (fun _ => rfl) _).symm)
  exact seminormIdeal_gradedSeminorm (𝒜 := A.sectionWeight w.centre) (sectionSeminorm_le_one w)
    (weightLex A.rank).toAddMonoidHom (weightLex A.rank).injective fun f hf ℓ => A.decompose_mem_of_isGradedBy w.centre (hJ w.centre) hf ℓ

/-- Lemma 8.4.4(3): the point `w^T` of the link. Its boundary norm is `|π|_{w^T} = |π|_w = e⁻¹`,
since `π` is invariant. -/
noncomputable def torusLink (w : A.Link) : A.Link where
  toBethPoint := torusPoint w.toBethPoint
  idealNorm_boundary := (idealNorm_torusPoint _ A.boundary_graded).trans w.idealNorm_boundary

/-- Lemma 8.4.4(3): `w^T` is valuative when `w` is. -/
theorem isValuative_torusLink {w : A.Link} (hw : w.IsValuative) : (torusLink w).IsValuative :=
  BethPoint.isValuative_ofSeminorm _ _ _ fun _ => eq_zero_of_torusSeminorm_eq_zero hw

/-- Lemma 8.4.4(3): `w^T` lies in the level fibre of `w`, since every stable ideal is invariant. -/
theorem torusLink_mem_levelFibre (w : A.Link) : torusLink w ∈ A.levelFibre w :=
  fun _ hJ => idealNorm_torusPoint _ hJ.1

section TorusValuation

variable {w : A.Link} (hw : w.IsValuative)

/-- The valuation of `w^T` on `K` at the image of a section over `U_x` is `|·|_{w^T}`. -/
theorem torusValuation_stableSectionsMap (a : Γ(A.X, A.stableOpen w.centre)) :
    ((torusLink w).functionFieldValuation (isValuative_torusLink hw)
      (A.stableSectionsMap w.centre a) : ℝ) = A.torusSeminorm w.toBethPoint a :=
  ((torusLink w).functionFieldValuation_sectionsToFunctionField (isValuative_torusLink hw)
    (A.mem_stableOpen _) (BethPoint.ofSeminorm_centre_mem (A.stableOpen w.centre).2
      (A.torusSeminorm w.toBethPoint) (torusSeminorm_le_one w.toBethPoint)) a).trans
    (BethPoint.ofSeminorm_germ (A.stableOpen w.centre).2 (A.torusSeminorm w.toBethPoint)
      (torusSeminorm_le_one w.toBethPoint) _ a)

/-- `w^T` and `w` have the same valuation at the image of a homogeneous section over `U_x`. -/
theorem torusValuation_stableSectionsMap_of_mem {ℓ : Fin A.rank → ℤ}
    {a : Γ(A.X, A.stableOpen w.centre)} (ha : a ∈ A.sectionWeight w.centre ℓ) :
    (torusLink w).functionFieldValuation (isValuative_torusLink hw)
        (A.stableSectionsMap w.centre a) =
      w.functionFieldValuation hw (A.stableSectionsMap w.centre a) :=
  NNReal.eq ((torusValuation_stableSectionsMap hw a).trans ((torusSeminorm_of_mem _ ha).trans
    (w.functionFieldValuation_sectionsToFunctionField hw (A.mem_stableOpen _) (A.mem_stableOpen _)
      a).symm))

/-- Lemma 8.4.4(4) on `K_ℓ`: the valuations of `w^T` and `w` agree on `K_ℓ`. An element of `K_ℓ`
is a quotient of homogeneous sections over `U_x` (Lemma 11.1.2(5)), and the two valuations agree on
homogeneous sections. -/
theorem torusValuation_of_mem {ℓ : Fin A.rank → ℤ} {f : A.X.functionField}
    (hf : f ∈ A.weight ℓ) :
    (torusLink w).functionFieldValuation (isValuative_torusLink hw) f =
      w.functionFieldValuation hw f := by
  obtain ⟨ν, a, ha, b, hb, hb0, heq⟩ := A.exists_mul_eq_of_mem_weight w.centre hf
  have hb' : w.functionFieldValuation hw (A.stableSectionsMap w.centre b) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero_iff _ (A.stableSectionsMap_injective _)).2 hb0)
  have h1 := congrArg ((torusLink w).functionFieldValuation (isValuative_torusLink hw)) heq
  have h2 := congrArg (w.functionFieldValuation hw) heq
  rw [map_mul, torusValuation_stableSectionsMap_of_mem hw hb,
    torusValuation_stableSectionsMap_of_mem hw ha] at h1
  rw [map_mul] at h2
  exact mul_right_cancel₀ hb' (h1.trans h2.symm)

/-- Lemma 8.4.4(4): for a valuative point `w` of the link and `f = Σ_i g_i` with `g_i ∈ K_{ℓ_i}`
for distinct weights `ℓ_i`, the valuation of `w^T` at `f` is `max_i |g_i|_w`. The bound `≤` holds
because `w^T` agrees with `w` on each `K_{ℓ_i}`. For `≥`, a product `d` of homogeneous
denominators of the `g_i` (Lemma 11.1.2(5)) has weight `ν` and makes each `g_i d` a section of
weight `ℓ_i + ν`, so the components of the section `f d` are the `g_i d`, and
`|f|_{w^T} |d|_w = |f d|_{w^T} = max_i |g_i d|_w`. -/
theorem torusValuation_sum {ι : Type*} {s : Finset ι} {ℓ : ι → Fin A.rank → ℤ}
    (hℓ : Set.InjOn ℓ s) {g : ι → A.X.functionField} (hg : ∀ i ∈ s, g i ∈ A.weight (ℓ i)) :
    (torusLink w).functionFieldValuation (isValuative_torusLink hw) (∑ i ∈ s, g i) =
      s.sup fun i => w.functionFieldValuation hw (g i) := by
  classical
  refine le_antisymm (Valuation.map_sum_le _ fun i hi => ?_) (Finset.sup_le fun i hi => ?_)
  · rw [torusValuation_of_mem hw (hg i hi)]
    exact Finset.le_sup (f := fun i => w.functionFieldValuation hw (g i)) hi
  obtain ⟨ν, d, hd, hd0, c, hc, hgc⟩ : ∃ ν, ∃ d ∈ A.sectionWeight w.centre ν,
      A.stableSectionsMap w.centre d ≠ 0 ∧ ∃ c : ι → Γ(A.X, A.stableOpen w.centre),
        (∀ j ∈ s, c j ∈ A.sectionWeight w.centre (ℓ j + ν)) ∧
          ∀ j ∈ s, g j * A.stableSectionsMap w.centre d = A.stableSectionsMap w.centre (c j) := by
    choose! μ a ha b hb hb0 heq using fun j (hj : j ∈ s) =>
      A.exists_mul_eq_of_mem_weight w.centre (hg j hj)
    refine ⟨∑ j ∈ s, μ j, ∏ j ∈ s, b j, SetLike.prod_mem_graded _ _ _ hb, ?_,
      fun j => a j * ∏ m ∈ s.erase j, b m, fun j hj => ?_, fun j hj => ?_⟩
    · rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun j hj =>
        (map_ne_zero_iff _ (A.stableSectionsMap_injective _)).2 (hb0 j hj)
    · have h := SetLike.mul_mem_graded (ha j hj)
        (SetLike.prod_mem_graded _ _ _ (F := s.erase j) fun m hm =>
          hb m (Finset.mem_of_mem_erase hm))
      rwa [add_assoc, Finset.add_sum_erase s μ hj] at h
    · dsimp only
      rw [← Finset.mul_prod_erase s b hj, map_mul, ← mul_assoc, heq j hj, map_mul]
  have hF : (∑ j ∈ s, g j) * A.stableSectionsMap w.centre d =
      A.stableSectionsMap w.centre (∑ j ∈ s, c j) := by
    rw [Finset.sum_mul, map_sum]
    exact Finset.sum_congr rfl hgc
  have hdec : (decompose (A.sectionWeight w.centre) (∑ j ∈ s, c j) (ℓ i + ν) :
      Γ(A.X, A.stableOpen w.centre)) = c i := by
    rw [← GradedRing.proj_apply, map_sum, Finset.sum_eq_single_of_mem i hi fun j hj hji => by
        rw [GradedRing.proj_apply,
          decompose_of_mem_ne _ (hc j hj) fun h => hji (hℓ hj hi (add_right_cancel h))],
      GradedRing.proj_apply, decompose_of_mem_same _ (hc i hi)]
  have hle := le_gradedValue (𝒜 := A.sectionWeight w.centre) (sectionSeminorm_le_one w.toBethPoint)
    (∑ j ∈ s, c j) (ℓ i + ν)
  rw [hdec] at hle
  refine le_of_mul_le_mul_right (a := w.functionFieldValuation hw (A.stableSectionsMap w.centre d))
    ?_ (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hd0))
  rw [← map_mul, hgc i hi, ← torusValuation_stableSectionsMap_of_mem hw hd, ← map_mul, hF,
    ← NNReal.coe_le_coe, torusValuation_stableSectionsMap hw,
    w.functionFieldValuation_sectionsToFunctionField hw (A.mem_stableOpen _) (A.mem_stableOpen _),
    torusSeminorm_apply]
  exact hle

/-- Lemma 8.4.4(4), the Gauss form: let `t_i ∈ K_{ℓ_i}` for linearly independent weights `ℓ_i`,
for instance nonzero elements for a basis of `M_X`. For `f = Σ_e c_e t^e` with `c_e ∈ K^T` and
`e ∈ ℤ^m`, the valuation of `w^T` at `f` is `max_e |c_e|_w |t|_w^e`. So the extension of `w^T` to
`K` is the Gauss norm over the restriction of `w` to `K^T` with radii `|t_i|_w`. -/
theorem torusValuation_gauss {m : ℕ} {ℓ : Fin m → Fin A.rank → ℤ} (hℓ : LinearIndependent ℤ ℓ)
    {t : Fin m → A.X.functionField} (ht : ∀ i, t i ∈ A.weight (ℓ i)) (s : Finset (Fin m → ℤ))
    {c : (Fin m → ℤ) → A.X.functionField} (hc : ∀ e ∈ s, c e ∈ A.invariantField) :
    (torusLink w).functionFieldValuation (isValuative_torusLink hw)
        (∑ e ∈ s, c e * ∏ i, t i ^ e i) =
      s.sup fun e => w.functionFieldValuation hw (c e) *
        ∏ i, w.functionFieldValuation hw (t i) ^ e i := by
  refine (torusValuation_sum hw (ℓ := fun e => ∑ i, e i • ℓ i)
    (g := fun e => c e * ∏ i, t i ^ e i) (fun e _ e' _ h => ?_) fun e he => ?_).trans ?_
  · have h0 := Fintype.linearIndependent_iff.1 hℓ (fun i => e i - e' i) (by
      simp only [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 h)
    funext i
    have := h0 i
    omega
  · have h := A.mul_mem_weight _ _ _ _ (hc e he) (A.prod_zpow_mem_weight ht e)
    rwa [zero_add] at h
  · simp only [map_mul, map_prod, map_zpow₀]

end TorusValuation

end LinkFrame

end Singularity
