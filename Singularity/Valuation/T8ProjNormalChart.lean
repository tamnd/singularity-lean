/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8ProjectiveModels

/-!
# A projective normal model is a projective closure

Target T8, milestone S16, issue #686, step B5 of the plan for the projective bridge, part 1. A projective normal model `X` of `K/k` is the normalization of the projective closure of `Spec k[T]` (`T8RemovalModel.IsProjectiveNormal k X T`). This file shows that `X` is also the projective closure of `Spec k[T'']` for one more finite set `T''`, with no normalization. So `X` has the same local rings as `projModel k T''`. This is the algebraic part of the claim of the plan that the scheme of a projective normal model is projective over `k`.

## Main results

* `exists_pow_mul_isIntegral`: if `x` is integral over `R[1/w]`, then `w ^ e x` is integral over `R` for some `e`.
* `isAffineModel_normalizationChart_projectiveChart`: the normalization `N_t` of the chart `k[x/t : x ∈ T]` is an affine model. This is the finiteness of the normalization.
* `exists_finset_projectiveChart_eq`: there are a finite set `T''` with `1 ∈ T''` and an exponent `d` such that `k[z/t^d : z ∈ T''] = N_t` for each `t ∈ T` with `t ≠ 0`.
* `exists_projModel_hasLocalRingsIn`: `projModel k T''` is a model with the same local rings as `X`.
* `exists_projModel_of_hasLocalRingsIn`: a model `U` with its local rings in `X` has its local rings in `projModel k T''`.

## The choices

The charts of the projective closure of `Spec k[T]` are `P_t = k[x/t : x ∈ T]`, and the charts of `X` have the same local rings as the normalizations `N_t` of the charts `P_t`. The fraction field of `P_t` can be smaller than `K`: for `T = {1, x²}` in `k(x)`, it is `k(x²)`. But the second clause of `IsProjectiveNormal` at the trivial valuation puts a chart of `X` in the fraction field of `N_t`. So `N_t` has the fraction field `K`, and a finite set `A ⊆ N_t` with `P_t[A]` of fraction field `K` exists. Then `N_t` is the normalization of the affine model `P_t[A]`, and the theorem of E. Noether makes it finitely generated, with generators `G_t`.

For `g ∈ G_t` and `t' ∈ T`, the element `g` is integral over `P_t ⊆ P_{t'}[t/t']`. So `(t/t')^e g ∈ N_{t'}` for some `e`. Let `d` be larger than all these exponents, and let `T''` be the set of the elements `u^d` for `u ∈ T` and `g t^d` for `t ∈ T` with `t ≠ 0` and `g ∈ G_t`. Then `k[z/t^d : z ∈ T''] = N_t`. The other charts `k[z/(g t^d) : z ∈ T'']` of `projModel k T''` are open sets of these, so they have the same local rings.

The plan states that `X` is `projModel` of some `T''`. The sets are not equal, because `projModel k T''` has more charts than `X`. The file proves the form that the scheme part needs: the two models have the same local rings (`HasLocalRingsIn` in both directions).

## References

* The handbook, Volume 9, Definition 12.6.1 and Theorem 12.7.13, Step 5.
* [Har77] R. Hartshorne, *Algebraic geometry*, Exercise II.5.14 (the projective normalization) and Exercise II.5.13 (the `d`-uple embedding).
* [AM69] M. F. Atiyah and I. G. Macdonald, *Introduction to commutative algebra*, Proposition 5.12 (integral closure and localization).
-/

universe u

namespace Singularity.T8ProjNormalChart

open T8Statements T8Models T8Join T8Reductions T8FundamentalRoute T8Completion T8Compactness
  T8RemovalModel T8ProjectiveModels

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-! ### Localization at the powers of one element -/

/-- The elements `x` of `K` with `w ^ e x ∈ R` for some `e`. If `w ∈ R` is not zero, this is the localization `R[1/w]`. -/
def awaySubalgebra (R : Subalgebra k K) {w : K} (hw : w ∈ R) : Subalgebra k K where
  carrier := {x | ∃ e : ℕ, w ^ e * x ∈ R}
  mul_mem' := by
    rintro x y ⟨e, he⟩ ⟨f, hf⟩
    refine ⟨e + f, ?_⟩
    rw [show w ^ (e + f) * (x * y) = (w ^ e * x) * (w ^ f * y) by ring]
    exact mul_mem he hf
  one_mem' := ⟨0, by rw [pow_zero, one_mul]; exact R.one_mem⟩
  add_mem' := by
    rintro x y ⟨e, he⟩ ⟨f, hf⟩
    refine ⟨e + f, ?_⟩
    rw [show w ^ (e + f) * (x + y) = w ^ f * (w ^ e * x) + w ^ e * (w ^ f * y) by ring]
    exact add_mem (mul_mem (pow_mem hw f) he) (mul_mem (pow_mem hw e) hf)
  zero_mem' := ⟨0, by rw [mul_zero]; exact R.zero_mem⟩
  algebraMap_mem' c := ⟨0, by rw [pow_zero, one_mul]; exact R.algebraMap_mem c⟩

theorem mem_awaySubalgebra {R : Subalgebra k K} {w : K} (hw : w ∈ R) {x : K} :
    x ∈ awaySubalgebra R hw ↔ ∃ e : ℕ, w ^ e * x ∈ R :=
  Iff.rfl

theorem le_awaySubalgebra {R : Subalgebra k K} {w : K} (hw : w ∈ R) : R ≤ awaySubalgebra R hw :=
  fun x hx => ⟨0, by rwa [pow_zero, one_mul]⟩

/-- Let `w ∈ R` be nonzero. If `x` is integral over `R[1/w]`, then `w ^ e x` is integral over `R` for some `e`. -/
theorem exists_pow_mul_isIntegral {R : Subalgebra k K} {w : K} (hw : w ∈ R) (hw0 : w ≠ 0)
    {x : K} (hx : IsIntegral (awaySubalgebra R hw) x) : ∃ e : ℕ, IsIntegral R (w ^ e * x) := by
  set L := awaySubalgebra R hw
  let j : R →+* L := (R.val : R →+* K).codRestrict L fun a => le_awaySubalgebra hw a.2
  let _ : Algebra R L := j.toAlgebra
  have _ : IsScalarTower R L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hloc : IsLocalization (Submonoid.powers (⟨w, hw⟩ : R)) L := by
    refine (isLocalization_iff _ L).mpr ⟨fun y => ?_, fun z => ?_, fun {a b} hab => ⟨1, ?_⟩⟩
    · obtain ⟨y, n, rfl⟩ := y
      have hinv : w⁻¹ ∈ L := ⟨1, by rw [pow_one, mul_inv_cancel₀ hw0]; exact R.one_mem⟩
      have hu : IsUnit (algebraMap R L ⟨w, hw⟩) :=
        isUnit_iff_exists_inv.mpr ⟨⟨w⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hw0)⟩
      show IsUnit (algebraMap R L (⟨w, hw⟩ ^ n))
      rw [map_pow]
      exact hu.pow n
    · obtain ⟨e, he⟩ := z.2
      refine ⟨(⟨w ^ e * z, he⟩, ⟨⟨w, hw⟩ ^ e, e, rfl⟩), Subtype.ext ?_⟩
      show (z : K) * ((⟨w, hw⟩ ^ e : R) : K) = w ^ e * z
      rw [SubmonoidClass.coe_pow, mul_comm]
    · have hab' : (a : K) = b := congrArg (fun t : L => (t : K)) hab
      rw [Subtype.ext hab']
  obtain ⟨⟨m, n, rfl⟩, hm⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (Submonoid.powers (⟨w, hw⟩ : R))
      (Rₘ := L) x hx
  refine ⟨n, ?_⟩
  rw [Submonoid.smul_def, Algebra.smul_def, map_pow] at hm
  exact hm

/-- Let `t` and `t'` be nonzero elements of `T`, and let `g` be in the normalization `N_{t'}` of `k[x/t' : x ∈ T]`. Then `(t'/t)^e g` is in the normalization `N_t` of `k[x/t : x ∈ T]` for some `e`. The chart `k[x/t' : x ∈ T]` lies in the localization of `k[x/t : x ∈ T]` at `t'/t`. -/
theorem exists_pow_mul_mem_normalizationChart {T : Finset K} {t t' : K} (ht' : t' ∈ T)
    (ht0 : t ≠ 0) (ht0' : t' ≠ 0) {g : K}
    (hg : g ∈ normalizationChart (projectiveChart k T t')) :
    ∃ e : ℕ, (t' / t) ^ e * g ∈ normalizationChart (projectiveChart k T t) := by
  have hw : t' / t ∈ projectiveChart k T t := div_mem_projectiveChart ht' t
  have hle : projectiveChart k T t' ≤ awaySubalgebra (projectiveChart k T t) hw := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨1, ?_⟩
    show (t' / t) ^ 1 * (x / t') ∈ projectiveChart k T t
    rw [pow_one, div_mul_div_comm, mul_comm t' x, mul_div_mul_right x t ht0']
    exact div_mem_projectiveChart hx t
  let φ : projectiveChart k T t' →+* awaySubalgebra (projectiveChart k T t) hw :=
    (Subalgebra.inclusion hle : _ →ₐ[k] _)
  have hint : IsIntegral (awaySubalgebra (projectiveChart k T t) hw) (RingHom.id K g) :=
    IsIntegral.map_of_comp_eq φ (RingHom.id K) (by ext; rfl) (mem_normalizationChart.mp hg)
  rw [RingHom.id_apply] at hint
  obtain ⟨e, he⟩ := exists_pow_mul_isIntegral hw (div_ne_zero ht0' ht0) hint
  exact ⟨e, mem_normalizationChart.mpr he⟩

/-! ### The normalization of a chart is finitely generated -/

/-- Let `A` have the fraction field `K`, and let `A` lie in the field that `S` generates. Then `k[S]` has the fraction field `K`. -/
theorem isFractionRing_adjoin_of_le {S : Set K} {A : Subalgebra k K} (hA : IsFractionRing A K)
    (hAS : A ≤ (IntermediateField.adjoin k S).toSubalgebra) :
    IsFractionRing (Algebra.adjoin k S) K := by
  have : IsFractionRing A K := hA
  refine IsFractionRing.of_field _ K fun z => ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) z
  have ha : (a : K) ∈ IntermediateField.adjoin k S := hAS a.2
  have hb : (b : K) ∈ IntermediateField.adjoin k S := hAS b.2
  obtain ⟨r, hr, s, hs, hrs⟩ := IntermediateField.mem_adjoin_iff_div.mp (div_mem ha hb)
  exact ⟨⟨r, hr⟩, ⟨s, hs⟩, hrs⟩

/-- Let `D` be finitely generated, and let `D` lie in the fraction field of `N`, that is, in the local ring of `N` at the trivial valuation. Then `D` lies in the field that a finite subset `A` of `N` generates. -/
theorem exists_finset_of_subset_centerLocalRing_top {D N : Subalgebra k K} (hD : D.FG)
    (h : (D : Set K) ⊆ centerLocalRing ⊤ N) :
    ∃ A : Finset K, (A : Set K) ⊆ N ∧
      D ≤ (IntermediateField.adjoin k (A : Set K)).toSubalgebra := by
  classical
  obtain ⟨s, rfl⟩ := hD
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨∅, by simp, Algebra.adjoin_le ?_⟩
    simp
  | insert d s _ ih =>
    obtain ⟨A, hAN, hA⟩ := ih fun x hx =>
      h (Algebra.adjoin_mono (Finset.coe_subset.mpr (Finset.subset_insert d s)) hx)
    have hd : d ∈ Algebra.adjoin k ((insert d s : Finset K) : Set K) :=
      Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_self d s))
    obtain ⟨a, ha, b, hb, -, -, hdab⟩ := h hd
    set A' : Finset K := insert a (insert b A)
    have haA' : a ∈ IntermediateField.adjoin k (A' : Set K) :=
      IntermediateField.subset_adjoin k _ (Finset.mem_coe.mpr (Finset.mem_insert_self a _))
    have hbA' : b ∈ IntermediateField.adjoin k (A' : Set K) :=
      IntermediateField.subset_adjoin k _ (Finset.mem_coe.mpr
        (Finset.mem_insert_of_mem (Finset.mem_insert_self b A)))
    have hAA' : IntermediateField.adjoin k (A : Set K) ≤ IntermediateField.adjoin k (A' : Set K) :=
      IntermediateField.adjoin.mono k _ _ fun y hy => Finset.mem_coe.mpr
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_coe.mp hy)))
    refine ⟨A', fun x hx => ?_, Algebra.adjoin_le fun x hx => ?_⟩
    · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx
      · exact ha
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hb
      · exact hAN (Finset.mem_coe.mpr hx)
    · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx
      · rw [hdab]
        exact (div_mem haA' hbA' : a / b ∈ IntermediateField.adjoin k (A' : Set K))
      · exact hAA' (hA (Algebra.subset_adjoin (Finset.mem_coe.mpr hx)))

/-- **The normalization of a chart of a projective normal model is finitely generated.** Let `X` be a complete normal model, projective normal for `T`. For `t ∈ T` with `t ≠ 0`, the normalization `N_t` of `k[x/t : x ∈ T]` is an affine model. The second clause of `IsProjectiveNormal` at the trivial valuation puts a chart of `X` in the fraction field of `N_t`. So `N_t` is the normalization of the affine model `k[x/t : x ∈ T][A]` for a finite set `A ⊆ N_t`, and `T8Completion.isAffineModel_normalizationChart` applies. -/
theorem isAffineModel_normalizationChart_projectiveChart {X : Set (Subalgebra k K)}
    {T : Finset K} (hX : IsCompleteNormalModel k X) (hXT : IsProjectiveNormal k X T) {t : K}
    (ht : t ∈ T) (ht0 : t ≠ 0) : IsAffineModel (normalizationChart (projectiveChart k T t)) := by
  classical
  obtain ⟨D, hD, hDN⟩ := (hXT.2 ⊤).2 _ ⟨_, ⟨t, ht, ht0, rfl⟩, rfl⟩
    fun _ => ValuationSubring.mem_top _
  obtain ⟨A, hAN, hDA⟩ := exists_finset_of_subset_centerLocalRing_top (hX.2.1 D hD).1.1 hDN
  set S : Finset K := T.image (fun x => x / t) ∪ A
  have hAS : (A : Set K) ⊆ (S : Set K) := fun x hx =>
    Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp hx))
  have hQ : IsAffineModel (Algebra.adjoin k (S : Set K)) :=
    ⟨Subalgebra.fg_adjoin_finset _, isFractionRing_adjoin_of_le (hX.2.1 D hD).1.2
      (hDA.trans (IntermediateField.toSubalgebra_le_toSubalgebra.mpr
        (IntermediateField.adjoin.mono k _ _ hAS)))⟩
  have hPQ : projectiveChart k T t ≤ Algebra.adjoin k (S : Set K) := by
    refine Algebra.adjoin_mono ?_
    rw [Finset.coe_union, Finset.coe_image]
    exact Set.subset_union_left
  have hQN : Algebra.adjoin k (S : Set K) ≤ normalizationChart (projectiveChart k T t) := by
    refine Algebra.adjoin_le ?_
    rw [Finset.coe_union, Finset.coe_image]
    rintro x (hx | hx)
    · exact le_normalizationChart _ (Algebra.subset_adjoin hx)
    · exact hAN hx
  have hNQ : normalizationChart (projectiveChart k T t) =
      normalizationChart (Algebra.adjoin k (S : Set K)) := by
    refine le_antisymm (normalizationChart_mono hPQ) fun x hx => ?_
    exact mem_normalizationChart_of_isIntegral
      (mem_normalizationChart.mp (normalizationChart_mono hQN hx))
  rw [hNQ]
  exact isAffineModel_normalizationChart hQ

/-! ### The set `T''` -/

/-- **The projective normalization is a projective closure** ([Har77, Exercise II.5.14]). Let `X` be a complete normal model, projective normal for `T`. There are a finite set `T''` with `1 ∈ T''` and an exponent `d` with these properties.
* `t ^ d ∈ T''` for each `t ∈ T`.
* `k[z/t^d : z ∈ T'']` is the normalization `N_t` of `k[x/t : x ∈ T]`, for each `t ∈ T` with `t ≠ 0`.

The set `T''` is the set of the elements `u^d` for `u ∈ T` and `g t^d` for `t ∈ T` with `t ≠ 0` and `g` in a finite set `G_t` of generators of `N_t`. -/
theorem exists_finset_projectiveChart_eq {X : Set (Subalgebra k K)} {T : Finset K}
    (hX : IsCompleteNormalModel k X) (hXT : IsProjectiveNormal k X T) :
    ∃ T'' : Finset K, (1 : K) ∈ T'' ∧ ∃ d : ℕ, (∀ t ∈ T, t ^ d ∈ T'') ∧
      ∀ t ∈ T, t ≠ 0 → projectiveChart k T'' (t ^ d) = normalizationChart (projectiveChart k T t) := by
  classical
  have hgen : ∀ t : K, ∃ G : Finset K, t ∈ T → t ≠ 0 →
      Algebra.adjoin k (G : Set K) = normalizationChart (projectiveChart k T t) := by
    intro t
    by_cases h : t ∈ T ∧ t ≠ 0
    · obtain ⟨G, hG⟩ := (isAffineModel_normalizationChart_projectiveChart hX hXT h.1 h.2).1
      exact ⟨G, fun _ _ => hG⟩
    · exact ⟨∅, fun ht ht0 => absurd ⟨ht, ht0⟩ h⟩
  choose G hG using hgen
  have hexp : ∀ t t' g : K, ∃ e : ℕ, t ∈ T → t' ∈ T → t ≠ 0 → t' ≠ 0 → g ∈ G t' →
      (t' / t) ^ e * g ∈ normalizationChart (projectiveChart k T t) := by
    intro t t' g
    by_cases h : t ∈ T ∧ t' ∈ T ∧ t ≠ 0 ∧ t' ≠ 0 ∧ g ∈ G t'
    · obtain ⟨-, ht', ht0, ht0', hg⟩ := h
      have hgN : g ∈ normalizationChart (projectiveChart k T t') := by
        rw [← hG t' ht' ht0']
        exact Algebra.subset_adjoin (Finset.mem_coe.mpr hg)
      obtain ⟨e, he⟩ := exists_pow_mul_mem_normalizationChart ht' ht0 ht0' hgN
      exact ⟨e, fun _ _ _ _ _ => he⟩
    · exact ⟨0, fun ht ht' ht0 ht0' hg => absurd ⟨ht, ht', ht0, ht0', hg⟩ h⟩
  choose e he using hexp
  set d : ℕ := ∑ t ∈ T, ∑ t' ∈ T, ∑ g ∈ G t', e t t' g
  have hd : ∀ t ∈ T, ∀ t' ∈ T, ∀ g ∈ G t', e t t' g ≤ d := by
    intro t ht t' ht' g hg
    calc e t t' g ≤ ∑ g ∈ G t', e t t' g := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hg
      _ ≤ ∑ t' ∈ T, ∑ g ∈ G t', e t t' g :=
          Finset.single_le_sum (f := fun t' => ∑ g ∈ G t', e t t' g)
            (fun _ _ => Nat.zero_le _) ht'
      _ ≤ d :=
          Finset.single_le_sum (f := fun t => ∑ t' ∈ T, ∑ g ∈ G t', e t t' g)
            (fun _ _ => Nat.zero_le _) ht
  set T'' : Finset K :=
    T.image (fun u => u ^ d) ∪ (T.filter (· ≠ 0)).biUnion fun t => (G t).image (fun g => g * t ^ d)
  have hpow : ∀ t ∈ T, t ^ d ∈ T'' := fun t ht =>
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, ht, rfl⟩)
  have h1 : (1 : K) ∈ T'' := by
    have h := hpow 1 hXT.1
    rwa [one_pow] at h
  refine ⟨T'', h1, d, hpow, fun t ht ht0 => le_antisymm ?_ ?_⟩
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z ∈ T'' := hz
    rcases Finset.mem_union.mp hz' with hz | hz
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
      show u ^ d / t ^ d ∈ normalizationChart (projectiveChart k T t)
      rw [← div_pow]
      exact pow_mem (le_normalizationChart _ (div_mem_projectiveChart hu t)) d
    · obtain ⟨t', ht', hz⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨ht', ht0'⟩ := Finset.mem_filter.mp ht'
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hz
      show g * t' ^ d / t ^ d ∈ normalizationChart (projectiveChart k T t)
      have hw : t' / t ∈ normalizationChart (projectiveChart k T t) :=
        le_normalizationChart _ (div_mem_projectiveChart ht' t)
      have heq : g * t' ^ d / t ^ d =
          (t' / t) ^ (d - e t t' g) * ((t' / t) ^ e t t' g * g) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hd t ht t' ht' g hg), div_pow]
        ring
      rw [heq]
      exact mul_mem (pow_mem hw _) (he t t' g ht ht' ht0 ht0' hg)
  · rw [← hG t ht ht0]
    refine Algebra.adjoin_le fun g hg => ?_
    have hz : g * t ^ d ∈ T'' := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨t, Finset.mem_filter.mpr ⟨ht, ht0⟩, Finset.mem_image.mpr ⟨g, Finset.mem_coe.mp hg, rfl⟩⟩)
    have hgT := div_mem_projectiveChart (k := k) hz (t ^ d)
    rw [mul_div_cancel_right₀ g (pow_ne_zero d ht0)] at hgT
    exact hgT

/-! ### The local rings -/

/-- If `Y` has its local rings in `W`, and `W` has its local rings in `Z`, then `Y` has its local rings in `Z`. -/
theorem hasLocalRingsIn_trans {Y W Z : Set (Subalgebra k K)} (hYW : HasLocalRingsIn Y W)
    (hWZ : HasLocalRingsIn W Z) : HasLocalRingsIn Y Z := by
  intro D hD V hDV
  obtain ⟨C, hC, hCV, hDC⟩ := hYW D hD V hDV
  obtain ⟨C', hC', hC'V, hCC'⟩ := hWZ C hC V hCV
  exact ⟨C', hC', hC'V, hDC.trans hCC'⟩

/-- **A projective normal model is a projective closure.** Let `X` be a complete normal model, projective normal for `T`. Then there is a finite set `T''` with `1 ∈ T''` such that `projModel k T''` is a model with the same local rings as `X`.

At a valuation `V` that contains a chart `D` of `X`, the first clause of `IsProjectiveNormal` gives a chart `P_t` in the local ring of `D`. That local ring is integrally closed, so it contains the normalization `N_t = k[z/t^d : z ∈ T'']`. The second clause gives a chart `D'` of `X` in the local ring of `N_t`, and `X` is separated. So `D` and `N_t` have the same local ring. -/
theorem exists_projModel_hasLocalRingsIn {X : Set (Subalgebra k K)} {T : Finset K}
    (hX : IsCompleteNormalModel k X) (hXT : IsProjectiveNormal k X T) :
    ∃ T'' : Finset K, (1 : K) ∈ T'' ∧ IsModel k (projModel k T'') ∧
      HasLocalRingsIn X (projModel k T'') ∧ HasLocalRingsIn (projModel k T'') X := by
  obtain ⟨T'', h1, d, hpow, hT''⟩ := exists_finset_projectiveChart_eq hX hXT
  have hN1 : IsAffineModel (projectiveChart k T'' (1 ^ d)) := by
    rw [hT'' 1 hXT.1 one_ne_zero]
    exact isAffineModel_normalizationChart_projectiveChart hX hXT hXT.1 one_ne_zero
  have hle : projectiveChart k T'' (1 ^ d) ≤ Algebra.adjoin k (T'' : Set K) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨z, hz, rfl⟩
    show z / 1 ^ d ∈ Algebra.adjoin k (T'' : Set K)
    rw [one_pow, div_one]
    exact Algebra.subset_adjoin hz
  have hY : IsModel k (projModel k T'') := isModel_projModel h1 hN1 hle
  have hXY : HasLocalRingsIn X (projModel k T'') := by
    intro D hD V hDV
    have : IsFractionRing D K := (hX.2.1 D hD).1.2
    have : IsIntegrallyClosed D := (hX.2.1 D hD).2
    obtain ⟨_, ⟨t, ht, ht0, rfl⟩, hPD⟩ := (hXT.2 V).1 D hD hDV
    have hND : (normalizationChart (projectiveChart k T t) : Set K) ⊆ centerLocalRing V D := by
      intro x hx
      refine mem_centerLocalRing_of_isIntegral hDV
        (fun y hy => mem_of_isIntegral (T := D) (A := D) le_rfl hy) ?_
      have hle' : projectiveChart k T t ≤ centerLocalSubalgebra V D := hPD
      let φ : projectiveChart k T t →+* centerLocalSubalgebra V D :=
        (Subalgebra.inclusion hle' : _ →ₐ[k] _)
      have hint : IsIntegral (centerLocalSubalgebra V D) (RingHom.id K x) :=
        IsIntegral.map_of_comp_eq φ (RingHom.id K) (by ext; rfl) (mem_normalizationChart.mp hx)
      rwa [RingHom.id_apply] at hint
    have hNV : ∀ c : normalizationChart (projectiveChart k T t), (c : K) ∈ V := fun c =>
      centerLocalRing_subset_valuationSubring hDV (hND c.2)
    obtain ⟨D', hD', hD'N⟩ := (hXT.2 V).2 _ ⟨_, ⟨t, ht, ht0, rfl⟩, rfl⟩ hNV
    have hD'V : ∀ c : D', (c : K) ∈ V := fun c =>
      centerLocalRing_subset_valuationSubring hNV (hD'N c.2)
    refine ⟨projectiveChart k T'' (t ^ d), ⟨t ^ d, hpow t ht, pow_ne_zero d ht0, rfl⟩, ?_⟩
    rw [hT'' t ht ht0]
    refine ⟨hNV, Set.Subset.antisymm ?_ (centerLocalRing_subset_of_subset hND)⟩
    exact centerLocalRing_subset_of_subset ((hX.2.2.2 D hD D' hD' V hDV hD'V).trans
      (centerLocalRing_subset_of_subset hD'N))
  have hYX : HasLocalRingsIn (projModel k T'') X := by
    intro C hC V hCV
    obtain ⟨D, hD, hDV⟩ := hX.2.2.1 V fun c => hCV ⟨_, C.algebraMap_mem c⟩
    obtain ⟨C', hC', hC'V, hDC'⟩ := hXY D hD V hDV
    exact ⟨D, hD, hDV, (centerLocalRing_eq_of_isModel hY hC hC' hCV hC'V).trans hDC'.symm⟩
  exact ⟨T'', h1, hY, hXY, hYX⟩

/-- A model `U` with its local rings in a projective normal model `X` has its local rings in a projective closure `projModel k T''` with `1 ∈ T''`. This is the input that the scheme part of step B5 needs: `Ũ` is an open set of the projective closure. -/
theorem exists_projModel_of_hasLocalRingsIn {X U : Set (Subalgebra k K)} {T : Finset K}
    (hX : IsCompleteNormalModel k X) (hXT : IsProjectiveNormal k X T)
    (hUX : HasLocalRingsIn U X) :
    ∃ T'' : Finset K, (1 : K) ∈ T'' ∧ IsModel k (projModel k T'') ∧
      HasLocalRingsIn U (projModel k T'') := by
  obtain ⟨T'', h1, hY, hXY, -⟩ := exists_projModel_hasLocalRingsIn hX hXT
  exact ⟨T'', h1, hY, hasLocalRingsIn_trans hUX hXY⟩

end Singularity.T8ProjNormalChart
