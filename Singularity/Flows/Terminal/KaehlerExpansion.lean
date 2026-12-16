/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Etale.Kaehler
import Singularity.Flows.Terminal.Localization

/-!
# The expansion of differentials along a `p`-basis in a subalgebra

A step of the route from Statement F to Statement T (Question 25.2.2 of Volume 10 of the handbook, Section 19.3), part 4 of item T4. Let `A` be a `k`-subalgebra of a field `K`, `τ_1, ..., τ_n ∈ A` and `D_1, ..., D_n` derivations of `K` such that every derivation `D'` of `K` is `D' g = ∑_i D_i(g) D'(τ_i)`. Over `K` this says `dg = ∑_i D_i(g) dτ_i` in `Ω_{K/k}`. In `Ω_{A/k}` the difference is only a torsion class. This file kills these classes: it proves `dg = ∑_i D_i(g) dτ_i` in `Ω_{A/k}` when `A` is the localization at the elements of index zero of a finitely generated algebra and the elements killing the classes of the generators have index zero. The expansion is what makes derivations of a quotient `A / I` determined by the images of the `τ_i` (Proposition 7.10(d) of the source of Section 19.3).

## Main definitions

* `Singularity.HasKaehlerExpansion A τ D g`: `dg = ∑_i D_i(g) dτ_i` in `Ω_{A/k}`.

## Main results

* `Singularity.exists_smul_kaehler_sub_eq_zero`: the class `dy - ∑_i D_i(y) dτ_i` of `Ω_{B/k}` is killed by a nonzero element of `B`, if `K` is the fraction field of `B`.
* `Singularity.HasKaehlerExpansion.of_smul_eq_zero`: if that element is a unit of `A ⊇ B`, the expansion of `y` holds in `Ω_{A/k}`.
* `Singularity.exists_forall_hasKaehlerExpansion`: the two steps together.
* `Singularity.HasKaehlerExpansion.mul`, `Singularity.HasKaehlerExpansion.inv`: Leibniz and the quotient rule.
* `Singularity.hasKaehlerExpansion_of_mem_indexZeroLocalization`: from the generators of `A_0` to the localization of `A_0` at the elements of index zero.

## The proof

`Ω_{K/k} = K ⊗_B Ω_{B/k}` for the localization `B → K`, and a linear form `φ` on `Ω_{K/k}` gives the derivation `φ ∘ d` of `K`, so `φ(dy - ∑_i D_i(y) dτ_i) = 0` for every `φ` and the class dies in `Ω_{K/k}`. An element of the kernel of a localization map is killed by an element of the submonoid. The expansion is stable under sums, products and inverses by the Leibniz rule and the quotient rule, both in `Ω_{A/k}` and for the `D_i`. So it is enough to kill the torsion classes of the generators of `A_0`: the killing elements are taken of index zero, so they become units of `A`, and the expansion extends from the generators to all of `A`. The `τ_i` need no killing element, since `D_i τ_j = δ_{ij}` makes their expansion trivial.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open KaehlerDifferential

noncomputable section

namespace Singularity

variable {K : Type*} [Field K] {k : Type*} [Field k] [Algebra k K]

/-- The **expansion of `dg`** along `τ` in `Ω_{A/k}`: `dg = ∑_i D_i(g) dτ_i` for the lifts `c_i` of `D_i(g)` and `t_i` of `τ_i` to `A`. -/
def HasKaehlerExpansion (A : Subalgebra k K) {n : ℕ} (τ : Fin n → K) (D : Fin n → Derivation ℤ K K)
    (g : K) : Prop :=
  ∀ (hg : g ∈ A) (c t : Fin n → A), (∀ i, (c i : K) = D i g) → (∀ i, (t i : K) = τ i) →
    KaehlerDifferential.D k A ⟨g, hg⟩ = ∑ i, c i • KaehlerDifferential.D k A (t i)

variable {A : Subalgebra k K} {n : ℕ} {τ : Fin n → K} {D : Fin n → Derivation ℤ K K}

/-- **The torsion class.** If every element of `K` is a quotient of elements of `B` and every derivation of `K` is `D' g = ∑_i D_i(g) D'(τ_i)`, then for `y ∈ B` with lifts `c_i` of `D_i(y)` and `t_i` of `τ_i` to `B`, a nonzero element of `B` kills `dy - ∑_i c_i dt_i` in `Ω_{B/k}`. -/
theorem exists_smul_kaehler_sub_eq_zero {B : Subalgebra k K}
    (hB : ∀ z : K, ∃ a ∈ B, ∃ b ∈ B, z = a / b)
    (hexp : ∀ (D' : Derivation ℤ K K) (g : K), D' g = ∑ i, D i g * D' (τ i))
    (y : B) (c t : Fin n → B) (hc : ∀ i, (c i : K) = D i y) (ht : ∀ i, (t i : K) = τ i) :
    ∃ s : B, (s : K) ≠ 0 ∧
      s • (KaehlerDifferential.D k B y - ∑ i, c i • KaehlerDifferential.D k B (t i)) = 0 := by
  classical
  have : FaithfulSMul B K := (faithfulSMul_iff_algebraMap_injective B K).2 Subtype.val_injective
  have : IsFractionRing B K := IsFractionRing.of_field B K fun z => by
    obtain ⟨a, ha, b, hb, rfl⟩ := hB z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  have hω : KaehlerDifferential.map k k B K
      (KaehlerDifferential.D k B y - ∑ i, c i • KaehlerDifferential.D k B (t i)) = 0 := by
    rw [← Module.forall_dual_apply_eq_zero_iff K]
    intro φ
    have h : φ (KaehlerDifferential.D k K (y : K)) =
        ∑ i, D i y * φ (KaehlerDifferential.D k K (τ i)) :=
      hexp ((φ.compDer (KaehlerDifferential.D k K)).restrictScalars ℤ) y
    simp only [map_sub, map_sum, sub_eq_zero]
    rw [KaehlerDifferential.map_D]
    refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [← smul_eq_mul, ← map_smul φ, map_smul (map k k B K), KaehlerDifferential.map_D]
    change _ = φ ((c i : K) • KaehlerDifferential.D k K (t i : K))
    rw [hc i, ht i]
  obtain ⟨⟨s, hs⟩, hsω⟩ :=
    (IsLocalizedModule.eq_zero_iff (nonZeroDivisors B) (KaehlerDifferential.map k k B K)).1 hω
  exact ⟨s, fun h0 => nonZeroDivisors.coe_ne_zero ⟨s, hs⟩ (Subtype.ext h0), hsω⟩

/-- **From a subalgebra to a larger one.** If `B ≤ A`, an element `s ∈ B` invertible in `A` kills `dy - ∑_i c_i dt_i` in `Ω_{B/k}`, and the `c_i` and `t_i` lift `D_i(y)` and `τ_i`, then `y` has the expansion in `Ω_{A/k}`. -/
theorem HasKaehlerExpansion.of_smul_eq_zero {B : Subalgebra k K} (hBA : B ≤ A) {y : B}
    {c t : Fin n → B} (hc : ∀ i, (c i : K) = D i y) (ht : ∀ i, (t i : K) = τ i) {s : B}
    (hs0 : (s : K) ≠ 0) (hs : (s : K)⁻¹ ∈ A)
    (h : s • (KaehlerDifferential.D k B y - ∑ i, c i • KaehlerDifferential.D k B (t i)) = 0) :
    HasKaehlerExpansion A τ D y := by
  intro hy c' t' hc' ht'
  let _ : Algebra B A := (Subalgebra.inclusion hBA).toAlgebra
  have : IsScalarTower k B A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hmap := congrArg (KaehlerDifferential.map k k B A) h
  rw [map_smul, map_zero, map_sub, map_sum, KaehlerDifferential.map_D,
    algebra_compatible_smul A s] at hmap
  have hinv : (⟨(s : K)⁻¹, hs⟩ : A) * algebraMap B A s = 1 :=
    Subtype.ext (inv_mul_cancel₀ hs0)
  have h2 := congrArg (fun m => (⟨(s : K)⁻¹, hs⟩ : A) • m) hmap
  simp only [smul_zero, smul_smul, hinv, one_smul] at h2
  rw [sub_eq_zero] at h2
  have hy' : (⟨y, hy⟩ : A) = algebraMap B A y := rfl
  rw [hy', h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, KaehlerDifferential.map_D, algebra_compatible_smul A (c i)]
  congr 2
  · exact Subtype.ext ((hc i).trans (hc' i).symm)
  · exact Subtype.ext ((ht i).trans (ht' i).symm)

/-- **A killing element.** If every element of `K` is a quotient of elements of `B`, every derivation of `K` is `D' g = ∑_i D_i(g) D'(τ_i)`, and `y`, the `D_i(y)` and the `τ_i` lie in `B`, there is `s ≠ 0` in `B` such that `y` has the expansion in every subalgebra `A ⊇ B` containing `s⁻¹`. -/
theorem exists_forall_hasKaehlerExpansion {B : Subalgebra k K}
    (hB : ∀ z : K, ∃ a ∈ B, ∃ b ∈ B, z = a / b)
    (hexp : ∀ (D' : Derivation ℤ K K) (g : K), D' g = ∑ i, D i g * D' (τ i)) {y : K}
    (hy : y ∈ B) (hc : ∀ i, D i y ∈ B) (ht : ∀ i, τ i ∈ B) :
    ∃ s ∈ B, s ≠ 0 ∧
      ∀ A : Subalgebra k K, B ≤ A → s⁻¹ ∈ A → HasKaehlerExpansion A τ D y := by
  obtain ⟨s, hs0, hs⟩ := exists_smul_kaehler_sub_eq_zero hB hexp ⟨y, hy⟩
    (fun i => ⟨D i y, hc i⟩) (fun i => ⟨τ i, ht i⟩) (fun _ => rfl) (fun _ => rfl)
  exact ⟨s, s.2, hs0, fun A hBA hsA =>
    HasKaehlerExpansion.of_smul_eq_zero (y := ⟨y, hy⟩) hBA (fun _ => rfl) (fun _ => rfl) hs0 hsA hs⟩

variable (hDA : ∀ i, ∀ g ∈ A, D i g ∈ A)
include hDA

/-- The expansion is stable under products, by the Leibniz rule. -/
theorem HasKaehlerExpansion.mul {g h : K} (hg : g ∈ A) (hh : h ∈ A)
    (Hg : HasKaehlerExpansion A τ D g) (Hh : HasKaehlerExpansion A τ D h) :
    HasKaehlerExpansion A τ D (g * h) := by
  intro hgh c t hc ht
  set cg : Fin n → A := fun i => ⟨D i g, hDA i g hg⟩
  set ch : Fin n → A := fun i => ⟨D i h, hDA i h hh⟩
  have e : (⟨g * h, hgh⟩ : A) = ⟨g, hg⟩ * ⟨h, hh⟩ := rfl
  have hci : ∀ i, c i = (⟨g, hg⟩ : A) * ch i + (⟨h, hh⟩ : A) * cg i := fun i => Subtype.ext (by
    rw [hc i, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rfl)
  rw [e, Derivation.leibniz, Hg hg cg t (fun _ => rfl) ht, Hh hh ch t (fun _ => rfl) ht,
    Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hci i, add_smul, mul_smul, mul_smul]

/-- The expansion is stable under sums. -/
theorem HasKaehlerExpansion.add {g h : K} (hg : g ∈ A) (hh : h ∈ A)
    (Hg : HasKaehlerExpansion A τ D g) (Hh : HasKaehlerExpansion A τ D h) :
    HasKaehlerExpansion A τ D (g + h) := by
  intro hgh c t hc ht
  set cg : Fin n → A := fun i => ⟨D i g, hDA i g hg⟩
  set ch : Fin n → A := fun i => ⟨D i h, hDA i h hh⟩
  have e : (⟨g + h, hgh⟩ : A) = ⟨g, hg⟩ + ⟨h, hh⟩ := rfl
  have hci : ∀ i, c i = cg i + ch i := fun i => Subtype.ext (by rw [hc i, map_add]; rfl)
  rw [e, map_add, Hg hg cg t (fun _ => rfl) ht, Hh hh ch t (fun _ => rfl) ht,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hci i, add_smul]

/-- The expansion is stable under inverses in `A`, by the quotient rule. -/
theorem HasKaehlerExpansion.inv {g : K} (hg : g ∈ A) (hg0 : g ≠ 0)
    (Hg : HasKaehlerExpansion A τ D g) : HasKaehlerExpansion A τ D g⁻¹ := by
  intro hgi' c t hc ht
  set cg : Fin n → A := fun i => ⟨D i g, hDA i g hg⟩
  have h1 : (⟨g⁻¹, hgi'⟩ : A) * ⟨g, hg⟩ = 1 := Subtype.ext (inv_mul_cancel₀ hg0)
  have hci : ∀ i, c i = -(⟨g⁻¹, hgi'⟩ : A) ^ 2 * cg i := fun i => Subtype.ext (by
    rw [hc i, Derivation.leibniz_inv, smul_eq_mul]
    rfl)
  rw [Derivation.leibniz_of_mul_eq_one _ h1, Hg hg cg t (fun _ => rfl) ht, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hci i, mul_smul]

omit hDA in
/-- The expansion holds for the elements of `k`. -/
theorem hasKaehlerExpansion_algebraMap (hk : ∀ i (c : k), D i (algebraMap k K c) = 0) (c : k) :
    HasKaehlerExpansion A τ D (algebraMap k K c) := by
  intro hc' c' t hc'' ht
  have e : (⟨algebraMap k K c, hc'⟩ : A) = algebraMap k A c := rfl
  have hz : ∀ i, c' i = 0 := fun i => Subtype.ext (by rw [hc'' i, hk]; rfl)
  rw [e, Derivation.map_algebraMap]
  simp [hz]

/-- **From the generators to the localization.** Let `A` be the localization at the elements of index zero of `k[T]`, and let the `D_i` keep `A` and kill `k`. If every element of `T` has the expansion in `Ω_{A/k}`, so does every element of `A`. -/
theorem hasKaehlerExpansion_of_mem_indexZeroLocalization {v : Valuation K NNReal}
    {θ : K →+* PowerSeries K} {ρ : NNReal} {h0 : ∀ g : K, PowerSeries.constantCoeff (θ g) = g}
    {T : Set K} (hA : A = indexZeroLocalization v θ ρ h0 (Algebra.adjoin k T))
    (hk : ∀ i (c : k), D i (algebraMap k K c) = 0)
    (hT : ∀ y ∈ T, HasKaehlerExpansion A τ D y) {g : K} (hg : g ∈ A) :
    HasKaehlerExpansion A τ D g := by
  have hle : Algebra.adjoin k T ≤ A := by
    rw [hA]
    exact le_indexZeroLocalization
  have h₀ : ∀ x ∈ Algebra.adjoin k T, HasKaehlerExpansion A τ D x := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact hT x hx
    | algebraMap c => exact hasKaehlerExpansion_algebraMap hk c
    | add x y hx' hy' hx hy => exact hx.add hDA (hle hx') (hle hy') hy
    | mul x y hx' hy' hx hy => exact hx.mul hDA (hle hx') (hle hy') hy
  rw [hA] at hg
  obtain ⟨a, ha, s, hs, hs0, rfl⟩ := hg
  have hsi : s⁻¹ ∈ A := by
    rw [hA]
    exact inv_mem_indexZeroLocalization_of_mem hs hs0
  exact (h₀ a ha).mul hDA (hle ha) hsi ((h₀ s hs).inv hDA (hle hs) hs0.1)

end Singularity
