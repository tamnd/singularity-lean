/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.PBasis.AlmostOrthogonal
import Singularity.Monomialization.Main.FFinite
import Singularity.Monomialization.PBasis.Perfect

/-!
# An almost orthogonal separating `p`-basis with the Hasse bound

This file is item T3 of the passage from Statement F to Statement T (Question 25.2.2 of Volume 10 of the handbook). Let `k` be a perfect field of characteristic `p`, let `L` be a function field in `Ω` with bounded derivations, and let `v` be the absolute value of `Ω` restricted to `L`. For every `c > 1`, the field `L` has a `c`-near-orthogonal `p`-basis `τ` (`Singularity.IsNearOrthogonalPBasis`), and `τ` is a separating transcendence basis of `L / k`. The coefficients of the Taylor map `T_τ` along `τ` are the Hasse derivatives `D^{(I)}` of the `p`-basis, and they satisfy the Hasse bound `|D^{(I)} g| |τ|^I ≤ c^{2|I|} |g|` for all `g` and all `I`.

## Main results

* `Singularity.IsAbsolutePBasis.isTranscendenceBasis` and `Singularity.IsAbsolutePBasis.isSeparable_adjoin`: over a perfect field `k`, a finite `p`-basis `τ` of a finitely generated field `K / k` is a separating transcendence basis of `K / k`.
* `Singularity.IsNearOrthogonalPBasis.taylor_bound_le`: the Hasse bound `|D^{(I)} g| |τ|^I ≤ c^{2|I|} |g|` for a `c`-near-orthogonal `p`-basis `τ`, `c ≥ 1`, and every `I`, the exponent `I = 0` included.
* `Singularity.IsThick.exists_isNearOrthogonalPBasis_isTranscendenceBasis`: let `K` be finitely generated over a perfect field `k`, with a valuation `v` that has bounded derivations over `k` and embeds isometrically in an algebraically closed valued field. For every `c > 1`, `K` has a `c`-near-orthogonal `p`-basis with `trdeg_k K` members that is a separating transcendence basis and satisfies the Hasse bound.
* `Singularity.Monomialization.HasBoundedDerivations.exists_hasseBound`: the same for a function field `L` in `Ω` with bounded derivations.

## Proof

Over a perfect field `k`, every additive derivation of `K` is a `k`-derivation, so bounded derivations over `k` make `v` absolutely thick (`Singularity.Monomialization.isThick_iff_isAbsolutelyThick`). The field `K` has a finite `p`-basis `σ` with `trdeg_k K` members (Proposition 3.2.5, `Singularity.exists_isPBasis_card_eq_trdeg`), and item F16 perturbs it to a `c`-near-orthogonal `p`-basis `τ` (`Singularity.IsAbsolutePBasis.exists_isNearOrthogonalPBasis_sub_mem`), using the isometric embedding in an algebraically closed field. The members of `τ` are distinct, so the set of the members is a `p`-basis of `K`, and by Proposition 3.2.5 again (`Singularity.isTranscendenceBasis_of_isPBasis`, `Singularity.isSeparable_of_isPBasis`) it is a separating transcendence basis.

The Hasse bound is Proposition 19.3.3(a), `Singularity.IsNearOrthogonalPBasis.taylor_bound`, which gives the sharper exponent `2|I| - 1` for `I ≠ 0`. For `I = 0` the coefficient is the constant term `T_τ(g)_0 = g`, and both sides are `|g|`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal MvPowerSeries Singularity.Algebra

namespace Singularity

section PBasis

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime] [CharP K p]
  {ι : Type*} [Fintype ι] {τ : ι → K}

/-- The members of a finite `p`-basis `τ` are distinct, so `τ` is a bijection from the index type onto the set of its members. -/
theorem IsAbsolutePBasis.exists_equiv_image [DecidableEq K] (hτ : IsAbsolutePBasis p τ) :
    ∃ e : ι ≃ Finset.univ.image τ, ∀ i, (e i : K) = τ i :=
  ⟨Equiv.ofBijective (fun i => ⟨τ i, Finset.mem_image_of_mem τ (Finset.mem_univ i)⟩)
    ⟨fun i j h => hτ.injective (congrArg Subtype.val h), fun b => by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 b.2
      exact ⟨i, Subtype.ext hi⟩⟩, fun _ => rfl⟩

/-- The set of the members of a finite `p`-basis `τ` of `K` is a `p`-basis of `K` in the sense of `Singularity.Algebra.IsPBasis`, over the prime field. -/
theorem IsAbsolutePBasis.isPBasis_image [DecidableEq K] (hτ : IsAbsolutePBasis p τ) :
    IsPBasis (⊥ : Subfield K) p (Finset.univ.image τ) := by
  obtain ⟨e, he⟩ := hτ.exists_equiv_image
  have h := hτ.comp_equiv e.symm
  rw [show τ ∘ e.symm = ((↑) : Finset.univ.image τ → K) from
    funext fun b => by rw [Function.comp_apply, ← he, e.apply_symm_apply]] at h
  exact (isAbsolutePBasis_iff_isPBasis p _).1 h

variable [PerfectField k] [Algebra.EssFiniteType k K]

/-- **Proposition 3.2.5 for families.** Over a perfect field `k`, a finite `p`-basis `τ` of a finitely generated field `K / k` is a transcendence basis of `K / k`. -/
theorem IsAbsolutePBasis.isTranscendenceBasis (hτ : IsAbsolutePBasis p τ) :
    IsTranscendenceBasis k τ := by
  classical
  obtain ⟨e, he⟩ := hτ.exists_equiv_image
  have h := (isTranscendenceBasis_of_isPBasis (k := k) hτ.isPBasis_image).comp_equiv e
  rwa [show ((↑) : Finset.univ.image τ → K) ∘ e = τ from funext he] at h

/-- **Proposition 3.2.5 for families.** Over a perfect field `k`, a finitely generated field `K / k` is separable algebraic over the subfield `k(τ)` generated by a finite `p`-basis `τ`. -/
theorem IsAbsolutePBasis.isSeparable_adjoin (hτ : IsAbsolutePBasis p τ) :
    Algebra.IsSeparable (IntermediateField.adjoin k (Set.range τ)) K := by
  classical
  have := isSeparable_of_isPBasis (k := k) hτ.isPBasis_image
  exact isSeparable_adjoin_of_eq (S := ((Finset.univ.image τ : Finset K) : Set K)) (by simp)

/-- Over a perfect field `k`, a finite `p`-basis of a finitely generated field `K / k` has `trdeg_k K` members. -/
theorem IsAbsolutePBasis.trdeg_eq_card (hτ : IsAbsolutePBasis p τ) :
    Algebra.trdeg k K = Fintype.card ι := by
  have h := (hτ.isTranscendenceBasis (k := k)).lift_cardinalMk_eq_trdeg
  rw [Cardinal.mk_fintype, Cardinal.lift_natCast] at h
  exact Cardinal.lift_eq_nat_iff.1 h.symm

end PBasis

section HasseBound

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] {v : Valuation K ℝ≥0}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {τ : ι → K} {c : ℝ≥0}

/-- **The Hasse bound.** Let `τ` be a `c`-near-orthogonal `p`-basis of `K`, `c ≥ 1`, with Taylor map `T_τ`, whose coefficients are the Hasse derivatives `D^{(I)} g`. Then `|D^{(I)} g| |τ|^I ≤ c^{2|I|} |g|` for all `g` and all `I`. For `I ≠ 0` this is Proposition 19.3.3(a), and for `I = 0` the coefficient is `g`. -/
theorem IsNearOrthogonalPBasis.taylor_bound_le (hτ : IsNearOrthogonalPBasis p v c τ) (hc : 1 ≤ c)
    (g : K) (I : ι →₀ ℕ) :
    v (coeff I (hτ.1.isRingPBasis.taylor g)) * ∏ i, v (τ i) ^ I i ≤ c ^ (2 * I.degree) * v g := by
  rcases eq_or_ne I 0 with rfl | hI
  · simp [coeff_zero_eq_constantCoeff_apply, hτ.1.isRingPBasis.taylor_constantCoeff]
  calc v (coeff I (hτ.1.isRingPBasis.taylor g)) * ∏ i, v (τ i) ^ I i
      = v (coeff I (hτ.1.isRingPBasis.taylor g) * ∏ i, τ i ^ I i) := by
        rw [map_mul, map_prod]
        simp only [map_pow]
    _ ≤ c ^ (2 * I.degree - 1) * v g := hτ.taylor_bound hc g hI
    _ ≤ c ^ (2 * I.degree) * v g :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (Nat.sub_le _ _)) zero_le

end HasseBound

section Thick

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectField k] [Algebra.EssFiniteType k K] {v : Valuation K ℝ≥0}

/-- **Almost orthogonal separating `p`-bases with the Hasse bound.** Let `K` be finitely generated over a perfect field `k` of characteristic `p`, with a valuation `v` that has bounded derivations over `k`, and let `f` be an isometric embedding of `(K, v)` in an algebraically closed valued field `(Ω, w)`. For every `c > 1`, `K` has a `c`-near-orthogonal `p`-basis `τ` with `n = trdeg_k K` members that is a separating transcendence basis of `K / k`, and the Taylor map along `τ` satisfies `|D^{(I)} g| |τ|^I ≤ c^{2|I|} |g|` for all `g` and `I`. -/
theorem IsThick.exists_isNearOrthogonalPBasis_isTranscendenceBasis (hv : IsThick k v)
    {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0) (f : K →+* Ω)
    (hf : ∀ a, w (f a) = v a) {c : ℝ≥0} (hc : 1 < c) :
    ∃ (n : ℕ) (τ : Fin n → K) (hτ : IsNearOrthogonalPBasis p v c τ),
      Algebra.trdeg k K = n ∧ IsTranscendenceBasis k τ ∧
        Algebra.IsSeparable (IntermediateField.adjoin k (Set.range τ)) K ∧
        ∀ (g : K) (I : Fin n →₀ ℕ),
          v (coeff I (hτ.1.isRingPBasis.taylor g)) * ∏ i, v (τ i) ^ I i ≤
            c ^ (2 * I.degree) * v g := by
  classical
  have : CharP k p := (Algebra.charP_iff k K p).mpr inferInstance
  have : ExpChar k p := .prime Fact.out
  have hv' : IsAbsolutelyThick v := (Monomialization.isThick_iff_isAbsolutelyThick k p v).1 hv
  obtain ⟨B, hB, -⟩ := exists_isPBasis_card_eq_trdeg (k := k) (L := K) (p := p)
  have hσ : IsAbsolutePBasis p (((↑) : B → K) ∘ B.equivFin.symm) :=
    ((isAbsolutePBasis_iff_isPBasis p B).2 hB).comp_equiv _
  obtain ⟨τ, hτ, -⟩ := hσ.exists_isNearOrthogonalPBasis_sub_mem hv' w f hf hc
  refine ⟨B.card, τ, hτ, ?_, hτ.1.isTranscendenceBasis, hτ.1.isSeparable_adjoin,
    fun g I => hτ.taylor_bound_le hc.le g I⟩
  rw [hτ.1.trdeg_eq_card (k := k), Fintype.card_fin]

end Thick

namespace Monomialization

open Charts

universe u

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- **Item T3 of the passage from Statement F to Statement T.** Let `L` be a function field in `Ω` with bounded derivations over a perfect field `k` of characteristic `p`, and let `v` be the absolute value of `Ω` restricted to `L`. For every `c > 1`, `L` has a `c`-near-orthogonal `p`-basis `τ` with `n = trdeg_k L` members that is a separating transcendence basis of `L / k`, and the Taylor map along `τ` satisfies the Hasse bound `|D^{(I)} g| |τ|^I ≤ c^{2|I|} |g|` for all `g` and `I`. -/
theorem HasBoundedDerivations.exists_hasseBound [PerfectField k] [IsAlgClosed (HahnSeries ℝ κ)]
    {p : ℕ} [Fact p.Prime] {L : IntermediateField k (HahnSeries ℝ κ)} [CharP L p]
    (hL : IsFunctionFieldIn L) (hB : HasBoundedDerivations L) {c : ℝ≥0} (hc : 1 < c) :
    ∃ (n : ℕ) (τ : Fin n → L)
      (hτ : IsNearOrthogonalPBasis p (absVal.comap (algebraMap L (HahnSeries ℝ κ))) c τ),
      Algebra.trdeg k L = n ∧ IsTranscendenceBasis k τ ∧
        Algebra.IsSeparable (IntermediateField.adjoin k (Set.range τ)) L ∧
        ∀ (g : L) (I : Fin n →₀ ℕ),
          absVal ((coeff I (hτ.1.isRingPBasis.taylor g) : L) : HahnSeries ℝ κ) *
              ∏ i, absVal (τ i : HahnSeries ℝ κ) ^ I i ≤
            c ^ (2 * I.degree) * absVal (g : HahnSeries ℝ κ) := by
  have : Algebra.EssFiniteType k L := IntermediateField.essFiniteType_iff.2 hL.1
  exact IsThick.exists_isNearOrthogonalPBasis_isTranscendenceBasis hB absVal
    (algebraMap L (HahnSeries ℝ κ)) (fun _ => rfl) hc

end Monomialization

end Singularity
