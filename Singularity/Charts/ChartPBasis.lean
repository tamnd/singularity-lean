/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Translation
import Singularity.Flows.Taylor
import Singularity.Frames.PBasis
import Singularity.Monomialization.Chart.LogDual
import Singularity.Monomialization.PBasis.DegreeCount

/-!
# The coordinates of a regular local chart

Lemma 20.1.3(c) and Lemma 20.1.8 of Volume 10 of the handbook, over an F-finite field `k` of characteristic `p`. Let `C` be a regular local chart of `L`, with coordinates `ξ`, and let `B_k` be a `p`-basis of `k`.

* `B_k` together with `ξ` is a `p`-basis of `L`, and the two parts are disjoint.
* There are unique `k`-derivations `∂_1, ..., ∂_n` of `L` dual to `ξ`. This part holds over every `k`.
* Along each coordinate `ξ_l` there is exactly one coordinate translation: a `k`-algebra map `α : L → L[[X]]` with constant term the identity, `α(ξ_l) = ξ_l + n_l X` and `α(ξ_m) = ξ_m` for `m ≠ l`.
* The coordinate translation along a non-monomial or residue coordinate is iterative, `α^{(t)} ∘ α^{(s)} = α^{(s + t)}`, and along a monomial coordinate it has the multiplicative law `α^{(t)} ∘ α^{(s)} = α^{(s + t + st)}`.

The proofs reuse what Chapter 13 proves for regular local charts. There `ξ` is a separating transcendence basis of `L / k` (Lemma 13.3.3(a), `Monomialization.IsRegularLocalChart.isTranscendenceBasis_coord` and `Monomialization.IsRegularLocalChart.isSeparable_adjoin_coord`), and the dual derivations are `Monomialization.IsRegularLocalChart.partialCoord` (Lemma 13.3.6). The book derives the separating transcendence basis from the `p`-basis instead; the two routes give the same statements. The `p`-basis is then Theorem 3.2.4(a), `Singularity.isPBasis_union_of_algebraicIndependent`. The coordinate translation is Theorem 18.2.4 for this `p`-basis, `Singularity.IsRingPBasis.existsUnique_ringHom_mvPowerSeries`, and it fixes `k` because it fixes `B_k`, by `Singularity.map_algebraMap_eq_C_of_isPBasis`. The group laws follow from the uniqueness in Theorem 18.2.4 with two variables, as in Corollary 18.2.6(b) (`Singularity.HasseSchmidtMap.isIterative_of_isRingPBasis`).

## Main results

* `Charts.IsRegularLocalChart.isPBasis_union_coord`: `B_k ∪ ξ` is a `p`-basis of `L` (Lemma 20.1.3(c), Lemma 20.1.8(a)).
* `Singularity.derivation_algebraMap_eq_zero_of_isPBasis`: a derivation that vanishes on `B_k` vanishes on `k`.
* `Charts.IsRegularLocalChart.existsUnique_derivation_dual`: the `k`-derivations of `L` dual to `ξ` exist and are unique (Lemma 20.1.3(c)).
* `Charts.isLogJacobianMatrix_logDual`, `Charts.IsLogJacobianMatrix.eq_logDual`, `Charts.isFull_iff_logDual`: the logarithmic Jacobian of `C` with respect to a regular local chart `C'` exists in `Ω_{L/k}` and is `(n'_m ∂'_m(ξ_l) / n_l)`, so fullness is the same with differentials (Definition 8.3.4(3)) or with dual derivations (Definition 20.1.6(b)).
* `Charts.IsRegularLocalChart.existsUnique_isCoordinateTranslation`: the coordinate translation along `ξ_l` exists and is unique (Lemma 20.1.8(b)).
* `Singularity.HasseSchmidtMap.extendCoeffwise_eq_subst_of_isRingPBasis`: the multiplicative law of the translation `x_{i₀} ↦ x_{i₀}(1 + t)` along a member of a finite `p`-basis.
* `Charts.IsCoordinateTranslation.isIterative`, `Charts.IsCoordinateTranslation.extendCoeffwise_eq_subst`: the group laws of Lemma 20.1.8(c).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Singularity.Algebra

universe u

namespace Singularity

/-- A derivation of `K` that vanishes on the image of a finite `p`-basis `B` of a subfield `k` vanishes on `k` (the first paragraph of the proof of Lemma 20.1.3(c)). Every `a ∈ k` is a sum `∑_c g_c^p b^c` of `p`-th powers times monomials in `B`, and a derivation kills `p`-th powers. -/
theorem derivation_algebraMap_eq_zero_of_isPBasis {p : ℕ} [Fact p.Prime] {K k : Type*} [Field K]
    [CharP K p] [Field k] [Algebra k K] {B : Finset k} (hB : IsPBasis (⊥ : Subfield k) p B)
    (D : Derivation ℤ K K) (h : ∀ b ∈ B, D (algebraMap k K b) = 0) (a : k) :
    D (algebraMap k K a) = 0 := by
  classical
  have : CharP k p := (RingHom.charP_iff (algebraMap k K) (algebraMap k K).injective p).mpr ‹_›
  let S : Subring K :=
    { carrier := {x | D x = 0}
      mul_mem' := fun {x y} (hx : D x = 0) (hy : D y = 0) => show D (x * y) = 0 by
        rw [D.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
      one_mem' := D.map_one_eq_zero
      add_mem' := fun {x y} (hx : D x = 0) (hy : D y = 0) => show D (x + y) = 0 by
        rw [map_add, hx, hy, add_zero]
      zero_mem' := D.map_zero
      neg_mem' := fun {x} (hx : D x = 0) => show D (-x) = 0 by rw [map_neg, hx, neg_zero] }
  obtain ⟨g, rfl⟩ := mem_frobeniusAdjoin.mp ((IsPBasis.isRingPBasis hB).mem a)
  change algebraMap k K _ ∈ S
  rw [map_sum]
  refine S.sum_mem fun c _ => ?_
  rw [map_mul, map_pow, map_taylorMonomial]
  refine S.mul_mem (Derivation.map_pow_char D p _) ?_
  rw [taylorMonomial]
  exact S.prod_mem fun i _ => S.pow_mem (h _ i.2) _

section GroupLaw

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {x : ι → K}

open MvPowerSeries in
/-- **The multiplicative law** of a translation along a member of a finite `p`-basis (the monomial case of Lemma 20.1.8(c)). Let `x` be a finite `p`-basis of `K` and `θ` a Hasse-Schmidt map with `θ(x_{i₀}) = x_{i₀}(1 + t)` and `θ(x_j) = x_j` for `j ≠ i₀`. Then `θ^{(t)} ∘ θ^{(s)} = θ^{(s + t + st)}`, with `s = X (inl ())` and `t = X (inr ())`. Both sides are ring maps `K → K[[s, t]]` with constant term the identity that send `x_{i₀}` to `x_{i₀}(1 + s)(1 + t)` and fix the other `x_j`, so they agree by the uniqueness in Theorem 3.3.5(c) with two variables. -/
theorem HasseSchmidtMap.extendCoeffwise_eq_subst_of_isRingPBasis (hx : IsRingPBasis p x)
    (θ : HasseSchmidtMap K) (i₀ : ι)
    (h₀ : θ.toRingHom (x i₀) = PowerSeries.C (x i₀) + PowerSeries.C (x i₀) * PowerSeries.X)
    (h₁ : ∀ j, j ≠ i₀ → θ.toRingHom (x j) = PowerSeries.C (x j)) (g : K) :
    extendCoeffwise θ.toRingHom (θ.toRingHom g) =
      subst (fun _ : Unit => (X (Sum.inl ()) + X (Sum.inr ()) + X (Sum.inl ()) * X (Sum.inr ()) :
        MvPowerSeries (Unit ⊕ Unit) K)) (θ.toRingHom g) := by
  have ha : HasSubst (fun _ : Unit => (X (Sum.inl ()) + X (Sum.inr ()) +
      X (Sum.inl ()) * X (Sum.inr ()) : MvPowerSeries (Unit ⊕ Unit) K)) :=
    hasSubst_of_constantCoeff_zero fun _ => by simp
  have hc (f : K) : MvPowerSeries.constantCoeff (σ := Unit) (θ.toRingHom f) = f :=
    θ.constantCoeff_apply' f
  obtain ⟨φ, -, hφ⟩ := hx.existsUnique_ringHom_mvPowerSeries (σ := Unit ⊕ Unit)
    (fun i => if i = i₀ then C (x i₀) + C (x i₀) * (X (Sum.inl ()) + X (Sum.inr ()) +
        X (Sum.inl ()) * X (Sum.inr ()))
      else (C (x i) : MvPowerSeries (Unit ⊕ Unit) K)) fun i => by
    split_ifs with h
    · simp [h]
    · simp
  have h1 : (extendCoeffwise θ.toRingHom).comp θ.toRingHom = φ := hφ _ ⟨fun f => by
      rw [RingHom.comp_apply, constantCoeff_extendCoeffwise, hc, hc], fun i => by
      rw [RingHom.comp_apply]
      split_ifs with h
      · subst h
        simp only [h₀, PowerSeries.C_apply, PowerSeries.X_apply, extendCoeffwise,
          RingHom.comp_apply, map_add, map_mul, map_C, map_X, sumFlatten_C_C, sumFlatten_C_X,
          sumFlatten_X]
        ring
      · simp only [h₁ i h, PowerSeries.C_apply, extendCoeffwise, RingHom.comp_apply, map_C,
          sumFlatten_C_C]⟩
  have h2 : (substAlgHom ha).toRingHom.comp θ.toRingHom = φ := hφ _ ⟨fun f => by
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom,
        constantCoeff_subst_of_constantCoeff_zero ha (fun _ => by simp), hc], fun i => by
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      split_ifs with h
      · subst h
        rw [h₀, PowerSeries.C_apply, PowerSeries.X_apply, map_add, map_mul,
          coe_substAlgHom, subst_C, subst_X ha]
      · rw [h₁ i h, PowerSeries.C_apply, coe_substAlgHom, subst_C]⟩
  have h := congrArg (fun ψ : K →+* MvPowerSeries (Unit ⊕ Unit) K => ψ g) (h1.trans h2.symm)
  simpa using h

end GroupLaw

end Singularity

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

open Monomialization.IsRegularLocalChart in
/-- **Lemma 20.1.3(c) and Lemma 20.1.8(a)**, the `p`-basis. Let `C` be a regular local chart of `L` and `B_k` a finite `p`-basis of `k`. Then `B_k` together with the coordinates `ξ` of `C` is a `p`-basis of `L`, and the two parts are disjoint. Since `ξ` is a separating transcendence basis of `L / k` (Lemma 13.3.3(a)), this is Theorem 3.2.4(a). -/
theorem IsRegularLocalChart.isPBasis_union_coord {p : ℕ} [Fact p.Prime] [CharP k p]
    [DecidableEq L] (hC : IsRegularLocalChart L C) {B : Finset k}
    (hB : IsPBasis (⊥ : Subfield k) p B) :
    IsPBasis (⊥ : Subfield L) p (B.image (algebraMap k L) ∪ Finset.univ.image (coordIn hC)) ∧
      Disjoint (B.image (algebraMap k L)) (Finset.univ.image (coordIn hC)) := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  have := isSeparable_adjoin_coordIn hC
  exact isPBasis_union_of_algebraicIndependent (t := coordIn hC) (isTranscendenceBasis_coord hC).1 hB

open Monomialization.IsRegularLocalChart in
/-- **Lemma 20.1.3(c)**, the dual derivations. For a regular local chart `C` of `L` there is exactly one family of `k`-derivations `∂_l` of `L` with `∂_l(ξ_m) = 1` for `l = m` and `0` otherwise. These are the derivations of Definition 20.1.6(b) (`Charts.isFull_iff_logDual`). The derivations are the partial derivatives of Lemma 13.3.6, and no hypothesis on `k` is needed. -/
theorem IsRegularLocalChart.existsUnique_derivation_dual (hC : IsRegularLocalChart L C) :
    ∃! D : C.Idx → Derivation k L L,
      ∀ l m, D l (ofAmbient L (C.coord m)) = if l = m then 1 else 0 := by
  classical
  refine ⟨partialCoord hC, fun l m => ?_, fun D hD => funext fun l => ?_⟩
  · rw [ofAmbient_coord hC, partialCoord_coordIn hC m l]
    exact if_congr eq_comm rfl rfl
  · refine sub_eq_zero.1 (derivation_eq_zero_of_map_coordIn hC _ fun m => ?_)
    rw [Derivation.sub_apply, ← ofAmbient_coord hC, hD, ofAmbient_coord hC,
      partialCoord_coordIn hC m l, if_congr eq_comm rfl rfl, sub_self]

open Monomialization.IsRegularLocalChart in
/-- **Lemma 20.1.8(b)**. Let `k` be F-finite of characteristic `p` and `C` a regular local chart of `L`. Along each coordinate `ξ_l` there is exactly one coordinate translation: a `k`-algebra map `α : L → L[[X]]` with constant term the identity, `α(ξ_l) = ξ_l + n_l X` and `α(ξ_m) = ξ_m` for `m ≠ l`. The map is the one of Theorem 18.2.4 for the `p`-basis `B_k ∪ ξ` of `L` that fixes `B_k`. It fixes `k` because it fixes `B_k`, and conversely a `k`-algebra map fixes `B_k`, which gives uniqueness. -/
theorem IsRegularLocalChart.existsUnique_isCoordinateTranslation {p : ℕ} [Fact p.Prime]
    [CharP k p] (hk : IsFFiniteField k p) (hC : IsRegularLocalChart L C) (l : C.Idx) :
    ∃! α : L →ₐ[k] PowerSeries L, IsCoordinateTranslation L C l α := by
  classical
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  obtain ⟨B, hB⟩ := isFFiniteField_iff_hasPBasis.mp hk
  obtain ⟨hU, hdisj⟩ := hC.isPBasis_union_coord hB
  set S := B.image (algebraMap k L) ∪ Finset.univ.image (coordIn hC)
  have hinj : Function.Injective (coordIn hC) := (isTranscendenceBasis_coord hC).1.injective
  have hne : ∀ c ∈ B, algebraMap k L c ≠ coordIn hC l := fun c hc h =>
    Finset.disjoint_left.1 hdisj (Finset.mem_image_of_mem _ hc)
      (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ l))
  let P : S → PowerSeries L := fun b => if (b : L) = coordIn hC l then
    PowerSeries.C (coordIn hC l) + PowerSeries.C (normalizerIn hC l) * PowerSeries.X
    else PowerSeries.C (b : L)
  obtain ⟨θ, ⟨h0, h1⟩, hu⟩ := (IsPBasis.isRingPBasis hU).existsUnique_ringHom_mvPowerSeries
    (σ := Unit) P fun b => by
      change PowerSeries.constantCoeff (P b) = (b : L)
      by_cases h : (b : L) = coordIn hC l
      · simp [P, h]
      · simp [P, h]
  have hP : ∀ b : S, (b : L) ≠ coordIn hC l → θ b = PowerSeries.C (b : L) := fun b h => by
    rw [h1 b]; simp [P, h]
  have hk' : ∀ c, θ (algebraMap k L c) = MvPowerSeries.C (algebraMap k L c) :=
    map_algebraMap_eq_C_of_isPBasis hB θ h0 fun c hc =>
      hP ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc)⟩ (hne c hc)
  let α : L →ₐ[k] PowerSeries L :=
    { θ with commutes' := fun c => (hk' c).trans (MvPowerSeries.algebraMap_apply).symm }
  have hmem : ∀ m, coordIn hC m ∈ S := fun m =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ m))
  have hα : IsCoordinateTranslation L C l α :=
    { constantCoeff_eq := h0
      map_self := by
        rw [ofAmbient_coord hC, ofAmbient_normalizer hC]
        exact (h1 ⟨_, hmem l⟩).trans (by simp [P])
      map_other := fun m hm => by
        rw [ofAmbient_coord hC]
        exact hP ⟨_, hmem m⟩ fun h => hm (hinj h) }
  refine ⟨α, hα, fun α' hα' => AlgHom.toRingHom_injective (hu _ ⟨hα'.constantCoeff_eq, ?_⟩)⟩
  rintro ⟨b, hb⟩
  rcases Finset.mem_union.1 hb with hb | hb
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hb
    change α' (algebraMap k L c) = _
    rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply]
    simp only [P, hne c hc, ite_false]
    rfl
  · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hb
    change α' (coordIn hC m) = _
    by_cases hm : m = l
    · subst hm
      have h := hα'.map_self
      rw [ofAmbient_coord hC, ofAmbient_normalizer hC] at h
      rw [h]
      simp [P]
    · have h := hα'.map_other m hm
      have hml : coordIn hC m ≠ coordIn hC l := fun h => hm (hinj h)
      rw [ofAmbient_coord hC] at h
      rw [h]
      simp [P, hml]

open Monomialization.IsRegularLocalChart in
/-- A coordinate translation along `ξ_l` fixes every member of the `p`-basis `B_k ∪ ξ` of `L` other than `ξ_l`: it fixes `k` and the other coordinates. -/
theorem IsCoordinateTranslation.map_of_mem_pBasis [DecidableEq L] {l : C.Idx}
    {α : L →ₐ[k] PowerSeries L} (hC : IsRegularLocalChart L C)
    (h : IsCoordinateTranslation L C l α) {B : Finset k} {b : L}
    (hb : b ∈ B.image (algebraMap k L) ∪ Finset.univ.image (coordIn hC))
    (hbl : b ≠ coordIn hC l) : α b = PowerSeries.C b := by
  rcases Finset.mem_union.1 hb with hb | hb
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hb
    rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply]
    rfl
  · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hb
    have hm : m ≠ l := fun hml => hbl (hml ▸ rfl)
    rw [← ofAmbient_coord hC]
    exact h.map_other m hm

open Monomialization.IsRegularLocalChart in
/-- **Lemma 20.1.8(c)**, non-monomial and residue coordinates. Over an F-finite `k`, the coordinate translation along a non-monomial or residue coordinate `ξ_l` of a regular local chart, for which `n_l = 1`, is iterative (Definition 18.2.2): `α^{(t)} ∘ α^{(s)} = α^{(s + t)}`, by `Singularity.HasseSchmidtMap.isIterative_iff`. This is Corollary 18.2.6(b) for the `p`-basis `B_k ∪ ξ`, with step `1`. -/
theorem IsCoordinateTranslation.isIterative {p : ℕ} [Fact p.Prime] [CharP k p]
    (hk : IsFFiniteField k p) (hC : IsRegularLocalChart L C) {m : Fin C.c ⊕ Fin C.s}
    {α : L →ₐ[k] PowerSeries L} (h : IsCoordinateTranslation L C (Sum.inr m) α) :
    h.toHasseSchmidtMap.IsIterative := by
  classical
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  obtain ⟨B, hB⟩ := isFFiniteField_iff_hasPBasis.mp hk
  obtain ⟨hU, -⟩ := hC.isPBasis_union_coord hB
  have hmem : coordIn hC (Sum.inr m) ∈
      B.image (algebraMap k L) ∪ Finset.univ.image (coordIn hC) :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hn : normalizerIn hC (Sum.inr m) = 1 := Subtype.ext rfl
  refine HasseSchmidtMap.isIterative_of_isRingPBasis (IsPBasis.isRingPBasis hU) _ ⟨_, hmem⟩ 1
    ?_ (fun j hj => h.map_of_mem_pBasis hC j.2 fun e => hj (Subtype.ext e))
    ((map_one _).trans (map_one _).symm)
  have h1 := h.map_self
  rw [ofAmbient_coord hC, ofAmbient_normalizer hC, hn] at h1
  exact h1

open Monomialization.IsRegularLocalChart in
/-- **Lemma 20.1.8(c)**, monomial coordinates. Over an F-finite `k`, the coordinate translation along a monomial coordinate `ξ_l = z_l` of a regular local chart, for which `n_l = ξ_l`, has the multiplicative law `α^{(t)} ∘ α^{(s)} = α^{(s + t + st)}`: applying `α` coefficientwise in `t` to `α(g)` in `s` gives `α(g)` with `s + t + st` substituted for `s`. -/
theorem IsCoordinateTranslation.extendCoeffwise_eq_subst {p : ℕ} [Fact p.Prime] [CharP k p]
    (hk : IsFFiniteField k p) (hC : IsRegularLocalChart L C) {i : Fin C.r}
    {α : L →ₐ[k] PowerSeries L} (h : IsCoordinateTranslation L C (Sum.inl i) α) (g : L) :
    extendCoeffwise α.toRingHom (α g) =
      MvPowerSeries.subst (fun _ : Unit => (MvPowerSeries.X (Sum.inl ()) +
        MvPowerSeries.X (Sum.inr ()) + MvPowerSeries.X (Sum.inl ()) * MvPowerSeries.X (Sum.inr ()) :
          MvPowerSeries (Unit ⊕ Unit) L)) (α g) := by
  classical
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  obtain ⟨B, hB⟩ := isFFiniteField_iff_hasPBasis.mp hk
  obtain ⟨hU, -⟩ := hC.isPBasis_union_coord hB
  have hmem : coordIn hC (Sum.inl i) ∈
      B.image (algebraMap k L) ∪ Finset.univ.image (coordIn hC) :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hn : normalizerIn hC (Sum.inl i) = coordIn hC (Sum.inl i) := Subtype.ext rfl
  refine HasseSchmidtMap.extendCoeffwise_eq_subst_of_isRingPBasis (IsPBasis.isRingPBasis hU)
    h.toHasseSchmidtMap ⟨_, hmem⟩ ?_ (fun j hj => h.map_of_mem_pBasis hC j.2
      fun e => hj (Subtype.ext e)) g
  have h1 := h.map_self
  rw [ofAmbient_coord hC, ofAmbient_normalizer hC, hn] at h1
  exact h1

/-! ### The logarithmic Jacobian -/

section LogJacobian

open Monomialization.IsRegularLocalChart

variable {C' : Chart k κ}

/-- **Definition 20.1.6(b)**, existence. Let `C'` be a regular local chart of `L`. The matrix `(n'_m ∂'_m(ξ_l) / n_l)`, with the `k`-derivations `∂'_m` dual to the coordinates of `C'`, expresses the logarithmic differentials of the coordinates of `C` in those of `C'` in `Ω_{L/k}`. Here `n'_m ∂'_m` is the log-dual derivation `Monomialization.IsRegularLocalChart.logDual` of Lemma 13.3.6. -/
theorem isLogJacobianMatrix_logDual (hC' : IsRegularLocalChart L C') (e : C.Idx ≃ C'.Idx) :
    IsLogJacobianMatrix L C C' e (Matrix.of fun l m =>
      (ofAmbient L (C.normalizer l))⁻¹ * logDual hC' (e m) (ofAmbient L (C.coord l))) := by
  intro l
  rw [derivation_eq_sum_logDual hC' (KaehlerDifferential.D k L) (ofAmbient L (C.coord l)),
    Finset.smul_sum, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.of_apply, ofAmbient_normalizer hC', ofAmbient_coord hC', smul_smul, smul_smul]
  congr 1
  ring

/-- **Definition 20.1.6(b)**, uniqueness. The logarithmic Jacobian matrix of `C` with respect to a regular local chart `C'` is `(n'_m ∂'_m(ξ_l) / n_l)`. Apply the log-dual derivations of `C'`, through `Ω_{L/k}`, to the defining equations. -/
theorem IsLogJacobianMatrix.eq_logDual (hC' : IsRegularLocalChart L C') {e : C.Idx ≃ C'.Idx}
    {M : Matrix C.Idx C.Idx L} (h : IsLogJacobianMatrix L C C' e M) :
    M = Matrix.of fun l m =>
      (ofAmbient L (C.normalizer l))⁻¹ * logDual hC' (e m) (ofAmbient L (C.coord l)) := by
  ext l m
  have h1 := congrArg (logDual hC' (e m)).liftKaehlerDifferential (h l)
  simp only [map_smul, map_sum, Derivation.liftKaehlerDifferential_comp_D, ofAmbient_coord hC',
    ofAmbient_normalizer hC', logDual_coord, e.apply_eq_iff_eq, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, inv_mul_cancel₀ (normalizerIn_ne_zero hC' _),
    mul_one] at h1
  rw [Matrix.of_apply, h1]

/-- **Definition 20.1.6**, the two forms of fullness. The field `L` is full exactly when some monomial chart `C` has a bound `ε > 0` with `ε ≤ |det (n'_m ∂'_m(ξ_l) / n_l)|` for every monomial chart `C'` that dominates `C` and every bijection of the coordinates, where `∂'_m` are the `k`-derivations of `L` dual to the coordinates of `C'` (Lemma 20.1.3(c)). -/
theorem isFull_iff_logDual :
    IsFull L ↔ ∃ C : Chart k κ, IsMonomialChart L C ∧ ∃ ε : NNReal, 0 < ε ∧
      ∀ C' : Chart k κ, ∀ hC' : IsMonomialChart L C', C'.Dominates C → ∀ e : C.Idx ≃ C'.Idx,
        ε ≤ absVal (((Matrix.of fun l m => (ofAmbient L (C.normalizer l))⁻¹ *
          logDual hC'.toIsRegularLocalChart (e m) (ofAmbient L (C.coord l))).det : L) :
            HahnSeries ℝ κ) := by
  constructor
  · rintro ⟨C, hC, ε, hε, h⟩
    exact ⟨C, hC, ε, hε, fun C' hC' hd e =>
      h C' hC' hd e _ (isLogJacobianMatrix_logDual hC'.toIsRegularLocalChart e)⟩
  · rintro ⟨C, hC, ε, hε, h⟩
    refine ⟨C, hC, ε, hε, fun C' hC' hd e M hM => ?_⟩
    rw [hM.eq_logDual hC'.toIsRegularLocalChart]
    exact h C' hC' hd e

end LogJacobian

end Singularity.Charts
