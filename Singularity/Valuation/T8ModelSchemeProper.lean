/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Singularity.Valuation.T8FundamentalLocus
import Singularity.Valuation.T8ModelSchemeSeparated

/-!
# The scheme of a complete model is proper

This file is a part of the Lean work on Target T8. It proves one step of box S5b of milestone S16 (#686). The file `Singularity/Valuation/T8ModelSchemeSeparated.lean` shows that the scheme of a model `M` is a variety over `k`. This file shows that the scheme of a complete model is proper over `k`. This is part 2 of Proposition 12.14.5 of Volume 9 of the handbook. It also proves the converse: if the scheme of a model is universally closed over `k`, then the model is complete.

The proof uses the valuative criterion of Mathlib. The scheme is separated, quasi-compact and of finite type over `k`, so only the existence part of the criterion is needed. Let `R` be a valuation ring with fraction field `L`, and let `Spec L ⟶ X` and `Spec R ⟶ Spec k` form a square over `k`. The point of `Spec L` lies in a chart `Spec A`, so the map comes from a ring map `φ : A → L`. Let `P` be the kernel of `φ`. Then `φ` extends to a map `π : A_P → L`, where `A_P` is the local ring of `A` at `P` in `K`.

The elements `z ∈ A_P` with `π z ∈ R` form a local subring of `K` (`isLocalRing_preimageSubring`). A valuation ring `W` of `K` dominates it. The model is complete, so `W` contains a chart `A'`. The next step is to show that `A' ⊆ A_P`. Let `W₁` be the elements `z` of `K` such that `z` times the kernel of `π` stays in the ideal of `W` that the kernel generates (`kernelSubring`). This is a valuation ring that contains `W` and `A_P`, and no element of `P` is a unit of `W₁`. The model is separated, so `A'` is in the local ring of `A` at the center of `W₁`, and this local ring is in `A_P`. Each `z ∈ A_P ∩ W` has `π z ∈ R`, so `π` maps `A'` to `R`. The lift is the map `Spec R ⟶ Spec A'` of this ring map, followed by the chart. The two charts meet in `Spec (A ⊔ A')`, and the map `π` on `A ⊔ A'` shows that the lift is compatible with `φ`.

For the converse, let `V` be a valuation ring of `K` that contains `k`. The generic point `Spec K ⟶ X` lifts to a map `Spec V ⟶ X`. The closed point of `Spec V` goes to a chart `Spec A`, so all of `Spec V` goes to `Spec A`. The lift is the identity in `K`, so `A ⊆ V`.

## Main results

* `isLocalRing_preimageSubring`, `exists_valuationSubring`: the preimage of a valuation ring under a map from a local ring to a field is a local ring, and a valuation ring of `K` dominates it.
* `exists_valuationSubring_le`: a valuation ring that contains `W` and `A_P`, in which no element of the kernel of `π` is a unit.
* `exists_chart_le_localSubalgebra`: for a complete model, a chart `A'` with `A' ⊆ A_P` and `π (A') ⊆ R`.
* `valuativeCriterion_existence_modelToSpec`: the existence part of the valuative criterion for the scheme of a complete model.
* `universallyClosed_modelToSpec`, `isProper_modelToSpec`: the scheme of a complete model is universally closed and proper over `k`.
* `isCompleteModel_of_universallyClosed`, `isProper_modelToSpec_iff`: a model whose scheme is universally closed over `k` is complete, so the scheme of a model is proper if and only if the model is complete.

## The choices

The valuative criterion of Mathlib asks for a lift for each valuation ring `R` and each square, not only for the valuation rings of `K`. So the proof works with a point of the scheme and a map of its local ring to a field `L`, and it builds the valuation ring `W` of `K` from the valuation ring `R` of `L`. The valuation ring `R` is a type with a map to `L`. The proof turns its image into a valuation subring of `L`. The lift is built from ring maps on two charts. It does not use the stalks or the residue fields of the scheme.

## What is not proved

This file does not prove that the scheme of a complete normal model is normal. It does not compare morphisms of schemes with maps between models.

## References

* [Har] R. Hartshorne, *Algebraic geometry*, Graduate Texts in Mathematics 52, 1977, Chapter II, Section 4.
* [ZS60] O. Zariski and P. Samuel, *Commutative algebra, Volume II*, 1960, Chapter VI, Section 17.
* The handbook, Volume 9, Proposition 12.14.5.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace Singularity.T8ModelSchemeProper

open T8Statements T8ModelGlue T8ModelSchemeGlue T8ModelSchemeData T8ModelScheme
  T8ModelSchemeSeparated T8FundamentalLocus

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-! ### Valuation rings over a local ring with a map to a field -/

section Algebra

/-- An element `x` of a subring `S` of the field `K` is a unit of `S` if and only if `x ≠ 0` and `x⁻¹ ∈ S`. -/
theorem isUnit_subring_iff {S : Subring K} (x : S) :
    IsUnit x ↔ (x : K) ≠ 0 ∧ (x : K)⁻¹ ∈ S := by
  constructor
  · rintro ⟨u, rfl⟩
    have h : ((u : S) : K) * ((u⁻¹ : Sˣ) : S) = 1 := congrArg (fun y : S => (y : K)) u.mul_inv
    refine ⟨left_ne_zero_of_mul_eq_one h, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right h]
    exact ((u⁻¹ : Sˣ) : S).2
  · rintro ⟨h0, hinv⟩
    refine isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
    change (x : K) * (x : K)⁻¹ = 1
    exact mul_inv_cancel₀ h0

variable {L : Type u} [Field L] {O : Subalgebra k K} (π : O →+* L) (Rv : ValuationSubring L)

/-- If `π z ≠ 0` implies that `z` is a unit of `O`, then `π` carries the inverse of such a `z` in `O` to the inverse of `π z`. -/
theorem map_inv_eq (hπ : ∀ z : O, π z ≠ 0 → (z : K)⁻¹ ∈ O) (z : O) (hz : π z ≠ 0) :
    π ⟨(z : K)⁻¹, hπ z hz⟩ = (π z)⁻¹ := by
  have hz0 : (z : K) ≠ 0 := fun h => hz (by rw [show z = 0 from Subtype.ext h, map_zero])
  have h : z * ⟨(z : K)⁻¹, hπ z hz⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hz0)
  have h' := congrArg π h
  rw [map_mul, map_one] at h'
  exact eq_inv_of_mul_eq_one_right h'

/-- The elements `z` of `O` with `π z ∈ Rv`, as a subring of `K`. -/
def preimageSubring : Subring K :=
  (Rv.toSubring.comap π).map (O.val : O →+* K)

theorem mem_preimageSubring {z : K} :
    z ∈ preimageSubring π Rv ↔ ∃ y : O, π y ∈ Rv ∧ (y : K) = z :=
  Subring.mem_map

variable {π Rv}

variable (hπ : ∀ z : O, π z ≠ 0 → (z : K)⁻¹ ∈ O)
include hπ

/-- If `π y` is a unit of `Rv`, then `y` is a unit of the preimage of `Rv`. -/
theorem inv_mem_preimageSubring (y : O) (hu : Rv.valuation (π y) = 1) :
    (y : K) ≠ 0 ∧ (y : K)⁻¹ ∈ preimageSubring π Rv := by
  have hy : π y ≠ 0 := fun h => by simp [h] at hu
  refine ⟨fun h => hy (by rw [show y = 0 from Subtype.ext h, map_zero]), ?_⟩
  refine (mem_preimageSubring π Rv).mpr ⟨⟨_, hπ y hy⟩, ?_, rfl⟩
  rw [map_inv_eq π hπ y hy, ← Rv.valuation_le_one_iff, map_inv₀, hu, inv_one]

/-- **The preimage of a valuation ring is local.** -/
theorem isLocalRing_preimageSubring : IsLocalRing (preimageSubring π Rv) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  obtain ⟨y, hy, hya⟩ := (mem_preimageSubring π Rv).mp a.2
  rcases (Rv.valuation_le_one_iff _).mpr hy |>.lt_or_eq with hlt | heq
  · right
    have h1 : Rv.valuation (π (1 - y)) = 1 := by
      rw [map_sub, map_one]
      exact Valuation.map_one_sub_of_lt _ hlt
    refine (isUnit_subring_iff _).mpr ?_
    have : ((1 - a : preimageSubring π Rv) : K) = ((1 - y : O) : K) := by
      simp [hya]
    rw [this]
    exact inv_mem_preimageSubring hπ (1 - y) h1
  · left
    refine (isUnit_subring_iff _).mpr ?_
    rw [← hya]
    exact inv_mem_preimageSubring hπ y heq

/-- **A valuation ring of `K` over the preimage of `Rv`.** There is a valuation ring `W` of `K` that contains each `z ∈ O` with `π z ∈ Rv`. Each `z ∈ O ∩ W` has `π z ∈ Rv`, and each `t ∈ O` with `π t = 0` is in the maximal ideal of `W`. -/
theorem exists_valuationSubring :
    ∃ W : ValuationSubring K, (∀ y : O, π y ∈ Rv → (y : K) ∈ W) ∧
      (∀ z : O, (z : K) ∈ W → π z ∈ Rv) ∧
      (∀ t : O, π t = 0 → W.valuation t < 1) := by
  have := isLocalRing_preimageSubring hπ (Rv := Rv)
  obtain ⟨W, hle, hloc⟩ := (LocalSubring.mk (preimageSubring π Rv)).exists_le_valuationSubring
  have hD : ∀ y : O, π y ∈ Rv → (y : K) ∈ preimageSubring π Rv := fun y hy =>
    (mem_preimageSubring π Rv).mpr ⟨y, hy, rfl⟩
  have hW : ∀ y : O, π y ∈ Rv → (y : K) ∈ W := fun y hy => hle (hD y hy)
  -- An element of `O` over a nonunit of `Rv` is a nonunit of `W`.
  have hlt : ∀ y : O, (hy : π y ∈ Rv) → Rv.valuation (π y) < 1 → W.valuation y < 1 := by
    intro y hy hlt
    refine ((W.valuation_le_one_iff _).mpr (hW y hy)).lt_of_ne fun heq => ?_
    have hu : IsUnit (⟨y, hW y hy⟩ : W) := (W.valuation_eq_one_iff _).mpr heq
    have hu' : IsUnit (⟨y, hD y hy⟩ : preimageSubring π Rv) :=
      hloc.map_nonunit (⟨y, hD y hy⟩ : preimageSubring π Rv) hu
    obtain ⟨hy0, hinv⟩ := (isUnit_subring_iff _).mp hu'
    obtain ⟨y', hy', hyy'⟩ := (mem_preimageSubring π Rv).mp hinv
    have h1 : y * y' = 1 := Subtype.ext (by
      change (y : K) * y' = 1
      rw [hyy', mul_inv_cancel₀ hy0])
    have h2 : Rv.valuation (π y) * Rv.valuation (π y') = 1 := by
      rw [← Valuation.map_mul, ← map_mul, h1, map_one, Valuation.map_one]
    have h3 : Rv.valuation (π y') ≤ 1 := (Rv.valuation_le_one_iff _).mpr hy'
    have h4 : Rv.valuation (π y) * Rv.valuation (π y') < 1 :=
      (mul_le_of_le_one_right' h3).trans_lt hlt
    exact h4.ne h2
  refine ⟨W, hW, fun z hz => ?_,
    fun t ht => hlt t (by rw [ht]; exact Rv.zero_mem) (by simp [ht])⟩
  by_contra hzR
  have hzπ : π z ≠ 0 := fun h => hzR (by rw [h]; exact Rv.zero_mem)
  have hz0 : (z : K) ≠ 0 := fun h => hzπ (by rw [show z = 0 from Subtype.ext h, map_zero])
  have hgt : 1 < Rv.valuation (π z) := not_le.mp fun h => hzR ((Rv.valuation_le_one_iff _).mp h)
  have hinv : Rv.valuation (π ⟨(z : K)⁻¹, hπ z hzπ⟩) < 1 := by
    rw [map_inv_eq π hπ z hzπ, map_inv₀]
    exact inv_lt_one_of_one_lt₀ hgt
  have hinvR : π ⟨(z : K)⁻¹, hπ z hzπ⟩ ∈ Rv := (Rv.valuation_le_one_iff _).mp hinv.le
  have h1 := hlt _ hinvR hinv
  have h2 : W.valuation (z : K) ≤ 1 := (W.valuation_le_one_iff _).mpr hz
  have h3 : W.valuation (z : K) * W.valuation (z : K)⁻¹ = 1 := by
    rw [← Valuation.map_mul, mul_inv_cancel₀ hz0, Valuation.map_one]
  exact ((mul_le_of_le_one_left' h2).trans_lt h1).ne h3

omit hπ

variable (π)

/-- The elements `z` of `K` such that for each `t ∈ O` with `π t = 0`, the element `z t` has valuation at most the valuation of some `t' ∈ O` with `π t' = 0`. It is a subring of `K` that contains `W` and `O`. -/
def kernelSubring (W : ValuationSubring K) : Subring K where
  carrier :=
    {z | ∀ t : O, π t = 0 → ∃ t' : O, π t' = 0 ∧ W.valuation (z * t) ≤ W.valuation t'}
  zero_mem' t _ := ⟨0, map_zero π, by simp⟩
  one_mem' t ht := ⟨t, ht, by simp⟩
  add_mem' := by
    intro a b ha hb t ht
    obtain ⟨t₁, ht₁, h₁⟩ := ha t ht
    obtain ⟨t₂, ht₂, h₂⟩ := hb t ht
    have h : W.valuation ((a + b) * t) ≤ max (W.valuation t₁) (W.valuation t₂) := by
      rw [add_mul]
      exact (Valuation.map_add _ _ _).trans (max_le_max h₁ h₂)
    rcases le_total (W.valuation (t₁ : K)) (W.valuation (t₂ : K)) with h' | h'
    · exact ⟨t₂, ht₂, h.trans (max_le h' le_rfl)⟩
    · exact ⟨t₁, ht₁, h.trans (max_le le_rfl h')⟩
  neg_mem' := by
    intro a ha t ht
    obtain ⟨t', ht', h⟩ := ha t ht
    exact ⟨t', ht', by rwa [neg_mul, Valuation.map_neg]⟩
  mul_mem' := by
    intro a b ha hb t ht
    obtain ⟨t₂, ht₂, h₂⟩ := hb t ht
    obtain ⟨t₁, ht₁, h₁⟩ := ha t₂ ht₂
    refine ⟨t₁, ht₁, ?_⟩
    calc W.valuation (a * b * t) = W.valuation a * W.valuation (b * t) := by
          rw [mul_assoc, Valuation.map_mul]
      _ ≤ W.valuation a * W.valuation (t₂ : K) := mul_le_mul_right h₂ _
      _ = W.valuation (a * t₂) := (Valuation.map_mul _ _ _).symm
      _ ≤ W.valuation (t₁ : K) := h₁

/-- **A valuation ring over `W` and `O`.** If each `t ∈ O` with `π t = 0` is in the maximal ideal of `W`, then there is a valuation ring `W₁ ⊇ W` of `K` that contains `O`, such that no nonzero `t ∈ O` with `π t = 0` is a unit of `W₁`. -/
theorem exists_valuationSubring_le (W : ValuationSubring K)
    (hW : ∀ t : O, π t = 0 → W.valuation t < 1) :
    ∃ W₁ : ValuationSubring K, W ≤ W₁ ∧ (∀ y : O, (y : K) ∈ W₁) ∧
      ∀ t : O, π t = 0 → (t : K) ≠ 0 → (t : K)⁻¹ ∉ W₁ := by
  have hWS : W.toSubring ≤ kernelSubring π W := fun w hw t ht =>
    ⟨t, ht, by
      rw [Valuation.map_mul]
      exact mul_le_of_le_one_left' ((W.valuation_le_one_iff _).mpr hw)⟩
  refine ⟨W.ofLE _ hWS, hWS,
    fun y t ht => ⟨y * t, by rw [map_mul, ht, mul_zero], le_rfl⟩, ?_⟩
  intro t ht ht0 hinv
  obtain ⟨t', ht', h⟩ := hinv t ht
  rw [inv_mul_cancel₀ ht0, Valuation.map_one] at h
  exact (h.trans_lt (hW t' ht')).false

end Algebra

/-! ### A chart through the center -/

section Chart

variable {L : Type u} [Field L] {M : Set (Subalgebra k K)} {A : Subalgebra k K}
  {P : PrimeSpectrum A} {π : localSubalgebra A P →+* L} {Rv : ValuationSubring L}

/-- **A chart of a complete model over a point with values in a valuation ring.** Let `A` be a chart of a complete model `M` and `P` a prime of `A`. Let `π : A_P → L` be a ring map to a field that is zero on `P`, such that each `z` with `π z ≠ 0` is a unit of `A_P`. Let `Rv` be a valuation ring of `L` that contains the image of `k`. Then there is a chart `A'` of `M` with `A' ⊆ A_P` and `π (A') ⊆ Rv`.

Take a valuation ring `W` of `K` over the preimage of `Rv` in `A_P`. The model is complete, so `W` contains a chart `A'`. A larger valuation ring `W₁` contains `W` and `A_P`, and its maximal ideal meets `A` in `P`. The model is separated, so `A'` is in the local ring of `A` at the center of `W₁`, which is `A_P`. -/
theorem exists_chart_le_localSubalgebra (hC : IsCompleteModel k M) (hAM : A ∈ M)
    (hπ : ∀ z : localSubalgebra A P, π z ≠ 0 → (z : K)⁻¹ ∈ localSubalgebra A P)
    (hP : ∀ s : A, s ∈ P.asIdeal → π ⟨s, le_localSubalgebra A P s.2⟩ = 0)
    (hk : ∀ c : k, π (algebraMap k _ c) ∈ Rv) :
    ∃ A' ∈ M, ∃ h : A' ≤ localSubalgebra A P,
      ∀ a : A', π (Subalgebra.inclusion h a) ∈ Rv := by
  obtain ⟨W, hW, hWR, hWt⟩ := exists_valuationSubring hπ (Rv := Rv)
  obtain ⟨W₁, hWW₁, hOW₁, hW₁⟩ := exists_valuationSubring_le π W hWt
  obtain ⟨A', hA'M, hA'W⟩ := hC.2 W fun c => hW _ (hk c)
  have hsep := hC.1.2.2.2 A' hA'M A hAM W₁ (fun a => hWW₁ (hA'W a))
    (fun a => hOW₁ ⟨a, le_localSubalgebra A P a.2⟩)
  have hle : A' ≤ localSubalgebra A P := by
    intro z hz
    obtain ⟨a, ha, s, hs, hs0, hsinv, rfl⟩ := hsep hz
    refine ⟨⟨a, ha⟩, ⟨s, hs⟩, fun hsP => hW₁ _ (hP ⟨s, hs⟩ hsP) hs0 hsinv, rfl⟩
  exact ⟨A', hA'M, hle, fun a => hWR _ (hA'W a)⟩

end Chart

/-! ### The valuative criterion -/

section Proper

variable {M : Set (Subalgebra k K)} (hM : IsModel k M)

/-- Two maps `Spec (A ⊔ B) ⟶ Spec A ⟶ X` and `Spec (A ⊔ B) ⟶ Spec B ⟶ X` through two charts of a model agree. -/
theorem spec_incl_modelChartι (A B : M) :
    Spec.map (incl (le_sup_left (a := (A : Subalgebra k K)) (b := B))) ≫
        modelChartι hM A =
      Spec.map (incl (le_sup_right (a := (A : Subalgebra k K)) (b := B))) ≫
        modelChartι hM B := by
  rw [← modelChartPullbackIso_hom_fst hM A B, ← modelChartPullbackIso_hom_snd hM A B,
    Category.assoc, Category.assoc, pullback.condition]

/-- **The existence part of the valuative criterion for the scheme of a complete model.** -/
theorem valuativeCriterion_existence_modelToSpec (hC : IsCompleteModel k M) :
    ValuativeCriterion.Existence (modelToSpec hM) := by
  rintro ⟨R, L, i₁, i₂, ⟨w⟩⟩
  -- The map `i₁` factors through a chart `Spec A`.
  obtain ⟨A, y, hy⟩ := exists_chartι_eq _ (fg_of_isModel hM) (i₁ default)
  have hrange : Set.range i₁ ⊆ Set.range (modelChartι hM A) := by
    rintro _ ⟨p, rfl⟩
    rw [Subsingleton.elim p default]
    exact ⟨y, hy⟩
  set φ := Spec.preimage (IsOpenImmersion.lift (modelChartι hM A) i₁ hrange) with hφdef
  have hφ : Spec.map φ ≫ modelChartι hM A = i₁ := by
    rw [hφdef, Spec.map_preimage, IsOpenImmersion.lift_fac]
  set ψ := Spec.preimage i₂ with hψdef
  have hψ : Spec.map ψ = i₂ := Spec.map_preimage i₂
  have hsq : CommRingCat.ofHom (algebraMap k A) ≫ φ =
      ψ ≫ CommRingCat.ofHom (algebraMap R L) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, hψ, ← w, ← hφ, Category.assoc, modelChartι_modelToSpec]
    rfl
  -- The ring map `φ : A → L` extends to the local ring `A_P` at its kernel `P`.
  obtain ⟨P, hP⟩ : ∃ P : PrimeSpectrum (A : Subalgebra k K), P.asIdeal = RingHom.ker φ.hom :=
    ⟨⟨_, RingHom.ker_isPrime _⟩, rfl⟩
  have hmem : ∀ a, a ∈ P.asIdeal ↔ φ.hom a = 0 := fun a => by rw [hP]; exact RingHom.mem_ker
  have := isLocalization_localSubalgebra (A : Subalgebra k K) P
  let π : localSubalgebra (A : Subalgebra k K) P →+* L :=
    IsLocalization.lift (M := P.asIdeal.primeCompl) (g := φ.hom) fun s =>
      isUnit_iff_ne_zero.mpr fun h => s.2 ((hmem _).mpr h)
  have hπA : ∀ a : (A : Subalgebra k K), π ⟨a, le_localSubalgebra _ P a.2⟩ = φ.hom a :=
    fun a => IsLocalization.lift_eq (M := P.asIdeal.primeCompl) _ a
  have hπ : ∀ z : localSubalgebra (A : Subalgebra k K) P, π z ≠ 0 →
      (z : K)⁻¹ ∈ localSubalgebra (A : Subalgebra k K) P := by
    intro z hz
    obtain ⟨a, s, hs, hzas⟩ := z.2
    have hs0 : (s : K) ≠ 0 := coe_ne_zero_of_not_mem _ hs
    have hzs : z * ⟨s, le_localSubalgebra _ P s.2⟩ = ⟨a, le_localSubalgebra _ P a.2⟩ :=
      Subtype.ext (by
        change (z : K) * s = a
        rw [hzas, div_mul_cancel₀ _ hs0])
    have ha : a ∉ P.asIdeal := by
      intro ha
      have h := congrArg π hzs
      rw [map_mul, hπA, hπA, (hmem _).mp ha] at h
      exact hz ((mul_eq_zero.mp h).resolve_right fun h' => hs ((hmem _).mpr h'))
    exact ⟨s, a, ha, by rw [hzas, inv_div]⟩
  -- The valuation ring `R` as a valuation subring of `L`.
  let Rv : ValuationSubring L :=
    ⟨(algebraMap R L).range, ValuationRing.isInteger_or_isInteger R⟩
  have hk : ∀ c : k, π (algebraMap k _ c) ∈ Rv := by
    intro c
    refine ⟨ψ.hom c, ?_⟩
    have h := congrArg (fun f => f.hom c) hsq
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h
    rw [← h, ← hπA]
    rfl
  obtain ⟨A', hA'M, hle, hR⟩ := exists_chart_le_localSubalgebra hC A.2 hπ
    (fun s hs => (hπA s).trans ((hmem _).mp hs)) hk
  -- The ring map `ρ : A' → R`.
  let ρ₀ : A' →+* L := π.comp (Subalgebra.inclusion hle).toRingHom
  have hinj : Function.Injective (algebraMap R L).rangeRestrict := fun a b h =>
    IsFractionRing.injective R L (congrArg Subtype.val h)
  let e := RingEquiv.ofBijective _ ⟨hinj, (algebraMap R L).rangeRestrict_surjective⟩
  let ρ : A' →+* R := e.symm.toRingHom.comp (ρ₀.codRestrict (algebraMap R L).range hR)
  have hρ : ∀ a, algebraMap R L (ρ a) = ρ₀ a := fun a =>
    congrArg Subtype.val (e.apply_symm_apply (ρ₀.codRestrict (algebraMap R L).range hR a))
  let B : M := ⟨A', hA'M⟩
  let χ : ↥((A : Subalgebra k K) ⊔ A') →+* L :=
    π.comp (Subalgebra.inclusion (sup_le (le_localSubalgebra _ P) hle)).toRingHom
  have hχA : incl (le_sup_left (a := (A : Subalgebra k K)) (b := B)) ≫
      CommRingCat.ofHom χ = φ := by
    ext a
    exact hπA a
  have hχB : incl (le_sup_right (a := (A : Subalgebra k K)) (b := B)) ≫
      CommRingCat.ofHom χ =
      CommRingCat.ofHom ρ ≫ CommRingCat.ofHom (algebraMap R L) := by
    ext a
    exact (hρ a).symm
  refine ⟨⟨⟨Spec.map (CommRingCat.ofHom ρ) ≫ modelChartι hM B, ?_, ?_⟩⟩⟩
  · rw [← Category.assoc, ← Spec.map_comp, ← hχB, Spec.map_comp, Category.assoc,
      ← spec_incl_modelChartι hM A B, ← Category.assoc, ← Spec.map_comp, hχA, hφ]
  · rw [Category.assoc, modelChartι_modelToSpec, structureMorphism, ← Spec.map_comp]
    refine Eq.trans ?_ hψ
    congr 1
    ext c
    apply IsFractionRing.injective R L
    have h := congrArg (fun f => f.hom c) hsq
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom]
    rw [hρ, ← h, ← hπA]
    rfl

/-- **The scheme of a complete model is universally closed over `k`.** -/
theorem universallyClosed_modelToSpec (hC : IsCompleteModel k M) :
    UniversallyClosed (modelToSpec hM) :=
  have := quasiCompact_modelToSpec hM
  UniversallyClosed.of_valuativeCriterion _ (valuativeCriterion_existence_modelToSpec hM hC)

/-- **The scheme of a complete model is proper over `k`.** Volume 9, Proposition 12.14.5, part 2, of the handbook. -/
theorem isProper_modelToSpec (hC : IsCompleteModel k M) : IsProper (modelToSpec hM) where
  toIsSeparated := isSeparated_modelToSpec hM
  toUniversallyClosed := universallyClosed_modelToSpec hM hC
  toLocallyOfFiniteType := locallyOfFiniteType_modelToSpec hM

/-- The map `Spec K ⟶ Spec A` of the inclusion of a chart `A` in `K`, followed by the chart, does not depend on the chart. -/
theorem spec_val_modelChartι (A B : M) :
    Spec.map (CommRingCat.ofHom (A : Subalgebra k K).val.toRingHom) ≫ modelChartι hM A =
      Spec.map (CommRingCat.ofHom (B : Subalgebra k K).val.toRingHom) ≫ modelChartι hM B := by
  have hA : incl (le_sup_left (a := (A : Subalgebra k K)) (b := B)) ≫
      CommRingCat.ofHom ((A : Subalgebra k K) ⊔ (B : Subalgebra k K)).val.toRingHom =
      CommRingCat.ofHom (A : Subalgebra k K).val.toRingHom := rfl
  have hB : incl (le_sup_right (a := (A : Subalgebra k K)) (b := B)) ≫
      CommRingCat.ofHom ((A : Subalgebra k K) ⊔ (B : Subalgebra k K)).val.toRingHom =
      CommRingCat.ofHom (B : Subalgebra k K).val.toRingHom := rfl
  rw [← hA, ← hB, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
    spec_incl_modelChartι]

/-- **A model whose scheme is universally closed over `k` is complete.** Let `V` be a valuation ring of `K` that contains `k`. The map `Spec K ⟶ X` of the generic point lifts to a map `Spec V ⟶ X`. The closed point of `Spec V` goes to a chart `Spec A`, so the whole of `Spec V` goes to `Spec A`. The lift is the identity in `K`, so `A ⊆ V`. -/
theorem isCompleteModel_of_universallyClosed [UniversallyClosed (modelToSpec hM)] :
    IsCompleteModel k M := by
  refine ⟨hM, fun V hV => ?_⟩
  obtain ⟨A₀, hA₀⟩ := hM.1
  let B₀ : M := ⟨A₀, hA₀⟩
  have hE : ValuativeCriterion.Existence (modelToSpec hM) := by
    have h : (ValuativeCriterion.Existence ⊓ @QuasiCompact) (modelToSpec hM) := by
      rw [← UniversallyClosed.eq_valuativeCriterion]
      infer_instance
    exact h.1
  let i₁ : Spec (CommRingCat.of K) ⟶ modelScheme hM :=
    Spec.map (CommRingCat.ofHom (B₀ : Subalgebra k K).val.toRingHom) ≫ modelChartι hM B₀
  let i₂ : Spec (CommRingCat.of V) ⟶ Spec (CommRingCat.of k) :=
    Spec.map (CommRingCat.ofHom ((algebraMap k K).codRestrict V hV))
  have hw : i₁ ≫ modelToSpec hM = Spec.map (CommRingCat.ofHom (algebraMap V K)) ≫ i₂ := by
    simp only [i₁, i₂, Category.assoc, modelChartι_modelToSpec, structureMorphism,
      ← Spec.map_comp]
    rfl
  obtain ⟨l, hl₁, hl₂⟩ := (hE ⟨V, K, i₁, i₂, ⟨hw⟩⟩).exists_lift
  -- The closed point of `Spec V` goes to a chart `Spec A`, so all of `Spec V` does.
  obtain ⟨A, y, hy⟩ := exists_chartι_eq _ (fg_of_isModel hM) (l (closedPoint V))
  have hrange : Set.range l ⊆ Set.range (modelChartι hM A) := by
    rintro _ ⟨p, rfl⟩
    exact ((specializes_closedPoint p).map l.continuous).mem_open
      (modelChartι hM A).isOpenEmbedding.isOpen_range ⟨y, hy⟩
  set ρ := Spec.preimage (IsOpenImmersion.lift (modelChartι hM A) l hrange) with hρdef
  have hρ : Spec.map ρ ≫ modelChartι hM A = l := by
    rw [hρdef, Spec.map_preimage, IsOpenImmersion.lift_fac]
  have h : ρ ≫ CommRingCat.ofHom (algebraMap V K) =
      CommRingCat.ofHom (A : Subalgebra k K).val.toRingHom := by
    apply Spec.map_injective
    rw [← cancel_mono (modelChartι hM A), spec_val_modelChartι hM A B₀, Spec.map_comp,
      Category.assoc, hρ]
    exact hl₁
  refine ⟨A, A.2, fun a => ?_⟩
  have ha := congrArg (fun f => f.hom a) h
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at ha
  change (a : K) ∈ V
  rw [show (a : K) = algebraMap V K (ρ.hom a) from ha.symm]
  exact (ρ.hom a).2

/-- **The scheme of a model is proper over `k` if and only if the model is complete.** Volume 9, Proposition 12.14.5, part 2, of the handbook, with its converse. -/
theorem isProper_modelToSpec_iff : IsProper (modelToSpec hM) ↔ IsCompleteModel k M :=
  ⟨fun _ => isCompleteModel_of_universallyClosed hM, isProper_modelToSpec hM⟩

end Proper

end Singularity.T8ModelSchemeProper
