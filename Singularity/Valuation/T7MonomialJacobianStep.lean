/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7Coordinates
import Singularity.Valuation.ToricChartRegularProof
import Singularity.Valuation.OpenCaseRankOne

/-!
# The step from a monomial log Jacobian ideal (Target T7)

This file is part of Level 4 of the milestone of Target T7 (tamnd/singularity-lean#685, item B4.4). It proves Corollary 2.8.11 of Volume 9 of the handbook (Corollary 11.5.10 of the textbook): one purely inseparable step of degree `p` has a regular center if the log Jacobian ideal of the equation is monomial.

The setting is the setting of `Singularity.MonomialInseparableStep`. Let `E'/E` be an extension of degree `p` of fields over `k`, let `W` be a valuation subring of `E'`, and let `A ⊆ W ∩ E` be an affine model of `E/k` with a regular local ring `R = T_A` at the center. Let `θ ∈ E' \ E` with `θ ^ p = f ∈ R`. Let `D` and `x` be a family of coordinates of `R` (`Singularity.IsCoordinateFamily`) whose values are a regular system of parameters, and let `J_D(f) = x^α R` for a normal crossings divisor `Δ`. Then `W` has a regular center on an affine model of `E'/k` that contains `A`.

The proof combines two results. The normal form (`Singularity.IsCoordinateFamily.isMonomialModPow_of_derivLogJacobian_eq_span`, Proposition 2.8.10) shows that `f` is monomial modulo `p`-th powers. The monomial step (`Singularity.monomialInseparableStep_of_prime`, Volume 5, Theorem 4.3.14) then gives the regular center.

## Main results

* `Singularity.hasRegularCenter_of_derivLogJacobian_eq_span`: Corollary 2.8.11 for a family of coordinates of `R` whose values are a regular system of parameters and whose residue classes are `p`-th powers.
* `Singularity.hasRegularCenter_of_derivLogJacobian_eq_span_of_residue`: the same statement with the hypothesis of the handbook on the residue field: `k` is perfect and the residue field of `R` is `k`.
* `Singularity.hasRegularCenter_of_derivLogJacobian_eq_span_mvPolynomial`: Corollary 2.8.11 with no hypothesis on the coordinates, for the field of fractions `E` of `k[x_i : i ∈ σ]` over a perfect field `k`, the model `k[x]` and a valuation centered at the origin. Then `R = k[x]_{(x)}`, and each family of derivations dual to `x` is a family of coordinates. `Singularity.exists_derivation_dual_mvPolynomial` gives such a family.
* `Singularity.RegularParametersArePBasis.hasRegularCenter_of_derivLogJacobian_eq_span`: Corollary 2.8.11 for each regular system of parameters, from the statement `Singularity.RegularParametersArePBasis` of `Singularity/Valuation/T7Coordinates.lean`. `Singularity/Valuation/T7RegularPBasis.lean` proves that statement and gives the theorem with no hypothesis.
* `Singularity.isLocalization_centerSubring`: the local ring `T_A` at the center is a localization of `A`.
* `Singularity.isPurelyInseparable_of_finrank_eq_prime`: an extension of degree `p` with an element `θ ∉ E` such that `θ ^ p ∈ E` is purely inseparable. So the statements above do not assume that `E'/E` is purely inseparable.

The file also removes the hypothesis `MonomialInseparableStepRankOne` from the theorems of `Singularity/Valuation/OpenCaseRankOne.lean`. It follows from `Singularity.monomialInseparableStepResidueAlgebraic_of_prime` (`Singularity.monomialInseparableStepRankOne_of_prime`). The new theorems have the suffix `_of_prime`.

## What is not proved

* For a general regular local ring that is essentially of finite type over a perfect field, the family of coordinates is a hypothesis here. It exists by `Singularity.RegularParametersArePBasis`, which `Singularity/Valuation/T7RegularPBasis.lean` proves.
* The statement MJ of Section 11.6 of the textbook, that the log Jacobian ideal becomes monomial on some model, is not proved. It is open for `n ≥ 4`.

## References

* Volume 9, Section 2.8 of the handbook: Proposition 2.8.10 and Corollary 2.8.11.
* Volume 5, Section 4.3 of the handbook: Theorem 4.3.14.
* The textbook, Sections 11.4 and 11.5: the normal form and the monomial step.
-/

open IsLocalRing Finset Module IntermediateField

universe u v

namespace Singularity

section Field

variable {k E E' : Type*} [Field k] [Field E] [Field E'] [Algebra k E] [Algebra E E']

/-- **An affine model has a finite transcendence degree.** If `A` is an affine model of `E/k`, then `trdeg_k E` is a natural number. -/
theorem exists_trdeg_eq_of_isAffineModel {A : Subalgebra k E} (hA : IsAffineModel A) :
    ∃ n : ℕ, Algebra.trdeg k E = n := by
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).mp hA.1
  have : IsFractionRing A E := hA.2
  have : Algebra.EssFiniteType A E :=
    Algebra.EssFiniteType.of_isLocalization E (nonZeroDivisors A)
  have : Algebra.EssFiniteType k E := Algebra.EssFiniteType.comp k A E
  exact Cardinal.lt_aleph0.1 (trdeg_lt_aleph0 k E)

/-- **A step of prime degree with a `p`-th root is purely inseparable.** Let `E'/E` have prime degree `p` in characteristic `p`, and let `θ ∈ E'` with `θ ∉ E` and `θ ^ p ∈ E`. Then `E' = E(θ)`, and `E'/E` is purely inseparable. -/
theorem isPurelyInseparable_of_finrank_eq_prime {p : ℕ} [hp : Fact p.Prime] [CharP E p]
    (hfin : finrank E E' = p) {θ : E'} (hθ : θ ∉ Set.range (algebraMap E E'))
    (hθp : θ ^ p ∈ Set.range (algebraMap E E')) : IsPurelyInseparable E E' := by
  have : FiniteDimensional E E' := Module.finite_of_finrank_pos (hfin ▸ hp.out.pos)
  have : ExpChar E p := ExpChar.prime hp.out
  have hdvd : finrank E E⟮θ⟯ ∣ p := by
    rw [← hfin, ← Module.finrank_mul_finrank E E⟮θ⟯ E']
    exact dvd_mul_right _ _
  have htop : E⟮θ⟯ = ⊤ := by
    rcases hp.out.eq_one_or_self_of_dvd _ hdvd with h1 | h1
    · rw [IntermediateField.finrank_eq_one_iff, adjoin_simple_eq_bot_iff, mem_bot] at h1
      exact absurd h1 hθ
    · exact IntermediateField.eq_of_le_of_finrank_eq le_top
        (by rw [h1, IntermediateField.finrank_top', hfin])
  have hpi : IsPurelyInseparable E E⟮θ⟯ :=
    (isPurelyInseparable_adjoin_simple_iff_pow_mem E E' p).2 ⟨1, by simpa using hθp⟩
  have : IsPurelyInseparable E (⊤ : IntermediateField E E') := htop ▸ hpi
  exact (IntermediateField.topEquiv (F := E) (E := E')).isPurelyInseparable

end Field

section CenterSubring

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The local ring `T_A` at the center of a `k`-subalgebra `A` is a `k`-algebra, because `k ⊆ A ⊆ T_A`. -/
noncomputable instance algebraCenterSubring (V : ValuationSubring K) (A : Subalgebra k K) :
    Algebra k (centerSubring V A.toSubring) :=
  ((algebraMap k K).codRestrict _ fun c => le_centerSubring _ (A.algebraMap_mem c)).toAlgebra

theorem coe_algebraMap_centerSubring (V : ValuationSubring K) (A : Subalgebra k K) (c : k) :
    ((algebraMap k (centerSubring V A.toSubring) c : centerSubring V A.toSubring) : K) =
      algebraMap k K c :=
  rfl

/-- **The local ring at the center is a localization.** Let `B → T_A` be a ring map that is injective, whose image in `K` is `A`, and let `M` be the elements of `B` whose images have the value `1`. Then `T_A` is the localization of `B` at `M`. -/
theorem isLocalization_centerSubring {B : Type*} [CommRing B] {V : ValuationSubring K}
    {A : Subring K} [Algebra B (centerSubring V A)]
    (hinj : Function.Injective (algebraMap B (centerSubring V A)))
    (hA : ∀ z ∈ A, ∃ b, ((algebraMap B (centerSubring V A) b : centerSubring V A) : K) = z)
    (M : Submonoid B)
    (hM : ∀ b, b ∈ M ↔ V.valuation (algebraMap B (centerSubring V A) b : K) = 1) :
    IsLocalization M (centerSubring V A) := by
  refine (isLocalization_iff M _).mpr ⟨fun m => ?_, fun z => ?_, fun {a b} hab => ⟨1, ?_⟩⟩
  · set y := algebraMap B (centerSubring V A) m
    have h1 : V.valuation (y : K) = 1 := (hM m).1 m.2
    have h0 : (y : K) ≠ 0 := fun h0 => by
      rw [h0, map_zero] at h1
      exact zero_ne_one h1
    refine isUnit_iff_exists_inv.mpr ⟨⟨_, inv_mem_centerSubring y.2 h1⟩, Subtype.ext ?_⟩
    change (y : K) * (y : K)⁻¹ = 1
    exact mul_inv_cancel₀ h0
  · obtain ⟨a, ha, c, hc, hc1, hz⟩ := mem_centerSubring.mp z.2
    obtain ⟨b, rfl⟩ := hA a ha
    obtain ⟨d, rfl⟩ := hA c hc
    exact ⟨(b, ⟨d, (hM d).2 hc1⟩), Subtype.ext hz⟩
  · rw [hinj hab]

/-- **The local ring at the center of an affine model is essentially of finite type.** -/
theorem essFiniteType_centerSubring {V : ValuationSubring K} {A : Subalgebra k K} (hA : A.FG) :
    Algebra.EssFiniteType k (centerSubring V A.toSubring) := by
  let : Algebra A (centerSubring V A.toSubring) :=
    ((A.val : A →+* K).codRestrict _ fun a => le_centerSubring A.toSubring a.2).toAlgebra
  have : IsScalarTower k A (centerSubring V A.toSubring) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let M : Submonoid A :=
    { carrier := {a | V.valuation (a : K) = 1}
      mul_mem' := fun {a b} ha hb => by
        change V.valuation ((a : K) * b) = 1
        rw [map_mul, ha, hb, one_mul]
      one_mem' := by
        change V.valuation ((1 : A) : K) = 1
        rw [OneMemClass.coe_one, map_one] }
  have : IsLocalization M (centerSubring V A.toSubring) :=
    isLocalization_centerSubring (B := A) (V := V) (A := A.toSubring)
      (fun a b h => Subtype.ext (congrArg (fun t : centerSubring V A.toSubring => (t : K)) h))
      (fun z hz => ⟨⟨z, hz⟩, rfl⟩) M
      fun _ => Iff.rfl
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).mp hA
  have : Algebra.EssFiniteType A (centerSubring V A.toSubring) :=
    Algebra.EssFiniteType.of_isLocalization _ M
  exact Algebra.EssFiniteType.comp k A (centerSubring V A.toSubring)

end CenterSubring

section Corollary

variable {p : ℕ} [hp : Fact p.Prime] {k : Type v} [Field k] [CharP k p]
  {E E' : Type u} [Field E] [Field E'] [Algebra k E] [Algebra k E'] [Algebra E E']
  [IsScalarTower k E E']

/-- **Corollary 2.8.11: the step from a monomial log Jacobian ideal** (Volume 9 of the handbook). Let `E'/E` be an extension of degree `p`, let `W` be a valuation subring of `E'`, and let `A ⊆ W ∩ E` be an affine model of `E/k` with a regular local ring `R = T_A` at the center. Let `θ ∈ E' \ E` with `θ ^ p = f ∈ R`. Let `D` and `x` be a family of coordinates of `R` whose values are a regular system of parameters, and let each residue class of `R` be a `p`-th power. If `J_D(f) = x^α R` for a set `Δ` of indices, then `W` has a regular center on an affine model of `E'/k` that contains `A`.

The derivations can be over any base ring `S`. The extension `E'/E` is purely inseparable by `Singularity.isPurelyInseparable_of_finrank_eq_prime`. -/
theorem hasRegularCenter_of_derivLogJacobian_eq_span (hfin : finrank E E' = p)
    (W : ValuationSubring E') {A : Subalgebra k E} (hAV : ∀ a ∈ A, a ∈ W.comap (algebraMap E E'))
    (hA : IsAffineModel A)
    [IsRegularLocalRing (centerSubring (W.comap (algebraMap E E')) A.toSubring)]
    {θ : E'} (hθ : θ ∉ Set.range (algebraMap E E'))
    {f : centerSubring (W.comap (algebraMap E E')) A.toSubring}
    (hf : algebraMap E E' (f : E) = θ ^ p) {S ι : Type*} [CommRing S]
    [Algebra S (centerSubring (W.comap (algebraMap E E')) A.toSubring)] [Fintype ι]
    [DecidableEq ι] [DecidableEq (centerSubring (W.comap (algebraMap E E')) A.toSubring)]
    {D : ι → Derivation S (centerSubring (W.comap (algebraMap E E')) A.toSubring)
      (centerSubring (W.comap (algebraMap E E')) A.toSubring)}
    {x : ι → centerSubring (W.comap (algebraMap E E')) A.toSubring}
    (hc : IsCoordinateFamily p D x)
    (hres : ∀ c : ResidueField (centerSubring (W.comap (algebraMap E E')) A.toSubring),
      ∃ e, e ^ p = c)
    (hs : IsRegularSystemOfParameters (univ.image x)) (hxinj : Function.Injective x)
    {Δ : Finset ι} {α : ι → ℕ} (hJ : derivLogJacobian D x Δ f = Ideal.span {∏ i ∈ Δ, x i ^ α i}) :
    HasRegularCenter k W (algebraMap E E' '' (A : Set E)) := by
  classical
  obtain ⟨n, htr⟩ := exists_trdeg_eq_of_isAffineModel hA
  have : CharP E p := charP_of_injective_algebraMap (algebraMap k E).injective p
  have : CharP (centerSubring (W.comap (algebraMap E E')) A.toSubring) p :=
    charP_of_injective_algebraMap (algebraMap k _).injective p
  have hpi : IsPurelyInseparable E E' :=
    isPurelyInseparable_of_finrank_eq_prime hfin hθ ⟨f, hf⟩
  exact monomialInseparableStep_of_prime (n := n) E E' htr hfin hpi W A hAV hA inferInstance θ hθ
    f hf (hc.isMonomialModPow_of_derivLogJacobian_eq_span hres hs hxinj hJ)

/-- **Corollary 2.8.11 with the hypothesis of the handbook on the residue field** (Volume 9 of the handbook). This is `Singularity.hasRegularCenter_of_derivLogJacobian_eq_span` for a perfect field `k` such that the residue field of `R` is `k`: each element of `R` is a constant `c ∈ k` plus an element of the maximal ideal. -/
theorem hasRegularCenter_of_derivLogJacobian_eq_span_of_residue [PerfectRing k p]
    (hfin : finrank E E' = p)
    (W : ValuationSubring E') {A : Subalgebra k E} (hAV : ∀ a ∈ A, a ∈ W.comap (algebraMap E E'))
    (hA : IsAffineModel A)
    [IsRegularLocalRing (centerSubring (W.comap (algebraMap E E')) A.toSubring)]
    (hκ : Function.Surjective
      (algebraMap k (ResidueField (centerSubring (W.comap (algebraMap E E')) A.toSubring))))
    {θ : E'} (hθ : θ ∉ Set.range (algebraMap E E'))
    {f : centerSubring (W.comap (algebraMap E E')) A.toSubring}
    (hf : algebraMap E E' (f : E) = θ ^ p) {S ι : Type*} [CommRing S]
    [Algebra S (centerSubring (W.comap (algebraMap E E')) A.toSubring)] [Fintype ι]
    [DecidableEq ι] [DecidableEq (centerSubring (W.comap (algebraMap E E')) A.toSubring)]
    {D : ι → Derivation S (centerSubring (W.comap (algebraMap E E')) A.toSubring)
      (centerSubring (W.comap (algebraMap E E')) A.toSubring)}
    {x : ι → centerSubring (W.comap (algebraMap E E')) A.toSubring}
    (hc : IsCoordinateFamily p D x)
    (hs : IsRegularSystemOfParameters (univ.image x)) (hxinj : Function.Injective x)
    {Δ : Finset ι} {α : ι → ℕ} (hJ : derivLogJacobian D x Δ f = Ideal.span {∏ i ∈ Δ, x i ^ α i}) :
    HasRegularCenter k W (algebraMap E E' '' (A : Set E)) := by
  refine hasRegularCenter_of_derivLogJacobian_eq_span hfin W hAV hA hθ hf hc (fun c => ?_) hs
    hxinj hJ
  obtain ⟨a, rfl⟩ := hκ c
  obtain ⟨b, rfl⟩ := surjective_frobenius k p a
  exact ⟨algebraMap k _ b, by rw [frobenius_def, map_pow]⟩

/-- **Corollary 2.8.11 for each regular system of parameters, from the statement `RegularParametersArePBasis`** (Volume 9 of the handbook). Let `k` be perfect, and let the residue field of the regular local ring `R = T_A` be `k`. Let `z` be a regular system of parameters of `R`. Assume `Singularity.RegularParametersArePBasis`. Then there are derivations `D` such that `D` and `z` are a family of coordinates, and for each `θ ∈ E' \ E` with `θ ^ p = f ∈ R` and `J_D(f) = z^α R`, `W` has a regular center on an affine model of `E'/k` that contains `A`. -/
theorem RegularParametersArePBasis.hasRegularCenter_of_derivLogJacobian_eq_span
    [PerfectRing k p] (h : RegularParametersArePBasis.{v, u} p k) (hfin : finrank E E' = p)
    (W : ValuationSubring E') {A : Subalgebra k E} (hAV : ∀ a ∈ A, a ∈ W.comap (algebraMap E E'))
    (hA : IsAffineModel A)
    [IsRegularLocalRing (centerSubring (W.comap (algebraMap E E')) A.toSubring)]
    [DecidableEq (centerSubring (W.comap (algebraMap E E')) A.toSubring)]
    (hκ : Function.Bijective
      (algebraMap k (ResidueField (centerSubring (W.comap (algebraMap E E')) A.toSubring))))
    {n : ℕ} {z : Fin n → centerSubring (W.comap (algebraMap E E')) A.toSubring}
    (hz : Function.Injective z) (hs : IsRegularSystemOfParameters (univ.image z)) :
    ∃ D : Fin n → Derivation k (centerSubring (W.comap (algebraMap E E')) A.toSubring)
        (centerSubring (W.comap (algebraMap E E')) A.toSubring),
      IsCoordinateFamily p D z ∧
        ∀ {θ : E'}, θ ∉ Set.range (algebraMap E E') →
          ∀ {f : centerSubring (W.comap (algebraMap E E')) A.toSubring},
            algebraMap E E' (f : E) = θ ^ p → ∀ {Δ : Finset (Fin n)} {α : Fin n → ℕ},
              derivLogJacobian D z Δ f = Ideal.span {∏ i ∈ Δ, z i ^ α i} →
                HasRegularCenter k W (algebraMap E E' '' (A : Set E)) := by
  classical
  have := essFiniteType_centerSubring (V := W.comap (algebraMap E E')) hA.1
  have : CharP (centerSubring (W.comap (algebraMap E E')) A.toSubring) p :=
    charP_of_injective_algebraMap (algebraMap k _).injective p
  obtain ⟨D, hc, -⟩ := h.isMonomialModPow hκ hz hs
  refine ⟨D, hc, fun hθ f hf Δ α hJ => ?_⟩
  exact hasRegularCenter_of_derivLogJacobian_eq_span_of_residue hfin W hAV hA hκ.2 hθ hf hc hs hz
    hJ

end Corollary

section Polynomial

open MvPolynomial

variable {σ : Type*} {k : Type v} {E : Type u} [Field k] [Field E] [Algebra k E]
  [Algebra (MvPolynomial σ k) E] [IsScalarTower k (MvPolynomial σ k) E]

variable (σ k E) in
/-- The model `k[x_i : i ∈ σ]` of the field `E`: the image of the polynomial ring in `E`. -/
noncomputable def mvPolynomialModel : Subalgebra k E :=
  (IsScalarTower.toAlgHom k (MvPolynomial σ k) E).range

theorem algebraMap_mem_mvPolynomialModel (g : MvPolynomial σ k) :
    algebraMap (MvPolynomial σ k) E g ∈ mvPolynomialModel σ k E :=
  (IsScalarTower.toAlgHom k (MvPolynomial σ k) E).mem_range_self g

/-- **The polynomial ring is an affine model of its field of fractions.** -/
theorem isAffineModel_mvPolynomialModel [Finite σ] [IsFractionRing (MvPolynomial σ k) E] :
    IsAffineModel (mvPolynomialModel σ k E) := by
  refine ⟨?_, ?_⟩
  · rw [mvPolynomialModel, ← Algebra.map_top]
    exact (Algebra.FiniteType.out (R := k) (A := MvPolynomial σ k)).map _
  · have : FaithfulSMul (mvPolynomialModel σ k E) E :=
      (faithfulSMul_iff_algebraMap_injective _ E).mpr Subtype.val_injective
    refine IsFractionRing.of_field _ E fun z => ?_
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ k) z
    exact ⟨⟨_, algebraMap_mem_mvPolynomialModel a⟩, ⟨_, algebraMap_mem_mvPolynomialModel b⟩, rfl⟩

variable {V : ValuationSubring E}

variable (σ k V) in
/-- The map from `k[x]` to the local ring `T` of `k[x]` at the center of `V`. -/
noncomputable abbrev polyToCenter :
    MvPolynomial σ k →+* centerSubring V (mvPolynomialModel σ k E).toSubring :=
  (algebraMap (MvPolynomial σ k) E).codRestrict _ fun g =>
    le_centerSubring _ (algebraMap_mem_mvPolynomialModel g)

omit [Algebra k E] [IsScalarTower k (MvPolynomial σ k) E] in
/-- **The center at the origin.** Let `k[x] ⊆ V` and `v(x_i) < 1` for each `i`. Then a polynomial `g` has `v(g) = 1` if and only if `g` is not in the ideal `(x)` of the origin. -/
theorem valuation_eq_one_iff_notMem_originIdeal
    (hV : ∀ g : MvPolynomial σ k, algebraMap (MvPolynomial σ k) E g ∈ V)
    (hx : ∀ i, V.valuation (algebraMap (MvPolynomial σ k) E (X i)) < 1) (g : MvPolynomial σ k) :
    V.valuation (algebraMap (MvPolynomial σ k) E g) = 1 ↔ g ∉ Algebra.originIdeal σ k := by
  let ψ : MvPolynomial σ k →+* V := (algebraMap (MvPolynomial σ k) E).codRestrict V hV
  let I : Ideal (MvPolynomial σ k) := (maximalIdeal V).comap ψ
  have hI : ∀ g, g ∈ I ↔ V.valuation (algebraMap (MvPolynomial σ k) E g) < 1 := fun g =>
    V.valuation_lt_one_iff (ψ g)
  have hle : Algebra.originIdeal σ k ≤ I := by
    rw [Algebra.originIdeal_eq_span, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact (hI _).2 (hx i)
  have hne : I ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, hI, map_one, map_one]
    exact lt_irrefl 1
  have heq : Algebra.originIdeal σ k = I :=
    (Algebra.originIdeal_isMaximal σ k).eq_of_le hne hle
  rw [heq, hI, not_lt]
  exact ⟨fun h => h.ge, fun h => le_antisymm (V.valuation_le_one ⟨_, hV g⟩) h⟩

variable [IsFractionRing (MvPolynomial σ k) E]

/-- **The local ring at the origin is a localization of `k[x]`.** Let `k[x] ⊆ V` and `v(x_i) < 1` for each `i`. Then the local ring `T` of `k[x]` at the center of `V` is the localization `k[x]_{(x)}`. -/
theorem isLocalization_centerSubring_mvPolynomial
    (hV : ∀ g : MvPolynomial σ k, algebraMap (MvPolynomial σ k) E g ∈ V)
    (hx : ∀ i, V.valuation (algebraMap (MvPolynomial σ k) E (X i)) < 1)
    [Algebra (MvPolynomial σ k) (centerSubring V (mvPolynomialModel σ k E).toSubring)]
    (hT : ∀ g, (algebraMap (MvPolynomial σ k)
      (centerSubring V (mvPolynomialModel σ k E).toSubring) g : E) =
        algebraMap (MvPolynomial σ k) E g) :
    IsLocalization (Algebra.originIdeal σ k).primeCompl
      (centerSubring V (mvPolynomialModel σ k E).toSubring) := by
  refine isLocalization_centerSubring (fun a b h => IsFractionRing.injective (MvPolynomial σ k) E
    ?_) (fun z hz => ?_) _ fun g => ?_
  · have h' := congrArg Subtype.val h
    rwa [hT, hT] at h'
  · obtain ⟨g, rfl⟩ := hz
    exact ⟨g, hT g⟩
  · rw [hT]
    exact (valuation_eq_one_iff_notMem_originIdeal hV hx g).symm

/-- The isomorphism of `k[x]_{(x)}` with the local ring of `k[x]` at the center of `V`. -/
private noncomputable def originEquiv
    (hV : ∀ g : MvPolynomial σ k, algebraMap (MvPolynomial σ k) E g ∈ V)
    (hx : ∀ i, V.valuation (algebraMap (MvPolynomial σ k) E (X i)) < 1) :
    Algebra.OriginLocalRing σ k ≃+* centerSubring V (mvPolynomialModel σ k E).toSubring :=
  letI := (polyToCenter σ k V).toAlgebra
  haveI := isLocalization_centerSubring_mvPolynomial hV hx fun _ => rfl
  (IsLocalization.algEquiv (Algebra.originIdeal σ k).primeCompl (Algebra.OriginLocalRing σ k)
    (centerSubring V (mvPolynomialModel σ k E).toSubring)).toRingEquiv

private theorem coe_originEquiv_algebraMap
    (hV : ∀ g : MvPolynomial σ k, algebraMap (MvPolynomial σ k) E g ∈ V)
    (hx : ∀ i, V.valuation (algebraMap (MvPolynomial σ k) E (X i)) < 1) (g : MvPolynomial σ k) :
    (originEquiv hV hx (algebraMap (MvPolynomial σ k) (Algebra.OriginLocalRing σ k) g) : E) =
      algebraMap (MvPolynomial σ k) E g := by
  let := (polyToCenter σ k V).toAlgebra
  have := isLocalization_centerSubring_mvPolynomial hV hx fun _ => rfl
  exact congrArg Subtype.val (AlgEquiv.commutes (IsLocalization.algEquiv
    (Algebra.originIdeal σ k).primeCompl (Algebra.OriginLocalRing σ k)
    (centerSubring V (mvPolynomialModel σ k E).toSubring)) g)

variable [Fintype σ]

/-- **The local ring at the origin is regular.** -/
theorem isRegularLocalRing_centerSubring_mvPolynomial
    (hV : ∀ g : MvPolynomial σ k, algebraMap (MvPolynomial σ k) E g ∈ V)
    (hx : ∀ i, V.valuation (algebraMap (MvPolynomial σ k) E (X i)) < 1) :
    IsRegularLocalRing (centerSubring V (mvPolynomialModel σ k E).toSubring) :=
  have : IsRegularLocalRing (Algebra.OriginLocalRing σ k) :=
    Algebra.isRegularLocalRing_originLocalRing σ k
  IsRegularLocalRing.of_ringEquiv (originEquiv hV hx)

/-- A ring isomorphism of local rings maps a regular system of parameters to a regular system of parameters. -/
theorem IsRegularSystemOfParameters.image_ringEquiv {R T : Type*} [CommRing R] [CommRing T]
    [IsLocalRing R] [IsLocalRing T] [DecidableEq T] (e : R ≃+* T) {s : Finset R}
    (hs : IsRegularSystemOfParameters s) : IsRegularSystemOfParameters (s.image e) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.coe_image, ← Ideal.map_span, hs.1, map_ringEquiv_maximalIdeal]
  · rw [Finset.card_image_of_injective _ e.injective, ← ringKrullDim_eq_of_ringEquiv e, hs.2]

/-- **The variables are a regular system of parameters at the origin.** -/
theorem isRegularSystemOfParameters_centerSubring_mvPolynomial
    [IsLocalRing (centerSubring V (mvPolynomialModel σ k E).toSubring)]
    [DecidableEq (centerSubring V (mvPolynomialModel σ k E).toSubring)]
    (hV : ∀ g : MvPolynomial σ k, algebraMap (MvPolynomial σ k) E g ∈ V)
    (hx : ∀ i, V.valuation (algebraMap (MvPolynomial σ k) E (X i)) < 1)
    (x : σ → centerSubring V (mvPolynomialModel σ k E).toSubring)
    (hxX : ∀ i, (x i : E) = algebraMap (MvPolynomial σ k) E (X i)) :
    IsRegularSystemOfParameters (univ.image x) := by
  classical
  have h := (Algebra.isRegularSystemOfParameters_X σ k).image_ringEquiv (originEquiv hV hx)
  rwa [Finset.image_image, show (originEquiv hV hx ∘ fun i : σ =>
      algebraMap (MvPolynomial σ k) (Algebra.OriginLocalRing σ k) (X i)) = x from
    funext fun i => Subtype.ext ((coe_originEquiv_algebraMap hV hx _).trans (hxX i).symm)] at h

omit [Algebra k E] [IsScalarTower k (MvPolynomial σ k) E] [Fintype σ] in
theorem injective_of_coe_eq_X {x : σ → E} (hxX : ∀ i, x i = algebraMap (MvPolynomial σ k) E (X i)) :
    Function.Injective x := fun i j h => by
  rw [hxX, hxX] at h
  exact X_injective (IsFractionRing.injective (MvPolynomial σ k) E h)

variable [DecidableEq σ] {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p]

/-- **The variables are a family of coordinates at the origin.** Let `k` be a perfect field of characteristic `p`, let `k[x] ⊆ V` and `v(x_i) < 1` for each `i`. Then each family of derivations `D_i` of the local ring `T = k[x]_{(x)}` with `D_i x_j = δ_{ij}` is a family of coordinates with the variables. -/
theorem isCoordinateFamily_centerSubring_mvPolynomial
    (hV : ∀ g : MvPolynomial σ k, algebraMap (MvPolynomial σ k) E g ∈ V)
    (hx : ∀ i, V.valuation (algebraMap (MvPolynomial σ k) E (X i)) < 1) {S : Type*} [CommRing S]
    [Algebra S (centerSubring V (mvPolynomialModel σ k E).toSubring)]
    {D : σ → Derivation S (centerSubring V (mvPolynomialModel σ k E).toSubring)
      (centerSubring V (mvPolynomialModel σ k E).toSubring)}
    {x : σ → centerSubring V (mvPolynomialModel σ k E).toSubring}
    (hxX : ∀ i, (x i : E) = algebraMap (MvPolynomial σ k) E (X i))
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) : IsCoordinateFamily p D x := by
  let := (polyToCenter σ k V).toAlgebra
  have := isLocalization_centerSubring_mvPolynomial hV hx fun _ => rfl
  have : CharP (centerSubring V (mvPolynomialModel σ k E).toSubring) p :=
    charP_of_injective_algebraMap (algebraMap k _).injective p
  refine isCoordinateFamily_of_forall_mem hD fun g => ?_
  have h := mem_frobeniusAdjoin_of_isLocalization (Algebra.originIdeal σ k).primeCompl
    (mem_frobeniusAdjoin_X σ k p) g
  rwa [show (fun i => algebraMap (MvPolynomial σ k)
      (centerSubring V (mvPolynomialModel σ k E).toSubring) (X i)) = x from
    funext fun j => Subtype.ext (hxX j).symm] at h

omit [Fintype σ] in
/-- **The derivations `∂/∂x_i` of the local ring at the origin.** Let `k[x] ⊆ V` and `v(x_i) < 1` for each `i`. Then there are `k`-derivations `D_i` of `T = k[x]_{(x)}` with `D_i x_j = δ_{ij}`. -/
theorem exists_derivation_dual_mvPolynomial
    (hV : ∀ g : MvPolynomial σ k, algebraMap (MvPolynomial σ k) E g ∈ V)
    (hx : ∀ i, V.valuation (algebraMap (MvPolynomial σ k) E (X i)) < 1)
    (x : σ → centerSubring V (mvPolynomialModel σ k E).toSubring)
    (hxX : ∀ i, (x i : E) = algebraMap (MvPolynomial σ k) E (X i)) :
    ∃ D : σ → Derivation k (centerSubring V (mvPolynomialModel σ k E).toSubring)
        (centerSubring V (mvPolynomialModel σ k E).toSubring),
      ∀ i j, D i (x j) = if i = j then 1 else 0 := by
  let := (polyToCenter σ k V).toAlgebra
  have : IsScalarTower k (MvPolynomial σ k) (centerSubring V (mvPolynomialModel σ k E).toSubring) :=
    IsScalarTower.of_algebraMap_eq fun c => Subtype.ext (IsScalarTower.algebraMap_apply k _ E c)
  have := isLocalization_centerSubring_mvPolynomial hV hx fun _ => rfl
  have hxa : ∀ j, x j = algebraMap (MvPolynomial σ k) _ (X j) := fun j => Subtype.ext (hxX j)
  refine ⟨fun i => localizationDerivation (Algebra.originIdeal σ k).primeCompl (pderiv i),
    fun i j => ?_⟩
  rw [hxa, localizationDerivation_algebraMap, pderiv_X, Pi.single_apply]
  split_ifs with h1 h2 h2
  · exact map_one _
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · exact map_zero _

/-- **Corollary 2.8.11 for the polynomial ring, with no hypothesis on the coordinates** (Volume 9 of the handbook). Let `k` be a perfect field of characteristic `p`, and let `E` be the field of fractions of `k[x_i : i ∈ σ]`. Let `E'/E` be an extension of degree `p`, and let `W` be a valuation subring of `E'` such that `v = W ∩ E` contains `k[x]` and has its center at the origin: `v(x_i) < 1` for each `i`. Then `R = T_{k[x]}` is the local ring `k[x]_{(x)}`, and it is regular. Let `D_i` be derivations of `R` with `D_i x_j = δ_{ij}` (`Singularity.exists_derivation_dual_mvPolynomial`). Let `θ ∈ E' \ E` with `θ ^ p = f ∈ R`. If `J_D(f) = x^α R` for a set `Δ` of indices, then `W` has a regular center on an affine model of `E'/k` that contains `k[x]`.

Each `k`-rational center of `v` on `k[x]` is the origin after a translation of the variables. The derivations can be over any base ring `S`. -/
theorem hasRegularCenter_of_derivLogJacobian_eq_span_mvPolynomial {E' : Type u} [Field E']
    [Algebra k E'] [Algebra E E'] [IsScalarTower k E E'] (hfin : finrank E E' = p)
    (W : ValuationSubring E')
    (hW : ∀ g : MvPolynomial σ k,
      algebraMap (MvPolynomial σ k) E g ∈ W.comap (algebraMap E E'))
    (hx : ∀ i, (W.comap (algebraMap E E')).valuation (algebraMap (MvPolynomial σ k) E (X i)) < 1)
    {θ : E'} (hθ : θ ∉ Set.range (algebraMap E E'))
    {f : centerSubring (W.comap (algebraMap E E')) (mvPolynomialModel σ k E).toSubring}
    (hf : algebraMap E E' (f : E) = θ ^ p) {S : Type*} [CommRing S]
    [Algebra S (centerSubring (W.comap (algebraMap E E')) (mvPolynomialModel σ k E).toSubring)]
    {D : σ → Derivation S
      (centerSubring (W.comap (algebraMap E E')) (mvPolynomialModel σ k E).toSubring)
      (centerSubring (W.comap (algebraMap E E')) (mvPolynomialModel σ k E).toSubring)}
    {x : σ → centerSubring (W.comap (algebraMap E E')) (mvPolynomialModel σ k E).toSubring}
    (hxX : ∀ i, (x i : E) = algebraMap (MvPolynomial σ k) E (X i))
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    {Δ : Finset σ} {α : σ → ℕ} (hJ : derivLogJacobian D x Δ f = Ideal.span {∏ i ∈ Δ, x i ^ α i}) :
    HasRegularCenter k W (algebraMap E E' '' (mvPolynomialModel σ k E : Set E)) := by
  classical
  have := isRegularLocalRing_centerSubring_mvPolynomial hW hx
  have : CharP (centerSubring (W.comap (algebraMap E E')) (mvPolynomialModel σ k E).toSubring) p :=
    charP_of_injective_algebraMap (algebraMap k _).injective p
  have hc := isCoordinateFamily_centerSubring_mvPolynomial (p := p) hW hx hxX hD
  have hs := isRegularSystemOfParameters_centerSubring_mvPolynomial hW hx x hxX
  have hxinj : Function.Injective x :=
    fun i j h => injective_of_coe_eq_X (k := k) hxX (congrArg Subtype.val h)
  have hmax : ∀ i, x i ∈ maximalIdeal _ := fun i => hs.1 ▸ Ideal.subset_span (by simp)
  have hAV : ∀ a ∈ mvPolynomialModel σ k E, a ∈ W.comap (algebraMap E E') := by
    rintro _ ⟨g, rfl⟩
    exact hW g
  exact hasRegularCenter_of_derivLogJacobian_eq_span hfin W hAV isAffineModel_mvPolynomialModel hθ
    hf hc (hc.exists_pow_eq_residue hmax) hs hxinj hJ

end Polynomial

section RankOne

variable {p n : ℕ} {k : Type v} [Field k]

/-- **The monomial step for the valuations of rank 1 of the route** holds for each prime `p` and each field `k` of characteristic `p`. It follows from `Singularity.monomialInseparableStepResidueAlgebraic_of_prime`. -/
theorem monomialInseparableStepRankOne_of_prime [Fact p.Prime] [CharP k p] :
    MonomialInseparableStepRankOne.{u} p n k :=
  monomialInseparableStepRankOne_of_residueAlgebraic monomialInseparableStepResidueAlgebraic_of_prime

/-- **Foliated log monomialization gives the step of degree `p`, for the valuations of rank 1 of the route**, without the hypothesis `MonomialInseparableStepRankOne`. This is `Singularity.regularCenterInseparableStepRankOne_of_foliated` with `Singularity.monomialInseparableStepRankOne_of_prime`. -/
theorem regularCenterInseparableStepRankOne_of_foliated_of_prime (p n : ℕ) [Fact p.Prime]
    {k : Type v} [Field k] [CharP k p] (hfol : FoliatedLogMonomializationRankOne.{u} p n k) :
    RegularCenterInseparableStepRankOne.{u} p n k :=
  regularCenterInseparableStepRankOne_of_foliated p n hfol monomialInseparableStepRankOne_of_prime

/-- **Local uniformization of a valuation of rank 1 over a perfect field**, without `hout` and without the hypothesis `MonomialInseparableStepRankOne`. This is `Singularity.hasLocalUniformization_of_ringKrullDim_eq_one_of_problemW` with `Singularity.monomialInseparableStepRankOne_of_prime`. -/
theorem hasLocalUniformization_of_ringKrullDim_eq_one_of_problemW_of_prime (p n : ℕ)
    [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectField k] (hW : ProblemW.{u} p n k)
    (htem : localUniformization_inseparable.{u}) (habh : localUniformization_abhyankar.{u})
    (hlow : ∀ m < n, LocalUniformizationInDim.{u} p m)
    {K : Type u} [Field K] [Algebra k K] (hK : IsFunctionField k K)
    (htr : Algebra.trdeg k K = n) (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K]
    (h1 : ringKrullDim V = 1) : HasLocalUniformization k V :=
  hasLocalUniformization_of_ringKrullDim_eq_one_of_problemW p n hW
    monomialInseparableStepRankOne_of_prime htem habh hlow hK htr V h1

/-- **Local uniformization in transcendence degree 4 over perfect fields, without `hout`**, and without the hypothesis `MonomialInseparableStepRankOne`. This is `Singularity.localUniformizationPerfectInDim_four_of_problemW_rankOneReduction` with `Singularity.monomialInseparableStepRankOne_of_prime`. -/
theorem localUniformizationPerfectInDim_four_of_problemW_rankOneReduction_of_prime (p : ℕ)
    (hp : p.Prime)
    (hW : ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k], ProblemW.{u} p 4 k)
    (hNS : ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k], RankOneReductionOverField k 4)
    (htem : localUniformization_inseparable.{u}) (habh : localUniformization_abhyankar.{u})
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u}) :
    LocalUniformizationPerfectInDim.{u} p 4 :=
  have : Fact p.Prime := ⟨hp⟩
  localUniformizationPerfectInDim_four_of_problemW_rankOneReduction p hp hW
    (fun _ _ _ _ => monomialInseparableStepRankOne_of_prime) hNS htem habh htwo hthree

/-- **The valuations of `hout` have local uniformization**, without `hout` and without the hypothesis `MonomialInseparableStepRankOne`. This is `Singularity.hasLocalUniformization_of_outsideOpenCaseNonAbhyankar_of_rankOneReduction` with `Singularity.monomialInseparableStepRankOne_of_prime`. -/
theorem hasLocalUniformization_of_outsideOpenCaseNonAbhyankar_of_rankOneReduction_of_prime
    (p : ℕ) (hp : p.Prime)
    (hW : ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k], ProblemW.{u} p 4 k)
    (hNS : ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k], RankOneReductionOverField k 4)
    (htem : localUniformization_inseparable.{u}) (habh : localUniformization_abhyankar.{u})
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u})
    {k K : Type u} [Field k] [CharP k p] [PerfectField k] [Field K] [Algebra k K]
    (hK : IsFunctionField k K) (htr : Algebra.trdeg k K = 4) (V : ValuationSubring K)
    [Algebra k V] [IsScalarTower k V K] (hV : Algebra.IsAlgebraic k (ResidueField V))
    (hA : ¬ IsAbhyankarValuation k V) (hO : ¬ IsOpenCaseValuation 4 k V) :
    HasLocalUniformization k V :=
  have : Fact p.Prime := ⟨hp⟩
  hasLocalUniformization_of_outsideOpenCaseNonAbhyankar_of_rankOneReduction p hp hW
    (fun _ _ _ _ => monomialInseparableStepRankOne_of_prime) hNS htem habh htwo hthree hK htr V
    hV hA hO

/-- **Resolution in dimension 4 from Problem W, without the outside hypothesis**, and without the hypothesis `MonomialInseparableStepRankOne`. This is `Singularity.resolutionDimFourCharP_of_problemW_rankOneReduction` with `Singularity.monomialInseparableStepRankOne_of_prime`. The other hypotheses stay. The library does not prove them, and this theorem does not prove resolution in dimension 4. -/
theorem resolutionDimFourCharP_of_problemW_rankOneReduction_of_prime
    (hW : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      ProblemW.{u} p 4 k)
    (htem : localUniformization_inseparable.{u})
    (habh : localUniformization_abhyankar.{u})
    (hNS : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      RankOneReductionOverField k 4)
    (hperf : LocalUniformizationOfPerfectFour.{u})
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u})
    (hpatch : resolution_of_localUniformization_four.{u}) :
    ResolutionDimFourCharP.{u} :=
  resolutionDimFourCharP_of_problemW_rankOneReduction hW htem
    (fun p hp _ _ _ _ =>
      have : Fact p.Prime := ⟨hp⟩
      monomialInseparableStepRankOne_of_prime)
    habh hNS hperf htwo hthree hpatch

/-- **The main reduction without the outside hypothesis, in the `Fund_4` form**, and without the hypothesis `MonomialInseparableStepRankOne`. This is `Singularity.resolutionDimFourCharP_of_problemW_rankOneReduction_fund4` with `Singularity.monomialInseparableStepRankOne_of_prime`. The library does not prove the other hypotheses, and this theorem does not prove resolution in dimension 4. -/
theorem resolutionDimFourCharP_of_problemW_rankOneReduction_fund4_of_prime
    (hW : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      ProblemW.{u} p 4 k)
    (htem : localUniformization_inseparable.{u})
    (habh : localUniformization_abhyankar.{u})
    (hNS : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      RankOneReductionOverField k 4)
    (hperf : LocalUniformizationOfPerfectFour.{u})
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u})
    (hfund : FundamentalTheoremFour.{u})
    (hreg : regularModification_of_weakLocalUniformization_fundamental_four.{u})
    (hstrong : StrongResolutionOfRegularModificationFour.{u})
    (hbase : ResolutionBaseChangeFour.{u}) :
    ResolutionDimFourCharP.{u} :=
  resolutionDimFourCharP_of_problemW_rankOneReduction_fund4 hW htem
    (fun p hp _ _ _ _ =>
      have : Fact p.Prime := ⟨hp⟩
      monomialInseparableStepRankOne_of_prime)
    habh hNS hperf htwo hthree hfund hreg hstrong hbase

end RankOne

end Singularity
