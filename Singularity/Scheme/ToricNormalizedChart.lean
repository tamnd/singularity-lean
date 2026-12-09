/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.ToricBlowupChart
import Singularity.Algebra.NormalizedChart

/-!
# The normalized charts of the blowup of a monomial ideal

Step 2 of the proof of Proposition 6.4.6(2) of Volume 10 of the handbook, as a statement on rings. Let `A` be a domain, `σ = ⟨s⟩` a cone, `R = A[S_σ]` and `I = (χ^{a_1}, ..., χ^{a_q}) ⊆ R` a monomial ideal (`Singularity.Toric.monomialIdeal`), with the cones `τ_j = {u ∈ σ : a_j(u) ≤ a_i(u) for all i}` (`Singularity.Toric.normalCone`). By Proposition 6.2.9(1) the normalization of the chart `R[I/χ^{a_j}]` of the blowup is
`C_j' = {g/χ^{n a_j} : n ≥ 0, g ∈ closure(I^n)} ⊆ R_{χ^{a_j}}`
(`Singularity.Algebra.normalizedChart`, the integral closure of the chart by `Singularity.Algebra.normalizedChart_eq_integralClosure`). This file proves `C_j' ≅ A[S_{τ_j}]` (`Singularity.Toric.normalizedChartEquivMonoidAlgebra`), compatibly with the maps from `R`, where on the toric side the map from `R` is induced by `S_σ ⊆ S_{τ_j}` (`Singularity.Toric.normalizedChartEquivMonoidAlgebra_algebraMap`). So the normalization of the chart `Spec R[I/χ^{a_j}]` is `U_{τ_j} = Spec A[S_{τ_j}]` (`Singularity.Toric.integralClosureEquivMonoidAlgebra`).

## The proof

Both rings embed into the Laurent ring `A[M]`, `M = ℤ^r`. On the toric side the embedding is the inclusion `A[S_{τ_j}] → A[M]` (`Singularity.Toric.monoidIncl`). On the other side, `χ^{a_j}` is a unit of `A[M]`, so the inclusion `R → A[M]` extends to `R_{χ^{a_j}} → A[M]` (`Singularity.Toric.awayLaurent`), and this map is injective (`Singularity.Toric.awayLaurent_injective`). It sends `g/χ^{n a_j}` to `g χ^{-n a_j}`.

The two images agree (`Singularity.Toric.range_normalizedChartToLaurent`). Let `g ∈ closure(I^n)`. Every exponent `y` of `g` lies in `n P`, `P` the Newton polyhedron of `I`, by part 1 of Proposition 6.4.6 for `I^n`, so `y - n a_j ∈ S_{τ_j}` by Step 2 (`Singularity.Toric.mem_monoid_normalCone_of_isNewtonPoint`), and `g χ^{-n a_j}` lies in `A[S_{τ_j}]`. Conversely, for `m ∈ S_{τ_j}` there are `n` and `y = m + n a_j` with `χ^y` integral over `I^n` (`Singularity.Toric.mem_monoid_normalCone_iff`), and then `χ^m` is the image of `χ^y/χ^{n a_j} ∈ C_j'`.

## What is not proved

Step 3 of the proof of Proposition 6.4.6(2), the gluing of the charts `U_{τ_j}` into `X_{Σ_I}`, is not formalized here. When all powers of `I` are integrally closed, the chart itself is `A[S_{τ_j}]` (`Singularity.Toric.idealChartEquivMonoidAlgebra`), with no domain hypothesis.
-/

universe u

namespace Singularity

namespace Toric

open _root_.Singularity.Algebra

variable {r q : ℕ} {s : Finset (Fin r → ℤ)} {A : Type u} [CommRing A]

section Laurent

variable (a : Fin q → monoid (cone s)) (j : Fin q)

/-- The image of `g/χ^{n a_j}` in `A[M]` is `g χ^{-n a_j}`. -/
theorem awayLaurent_fraction (g : AddMonoidAlgebra A (monoid (cone s))) (n : ℕ) :
    awayLaurent A a j (algebraMap _ _ g *
      IsLocalization.Away.invSelf (AddMonoidAlgebra.single (a j) (1 : A)) ^ n) =
        monoidIncl A (cone s) g * AddMonoidAlgebra.single (-(n • (a j : Fin r → ℤ))) 1 := by
  rw [map_mul, map_pow, awayLaurent_algebraMap, awayLaurent_invSelf, AddMonoidAlgebra.single_pow,
    one_pow, smul_neg]

/-- The monomial `χ^m` of `A[M]`, for `m ∈ S_τ`, is in the image of `A[S_τ]`. -/
theorem single_mem_range_monoidIncl {τ : PointedCone ℝ (Fin r → ℝ)} {m : Fin r → ℤ}
    (hm : m ∈ monoid τ) (c : A) :
    AddMonoidAlgebra.single m c ∈ (monoidIncl A τ).range :=
  ⟨AddMonoidAlgebra.single ⟨m, hm⟩ c, by
    rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
    rfl⟩

variable (A) in
/-- The map `C_j' → A[M]`, the restriction of `R_{χ^{a_j}} → A[M]` to the normalized chart. -/
noncomputable abbrev normalizedChartToLaurent :
    normalizedChart (monomialIdeal A a) (AddMonoidAlgebra.single (a j) (1 : A)) →+*
      AddMonoidAlgebra A (Fin r → ℤ) :=
  (awayLaurent A a j).comp (Subalgebra.val _).toRingHom

variable (A) in
/-- The map `C_j' → A[M]` is injective. -/
theorem normalizedChartToLaurent_injective : Function.Injective (normalizedChartToLaurent A a j) :=
  (awayLaurent_injective A a j).comp Subtype.val_injective

variable {a j}

/-- The inclusion `A[S_τ] → A[M]` is injective. -/
theorem monoidIncl_injective (τ : PointedCone ℝ (Fin r → ℝ)) :
    Function.Injective (monoidIncl A τ) :=
  AddMonoidAlgebra.mapDomain_injective Subtype.val_injective

end Laurent

section Chart

variable (A) [IsDomain A] (a : Fin q → monoid (cone s)) (j : Fin q)

/-- The image in `A[M]` of a fraction `g/χ^{n a_j}`, `g` integral over `I^n`, lies in `A[S_{τ_j}]`. -/
theorem awayLaurent_fraction_mem_range {n : ℕ} {g : AddMonoidAlgebra A (monoid (cone s))}
    (hg : g ∈ integralClosurePow (monomialIdeal A a) n) :
    awayLaurent A a j (algebraMap _ _ g *
      IsLocalization.Away.invSelf (AddMonoidAlgebra.single (a j) (1 : A)) ^ n) ∈
        (monoidIncl A (normalCone (cone s) (fun k => (a k : Fin r → ℤ)) j)).range := by
  classical
  rw [awayLaurent_fraction, ← AddMonoidAlgebra.sum_coeff_single g, Finsupp.sum, map_sum,
    Finset.sum_mul]
  refine Subring.sum_mem _ fun y hy => ?_
  rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
    AddMonoidAlgebra.single_mul_single, mul_one]
  refine single_mem_range_monoidIncl ?_ _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [zero_smul, neg_zero, add_zero]
    exact monoid_le_monoid_normalCone a j y.2
  · have h := isNewtonPoint_nsmul_of_mem_integralClosurePow a hn hg hy
    refine mem_monoid_normalCone_of_isNewtonPoint (n := n) ?_
    rw [AddSubmonoid.coe_subtype, ← sub_eq_add_neg, sub_add_cancel]
    exact h

/-- **Proposition 6.4.6(2), Step 2**: the images of `C_j'` and of `A[S_{τ_j}]` in the Laurent ring `A[M]` agree. -/
theorem range_normalizedChartToLaurent :
    (normalizedChartToLaurent A a j).range =
        (monoidIncl A (normalCone (cone s) (fun k => (a k : Fin r → ℤ)) j)).range := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨x, hx⟩, rfl⟩
    change awayLaurent A a j x ∈ _
    unfold normalizedChart at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨n, g, hg, rfl⟩ := hx
      exact awayLaurent_fraction_mem_range A a j hg
    | algebraMap g =>
      have := awayLaurent_fraction_mem_range A a j
        (show g ∈ integralClosurePow (monomialIdeal A a) 0 by
          rw [integralClosurePow_zero]; trivial)
      rwa [pow_zero, mul_one] at this
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  · rintro _ ⟨z, rfl⟩
    induction z using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add f g hf hg => rw [map_add]; exact add_mem hf hg
    | single m c =>
      obtain ⟨n, y, hy, hmem⟩ := (mem_monoid_normalCone_iff (A := A) a j).1 m.2
      have hc : AddMonoidAlgebra.single y c ∈ integralClosurePow (monomialIdeal A a) n := by
        have e : AddMonoidAlgebra.single y c =
            AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single y (1 : A) := by
          rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
        rw [e]
        exact Ideal.mul_mem_left _ _ hmem
      refine ⟨⟨_, mem_normalizedChart_of_mem hc⟩, ?_⟩
      change awayLaurent A a j (algebraMap _ _ (AddMonoidAlgebra.single y c) *
        IsLocalization.Away.invSelf (AddMonoidAlgebra.single (a j) (1 : A)) ^ n) = _
      rw [awayLaurent_fraction, AddMonoidAlgebra.mapDomainRingHom_apply,
        AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomainRingHom_apply,
        AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, mul_one,
        AddSubmonoid.coe_subtype, AddSubmonoid.coe_subtype, hy, add_neg_cancel_right]

/-- **Proposition 6.4.6(2), Step 2**: the normalized chart `C_j' = {g/χ^{n a_j} : g ∈ closure(I^n)}` of the blowup of `U_σ` along the monomial ideal `I` is isomorphic to `A[S_{τ_j}]`. Both are identified with the same subring of the Laurent ring `A[M]`. -/
noncomputable def normalizedChartEquivMonoidAlgebra :
    normalizedChart (monomialIdeal A a) (AddMonoidAlgebra.single (a j) (1 : A)) ≃+*
      AddMonoidAlgebra A (monoid (normalCone (cone s) (fun k => (a k : Fin r → ℤ)) j)) :=
  (RingEquiv.ofBijective (normalizedChartToLaurent A a j).rangeRestrict
      ⟨fun _ _ h => normalizedChartToLaurent_injective A a j (congrArg Subtype.val h),
        (normalizedChartToLaurent A a j).rangeRestrict_surjective⟩).trans
    ((RingEquiv.subringCongr (range_normalizedChartToLaurent A a j)).trans
      (monoidInclRangeEquiv A (normalCone (cone s) (fun k => (a k : Fin r → ℤ)) j)).symm)

/-- The isomorphism `C_j' ≅ A[S_{τ_j}]` is compatible with the embeddings into the Laurent ring `A[M]`. -/
theorem monoidIncl_normalizedChartEquivMonoidAlgebra
    (z : normalizedChart (monomialIdeal A a) (AddMonoidAlgebra.single (a j) (1 : A))) :
    monoidIncl A (normalCone (cone s) (fun k => (a k : Fin r → ℤ)) j)
      (normalizedChartEquivMonoidAlgebra A a j z) = normalizedChartToLaurent A a j z :=
  congrArg Subtype.val ((monoidInclRangeEquiv A _).apply_symm_apply
    (RingEquiv.subringCongr (range_normalizedChartToLaurent A a j)
      ((normalizedChartToLaurent A a j).rangeRestrict z)))

/-- The isomorphism `C_j' ≅ A[S_{τ_j}]` is compatible with the maps from `R = A[S_σ]`: on the toric side the map from `R` is induced by the inclusion `S_σ ⊆ S_{τ_j}`. -/
theorem normalizedChartEquivMonoidAlgebra_algebraMap (g : AddMonoidAlgebra A (monoid (cone s))) :
    normalizedChartEquivMonoidAlgebra A a j (algebraMap _ _ g) = normalConeHom A a j g := by
  apply monoidIncl_injective
  rw [monoidIncl_normalizedChartEquivMonoidAlgebra, ← RingHom.comp_apply (monoidIncl A _),
    monoidIncl_comp_normalConeHom]
  exact awayLaurent_algebraMap A a j g

/-- The isomorphism `C_j' ≅ A[S_{τ_j}]` sends `χ^{a_i}/χ^{a_j}` to `χ^{a_i - a_j}`. -/
theorem normalizedChartEquivMonoidAlgebra_div (i : Fin q)
    (h : algebraMap _ (Localization.Away (AddMonoidAlgebra.single (a j) (1 : A)))
        (AddMonoidAlgebra.single (a i) (1 : A)) *
        IsLocalization.Away.invSelf (AddMonoidAlgebra.single (a j) (1 : A)) ∈
      normalizedChart (monomialIdeal A a) (AddMonoidAlgebra.single (a j) (1 : A))) :
    normalizedChartEquivMonoidAlgebra A a j ⟨_, h⟩ =
      AddMonoidAlgebra.single ⟨_, sub_mem_monoid_normalCone a j i⟩ 1 := by
  apply monoidIncl_injective
  rw [monoidIncl_normalizedChartEquivMonoidAlgebra]
  have := awayLaurent_fraction a j (AddMonoidAlgebra.single (a i) (1 : A)) 1
  rw [pow_one] at this
  change awayLaurent A a j (algebraMap _ (Localization.Away (AddMonoidAlgebra.single (a j) (1 : A)))
    (AddMonoidAlgebra.single (a i) (1 : A)) *
      IsLocalization.Away.invSelf (AddMonoidAlgebra.single (a j) (1 : A))) = _
  rw [this, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single,
    AddMonoidAlgebra.single_mul_single, mul_one, one_smul, ← sub_eq_add_neg]
  rfl

/-- **Proposition 6.4.6(2), Step 2, with Proposition 6.2.9(1)**: the normalization of the chart `R[I/χ^{a_j}]` of the blowup of `U_σ` along the monomial ideal `I`, its integral closure in `R_{χ^{a_j}}`, is isomorphic to `A[S_{τ_j}]`. -/
noncomputable def integralClosureEquivMonoidAlgebra :
    ((integralClosure (idealChart (monomialIdeal A a) (AddMonoidAlgebra.single (a j) (1 : A)))
      (Localization.Away (AddMonoidAlgebra.single (a j) (1 : A)))).restrictScalars
        (AddMonoidAlgebra A (monoid (cone s))) :
        Subalgebra (AddMonoidAlgebra A (monoid (cone s)))
          (Localization.Away (AddMonoidAlgebra.single (a j) (1 : A)))) ≃+*
      AddMonoidAlgebra A (monoid (normalCone (cone s) (fun k => (a k : Fin r → ℤ)) j)) :=
  (Subalgebra.equivOfEq _ _ (normalizedChart_eq_integralClosure
    (show AddMonoidAlgebra.single (a j) (1 : A) ∈ monomialIdeal A a from
      Ideal.subset_span ⟨j, rfl⟩) (single_ne_zero_monoid (a j))).symm).toRingEquiv.trans
      (normalizedChartEquivMonoidAlgebra A a j)

end Chart

end Toric

end Singularity
