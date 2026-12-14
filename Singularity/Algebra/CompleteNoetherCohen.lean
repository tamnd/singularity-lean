/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.CohenQuotientExists
import Singularity.Algebra.CohenWittRegular
import Singularity.Threefold.InseparableStep.CompleteNoether

/-!
# Noether normalization of a complete local domain of mixed characteristic

Let `(A, m, κ)` be a complete Noetherian local domain of characteristic `0` whose residue field `κ` has characteristic `p > 0`, and let `dim A = e + 1`. This file proves that there are a Cohen ring `C` for `κ` (a complete discrete valuation ring of characteristic `0` with maximal ideal `(p)`) and an injective finite ring map `C[[X_1, ..., X_e]] → A` ([Mat89, Theorem 29.4], mixed characteristic case). This is the first half of the proof that a complete Noetherian local ring of mixed characteristic is a Nagata ring (Volume 10, Theorem 6.2.4 of the handbook, and Appendix A.1.19). The file `Singularity/Threefold/InseparableStep/CompleteNoether.lean` proves the equicharacteristic case, with a field `K` in place of `C`.

The proof follows Matsumura.

1. The Cohen ring `C` and a local map `C → A` that induces an isomorphism of residue fields come from `Singularity.Algebra.exists_isCohenRing_isLocalHom`.
2. Since `A` is a domain of characteristic `0`, `p` is a nonzero element of `m`, so `dim A/pA ≤ e`. A system of parameters of `A/pA` lifts to `x_1, ..., x_e ∈ m` with `√(p, x_1, ..., x_e) = m` (`exists_radical_span_insert_eq_maximalIdeal`).
3. The theorem of Cohen (`Singularity.Algebra.exists_cohenMap_of_commRing`) gives a map of `C`-algebras `φ : C[[X_1, ..., X_e]] → A` with `φ (X_i) = x_i`.
4. The map `φ` is finite. First `A/(x)` is a finite `C`-module, by the complete Nakayama lemma for the `p`-adic topology of `C` (`moduleFinite_quotient_of_le_radical`). Then `A` is a finite module over `C[[X]]`, by the complete Nakayama lemma for the `(X)`-adic topology (`moduleFinite_of_moduleFinite_quotient`).
5. The map `φ` is injective by a count of dimensions: `dim C[[X_1, ..., X_e]] ≤ e + 1 = dim A` (`injective_of_finite_of_ringKrullDim_eq_succ`).

## Main results

* `Singularity.Algebra.moduleFinite_quotient_of_le_radical`: let `C → A` be a ring map to a Noetherian local ring with `C → κ` surjective, let `C` be precomplete for an ideal `I`, and let `J` be an ideal of `A` with `m ⊆ √(J + I A)`. Then `A/J` is a finite `C`-module.
* `Singularity.Algebra.finite_mvPowerSeries_of_le_radical_sup`: the map `φ : C[[X_1, ..., X_n]] → A` is finite if `√((φ (X_1), ..., φ (X_n)) + m_C A) ⊇ m`.
* `Singularity.Algebra.injective_of_finite_of_ringKrullDim_eq_succ`: a finite map `C[[X_1, ..., X_e]] → A` with `dim A = e + 1` is injective.
* `Singularity.Algebra.exists_injective_finite_mvPowerSeries_cohen`: [Mat89, Theorem 29.4], the case of a complete local domain of mixed characteristic.

## References

* [Mat89] H. Matsumura, Commutative ring theory, Theorem 29.4.
-/

open IsLocalRing

namespace Singularity.Algebra

universe u

section Finite

variable {A : Type*} [CommRing A] [IsLocalRing A] {C : Type*} [CommRing C] [Algebra C A]

/-- Let `y` generate the maximal ideal `m` of `A`, and let `C → κ` be surjective. Then each `a ∈ A` is congruent modulo `m^(n+1)` to `P (y)` for a polynomial `P` over `C` of total degree at most `n`. -/
theorem exists_totalDegree_le_sub_mem_pow_succ_of_commRing {σ : Type*} [Fintype σ] (y : σ → A)
    (hgen : maximalIdeal A = Ideal.span (Set.range y))
    (hres : Function.Surjective fun c : C => residue A (algebraMap C A c)) (a : A) (n : ℕ) :
    ∃ P : MvPolynomial σ C, P.totalDegree ≤ n ∧
      a - MvPolynomial.aeval y P ∈ maximalIdeal A ^ (n + 1) := by
  induction n with
  | zero =>
    have ha : a ∈ maximalIdeal A ^ 0 := by
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    obtain ⟨P, hP, haP⟩ := exists_homogeneous_sub_mem_pow_succ_of_commRing y hgen hres 0 a ha
    exact ⟨P, hP.totalDegree_le, haP⟩
  | succ n ih =>
    obtain ⟨P, hP, haP⟩ := ih
    obtain ⟨Q, hQ, haQ⟩ :=
      exists_homogeneous_sub_mem_pow_succ_of_commRing y hgen hres (n + 1) _ haP
    refine ⟨P + Q, (MvPolynomial.totalDegree_add P Q).trans
      (max_le (hP.trans (Nat.le_succ n)) hQ.totalDegree_le), ?_⟩
    rw [map_add, ← sub_sub]
    exact haQ

variable [IsNoetherianRing A]

/-- **The quotient is finite over the coefficient ring.** Let `A` be a Noetherian local ring, let `C → A` be a ring map with `C → κ` surjective, and let `C` be precomplete for an ideal `I` with `I A ⊆ m`. Let `J` be an ideal of `A` with `m ⊆ √(J + I A)`. Then `A/J` is a finite `C`-module. Some power `m^N` lies in `J + I A`, so the monomials of degree at most `N` in generators of `m` generate `A/J` modulo `I (A/J)`, and the complete Nakayama lemma applies. -/
theorem moduleFinite_quotient_of_le_radical (I : Ideal C) [IsPrecomplete I C]
    (hres : Function.Surjective fun c : C => residue A (algebraMap C A c)) (J : Ideal A)
    (hI : I.map (algebraMap C A) ≤ maximalIdeal A)
    (hJ : maximalIdeal A ≤ (J ⊔ I.map (algebraMap C A)).radical) :
    Module.Finite C (A ⧸ J) := by
  classical
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hJ
    (IsNoetherian.noetherian (maximalIdeal A))
  obtain ⟨y, hy⟩ := exists_maximalIdeal_eq_span_range_fin (R := A)
  obtain ⟨r, s, hs⟩ := Module.Finite.exists_fin (R := C)
    (M := MvPolynomial.restrictTotalDegree (Fin (maximalIdeal A).spanFinrank) C N)
  let L : A →ₗ[C] A ⧸ J := (Ideal.Quotient.mkₐ C J).toLinearMap
  let t : Fin r → A ⧸ J := fun i =>
    L (MvPolynomial.aeval y (s i : MvPolynomial (Fin (maximalIdeal A).spanFinrank) C))
  have := Singularity.isPrecomplete_pi (ι := Fin r) I
  have : IsHausdorff I (A ⧸ J) := IsHausdorff.of_map (J := maximalIdeal A) hI
  have hsurj : Function.Surjective (Fintype.linearCombination C t) := by
    refine surjective_of_mkQ_comp_surjective (I := I) ?_
    intro b
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨P, hP, haP⟩ := exists_totalDegree_le_sub_mem_pow_succ_of_commRing y hy hres a N
    have hPN : P ∈ MvPolynomial.restrictTotalDegree (Fin (maximalIdeal A).spanFinrank) C N := by
      rw [MvPolynomial.mem_restrictTotalDegree]
      exact hP
    have hmem : (⟨P, hPN⟩ : MvPolynomial.restrictTotalDegree
        (Fin (maximalIdeal A).spanFinrank) C N) ∈ Submodule.span C (Set.range s) := by
      rw [hs]
      exact Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun C).mp hmem
    have hPt : MvPolynomial.aeval y P = ∑ i, c i •
        MvPolynomial.aeval y (s i : MvPolynomial (Fin (maximalIdeal A).spanFinrank) C) := by
      have h := congrArg (fun q : MvPolynomial.restrictTotalDegree
        (Fin (maximalIdeal A).spanFinrank) C N =>
          MvPolynomial.aeval y (q : MvPolynomial (Fin (maximalIdeal A).spanFinrank) C)) hc
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul] at h
      exact h.symm
    have hfv : Fintype.linearCombination C t c = L (MvPolynomial.aeval y P) := by
      rw [Fintype.linearCombination_apply, hPt, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
    refine ⟨c, ?_⟩
    have h1 : MvPolynomial.aeval y P - a ∈ J ⊔ I.map (algebraMap C A) := by
      rw [← neg_sub]
      exact hN (Ideal.pow_le_pow_right (Nat.le_succ N) (Submodule.neg_mem _ haP))
    obtain ⟨j, hj, i, hi, hji⟩ := Submodule.mem_sup.mp h1
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, hfv,
      Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]
    change Ideal.Quotient.mk J (MvPolynomial.aeval y P) - Ideal.Quotient.mk J a ∈ _
    rw [← map_sub, ← hji, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hj, zero_add,
      IsScalarTower.algebraMap_eq C A (A ⧸ J), ← Ideal.map_map]
    exact Ideal.mem_map_of_mem _ hi
  exact Module.Finite.of_surjective (Fintype.linearCombination C t) hsurj

/-- **Lifting finiteness from a quotient.** Let `C → S → A` be ring maps to a Noetherian local ring `A`, let `S` be precomplete for an ideal `I`, and let `J = I A ⊆ m`. If `A/J` is a finite `C`-module, then `A` is a finite `S`-module, by the complete Nakayama lemma for the `I`-adic topology. -/
theorem moduleFinite_of_moduleFinite_quotient {S : Type*} [CommRing S] [Algebra C S]
    [Algebra S A] [IsScalarTower C S A] (I : Ideal S) [IsPrecomplete I S] (J : Ideal A)
    (hIJ : I.map (algebraMap S A) = J) (hJ : J ≤ maximalIdeal A) [Module.Finite C (A ⧸ J)] :
    Module.Finite S A := by
  obtain ⟨r, t, ht⟩ := Module.Finite.exists_fin (R := C) (M := A ⧸ J)
  choose u hu using fun i => Ideal.Quotient.mkₐ_surjective C J (t i)
  have := Singularity.isPrecomplete_pi (ι := Fin r) I
  have : IsHausdorff I A := IsHausdorff.of_map (J := maximalIdeal A) (hIJ.le.trans hJ)
  have hsurj : Function.Surjective (Fintype.linearCombination S u) := by
    refine surjective_of_mkQ_comp_surjective (I := I) ?_
    intro b
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    have hmem : Ideal.Quotient.mkₐ C J a ∈ Submodule.span C (Set.range t) := by
      rw [ht]
      exact Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun C).mp hmem
    refine ⟨fun i => algebraMap C S (c i), ?_⟩
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
      Ideal.smul_top_eq_map, hIJ, Submodule.restrictScalars_mem,
      ← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk C, map_sub, sub_eq_zero,
      Fintype.linearCombination_apply, map_sum, ← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [algebraMap_smul, map_smul, hu i]
  exact Module.Finite.of_surjective (Fintype.linearCombination S u) hsurj

variable [IsLocalRing C] [IsAdicComplete (maximalIdeal C) C]

/-- **Finiteness over a power series ring over a complete local ring.** Let `A` be a Noetherian local ring, let `C` be a complete local ring, let `C → κ` be surjective with `m_C A ⊆ m`, and let `φ : C[[X_1, ..., X_n]] → A` be a map of `C`-algebras with `φ (X_i) ∈ m`. If `m ⊆ √((φ (X_1), ..., φ (X_n)) + m_C A)`, then `φ` is finite. -/
theorem finite_mvPowerSeries_of_le_radical_sup {σ : Type*} [Fintype σ]
    (hres : Function.Surjective fun c : C => residue A (algebraMap C A c))
    (hC : (maximalIdeal C).map (algebraMap C A) ≤ maximalIdeal A)
    (φ : MvPowerSeries σ C →ₐ[C] A) (hxm : ∀ i, φ (MvPowerSeries.X i) ∈ maximalIdeal A)
    (hx : maximalIdeal A ≤ (Ideal.span (Set.range fun i => φ (MvPowerSeries.X i)) ⊔
      (maximalIdeal C).map (algebraMap C A)).radical) :
    φ.Finite := by
  let : Algebra (MvPowerSeries σ C) A := φ.toRingHom.toAlgebra
  have : IsScalarTower C (MvPowerSeries σ C) A :=
    IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  have := moduleFinite_quotient_of_le_radical (maximalIdeal C) hres _ hC hx
  have hmap : (Ideal.span (Set.range (MvPowerSeries.X (σ := σ) (R := C)))).map
      (algebraMap (MvPowerSeries σ C) A) =
      Ideal.span (Set.range fun i => φ (MvPowerSeries.X i)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have hle : Ideal.span (Set.range fun i => φ (MvPowerSeries.X i)) ≤ maximalIdeal A := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hxm i
  exact moduleFinite_of_moduleFinite_quotient (C := C)
    (Ideal.span (Set.range (MvPowerSeries.X (σ := σ) (R := C)))) _ hmap hle

end Finite

section Injective

/-- Let `C` be a Noetherian local ring whose maximal ideal is principal, and let `A` be a ring with `dim A = e + 1`. Then each finite ring map `C[[X_1, ..., X_e]] → A` is injective, because `dim C[[X_1, ..., X_e]] ≤ e + 1` and the dimension drops modulo a nonzero element. -/
theorem injective_of_finite_of_ringKrullDim_eq_succ {A : Type*} [CommRing A] {C : Type*}
    [CommRing C] [IsDomain C] [IsLocalRing C] [IsNoetherianRing C] {π : C}
    (hπ : maximalIdeal C = Ideal.span {π}) {e : ℕ} (he : ringKrullDim A = e + 1)
    (φ : MvPowerSeries (Fin e) C →+* A) (hφ : φ.Finite) : Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hne
  have hnzd : f ∈ nonZeroDivisors (MvPowerSeries (Fin e) C) := mem_nonZeroDivisors_of_ne_zero hne
  let ψ : MvPowerSeries (Fin e) C ⧸ Ideal.span {f} →+* A :=
    Ideal.Quotient.lift _ φ fun g hg => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hg
      rw [map_mul, hf, mul_zero]
  have hcomp : ψ.comp (Ideal.Quotient.mk (Ideal.span {f})) = φ := rfl
  have hψ : ψ.Finite := by
    apply RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk (Ideal.span {f}))
    rw [hcomp]
    exact hφ
  let : Algebra (MvPowerSeries (Fin e) C ⧸ Ideal.span {f}) A := ψ.toAlgebra
  have : Module.Finite (MvPowerSeries (Fin e) C ⧸ Ideal.span {f}) A := hψ
  have h1 :=
    Singularity.ringKrullDim_le_of_isIntegral (MvPowerSeries (Fin e) C ⧸ Ideal.span {f}) A
  have h2 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hnzd
  have h3 := ringKrullDim_mvPowerSeries_le_card_add_one (σ := Fin e) hπ
  rw [Fintype.card_fin] at h3
  have h4 : ringKrullDim A + 1 ≤
      ringKrullDim (MvPowerSeries (Fin e) C ⧸ Ideal.span {f}) + 1 := by
    gcongr
  have h5 := (h4.trans h2).trans h3
  rw [he] at h5
  have h6 : e + 1 + 1 ≤ e + 1 := by exact_mod_cast h5
  omega

end Injective

section Parameters

variable {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

/-- Let `A` be a Noetherian local ring with `dim A = e + 1`, and let `π ∈ m` be a nonzerodivisor. Then there are `x_1, ..., x_e ∈ m` with `√(π, x_1, ..., x_e) = m`. They are lifts of a system of parameters of `A/πA`, padded with zeros, since `dim A/πA ≤ e`. -/
theorem exists_radical_span_insert_eq_maximalIdeal {π : A} (hπ : π ∈ maximalIdeal A)
    (hπ0 : π ∈ nonZeroDivisors A) {e : ℕ} (he : ringKrullDim A = e + 1) :
    ∃ x : Fin e → A, (∀ i, x i ∈ maximalIdeal A) ∧
      (Ideal.span (insert π (Set.range x))).radical = maximalIdeal A := by
  classical
  have hne : Ideal.span {π} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact (mem_maximalIdeal π).mp hπ
  have : Nontrivial (A ⧸ Ideal.span {π}) := Ideal.Quotient.nontrivial_iff.mpr hne
  have : IsLocalRing (A ⧸ Ideal.span {π}) := .of_surjective' _ Ideal.Quotient.mk_surjective
  obtain ⟨s, hs, hcard⟩ := exists_card_eq_ringKrullDim (R := A ⧸ Ideal.span {π})
  have hdim := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hπ0
  rw [← hcard, he] at hdim
  have hse : s.card ≤ e := by
    have h : s.card + 1 ≤ e + 1 := by exact_mod_cast hdim
    omega
  let g : Fin s.card → A := fun i =>
    Function.surjInv Ideal.Quotient.mk_surjective (s.equivFin.symm i : A ⧸ Ideal.span {π})
  have hg : ∀ i, Ideal.Quotient.mk (Ideal.span {π}) (g i) = s.equivFin.symm i := fun i =>
    Function.surjInv_eq Ideal.Quotient.mk_surjective _
  let x : Fin e → A := fun i => if h : (i : ℕ) < s.card then g ⟨i, h⟩ else 0
  have hspan : Ideal.span (Set.range (Ideal.Quotient.mk (Ideal.span {π}) ∘ x)) =
      Ideal.span (s : Set (A ⧸ Ideal.span {π})) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases h : (i : ℕ) < s.card
      · simp only [Function.comp_apply, x, h, ↓reduceDIte, hg]
        exact Ideal.subset_span (s.equivFin.symm ⟨i, h⟩).2
      · simp only [Function.comp_apply, x, h, ↓reduceDIte, map_zero]
        exact Ideal.zero_mem _
    · rw [Ideal.span_le]
      intro b hb
      refine Ideal.subset_span ⟨⟨s.equivFin ⟨b, hb⟩, (s.equivFin ⟨b, hb⟩).2.trans_le hse⟩, ?_⟩
      simp [x, hg]
  have hmapT : (Ideal.span (insert π (Set.range x))).map (Ideal.Quotient.mk (Ideal.span {π})) =
      Ideal.span (s : Set (A ⧸ Ideal.span {π})) := by
    rw [Ideal.map_span, Set.image_insert_eq, Ideal.Quotient.mk_singleton_self,
      Ideal.span_insert_zero, ← Set.range_comp, hspan]
  have hT : Ideal.span (insert π (Set.range x)) =
      (Ideal.span (s : Set (A ⧸ Ideal.span {π}))).comap (Ideal.Quotient.mk (Ideal.span {π})) := by
    rw [← hmapT, Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    exact (sup_eq_left.mpr
      (Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert π _)))).symm
  have hrad : (Ideal.span (insert π (Set.range x))).radical = maximalIdeal A := by
    rw [hT, ← Ideal.comap_radical, hs]
    exact eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
  refine ⟨x, fun i => ?_, hrad⟩
  rw [← hrad]
  exact Ideal.le_radical (Ideal.subset_span (Set.mem_insert_of_mem π ⟨i, rfl⟩))

end Parameters

/-- **Noether normalization of a complete local domain of mixed characteristic** ([Mat89, Theorem 29.4]). Let `A` be a complete Noetherian local domain of characteristic `0` whose residue field has characteristic `p`, and let `dim A = e + 1`. Then there are a Cohen ring `C` for the residue field of `A`, that is, a complete discrete valuation ring of characteristic `0` with maximal ideal `(p)`, and an injective finite ring map `C[[X_1, ..., X_e]] → A`. -/
theorem exists_injective_finite_mvPowerSeries_cohen (p : ℕ) [Fact p.Prime] (A : Type u)
    [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] [CharZero A] [CharP (ResidueField A) p] {e : ℕ}
    (he : ringKrullDim A = e + 1) :
    ∃ (C : Type u) (_ : CommRing C) (_ : IsDomain C) (_ : IsDiscreteValuationRing C),
      CharZero C ∧ maximalIdeal C = Ideal.span {(p : C)} ∧ IsAdicComplete (maximalIdeal C) C ∧
        ∃ φ : MvPowerSeries (Fin e) C →+* A, Function.Injective φ ∧ φ.Finite := by
  obtain ⟨C, _, _, _, h1, h2, h3, e', ψ, -, hres, -⟩ := exists_isCohenRing_isLocalHom p A
  let : Algebra C A := ψ.toAlgebra
  have hsurj : Function.Surjective fun c : C => residue A (algebraMap C A c) := by
    intro b
    obtain ⟨y, hy⟩ := residue_surjective (e'.symm b)
    refine ⟨y, ?_⟩
    change residue A (ψ y) = b
    rw [hres, hy, RingEquiv.apply_symm_apply]
  have hpm : (p : A) ∈ maximalIdeal A := by
    rw [← residue_eq_zero_iff, map_natCast]
    exact CharP.cast_eq_zero _ p
  have hp0 : (p : A) ∈ nonZeroDivisors A :=
    mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hpC : (maximalIdeal C).map (algebraMap C A) = Ideal.span {(p : A)} := by
    rw [h2, Ideal.map_span, Set.image_singleton, map_natCast]
  obtain ⟨x, hxm, hx⟩ := exists_radical_span_insert_eq_maximalIdeal hpm hp0 he
  obtain ⟨φ, hφX, -, -⟩ := exists_cohenMap_of_commRing (A := C) x hxm
  have hfin : φ.Finite := by
    refine finite_mvPowerSeries_of_le_radical_sup hsurj ?_ φ (fun i => by rw [hφX i]; exact hxm i) ?_
    · rw [hpC, Ideal.span_le, Set.singleton_subset_iff]
      exact hpm
    · simp only [hφX]
      rw [hpC, sup_comm, ← Ideal.span_insert, hx]
  exact ⟨C, inferInstance, inferInstance, inferInstance, h1, h2, h3, φ.toRingHom,
    injective_of_finite_of_ringKrullDim_eq_succ h2 he φ.toRingHom hfin, hfin⟩

end Singularity.Algebra
