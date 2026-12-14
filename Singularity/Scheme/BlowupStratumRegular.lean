/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Singularity.Algebra.GenericRegularPerfect
import Singularity.Algebra.RegularLocalization
import Singularity.Algebra.RegularSystem
import Singularity.Scheme.BlowupStratumChart
import Singularity.Surface.Blowup.Chart
import Singularity.Surface.Blowup.IdealChart

/-!
# Proposition 6.3.7, Steps 1 and 2: the chart of the blowup of a stratum is regular

Proposition 6.3.7 of Volume 10 of the handbook, Steps 1 and 2 of its proof, for a stratum of any codimension. Let `R` be a ring, `a, b_0, ..., b_{n-1} ∈ R`, and let `B = R[b_0/a, ..., b_{n-1}/a] ⊆ R_a` be the chart for `a` of the blowup of `I = (a, b_0, ..., b_{n-1})` (`Singularity.idealChart`).

* Step 1. If `a` is a nonzerodivisor and each `b_k` is a nonzerodivisor modulo `(a) + (b_j : j > k)`, then `B` is the expected ring `R[T_0, ..., T_{n-1}]/(a T_j - b_j)` (`Singularity.ker_stratumChartAeval`, `Singularity.range_stratumChartAeval`), and `B/aB ≅ (R/I)[T_0, ..., T_{n-1}]` (`Singularity.stratumChartQuotientEquiv`).
* Step 2. If `R` is a regular local ring and `a, b_0, ..., b_{n-1}` are part of a regular system of parameters, then `B` is a regular ring (`Singularity.isRegularRing_idealChart_stratum`).

## The proof of Step 1

The book localizes `R[T]` at a prime and permutes the regular sequence `a, a T_1 - b_1, ..., a T_n - b_n`. Here the proof is by induction on `n`, one variable at a time, as in the case `n = 1` of `Singularity.ker_stratumChartMap`. Write `L` for the ideal `(a T_j - b_j : j ≥ 1)` of `A = R[T_1, ..., T_{n-1}]`. Modulo `a`, the ideal `L` is `(a, b_1, ..., b_{n-1}) A`, so `b_0` is a nonzerodivisor on `A/(L + aA) = (R/(a, b_1, ..., b_{n-1}))[T]`, and by induction `a` is a nonzerodivisor on `A/L`. One more variable (`Singularity.mem_map_C_sup_span_of_C_mul_mem`): if `a F = P + G (a T_0 - b_0)` with `P ∈ L A[T_0]`, then comparing coefficients gives `b_0 G_m ∈ L + (a)`, so `G = G_1 + a H` with `G_1 ∈ L A[T_0]`, and `a (F - H (a T_0 - b_0)) ∈ L A[T_0]` gives `F ∈ L A[T_0] + (a T_0 - b_0)`.

So `a` is a nonzerodivisor modulo `(a T_j - b_j)`. Each `F` satisfies `a^d F ≡ c` modulo `(a T_j - b_j)` with `a^d F(b/a) = c`, so if `F(b/a) = 0`, then `a^N F ∈ (a T_j - b_j)` and `F ∈ (a T_j - b_j)`.

## The proof of Step 2

The ring `B` is a Noetherian domain, `B_a = R_a` is regular, and `B/aB ≅ (R/I)[T]` is regular, since `R/I` is a regular local ring (Part 1 in local form, `Singularity.Algebra.isRegularLocalRing_quotient_span_range`), its localizations are regular (`Singularity.Algebra.isRegularLocalRing_localization`), and a polynomial ring over a regular ring is regular. So `B` is regular (`Singularity.Algebra.isRegularRing_of_quotient_of_isLocalization`). The parameters are numbered so that `b_k = z_{s-k}` for the regular system of parameters `z_0, ..., z_{d-1}` and `a = z_0`: then `(a) + (b_j : j > k)` is `(z_0, ..., z_{s-k-1})` and `b_k = z_{s-k}` is the next parameter.

## Main results

* `Singularity.mem_map_C_sup_span_of_C_mul_mem`: one variable of Step 1, modulo an ideal.
* `Singularity.stratumIdeal`: the ideal `(a T_j - b_j)`, with `Singularity.stratumIdeal_sup_span_C`: modulo `a` it is `(a, b_0, ..., b_{n-1})`.
* `Singularity.mem_stratumIdeal_of_C_mul_mem`: `a` is a nonzerodivisor modulo `(a T_j - b_j)`.
* `Singularity.stratumChartAeval`, `Singularity.range_stratumChartAeval`, `Singularity.ker_stratumChartAeval`: Step 1, the chart is `R[T]/(a T_j - b_j)`.
* `Singularity.stratumChartQuotientEquiv`: Step 1, `B/aB ≅ (R/I)[T]`.
* `Singularity.isRegularRing_idealChart_stratum`: Step 2, the chart is a regular ring.
-/

open Ideal

namespace Singularity

section OneStep

open Polynomial

variable {A : Type*} [CommRing A] {K : Ideal A} {a b : A}

/-- One variable of Step 1 of the proof of Proposition 6.3.7, modulo an ideal `K`. Let `a` be a nonzerodivisor modulo `K` and `b` a nonzerodivisor modulo `K + (a)`. Then `a` is a nonzerodivisor modulo `K A[X] + (aX - b)`. -/
theorem mem_map_C_sup_span_of_C_mul_mem (ha : ∀ x, a * x ∈ K → x ∈ K)
    (hb : ∀ x, b * x ∈ K ⊔ span {a} → x ∈ K ⊔ span {a}) {F : A[X]}
    (hF : C a * F ∈ K.map C ⊔ span {C a * X - C b}) :
    F ∈ K.map C ⊔ span {C a * X - C b} := by
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Submodule.mem_sup.1 hF
  obtain ⟨G, rfl⟩ := mem_span_singleton'.1 hQ
  have hG : G ∈ K.map C ⊔ span {C a} := by
    have h : G ∈ (K ⊔ span {a}).map C := by
      refine Ideal.mem_map_C_iff.2 fun n => hb _ ?_
      have h := congrArg (coeff · n) hPQ
      have h' : G * (C a * X - C b) = C a * (G * X) - C b * G := by ring
      simp only [h', coeff_add, coeff_sub, coeff_C_mul] at h
      have hb' : b * G.coeff n = P.coeff n + ((G * X).coeff n - F.coeff n) * a := by
        linear_combination -h
      rw [hb']
      exact add_mem (mem_sup_left (Ideal.mem_map_C_iff.1 hP n))
        (mem_sup_right (mul_mem_left _ _ (mem_span_singleton_self a)))
    rwa [Ideal.map_sup, Ideal.map_span, Set.image_singleton] at h
  obtain ⟨G₁, hG₁, G₂, hG₂, rfl⟩ := Submodule.mem_sup.1 hG
  obtain ⟨H, rfl⟩ := mem_span_singleton'.1 hG₂
  have hY : F - H * (C a * X - C b) ∈ K.map C := by
    have h : C a * (F - H * (C a * X - C b)) ∈ K.map C := by
      have h' : C a * (F - H * (C a * X - C b)) = P + G₁ * (C a * X - C b) := by
        linear_combination -hPQ
      rw [h']
      exact add_mem hP (mul_mem_right _ _ hG₁)
    refine Ideal.mem_map_C_iff.2 fun n => ha _ ?_
    rw [← coeff_C_mul]
    exact Ideal.mem_map_C_iff.1 h n
  have h : F = (F - H * (C a * X - C b)) + H * (C a * X - C b) := by ring
  rw [h]
  exact add_mem (mem_sup_left hY) (mem_sup_right (mul_mem_left _ _ (mem_span_singleton_self _)))

end OneStep

section Stratum

open MvPolynomial

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The ideal `(a T_j - b_j)` of `R[T_0, ..., T_{n-1}]`. By Step 1 of the proof of Proposition 6.3.7 it is the kernel of the chart map of the blowup of `(a, b_0, ..., b_{n-1})` (`Singularity.ker_stratumChartAeval`). -/
noncomputable def stratumIdeal (a : R) (b : Fin n → R) : Ideal (MvPolynomial (Fin n) R) :=
  span (Set.range fun j => C a * X j - C (b j))

/-- Modulo `a`, the ideal `(a T_j - b_j)` is `(a, b_0, ..., b_{n-1})`. -/
theorem stratumIdeal_sup_span_C (a : R) (b : Fin n → R) :
    stratumIdeal a b ⊔ span {C a} = (span (insert a (Set.range b))).map C := by
  rw [stratumIdeal, Ideal.map_span, Set.image_insert_eq, ← Set.range_comp]
  refine le_antisymm (sup_le (span_le.2 ?_) (span_le.2 ?_)) (span_le.2 ?_)
  · rintro _ ⟨j, rfl⟩
    exact sub_mem (mul_mem_right _ _ (subset_span (Set.mem_insert _ _)))
      (subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩))
  · rintro _ rfl
    exact subset_span (Set.mem_insert _ _)
  · rintro _ (rfl | ⟨j, rfl⟩)
    · exact mem_sup_right (mem_span_singleton_self _)
    · have h : C (b j) = C a * X j - (C a * X j - C (b j)) := by ring
      show C (b j) ∈ _
      rw [h]
      exact sub_mem (mem_sup_right (mul_mem_right _ _ (mem_span_singleton_self _)))
        (mem_sup_left (subset_span ⟨j, rfl⟩))

/-- **Step 1 of the proof of Proposition 6.3.7 of Volume 10**, the regular sequence. Let `a` be a nonzerodivisor of `R` and let each `b_k` be a nonzerodivisor modulo `(a) + (b_j : j > k)`. Then `a` is a nonzerodivisor modulo `(a T_j - b_j)`: if `a F ∈ (a T_j - b_j)`, then `F ∈ (a T_j - b_j)`. -/
theorem mem_stratumIdeal_of_C_mul_mem {a : R} {b : Fin n → R} (ha : ∀ x, a * x = 0 → x = 0)
    (hb : ∀ k x, b k * x ∈ span (insert a (b '' Set.Ioi k)) →
      x ∈ span (insert a (b '' Set.Ioi k)))
    {F : MvPolynomial (Fin n) R} (hF : C a * F ∈ stratumIdeal a b) : F ∈ stratumIdeal a b := by
  induction n with
  | zero =>
    rw [stratumIdeal, Set.range_eq_empty, span_empty, mem_bot] at hF ⊢
    ext m
    simpa using ha (F.coeff m)
      (by simpa [MvPolynomial.coeff_C_mul] using congrArg (fun p => p.coeff m) hF)
  | succ n ih =>
    have hC : ∀ r : R, finSuccEquiv R n (C r) = Polynomial.C (C r) := fun r => by
      simp [finSuccEquiv_apply]
    have hsucc : ∀ i : Fin n, finSuccEquiv R n (C a * X i.succ - C (b i.succ)) =
        Polynomial.C (C a * X i - C (b i.succ)) := fun i => by
      simp [hC, finSuccEquiv_X_succ]
    have hzero : finSuccEquiv R n (C a * X 0 - C (b 0)) =
        Polynomial.C (C a) * Polynomial.X - Polynomial.C (C (b 0)) := by
      simp [hC, finSuccEquiv_X_zero]
    have hmap : (stratumIdeal a b).map (finSuccEquiv R n) =
        (stratumIdeal a (b ∘ Fin.succ)).map Polynomial.C ⊔
          span {Polynomial.C (C a) * Polynomial.X - Polynomial.C (C (b 0))} := by
      rw [stratumIdeal.eq_1 a b, Ideal.map_span]
      refine le_antisymm (span_le.2 ?_) (sup_le ?_ (span_le.2 ?_))
      · rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
        cases j using Fin.cases with
        | zero => exact mem_sup_right (subset_span hzero)
        | succ i =>
          rw [SetLike.mem_coe, hsucc]
          exact mem_sup_left (mem_map_of_mem _ (subset_span ⟨i, rfl⟩))
      · rw [Ideal.map_le_iff_le_comap, stratumIdeal]
        refine span_le.2 ?_
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, mem_comap]
        exact subset_span ⟨_, ⟨i.succ, rfl⟩, hsucc i⟩
      · rintro _ rfl
        exact subset_span ⟨_, ⟨0, rfl⟩, hzero⟩
    have hmem : ∀ G, G ∈ stratumIdeal a b ↔
        finSuccEquiv R n G ∈ (stratumIdeal a b).map (finSuccEquiv R n) := fun G => by
      rw [← mem_comap, comap_map_of_bijective _ (finSuccEquiv R n).bijective]
    rw [hmem, hmap] at hF ⊢
    rw [map_mul, hC] at hF
    refine mem_map_C_sup_span_of_C_mul_mem (fun x hx => ih (b := b ∘ Fin.succ) (F := x) ?_ hx)
      (fun x hx => ?_) hF
    · intro k y hy
      rw [Set.image_comp, Fin.image_succ_Ioi] at hy ⊢
      exact hb k.succ y hy
    · have hI : Set.range (b ∘ Fin.succ) = b '' Set.Ioi 0 := by
        rw [Set.range_comp, Fin.range_succ]
        congr 1
        ext j
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_Ioi]
        exact (Fin.pos_iff_ne_zero' j).symm
      rw [stratumIdeal_sup_span_C, hI] at hx ⊢
      refine MvPolynomial.mem_map_C_iff.2 fun m => hb 0 _ ?_
      have h := MvPolynomial.mem_map_C_iff.1 hx m
      rwa [coeff_C_mul] at h

/-- If `a^N F ∈ (a T_j - b_j)`, then `F ∈ (a T_j - b_j)`, under the hypotheses of `Singularity.mem_stratumIdeal_of_C_mul_mem`. -/
theorem mem_stratumIdeal_of_pow_mul_mem {a : R} {b : Fin n → R} (ha : ∀ x, a * x = 0 → x = 0)
    (hb : ∀ k x, b k * x ∈ span (insert a (b '' Set.Ioi k)) →
      x ∈ span (insert a (b '' Set.Ioi k)))
    {N : ℕ} {F : MvPolynomial (Fin n) R} (hF : C a ^ N * F ∈ stratumIdeal a b) :
    F ∈ stratumIdeal a b := by
  induction N generalizing F with
  | zero => simpa using hF
  | succ N ih =>
    rw [pow_succ', mul_assoc] at hF
    exact ih (mem_stratumIdeal_of_C_mul_mem ha hb hF)

/-- The chart map `R[T_0, ..., T_{n-1}] → R_a`, `T_j ↦ b_j/a`. Its image is the chart `R[I/a]` of the blowup of `I = (a, b_0, ..., b_{n-1})`. -/
noncomputable def stratumChartAeval (a : R) (b : Fin n → R) :
    MvPolynomial (Fin n) R →ₐ[R] Localization.Away a :=
  aeval fun j => algebraMap R (Localization.Away a) (b j) * IsLocalization.Away.invSelf a

/-- The chart map sends `T_j` to `b_j/a`. -/
theorem stratumChartAeval_X (a : R) (b : Fin n → R) (j : Fin n) :
    stratumChartAeval a b (X j) =
      algebraMap R (Localization.Away a) (b j) * IsLocalization.Away.invSelf a :=
  aeval_X _ _

/-- The image of `R[T] → R_a`, `T_j ↦ b_j/a`, is the chart `R[I/a]` for `I = (a, b_0, ..., b_{n-1})`. -/
theorem range_stratumChartAeval (a : R) (b : Fin n → R) :
    (stratumChartAeval a b).range = idealChart (span (insert a (Set.range b))) a := by
  rw [stratumChartAeval, ← Algebra.adjoin_range_eq_range_aeval]
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
  · rintro _ ⟨j, rfl⟩
    exact div_mem_idealChart (subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩))
  · rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe] at hx
    dsimp only
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with rfl | ⟨j, rfl⟩
      · rw [IsLocalization.Away.mul_invSelf]
        exact Subalgebra.one_mem _
      · exact Algebra.subset_adjoin ⟨j, rfl⟩
    | zero => simp
    | add y z _ _ hy hz =>
      rw [map_add, add_mul]
      exact add_mem hy hz
    | smul r y _ hy =>
      rw [smul_eq_mul, map_mul, mul_assoc]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ r) hy

/-- For each `F` there are `d` and `c ∈ R` with `a^d F ≡ c` modulo `(a T_j - b_j)` and `a^d F(b/a) = c` in `R_a`. -/
theorem exists_pow_mul_sub_C_mem_stratumIdeal (a : R) (b : Fin n → R)
    (F : MvPolynomial (Fin n) R) :
    ∃ (d : ℕ) (c : R), C a ^ d * F - C c ∈ stratumIdeal a b ∧
      algebraMap R (Localization.Away a) a ^ d * stratumChartAeval a b F = algebraMap R _ c := by
  have hu := IsLocalization.Away.mul_invSelf (S := Localization.Away a) a
  induction F using MvPolynomial.induction_on with
  | C c => exact ⟨0, c, by simp, by simp [stratumChartAeval]⟩
  | add p q hp hq =>
    obtain ⟨d, c, hpL, hpc⟩ := hp
    obtain ⟨e, c', hqL, hqc⟩ := hq
    refine ⟨d + e, a ^ e * c + a ^ d * c', ?_, ?_⟩
    · have h : C a ^ (d + e) * (p + q) - C (a ^ e * c + a ^ d * c') =
          C a ^ e * (C a ^ d * p - C c) + C a ^ d * (C a ^ e * q - C c') := by
        simp only [map_add, map_mul, map_pow]
        ring
      rw [h]
      exact add_mem (mul_mem_left _ _ hpL) (mul_mem_left _ _ hqL)
    · rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, ← hpc, ← hqc]
      ring
  | mul_X p j hp =>
    obtain ⟨d, c, hpL, hpc⟩ := hp
    refine ⟨d + 1, c * b j, ?_, ?_⟩
    · have h : C a ^ (d + 1) * (p * X j) - C (c * b j) =
          (C a ^ d * p - C c) * (C a * X j) + C c * (C a * X j - C (b j)) := by
        simp only [map_mul]
        ring
      rw [h]
      exact add_mem (mul_mem_right _ _ hpL) (mul_mem_left _ _ (subset_span ⟨j, rfl⟩))
    · rw [map_mul (stratumChartAeval a b), stratumChartAeval_X,
        map_mul (algebraMap R (Localization.Away a)), ← hpc]
      linear_combination (algebraMap R (Localization.Away a) a ^ d * stratumChartAeval a b p *
        algebraMap R (Localization.Away a) (b j)) * hu

/-- **Step 1 of the proof of Proposition 6.3.7 of Volume 10.** Let `a` be a nonzerodivisor and let each `b_k` be a nonzerodivisor modulo `(a) + (b_j : j > k)`. The kernel of `R[T] → R_a`, `T_j ↦ b_j/a`, is `(a T_j - b_j)`, so the chart `R[I/a]` is `R[T]/(a T_j - b_j)`. -/
theorem ker_stratumChartAeval {a : R} {b : Fin n → R} (ha : ∀ x, a * x = 0 → x = 0)
    (hb : ∀ k x, b k * x ∈ span (insert a (b '' Set.Ioi k)) →
      x ∈ span (insert a (b '' Set.Ioi k))) :
    RingHom.ker (stratumChartAeval a b) = stratumIdeal a b := by
  refine le_antisymm (fun F hF => ?_) (span_le.2 ?_)
  · obtain ⟨d, c, hL, hc⟩ := exists_pow_mul_sub_C_mem_stratumIdeal a b F
    rw [RingHom.mem_ker.1 hF, mul_zero, eq_comm,
      IsLocalization.map_eq_zero_iff (Submonoid.powers a)] at hc
    obtain ⟨⟨_, M, rfl⟩, hM⟩ := hc
    have hN : C a ^ (M + d) * F ∈ stratumIdeal a b := by
      have h : C a ^ (M + d) * F = C a ^ M * (C a ^ d * F - C c) + C (a ^ M * c) := by
        simp only [map_mul, map_pow]
        ring
      rw [h, show a ^ M * c = 0 from hM, map_zero, add_zero]
      exact mul_mem_left _ _ hL
    exact mem_stratumIdeal_of_pow_mul_mem ha hb hN
  · rintro _ ⟨j, rfl⟩
    have hu := IsLocalization.Away.mul_invSelf (S := Localization.Away a) a
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, stratumChartAeval_X,
      MvPolynomial.algHom_C, MvPolynomial.algHom_C]
    linear_combination algebraMap R (Localization.Away a) (b j) * hu

/-- The chart map `R[T] → R[I/a]`, `T_j ↦ b_j/a`, onto the chart. -/
noncomputable def stratumChartHom (a : R) (b : Fin n → R) :
    MvPolynomial (Fin n) R →ₐ[R] idealChart (span (insert a (Set.range b))) a :=
  (stratumChartAeval a b).codRestrict _ fun F => by
    rw [← range_stratumChartAeval]
    exact AlgHom.mem_range_self _ F

/-- The chart map `R[T] → R[I/a]` followed by the inclusion `R[I/a] ⊆ R_a` is `T_j ↦ b_j/a`. -/
theorem coe_stratumChartHom (a : R) (b : Fin n → R) (F : MvPolynomial (Fin n) R) :
    (stratumChartHom a b F : Localization.Away a) = stratumChartAeval a b F :=
  rfl

/-- The chart map `R[T] → R[I/a]` is surjective. -/
theorem stratumChartHom_surjective (a : R) (b : Fin n → R) :
    Function.Surjective (stratumChartHom a b) := by
  rintro ⟨β, hβ⟩
  rw [← range_stratumChartAeval] at hβ
  obtain ⟨F, rfl⟩ := (AlgHom.mem_range _).1 hβ
  exact ⟨F, Subtype.ext rfl⟩

/-- The map `R[T] → R[I/a] → R[I/a]/(a)`. -/
noncomputable def stratumChartQuotientHom (a : R) (b : Fin n → R) :
    MvPolynomial (Fin n) R →+*
      idealChart (span (insert a (Set.range b))) a ⧸
        span {algebraMap R (idealChart (span (insert a (Set.range b))) a) a} :=
  (Ideal.Quotient.mk _).comp (stratumChartHom a b : MvPolynomial (Fin n) R →+* _)

/-- The map `R[T] → R[I/a]/(a)` is surjective. -/
theorem stratumChartQuotientHom_surjective (a : R) (b : Fin n → R) :
    Function.Surjective (stratumChartQuotientHom a b) :=
  Ideal.Quotient.mk_surjective.comp (stratumChartHom_surjective a b)

/-- The kernel of `R[T] → R[I/a]/(a)` is `I R[T]`. -/
theorem ker_stratumChartQuotientHom {a : R} {b : Fin n → R} (ha : ∀ x, a * x = 0 → x = 0)
    (hb : ∀ k x, b k * x ∈ span (insert a (b '' Set.Ioi k)) →
      x ∈ span (insert a (b '' Set.Ioi k))) :
    RingHom.ker (stratumChartQuotientHom a b) = (span (insert a (Set.range b))).map C := by
  have hk : ∀ F, stratumChartHom a b F = 0 ↔ F ∈ stratumIdeal a b := fun F => by
    rw [← ker_stratumChartAeval ha hb, RingHom.mem_ker, ← coe_stratumChartHom,
      ZeroMemClass.coe_eq_zero]
  rw [← stratumIdeal_sup_span_C]
  ext F
  simp only [RingHom.mem_ker, stratumChartQuotientHom, RingHom.comp_apply, RingHom.coe_coe,
    Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro hF
    obtain ⟨β, hβ⟩ := mem_span_singleton'.1 hF
    obtain ⟨G, rfl⟩ := stratumChartHom_surjective a b β
    have h0 : stratumChartHom a b (F - G * C a) = 0 := by
      rw [map_sub, map_mul, MvPolynomial.algHom_C, hβ, sub_self]
    have h : F = (F - G * C a) + G * C a := by ring
    rw [h]
    exact add_mem (mem_sup_left ((hk _).1 h0))
      (mem_sup_right (mul_mem_left _ _ (mem_span_singleton_self _)))
  · intro hF
    obtain ⟨P, hP, Q, hQ, rfl⟩ := Submodule.mem_sup.1 hF
    obtain ⟨G, rfl⟩ := mem_span_singleton'.1 hQ
    rw [map_add, (hk P).2 hP, zero_add, map_mul, MvPolynomial.algHom_C]
    exact mul_mem_left _ _ (mem_span_singleton_self _)

/-- **Step 1 of the proof of Proposition 6.3.7 of Volume 10**, the quotient. Under the hypotheses of `Singularity.ker_stratumChartAeval`, the chart `B = R[I/a]` satisfies `B/aB ≅ (R/I)[T_0, ..., T_{n-1}]`. -/
noncomputable def stratumChartQuotientEquiv {a : R} {b : Fin n → R}
    (ha : ∀ x, a * x = 0 → x = 0)
    (hb : ∀ k x, b k * x ∈ span (insert a (b '' Set.Ioi k)) →
      x ∈ span (insert a (b '' Set.Ioi k))) :
    idealChart (span (insert a (Set.range b))) a ⧸
        span {algebraMap R (idealChart (span (insert a (Set.range b))) a) a} ≃+*
      MvPolynomial (Fin n) (R ⧸ span (insert a (Set.range b))) :=
  (RingHom.quotientKerEquivOfSurjective (stratumChartQuotientHom_surjective a b)).symm.trans
    ((Ideal.quotEquivOfEq (ker_stratumChartQuotientHom ha hb)).trans
      (quotientEquivQuotientMvPolynomial _).toRingEquiv.symm)

end Stratum

section Regular

open IsLocalRing

variable {R : Type*} {d : ℕ} {x : Fin d → R}

/-- The parameters `z_s, z_{s-1}, ..., z_1` of a stratum `(z_0, ..., z_s)`, numbered so that `z_{s-k}` is a nonzerodivisor modulo `(z_0) + (z_{s-j} : j > k)`. -/
def stratumTail (x : Fin d → R) {s : ℕ} (hs : s + 1 ≤ d) : Fin s → R :=
  fun k => x ⟨s - k, by have := k.isLt; omega⟩

/-- The ideal `(z_0) + (z_{s-j} : j > k)` is `(z_0, ..., z_{s-k-1})`. -/
theorem insert_image_stratumTail {s : ℕ} (hs : s + 1 ≤ d) (k : Fin s) :
    insert (x ⟨0, by omega⟩) (stratumTail x hs '' Set.Ioi k) =
      Set.range fun j : Fin (s - k) => x ⟨j, by have := j.isLt; omega⟩ := by
  ext y
  constructor
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨⟨0, by have := k.isLt; omega⟩, rfl⟩
    · have hj : (k : ℕ) < j := hj
      exact ⟨⟨s - j, by have := j.isLt; omega⟩, rfl⟩
  · rintro ⟨j, rfl⟩
    by_cases hj0 : (j : ℕ) = 0
    · exact Or.inl (congrArg x (Fin.ext hj0))
    · right
      have := j.isLt
      refine ⟨⟨s - j, by omega⟩, ?_,
        congrArg x (Fin.ext (show s - (s - (j : ℕ)) = j by omega))⟩
      show (k : ℕ) < s - j
      omega

/-- The stratum `(z_0) + (z_1, ..., z_s)` is `(z_0, ..., z_s)`. -/
theorem insert_range_stratumTail {s : ℕ} (hs : s + 1 ≤ d) :
    insert (x ⟨0, by omega⟩) (Set.range (stratumTail x hs)) =
      Set.range fun j : Fin (s + 1) => x ⟨j, by omega⟩ := by
  ext y
  constructor
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨0, congrArg x (Fin.ext (by simp))⟩
    · have := j.isLt
      exact ⟨⟨s - j, by omega⟩, rfl⟩
  · rintro ⟨j, rfl⟩
    by_cases hj0 : (j : ℕ) = 0
    · exact Or.inl (congrArg x (Fin.ext hj0))
    · have := j.isLt
      exact Or.inr ⟨⟨s - j, by omega⟩,
        congrArg x (Fin.ext (show s - (s - (j : ℕ)) = j by omega))⟩

/-- For a regular system of parameters `z_0, ..., z_{d-1}` and `s < d`, the hypotheses of Step 1 hold for `a = z_0` and `b = (z_s, ..., z_1)`. -/
theorem stratumTail_hyps [CommRing R] [IsRegularLocalRing R] (hx : span (Set.range x) = maximalIdeal R)
    (hd : ringKrullDim R = d) {s : ℕ} (hs : s + 1 ≤ d) :
    (∀ y, x ⟨0, by omega⟩ * y = 0 → y = 0) ∧
      ∀ k y, stratumTail x hs k * y ∈
          span (insert (x ⟨0, by omega⟩) (stratumTail x hs '' Set.Ioi k)) →
        y ∈ span (insert (x ⟨0, by omega⟩) (stratumTail x hs '' Set.Ioi k)) := by
  have hd' : ringKrullDim R = Fintype.card (Fin d) := by rw [hd, Fintype.card_fin]
  have hnot : ∀ i : Fin d, ∀ m : ℕ, m ≤ i → (hm : m ≤ d) →
      x i ∉ span (Set.range fun j : Fin m => x ⟨j, by have := j.isLt; omega⟩) := by
    intro i m hmi hm h
    refine notMem_span_ne_of_span_eq_maximalIdeal hx hd' i (span_mono ?_ h)
    rintro _ ⟨j, rfl⟩
    have := j.isLt
    exact ⟨⟨⟨j, by omega⟩, fun h =>
      absurd (congrArg Fin.val h) (by dsimp only; omega)⟩, rfl⟩
  have := Algebra.isDomain_of_isRegularLocalRing R
  refine ⟨fun y hy => (mul_eq_zero.1 hy).resolve_left fun h0 => ?_, fun k y hy => ?_⟩
  · refine hnot ⟨0, by omega⟩ 0 le_rfl (Nat.zero_le _) ?_
    rw [h0]
    exact zero_mem _
  · have hk := k.isLt
    rw [insert_image_stratumTail hs k] at hy ⊢
    have hq := (Algebra.isRegularLocalRing_quotient_span_range x hx hd
      (i := s - k) (by omega)).1
    have := @Algebra.isDomain_of_isRegularLocalRing _ _ hq
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul] at hy
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    refine (mul_eq_zero.1 hy).resolve_left fun h0 => ?_
    rw [Ideal.Quotient.eq_zero_iff_mem] at h0
    exact hnot ⟨s - k, by omega⟩ (s - k) le_rfl (by omega) h0

/-- **Step 2 of the proof of Proposition 6.3.7 of Volume 10.** Let `R` be a regular local ring with regular system of parameters `z_0, ..., z_{d-1}` and let `s < d`. The chart `R[I/z_0]` of the blowup of the stratum `I = (z_0, ..., z_s)` is a regular ring. -/
theorem isRegularRing_idealChart_stratum [CommRing R] [IsRegularLocalRing R]
    (hx : span (Set.range x) = maximalIdeal R) (hd : ringKrullDim R = d) {s : ℕ}
    (hs : s + 1 ≤ d) :
    IsRegularRing (idealChart (span (Set.range fun j : Fin (s + 1) => x ⟨j, by omega⟩))
      (x ⟨0, by omega⟩)) := by
  obtain ⟨ha, hb⟩ := stratumTail_hyps hx hd hs
  have hq : IsRegularLocalRing
      (R ⧸ span (insert (x ⟨0, by omega⟩) (Set.range (stratumTail x hs)))) := by
    rw [insert_range_stratumTail hs]
    exact (Algebra.isRegularLocalRing_quotient_span_range x hx hd (i := s + 1) hs).1
  rw [← insert_range_stratumTail hs]
  set a := x ⟨0, by omega⟩
  set I := span (insert a (Set.range (stratumTail x hs)))
  have := Algebra.isDomain_of_isRegularLocalRing R
  have ha0 : a ≠ 0 := fun h => one_ne_zero (ha 1 (by rw [h, zero_mul]))
  have : IsDomain (Localization.Away a) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ha0)
  have : IsNoetherianRing (idealChart I a) :=
    isNoetherianRing_of_surjective _ _ (stratumChartHom a (stratumTail x hs) :
      MvPolynomial (Fin s) R →+* _) (stratumChartHom_surjective a _)
  have : IsRegularRing R :=
    isRegularRing_iff.mpr fun p _ => Algebra.isRegularLocalRing_localization p
  have : IsRegularRing (Localization.Away a) :=
    Algebra.isRegularRing_of_isLocalization (Submonoid.powers a)
  have := idealChart_isLocalization_away I a
  have : IsRegularRing (R ⧸ I) :=
    isRegularRing_iff.mpr fun p _ => Algebra.isRegularLocalRing_localization p
  have hne : algebraMap R (idealChart I a) a ≠ 0 := fun h => by
    have h' := congrArg Subtype.val h
    rw [Subalgebra.coe_algebraMap, ZeroMemClass.coe_zero] at h'
    exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a).ne_zero h'
  exact Algebra.isRegularRing_of_quotient_of_isLocalization _ hne (Localization.Away a)
    (IsRegularRing.of_ringEquiv (stratumChartQuotientEquiv ha hb).symm)

end Regular

end Singularity
