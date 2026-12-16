/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.CorankDrop
import Singularity.Charts.Proof.PolynomialPush
import Singularity.Charts.GaussFlow

/-!
# The push keeps the henselization

The descent step of Statement C (Volume 10, Chapter 21) computes over the pushed field `Q_u(L)(u)` instead of `L(u)` (item SC-hens of the plan of #1435, in its form with a single push variable `u`). Let `(t, θ, P)` be a polynomial model of a formal flow `α` of `L`, with law constant `γ`, let `u` be a Gauss element of radius `c < 1` over `L`, and let `Q : L → Ω` be a `k`-embedding that agrees with the push `Q_u(a) = Σ_e coeff_e α(a) u^e` on the local ring `O` of `k[t, θ]` and moves its elements by at most `c`, as produced by `Charts.FormalFlow.corank_push_lt_of_model`. Then `L(u)` and `Q(L)(u)` have the same henselization, and so do `L(a)(u)` and `Q(L)(a)(u)` for every tuple `a`.

**The inverse push (H1).** Each `α(t_i)` is a polynomial `Σ_{n ≤ N} a_n X^n`. The law `α^{(Y)} ∘ α^{(u)} = α^{(Y + u + γ Y u)}` gives `Σ_e Q(a_e) Y^e = Σ_n a_n (Y + u + γ Y u)^n`. At `Y = -u / (1 + γ u)` the right side is `a_0 = t_i`, so `t_i = Σ_{e ≤ N} Q(a_e) Y^e` lies in `Q(L)(u)`; here `Q(γ) = γ` since `α` fixes `γ`.

**The two inclusions (H2).** Each `Q(t_i) = Σ_e a_e u^e` lies in `L(u)`, and `Q(θ)` is a Hensel root over `L(u)^h ∩ 𝒪` of the image of `P` under `t ↦ Q(t)`, near `θ`, so `Q(L) ⊆ L(u)^h`. In the other direction `t_i ∈ Q(L)(u)` by H1, and `θ` is a Hensel root of `P(t, Y)` near `Q(θ)`, so `L ⊆ Q(L)(u)^h`. Two fields each inside the henselization of the other have the same henselization.

## Main results

* `Charts.FormalFlow.eq_sum_push_inverse`: the inverse push, `t_i = Σ_{e ≤ N} Q(coeff_e α(t_i)) (-u / (1 + γ u))^e`.
* `Charts.FormalFlow.henselization_push_eq`: `L(u)^h = Q(L)(u)^h`.
* `Charts.FormalFlow.henselization_adjoin_push_eq`: `L(a)(u)^h = Q(L)(a)(u)^h` for every finite tuple `a`.
* `Charts.henselization_eq_of_le_henselizationField`: two subfields, each contained in the henselization of the other, have the same henselization.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-! ### Henselizations of adjoined tuples -/

/-- `L(x) ⊆ M` when `L ⊆ M` and every `x_i` lies in `M`. -/
theorem adjoinTuple_le_of {L M : IntermediateField k (HahnSeries ℝ κ)} {ι : Type*}
    {x : ι → HahnSeries ℝ κ} (hL : L ≤ M) (hx : ∀ i, x i ∈ M) : adjoinTuple L x ≤ M :=
  IntermediateField.adjoin_le_iff.2 (Set.union_subset (fun _ hy => hL hy)
    (Set.range_subset_iff.2 hx))

/-- Two subfields, each contained in the henselization of the other, have the same
henselization. -/
theorem henselization_eq_of_le_henselizationField {M M' : IntermediateField k (HahnSeries ℝ κ)}
    (h : M ≤ henselizationField M') (h' : M' ≤ henselizationField M) :
    henselization M = henselization M' :=
  (henselization_eq_of_le le_sup_left (sup_le (le_henselizationField M) h')).symm.trans
    (henselization_eq_of_le le_sup_right (sup_le h (le_henselizationField M')))

/-- If `L₁ ⊆ L₂(x)^h` and `L₂ ⊆ L₁(x)^h`, then `L₁(x)^h = L₂(x)^h`. -/
theorem henselization_adjoinTuple_eq_of_le {L₁ L₂ : IntermediateField k (HahnSeries ℝ κ)}
    {ι : Type*} {x : ι → HahnSeries ℝ κ} (h₁ : L₁ ≤ henselizationField (adjoinTuple L₂ x))
    (h₂ : L₂ ≤ henselizationField (adjoinTuple L₁ x)) :
    henselization (adjoinTuple L₁ x) = henselization (adjoinTuple L₂ x) :=
  henselization_eq_of_le_henselizationField
    (adjoinTuple_le_of h₁ fun i => le_henselizationField _ (mem_adjoinTuple L₂ x i))
    (adjoinTuple_le_of h₂ fun i => le_henselizationField _ (mem_adjoinTuple L₁ x i))

/-- If `L₁ ⊆ L₂(x)^h`, then `L₁(a) ⊆ L₂(a)(x)^h`. -/
theorem adjoinTuple_le_henselizationField_adjoinTuple
    {L₁ L₂ : IntermediateField k (HahnSeries ℝ κ)} {ι ι' : Type*} {x : ι → HahnSeries ℝ κ}
    (a : ι' → HahnSeries ℝ κ) (h : L₁ ≤ henselizationField (adjoinTuple L₂ x)) :
    adjoinTuple L₁ a ≤ henselizationField (adjoinTuple (adjoinTuple L₂ a) x) := by
  have hle : adjoinTuple L₂ x ≤ adjoinTuple (adjoinTuple L₂ a) x :=
    adjoinTuple_le_of ((le_adjoinTuple L₂ a).trans (le_adjoinTuple _ x)) (mem_adjoinTuple _ x)
  exact adjoinTuple_le_of (h.trans (henselizationField_mono hle)) fun i =>
    le_henselizationField _ (le_adjoinTuple _ x (mem_adjoinTuple L₂ a i))

/-- A polynomial over `k` in elements of `F^h` of absolute value at most `1` lies in the Hensel
closed ring `F^h ∩ 𝒪`. -/
theorem aeval_mem_henselizationField_integer {E : IntermediateField k (HahnSeries ℝ κ)}
    {ι : Type*} {s : ι → HahnSeries ℝ κ} (hs : ∀ j, s j ∈ henselizationField E)
    (hs1 : ∀ j, absVal (s j) ≤ 1) (p : MvPolynomial ι k) :
    MvPolynomial.aeval s p ∈
      (henselizationField E).toSubalgebra.toSubring ⊓ (absVal (κ := κ)).integer := by
  have hp : MvPolynomial.aeval s p ∈ Algebra.adjoin k (Set.range s) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact AlgHom.mem_range_self _ _
  refine Subring.mem_inf.2 ⟨Algebra.adjoin_le (Set.range_subset_iff.2 hs) hp, ?_⟩
  exact (Valuation.mem_integer_iff _ _).2
    (absVal_le_one_of_mem_adjoin (by rintro _ ⟨j, rfl⟩; exact hs1 j) hp)

/-- A sum over `range A` equals the sum over `range B` when the terms vanish from `A` on and
from `B` on. -/
theorem sum_range_eq_sum_range_of_eq_zero {M : Type*} [AddCommMonoid M] {x : ℕ → M} {A B : ℕ}
    (hA : ∀ n, A ≤ n → x n = 0) (hB : ∀ n, B ≤ n → x n = 0) :
    ∑ n ∈ Finset.range A, x n = ∑ n ∈ Finset.range B, x n := by
  rcases le_total A B with h | h
  · exact Finset.sum_subset (Finset.range_subset_range.2 h) fun n _ hn =>
      hA n (by simpa using hn)
  · exact (Finset.sum_subset (Finset.range_subset_range.2 h) fun n _ hn =>
      hB n (by simpa using hn)).symm

namespace FormalFlow

variable {L : IntermediateField k (HahnSeries ℝ κ)} (F : FormalFlow L)

/-- The realization of an element whose image under the flow is a polynomial of degree `< N`
is the sum of its first `N` terms. -/
theorem realize_eq_sum_range (b : HahnSeries ℝ κ) {f : L} {N : ℕ}
    (h : ∀ e, N ≤ e → PowerSeries.coeff e (F.toAlgHom f) = 0) :
    F.realize b f = ∑ e ∈ Finset.range N, F.realizeTerm b f e := by
  have hz : ∀ e, N ≤ e → F.realizeTerm b f e = 0 := fun e he => by
    rw [realizeTerm, h e he, ZeroMemClass.coe_zero, zero_mul]
  have hc : AbsValTendsToZero (F.realizeTerm b f) := fun ε hε =>
    ⟨N, fun e he => by rw [hz e he, map_zero]; exact hε⟩
  rw [realize_eq hc, hsum_eq_sum_range fun e he => by rw [AbsValTendsToZero.family_apply, hz e he]]
  simp only [AbsValTendsToZero.family_apply]

variable {F}

/-- **The inverse push, the computation.** If `α(f)` is a polynomial of degree at most `N`, and
`Q` agrees with the realization at `u` on its coefficients, then
`f = Σ_{e ≤ N} Q(coeff_e α(f)) (-u / (1 + γ u))^e`, by the law of the flow. -/
theorem coe_eq_sum_map_coeff {f : L} {N : ℕ} {u : HahnSeries ℝ κ} {Q : L →ₐ[k] HahnSeries ℝ κ}
    (hN : ∀ e, N < e → PowerSeries.coeff e (F.toAlgHom f) = 0)
    (hQ : ∀ e, Q (PowerSeries.coeff e (F.toAlgHom f)) =
      F.realize u (PowerSeries.coeff e (F.toAlgHom f)))
    (hγ : 1 + (F.lawConst : HahnSeries ℝ κ) * u ≠ 0) :
    (f : HahnSeries ℝ κ) = ∑ e ∈ Finset.range (N + 1),
      Q (PowerSeries.coeff e (F.toAlgHom f)) * (-u / (1 + (F.lawConst : HahnSeries ℝ κ) * u)) ^ e := by
  classical
  set Y := -u / (1 + (F.lawConst : HahnSeries ℝ κ) * u) with hY
  have hzero : ∀ n e d, n < e ∨ n < d → lawCoeff F.lawConst n e d = 0 := fun n e d h =>
    lawCoeff_eq_zero F.lawConst (by omega)
  have hcoef : ∀ e d, PowerSeries.coeff d (F.toAlgHom (PowerSeries.coeff e (F.toAlgHom f))) =
      ∑ n ∈ Finset.range (N + 1),
        PowerSeries.coeff n (F.toAlgHom f) * lawCoeff F.lawConst n e d := by
    intro e d
    rw [F.coeff_coeff_eq_sum]
    refine sum_range_eq_sum_range_of_eq_zero (fun n hn => ?_) (fun n hn => ?_)
    · rw [lawCoeff_eq_zero F.lawConst (by omega), mul_zero]
    · rw [hN n (by omega), zero_mul]
  have hQe : ∀ e, Q (PowerSeries.coeff e (F.toAlgHom f)) = ∑ d ∈ Finset.range (N + 1),
      ∑ n ∈ Finset.range (N + 1), ((PowerSeries.coeff n (F.toAlgHom f) : L) : HahnSeries ℝ κ) *
        ((lawCoeff F.lawConst n e d : L) : HahnSeries ℝ κ) * u ^ d := by
    intro e
    have hv : ∀ d, N + 1 ≤ d →
        PowerSeries.coeff d (F.toAlgHom (PowerSeries.coeff e (F.toAlgHom f))) = 0 := fun d hd => by
      rw [hcoef]
      exact Finset.sum_eq_zero fun n hn => by
        rw [hzero n e d (Or.inr (by rw [Finset.mem_range] at hn; omega)), mul_zero]
    rw [hQ, F.realize_eq_sum_range u hv]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [realizeTerm, hcoef]
    simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, Finset.sum_mul]
  have hlaw : ∀ n ∈ Finset.range (N + 1), ∑ e ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (N + 1),
      ((lawCoeff F.lawConst n e d : L) : HahnSeries ℝ κ) * Y ^ e * u ^ d =
        (Y + u + (F.lawConst : HahnSeries ℝ κ) * Y * u) ^ n := by
    intro n hn
    rw [Finset.mem_range] at hn
    have hm := sum_map_lawCoeff_mul (algebraMap L (HahnSeries ℝ κ)) F.lawConst Y u n
    simp only [IntermediateField.algebraMap_apply] at hm
    rw [← hm]
    have h1 : ∀ e d, n < e ∨ n < d →
        ((lawCoeff F.lawConst n e d : L) : HahnSeries ℝ κ) * Y ^ e * u ^ d = 0 := fun e d h => by
      rw [hzero n e d h, ZeroMemClass.coe_zero, zero_mul, zero_mul]
    rw [Finset.sum_congr rfl fun e _ => sum_range_eq_sum_range_of_eq_zero (A := N + 1) (B := n + 1)
      (fun d hd => h1 e d (Or.inr (by omega))) (fun d hd => h1 e d (Or.inr (by omega)))]
    exact sum_range_eq_sum_range_of_eq_zero (A := N + 1) (B := n + 1)
      (fun e he => Finset.sum_eq_zero fun d _ => h1 e d (Or.inl (by omega)))
      (fun e he => Finset.sum_eq_zero fun d _ => h1 e d (Or.inl (by omega)))
  have hY0 : Y + u + (F.lawConst : HahnSeries ℝ κ) * Y * u = 0 := by
    have : Y * (1 + (F.lawConst : HahnSeries ℝ κ) * u) = -u := div_mul_cancel₀ _ hγ
    linear_combination this
  have hswap : ∀ g : ℕ → ℕ → ℕ → HahnSeries ℝ κ,
      ∑ e ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
        g e d n = ∑ n ∈ Finset.range (N + 1), ∑ e ∈ Finset.range (N + 1),
          ∑ d ∈ Finset.range (N + 1), g e d n := fun g =>
    (Finset.sum_congr rfl fun e _ => Finset.sum_comm).trans Finset.sum_comm
  calc (f : HahnSeries ℝ κ)
      = ∑ n ∈ Finset.range (N + 1), ((PowerSeries.coeff n (F.toAlgHom f) : L) : HahnSeries ℝ κ) *
          (Y + u + (F.lawConst : HahnSeries ℝ κ) * Y * u) ^ n := by
        rw [hY0, Finset.sum_eq_single 0 (fun n _ hn => by rw [zero_pow hn, mul_zero])
          (fun h => absurd (Finset.mem_range.2 (Nat.succ_pos N)) h), pow_zero, mul_one,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, F.constantCoeff_eq]
    _ = ∑ n ∈ Finset.range (N + 1), ((PowerSeries.coeff n (F.toAlgHom f) : L) : HahnSeries ℝ κ) *
          ∑ e ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (N + 1),
            ((lawCoeff F.lawConst n e d : L) : HahnSeries ℝ κ) * Y ^ e * u ^ d :=
        Finset.sum_congr rfl fun n hn => by rw [hlaw n hn]
    _ = ∑ e ∈ Finset.range (N + 1), Q (PowerSeries.coeff e (F.toAlgHom f)) * Y ^ e := by
        simp only [hQe, Finset.mul_sum, Finset.sum_mul]
        symm
        refine (hswap _).trans ?_
        exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun e _ =>
          Finset.sum_congr rfl fun d _ => by ring

section Push

variable {D : ℕ} {t : Fin D → HahnSeries ℝ κ} {θ : HahnSeries ℝ κ}
  {P : Polynomial (MvPolynomial (Fin D) k)} {c : ℝ≥0} {u : HahnSeries ℝ κ}
  {Q : L →ₐ[k] HahnSeries ℝ κ}

/-- An embedding that agrees with the push on the local ring of the model agrees with it at
every element where the push converges. -/
theorem map_eq_realize_of_tendsto (hF : F.IsPolynomialModel t θ P) (hc : c < 1)
    (hu : IsGaussTuple L (fun _ : Fin 1 => u) fun _ => c)
    (hQ : ∀ a : L, (a : HahnSeries ℝ κ) ∈ localRing (Algebra.adjoin k (insert θ (Set.range t))) →
      Q a = F.realize u a ∧ absVal (Q a - (a : HahnSeries ℝ κ)) ≤ c) {f : L}
    (hf : AbsValTendsToZero (F.realizeTerm u f)) : Q f = F.realize u f := by
  classical
  obtain ⟨-, hL, -, ht1, hθ1, hP, hP', htα⟩ := hF
  set A := Algebra.adjoin k (insert θ (Set.range t)) with hA
  have hA1 : ∀ a ∈ A, absVal a ≤ 1 := fun a ha => absVal_le_one_of_mem_adjoin (by
    rintro x (rfl | ⟨i, rfl⟩)
    exacts [hθ1, ht1 i]) ha
  have hAL : ∀ a ∈ A, a ∈ L := by
    have : A ≤ L.toSubalgebra :=
      Algebra.adjoin_le (by rw [hL]; exact IntermediateField.subset_adjoin k _)
    exact fun a ha => this ha
  have hconv : ∀ g : L, (g : HahnSeries ℝ κ) ∈ A → AbsValTendsToZero (F.realizeTerm u g) :=
    fun g hg => F.absValTendsToZero_realizeTerm_of_le_one (hu.absVal_eq 0).le hc fun e => by
      have := absVal_le_one_of_mem_localRing hA1
        (F.seriesCoeff_mem_localRing hL hP hP' (fun i => (htα i).1) (mem_localRing_of_mem hg) e)
      simpa only [seriesCoeff, ofAmbient_coe] using this
  have hf' : (f : HahnSeries ℝ κ) ∈ IntermediateField.adjoin k (insert θ (Set.range t)) :=
    hL ▸ f.2
  obtain ⟨a, ha, b, hb, hb0, hab⟩ := exists_div_of_mem_adjoin hf'
  obtain ⟨a', rfl⟩ : ∃ a' : L, (a' : HahnSeries ℝ κ) = a := ⟨⟨a, hAL a ha⟩, rfl⟩
  obtain ⟨b', rfl⟩ : ∃ b' : L, (b' : HahnSeries ℝ κ) = b := ⟨⟨b, hAL b hb⟩, rfl⟩
  have hb0' : b' ≠ 0 := fun h => hb0 (by rw [h, ZeroMemClass.coe_zero])
  have hfab : f * b' = a' := Subtype.ext (by
    rw [MulMemClass.coe_mul, hab, div_mul_cancel₀ _ hb0])
  have hmul : F.realize u a' = F.realize u f * F.realize u b' := by
    rw [← hfab]
    exact F.realize_mul_of hf (hconv b' hb) (by rw [hfab]; exact hconv a' ha)
  have hQb0 : Q b' ≠ 0 := (map_ne_zero Q).2 hb0'
  apply mul_right_cancel₀ hQb0
  rw [← map_mul, hfab, (hQ a' (mem_localRing_of_mem ha)).1, hmul,
    (hQ b' (mem_localRing_of_mem hb)).1]

/-- The embedding fixes the law constant. -/
theorem map_lawConst_eq (hF : F.IsPolynomialModel t θ P) (hc : c < 1)
    (hu : IsGaussTuple L (fun _ : Fin 1 => u) fun _ => c)
    (hQ : ∀ a : L, (a : HahnSeries ℝ κ) ∈ localRing (Algebra.adjoin k (insert θ (Set.range t))) →
      Q a = F.realize u a ∧ absVal (Q a - (a : HahnSeries ℝ κ)) ≤ c) :
    Q F.lawConst = F.lawConst := by
  have h : AbsValTendsToZero (F.realizeTerm u F.lawConst) := fun ε hε => ⟨1, fun e he => by
    simp only [realizeTerm, F.map_lawConst, PowerSeries.coeff_C, show e ≠ 0 by omega, ↓reduceIte,
      ZeroMemClass.coe_zero, zero_mul, map_zero]
    exact hε⟩
  rw [map_eq_realize_of_tendsto hF hc hu hQ h, F.realize_lawConst]

/-- `1 + γ u ≠ 0`, since `|γ u| ≤ |u| = c < 1`. -/
theorem one_add_lawConst_mul_ne_zero (hc : c < 1)
    (hu : IsGaussTuple L (fun _ : Fin 1 => u) fun _ => c) :
    1 + (F.lawConst : HahnSeries ℝ κ) * u ≠ 0 := by
  intro h
  have h1 : absVal ((F.lawConst : HahnSeries ℝ κ) * u) < 1 := by
    rw [map_mul, hu.absVal_eq 0]
    exact (mul_le_of_le_one_left zero_le F.absVal_lawConst_le_one).trans_lt hc
  have h2 : (F.lawConst : HahnSeries ℝ κ) * u = -1 := by linear_combination h
  rw [h2, Valuation.map_neg, map_one] at h1
  exact lt_irrefl _ h1

/-- **The inverse push (H1).** Let `(t, θ, P)` be a polynomial model of the formal flow `α` of `L`
with law constant `γ`, `u` a Gauss element of radius `c < 1` over `L`, and `Q` a `k`-embedding of
`L` that agrees with the push `Q_u` on the local ring of `k[t, θ]`. Then
`t_i = Σ_{e ≤ N} Q(coeff_e α(t_i)) (-u / (1 + γ u))^e` for some `N`. -/
theorem eq_sum_push_inverse (hF : F.IsPolynomialModel t θ P) (hc : c < 1)
    (hu : IsGaussTuple L (fun _ : Fin 1 => u) fun _ => c)
    (hQ : ∀ a : L, (a : HahnSeries ℝ κ) ∈ localRing (Algebra.adjoin k (insert θ (Set.range t))) →
      Q a = F.realize u a ∧ absVal (Q a - (a : HahnSeries ℝ κ)) ≤ c) (i : Fin D) :
    ∃ N, t i = ∑ e ∈ Finset.range (N + 1),
      Q (PowerSeries.coeff e (F.toAlgHom ⟨t i, hF.mem_t i⟩)) *
        (-u / (1 + (F.lawConst : HahnSeries ℝ κ) * u)) ^ e := by
  have hF' := hF
  obtain ⟨-, -, -, -, -, -, -, htα⟩ := hF'
  obtain ⟨hcoef, N, hN⟩ := htα i
  refine ⟨N, coe_eq_sum_map_coeff (f := ⟨t i, hF.mem_t i⟩) (N := N) (fun e he => ?_)
    (fun e => (hQ _ ?_).1) (one_add_lawConst_mul_ne_zero hc hu)⟩
  · have := hN e he
    rw [seriesCoeff, ofAmbient_of_mem (hF.mem_t i)] at this
    exact_mod_cast this
  · have := hcoef e
    rwa [seriesCoeff, ofAmbient_of_mem (hF.mem_t i)] at this

/-- An element of `k[t, θ]` of absolute value at most `1` keeps it under `Q`. -/
theorem absVal_map_le_one (hc : c < 1)
    (hQ : ∀ a : L, (a : HahnSeries ℝ κ) ∈ localRing (Algebra.adjoin k (insert θ (Set.range t))) →
      Q a = F.realize u a ∧ absVal (Q a - (a : HahnSeries ℝ κ)) ≤ c) {x : L}
    (hx : (x : HahnSeries ℝ κ) ∈ Algebra.adjoin k (insert θ (Set.range t)))
    (h1 : absVal (x : HahnSeries ℝ κ) ≤ 1) : absVal (Q x) ≤ 1 :=
  calc absVal (Q x) = absVal ((Q x - (x : HahnSeries ℝ κ)) + (x : HahnSeries ℝ κ)) := by rw [sub_add_cancel]
    _ ≤ max (absVal (Q x - (x : HahnSeries ℝ κ))) (absVal (x : HahnSeries ℝ κ)) :=
      Valuation.map_add _ _ _
    _ ≤ 1 := max_le (((hQ x (mem_localRing_of_mem hx)).2).trans hc.le) h1

/-- **H2, first inclusion.** `Q(L) ⊆ L(u)^h`. -/
theorem fieldRange_le_henselizationField (hF : F.IsPolynomialModel t θ P) (hc : c < 1)
    (hQ : ∀ a : L, (a : HahnSeries ℝ κ) ∈ localRing (Algebra.adjoin k (insert θ (Set.range t))) →
      Q a = F.realize u a ∧ absVal (Q a - (a : HahnSeries ℝ κ)) ≤ c) :
    Q.fieldRange ≤ henselizationField (adjoinTuple L fun _ : Fin 1 => u) := by
  classical
  have hF' := hF
  obtain ⟨hmon, hL, -, ht1, hθ1, hP, hP', htα⟩ := hF'
  set E := adjoinTuple L fun _ : Fin 1 => u with hE
  have hEh : E ≤ henselizationField E := le_henselizationField E
  have hS := isHenselClosed_henselization_integer E
  let t' : Fin D → L := fun j => ⟨t j, hF.mem_t j⟩
  let θ' : L := ⟨θ, hF.mem_θ⟩
  have htA : ∀ j, (t' j : HahnSeries ℝ κ) ∈ Algebra.adjoin k (insert θ (Set.range t)) := fun j =>
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  have hθA : (θ' : HahnSeries ℝ κ) ∈ Algebra.adjoin k (insert θ (Set.range t)) :=
    Algebra.subset_adjoin (Set.mem_insert _ _)
  -- `Q(t_j) = Σ_e coeff_e α(t_j) u^e` lies in `L(u)`.
  have htE : ∀ j, Q (t' j) ∈ E := by
    intro j
    obtain ⟨-, N, hN⟩ := htα j
    have hz : ∀ e, N + 1 ≤ e → PowerSeries.coeff e (F.toAlgHom (t' j)) = 0 := fun e he => by
      have := hN e (by omega)
      rw [seriesCoeff, ofAmbient_of_mem (hF.mem_t j)] at this
      exact_mod_cast this
    rw [(hQ _ (mem_localRing_of_mem (htA j))).1, F.realize_eq_sum_range u hz]
    exact sum_mem fun e _ => mul_mem (le_adjoinTuple L _ (PowerSeries.coeff e (F.toAlgHom (t' j))).2)
      (pow_mem (mem_adjoinTuple L (fun _ : Fin 1 => u) 0) e)
  -- `Q(θ)` is a Hensel root over `L(u)^h ∩ 𝒪`, near `θ`.
  have hval : ∀ (R : Polynomial (MvPolynomial (Fin D) k)) (x : L),
      R.eval₂ (MvPolynomial.aeval fun j => Q (t' j)).toRingHom (Q x) =
        Q (R.eval₂ (MvPolynomial.aeval t').toRingHom x) := fun R => eval₂_aeval_map Q R t'
  have hPL : P.eval₂ (MvPolynomial.aeval t').toRingHom θ' = 0 := by
    apply Subtype.val_injective
    exact (eval₂_aeval_map L.val P t' θ').symm.trans hP
  have hP'L : absVal ((P.derivative.eval₂ (MvPolynomial.aeval t').toRingHom θ' : L) :
      HahnSeries ℝ κ) = 1 := by
    rw [← hP']
    exact congrArg absVal (eval₂_aeval_map L.val P.derivative t' θ').symm
  have hP'A : ((P.derivative.eval₂ (MvPolynomial.aeval t').toRingHom θ' : L) :
      HahnSeries ℝ κ) ∈ Algebra.adjoin k (insert θ (Set.range t)) := by
    convert eval₂_mem_adjoin P.derivative t θ using 1
    exact (eval₂_aeval_map L.val P.derivative t' θ').symm
  have hθQ : Q θ' ∈ henselizationField E := by
    refine (Subring.mem_inf.1 (hS.2 (P.map (MvPolynomial.aeval fun j => Q (t' j)).toRingHom)
      (hmon.map _) (fun i => ?_) (Q θ') ?_ ?_ ⟨θ, ?_, ?_⟩)).1
    · rw [Polynomial.coeff_map]
      exact aeval_mem_henselizationField_integer (fun j => hEh (htE j))
        (fun j => absVal_map_le_one hc hQ (htA j) (ht1 j)) _
    · rw [Polynomial.eval_map, hval, hPL, map_zero]
    · rw [Polynomial.derivative_map, Polynomial.eval_map, hval, ← hP'L]
      refine absVal_eq_of_absVal_sub_lt ?_
      rw [hP'L]
      exact ((hQ _ (mem_localRing_of_mem hP'A)).2).trans_lt hc
    · exact Subring.mem_inf.2 ⟨hEh (le_adjoinTuple L _ hF.mem_θ),
        (Valuation.mem_integer_iff _ _).2 hθ1⟩
    · exact ((hQ θ' (mem_localRing_of_mem hθA)).2).trans_lt hc
  -- The generators of `L` go into `L(u)^h`.
  intro x hx
  obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.1 hx
  have hsub : insert θ (Set.range t) ⊆ (L : Set (HahnSeries ℝ κ)) := by
    rintro _ (rfl | ⟨j, rfl⟩)
    exacts [hF.mem_θ, hF.mem_t j]
  refine map_mem_of_mem_adjoin hsub Q (fun z hz => ?_) y (hL ▸ y.2)
  rcases hz with rfl | ⟨j, rfl⟩
  · exact hθQ
  · exact hEh (htE j)

/-- **H2, second inclusion.** `L ⊆ Q(L)(u)^h`. -/
theorem le_henselizationField_push (hF : F.IsPolynomialModel t θ P) (hc : c < 1)
    (hu : IsGaussTuple L (fun _ : Fin 1 => u) fun _ => c)
    (hQ : ∀ a : L, (a : HahnSeries ℝ κ) ∈ localRing (Algebra.adjoin k (insert θ (Set.range t))) →
      Q a = F.realize u a ∧ absVal (Q a - (a : HahnSeries ℝ κ)) ≤ c) :
    L ≤ henselizationField (adjoinTuple Q.fieldRange fun _ : Fin 1 => u) := by
  classical
  have hF' := hF
  obtain ⟨hmon, hL, -, ht1, hθ1, hP, hP', -⟩ := hF'
  set E := adjoinTuple Q.fieldRange fun _ : Fin 1 => u with hE
  have hEh : E ≤ henselizationField E := le_henselizationField E
  have hS := isHenselClosed_henselization_integer E
  have hQE : ∀ x : L, Q x ∈ E := fun x =>
    le_adjoinTuple _ _ (AlgHom.mem_fieldRange.2 ⟨x, rfl⟩)
  have huE : u ∈ E := mem_adjoinTuple _ (fun _ : Fin 1 => u) 0
  have hγE : (F.lawConst : HahnSeries ℝ κ) ∈ E := by
    rw [← map_lawConst_eq hF hc hu hQ]
    exact hQE _
  -- `t_i ∈ Q(L)(u)` by the inverse push.
  have htE : ∀ j, t j ∈ E := fun j => by
    obtain ⟨N, hN⟩ := eq_sum_push_inverse hF hc hu hQ j
    rw [hN]
    exact sum_mem fun e _ => mul_mem (hQE _)
      (pow_mem (div_mem (neg_mem huE) (add_mem (one_mem _) (mul_mem hγE huE))) e)
  -- `θ` is a Hensel root over `Q(L)(u)^h ∩ 𝒪`, near `Q(θ)`.
  have hθA : θ ∈ Algebra.adjoin k (insert θ (Set.range t)) :=
    Algebra.subset_adjoin (Set.mem_insert _ _)
  have hθE : θ ∈ henselizationField E := by
    refine (Subring.mem_inf.1 (hS.2 (P.map (MvPolynomial.aeval t).toRingHom)
      (hmon.map _) (fun i => ?_) θ ?_ ?_ ⟨Q ⟨θ, hF.mem_θ⟩, ?_, ?_⟩)).1
    · rw [Polynomial.coeff_map]
      exact aeval_mem_henselizationField_integer (fun j => hEh (htE j)) ht1 _
    · rw [Polynomial.eval_map]
      exact hP
    · rw [Polynomial.derivative_map, Polynomial.eval_map]
      exact hP'
    · exact Subring.mem_inf.2 ⟨hEh (hQE _),
        (Valuation.mem_integer_iff _ _).2 (absVal_map_le_one (x := ⟨θ, hF.mem_θ⟩) hc hQ hθA hθ1)⟩
    · rw [Valuation.map_sub_swap]
      exact ((hQ ⟨θ, hF.mem_θ⟩ (mem_localRing_of_mem hθA)).2).trans_lt hc
  intro x hx
  rw [hL] at hx
  refine (IntermediateField.adjoin_le_iff.2 ?_ : _ ≤ henselizationField E) hx
  rintro _ (rfl | ⟨j, rfl⟩)
  · exact hθE
  · exact hEh (htE j)

/-- **H2.** The push keeps the henselization: `L(u)^h = Q(L)(u)^h`. -/
theorem henselization_push_eq (hF : F.IsPolynomialModel t θ P) (hc : c < 1)
    (hu : IsGaussTuple L (fun _ : Fin 1 => u) fun _ => c)
    (hQ : ∀ a : L, (a : HahnSeries ℝ κ) ∈ localRing (Algebra.adjoin k (insert θ (Set.range t))) →
      Q a = F.realize u a ∧ absVal (Q a - (a : HahnSeries ℝ κ)) ≤ c) :
    henselization (adjoinTuple L fun _ : Fin 1 => u) =
      henselization (adjoinTuple Q.fieldRange fun _ : Fin 1 => u) :=
  henselization_adjoinTuple_eq_of_le (le_henselizationField_push hF hc hu hQ)
    (fieldRange_le_henselizationField hF hc hQ)

/-- **H2 with a tuple.** The push keeps the henselization after adjoining any tuple `a`:
`L(a)(u)^h = Q(L)(a)(u)^h`. -/
theorem henselization_adjoin_push_eq (hF : F.IsPolynomialModel t θ P) (hc : c < 1)
    (hu : IsGaussTuple L (fun _ : Fin 1 => u) fun _ => c)
    (hQ : ∀ a : L, (a : HahnSeries ℝ κ) ∈ localRing (Algebra.adjoin k (insert θ (Set.range t))) →
      Q a = F.realize u a ∧ absVal (Q a - (a : HahnSeries ℝ κ)) ≤ c) {m : ℕ} (a : Fin m → HahnSeries ℝ κ) :
    henselization (adjoinTuple (adjoinTuple L a) fun _ : Fin 1 => u) =
      henselization (adjoinTuple (adjoinTuple Q.fieldRange a) fun _ : Fin 1 => u) :=
  henselization_adjoinTuple_eq_of_le
    (adjoinTuple_le_henselizationField_adjoinTuple a (le_henselizationField_push hF hc hu hQ))
    (adjoinTuple_le_henselizationField_adjoinTuple a
      (fieldRange_le_henselizationField hF hc hQ))

end Push

end FormalFlow

end

end Singularity.Charts
