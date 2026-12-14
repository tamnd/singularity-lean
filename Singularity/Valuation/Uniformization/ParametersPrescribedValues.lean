/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Basic.NNReal.Defs
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Valuation.Basic

/-!
# A system of parameters with prescribed values

Target T8, milestone S16, issue #686. This file proves Lemma 3.2 of the research note "LU^reg: local uniformization that keeps the regular locus regular" (`plans/research-lureg.md`). The result goes into Section 12.18 of the handbook (Volume 9). The numbers here are the numbers of the note.

Lemma 3.2 of the note: let `R` be a noetherian local ring of dimension `d`, dominated by a valuation `v` of rank 1, and let `β_1, ..., β_d` be values of elements of the maximal ideal. Then there is a system of parameters `T_1, ..., T_d` of `R` with `v(T_i) = β_i`. The referee report on the note (`plans/referee-lureg.md`, Section 2) finds the proof correct. It notes that the proof uses only that the ideals `I_β = {f : v(f) ≥ β}` are primary to the maximal ideal. For a valuation of rank 1 that dominates `R`, this is the archimedean property of the value group.

## Main results

* `Singularity.ParametersPrescribedValues.ringKrullDim_quotient_sup_add_one_le`: if `x` is in no minimal prime of `J`, then `dim R/(J + (x)) + 1 ≤ dim R/J`.
* `Singularity.ParametersPrescribedValues.exists_mem_eq_of_not_mem_minimalPrimes`: prime avoidance with a prescribed value. If the maximal ideal is not a minimal prime of `J`, and `β` is the value of an element of the maximal ideal, then there is `x` with `v(x) = β` in no minimal prime of `J`.
* `Singularity.ParametersPrescribedValues.exists_values_eq_ringKrullDim_quotient_eq_zero`: the lemma for `r ≥ dim R` elements.
* `Singularity.ParametersPrescribedValues.exists_parameters_with_values`: Lemma 3.2 of the note. If `dim R = d`, there are `T_1, ..., T_d` with `v(T_i) = β_i` and `dim R/(T_1, ..., T_d) = 0`, that is, a system of parameters of `R`.

## The proof

The proof is the proof of the note. Choose `T_1, ..., T_j` by induction, with `dim R/(T_1, ..., T_j) + j ≤ d`. Let `J = (T_1, ..., T_j)`. If the maximal ideal is a minimal prime of `J`, then `dim R/J ≤ 0`, and any element `T_{j+1}` with the value `β_{j+1}` keeps the bound. If not, then the ideal `I = {v ≤ β_{j+1}}` is in no minimal prime of `J`, because `I` is primary to the maximal ideal. It is not in the ideal `{v < β_{j+1}}` either. By prime avoidance, `I` has an element `T_{j+1}` that is in none of these ideals. Then `v(T_{j+1}) = β_{j+1}`, and the dimension drops by 1 (`Module.supportDim_quotSMulTop_succ_le_of_notMem_minimalPrimes`). At the end `dim R/(T_1, ..., T_d) + d ≤ d`, and the quotient is not zero, so its dimension is 0.

## The choices

The valuation is a `Valuation R ℝ≥0` on the ring `R`, in multiplicative notation: a positive value `β` of the note is a value `β < 1` here. Domination is the two conditions `v(x) ≤ 1` for all `x ∈ R` and `v(x) < 1` for `x` in the maximal ideal. The value group of a valuation of rank 1 embeds in `ℝ`, so this is the case of the note. The ring `R` need not be a domain, and its residue field need not be infinite. The value `β_i` is given with an element `f_i ∈ R` with `v(f_i) = β_i`, and `0 < β_i < 1`.

A system of parameters of a local ring of dimension `d` is a sequence of `d` elements that generates an ideal primary to the maximal ideal. Here this is stated as `dim R/(T_1, ..., T_d) = 0`, the form of the dimension theory of Mathlib.

## References

* The research note `plans/research-lureg.md`, Lemma 3.2, and its referee report `plans/referee-lureg.md`, Section 2.
* The handbook, Volume 9, Section 12.18.
-/

open scoped NNReal

namespace Singularity.ParametersPrescribedValues

open IsLocalRing

variable {R : Type*} [CommRing R]

/-! ### Dimension theory -/

/-- If `J ≤ J'`, then `dim R/J' ≤ dim R/J`. -/
theorem ringKrullDim_quotient_anti {J J' : Ideal R} (h : J ≤ J') :
    ringKrullDim (R ⧸ J') ≤ ringKrullDim (R ⧸ J) :=
  ringKrullDim_le_of_surjective (Ideal.Quotient.factor h) (Ideal.Quotient.factor_surjective h)

/-- If `x` is in no minimal prime of `J`, then `dim R/(J + (x)) + 1 ≤ dim R/J`. This is the module form `Module.supportDim_quotSMulTop_succ_le_of_notMem_minimalPrimes` for the module `R/J`. -/
theorem ringKrullDim_quotient_sup_add_one_le {J : Ideal R} {x : R}
    (hn : ∀ p ∈ J.minimalPrimes, x ∉ p) :
    ringKrullDim (R ⧸ (J ⊔ Ideal.span {x})) + 1 ≤ ringKrullDim (R ⧸ J) := by
  have h := Module.supportDim_quotSMulTop_succ_le_of_notMem_minimalPrimes (M := R ⧸ J) (x := x)
    (by rw [Ideal.annihilator_quotient]; exact hn)
  rw [Module.supportDim_quotient_eq_ringKrullDim] at h
  have heq : Module.supportDim R (QuotSMulTop x (R ⧸ J)) =
      ringKrullDim (R ⧸ (J ⊔ Ideal.span {x})) := by
    rw [Module.supportDim, Module.support_quotSMulTop, Module.support_eq_zeroLocus,
      Ideal.annihilator_quotient, ringKrullDim_quotient, PrimeSpectrum.zeroLocus_sup,
      PrimeSpectrum.zeroLocus_span]
  rwa [heq] at h

/-- If the maximal ideal is a minimal prime of `J`, then `dim R/J ≤ 0`: each prime that contains `J` is the maximal ideal. -/
theorem ringKrullDim_quotient_nonpos [IsLocalRing R] {J : Ideal R}
    (hm : maximalIdeal R ∈ J.minimalPrimes) : ringKrullDim (R ⧸ J) ≤ 0 := by
  rw [ringKrullDim_quotient, Order.krullDim_nonpos_iff_forall_isMax]
  have hall : ∀ p : PrimeSpectrum.zeroLocus (R := R) J, p.1.asIdeal = maximalIdeal R := by
    rintro ⟨p, hp⟩
    have hle : p.asIdeal ≤ maximalIdeal R := le_maximalIdeal p.isPrime.ne_top
    exact le_antisymm hle (hm.2 ⟨p.isPrime, hp⟩ hle)
  intro p q _
  have h : q.1 = p.1 := PrimeSpectrum.ext ((hall q).trans (hall p).symm)
  exact le_of_eq (Subtype.ext h)

/-! ### The ideals of a valuation -/

section Valuation

variable (v : Valuation R ℝ≥0) (hv1 : ∀ x, v x ≤ 1)

/-- The ideal `{x : v(x) ≤ β}` of `R`, for a valuation with `v ≤ 1` on `R`. In the additive notation of the note this is the ideal `I_β = {f : v(f) ≥ β}`. -/
def leIdeal (β : ℝ≥0) : Ideal R where
  carrier := {x | v x ≤ β}
  add_mem' {a b} ha hb := (v.map_add a b).trans (max_le ha hb)
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    simp only [smul_eq_mul, Set.mem_ofPred_eq, map_mul]
    exact (mul_le_of_le_one_left (zero_le) (hv1 c)).trans hx

/-- The ideal `{x : v(x) < β}` of `R`, for `β > 0`. In the additive notation of the note this is the ideal `I_β^+ = {f : v(f) > β}`. -/
def ltIdeal {β : ℝ≥0} (hβ : 0 < β) : Ideal R where
  carrier := {x | v x < β}
  add_mem' {a b} ha hb := lt_of_le_of_lt (v.map_add a b) (max_lt ha hb)
  zero_mem' := by simpa using hβ
  smul_mem' c {x} hx := by
    simp only [smul_eq_mul, Set.mem_ofPred_eq, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (zero_le) (hv1 c)) hx

variable {v hv1}

/-- The ideal `{v ≤ β}` is primary to the maximal ideal: each prime that contains it contains the maximal ideal. This holds because each `x` in the maximal ideal has `v(x) < 1`, so `v(x^n) ≤ β` for a large `n` (the archimedean property). -/
theorem maximalIdeal_le_of_leIdeal_le [IsLocalRing R] (hvm : ∀ x ∈ maximalIdeal R, v x < 1)
    {β : ℝ≥0} (hβ : 0 < β) {q : Ideal R} [hq : q.IsPrime] (h : leIdeal v hv1 β ≤ q) :
    maximalIdeal R ≤ q := by
  intro x hx
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one hβ (hvm x hx)
  have hxn : x ^ n ∈ leIdeal v hv1 β := by
    change v (x ^ n) ≤ β
    rw [map_pow]
    exact hn.le
  exact hq.mem_of_pow_mem n (h hxn)

/-- An element with a value `< 1` is in the maximal ideal. -/
theorem mem_maximalIdeal_of_lt_one [IsLocalRing R] (hv1 : ∀ x, v x ≤ 1) {x : R} (hx : v x < 1) :
    x ∈ maximalIdeal R := by
  by_contra h
  obtain ⟨u, rfl⟩ := (notMem_maximalIdeal).mp h
  have h1 : v (u : R) * v ((u⁻¹ : Rˣ) : R) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have h2 : v (u : R) * v ((u⁻¹ : Rˣ) : R) ≤ v (u : R) := mul_le_of_le_one_right zero_le (hv1 _)
  rw [h1] at h2
  exact absurd hx (not_lt.mpr h2)

/-- **Prime avoidance with a prescribed value.** Let `R` be a noetherian local ring, and let `v` dominate `R`. If the maximal ideal is not a minimal prime of `J`, and `β > 0` is the value of an element, then there is `x` with `v(x) = β` that is in no minimal prime of `J`. -/
theorem exists_mem_eq_of_not_mem_minimalPrimes [IsNoetherianRing R] [IsLocalRing R]
    (hv1 : ∀ x, v x ≤ 1) (hvm : ∀ x ∈ maximalIdeal R, v x < 1) {β : ℝ≥0} (hβ : 0 < β) (hf : ∃ f : R, v f = β)
    {J : Ideal R} (hJ : maximalIdeal R ∉ J.minimalPrimes) :
    ∃ x : R, v x = β ∧ ∀ p ∈ J.minimalPrimes, x ∉ p := by
  classical
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing R J
  set Ip := ltIdeal v hv1 hβ
  let s : Finset (Ideal R) := insert Ip hfin.toFinset
  have hp : ∀ i ∈ s, i ≠ Ip → i ≠ Ip → Ideal.IsPrime (id i) := by
    intro i hi hi' _
    rcases Finset.mem_insert.mp hi with h | h
    · exact absurd h hi'
    · exact (Set.Finite.mem_toFinset hfin).mp h |>.1.1
  have hnot : ¬ ∃ i ∈ s, leIdeal v hv1 β ≤ id i := by
    rintro ⟨i, hi, hle⟩
    rcases Finset.mem_insert.mp hi with rfl | h
    · obtain ⟨f, hf⟩ := hf
      have h1 : f ∈ leIdeal v hv1 β := show v f ≤ β from hf.le
      exact absurd (hle h1) (show ¬ v f < β from by rw [hf]; exact lt_irrefl β)
    · have hmin := (Set.Finite.mem_toFinset hfin).mp h
      have hprime : i.IsPrime := hmin.1.1
      have hm := maximalIdeal_le_of_leIdeal_le (q := i) hvm hβ hle
      have heq : i = maximalIdeal R := le_antisymm (le_maximalIdeal hprime.ne_top) hm
      exact hJ (heq ▸ hmin)
  rw [← Ideal.subset_union_prime (f := id) Ip Ip hp] at hnot
  obtain ⟨x, hx, hxU⟩ := Set.not_subset.mp hnot
  simp only [Set.mem_iUnion, id, not_exists, Finset.mem_coe, s] at hxU
  refine ⟨x, ?_, fun p hpJ hxp => hxU p (Finset.mem_insert_of_mem
    ((Set.Finite.mem_toFinset hfin).mpr hpJ)) hxp⟩
  have h1 : v x ≤ β := hx
  have h2 : ¬ v x < β := fun h => hxU Ip (Finset.mem_insert_self _ _) h
  exact le_antisymm h1 (not_lt.mp h2)

/-! ### The lemma -/

private theorem add_succ_le_of {a b : WithBot ℕ∞} {r j : ℕ} (h1 : a + 1 ≤ b)
    (h2 : b + j ≤ r) : a + ((j + 1 : ℕ) : WithBot ℕ∞) ≤ r := by
  calc a + ((j + 1 : ℕ) : WithBot ℕ∞) = (a + 1) + j := by push_cast; rw [add_comm (j : WithBot ℕ∞) 1, add_assoc]
    _ ≤ b + j := by gcongr
    _ ≤ r := h2

private theorem eq_zero_of_add_le {d : WithBot ℕ∞} {r : ℕ} (h0 : 0 ≤ d) (h : d + r ≤ r) :
    d = 0 := by
  induction d using WithBot.recBotCoe with
  | bot => exact absurd h0 (by simp)
  | coe n =>
    induction n using ENat.recTopCoe with
    | top =>
      have h' : ((((⊤ : ℕ∞) + (r : ℕ∞) : ℕ∞)) : WithBot ℕ∞) ≤ ((r : ℕ∞) : WithBot ℕ∞) := by
        exact_mod_cast h
      have h'' := WithBot.coe_le_coe.mp h'
      rw [top_add, top_le_iff] at h''
      exact absurd h'' (by simp)
    | coe m =>
      have h' : ((m + r : ℕ) : WithBot ℕ∞) ≤ (r : ℕ) := by exact_mod_cast h
      have : m = 0 := by
        have := WithBot.coe_le_coe.mp (show (((m + r : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ ((r : ℕ∞) : WithBot ℕ∞)
          by exact_mod_cast h')
        have := ENat.natCast_le_natCast.mp this
        omega
      subst this
      rfl

/-- **Lemma 3.2 of the note, for `r ≥ dim R` elements.** Let `R` be a noetherian local ring with `dim R ≤ r`, and let `v` be a valuation with real values that dominates `R`. Let `β_1, ..., β_r` be values of elements of `R`, with `0 < β_i < 1`. Then there are `T_1, ..., T_r ∈ R` with `v(T_i) = β_i` and `dim R/(T_1, ..., T_r) = 0`. -/
theorem exists_values_eq_ringKrullDim_quotient_eq_zero [IsNoetherianRing R] [IsLocalRing R]
    (v : Valuation R ℝ≥0) (hv1 : ∀ x, v x ≤ 1) (hvm : ∀ x ∈ maximalIdeal R, v x < 1) {r : ℕ}
    (hdim : ringKrullDim R ≤ r) (β : Fin r → ℝ≥0)
    (hβ : ∀ i, 0 < β i ∧ β i < 1 ∧ ∃ f : R, v f = β i) :
    ∃ T : Fin r → R, (∀ i, v (T i) = β i) ∧
      ringKrullDim (R ⧸ Ideal.span (Set.range T)) = 0 := by
  classical
  let β' : ℕ → ℝ≥0 := fun i => if h : i < r then β ⟨i, h⟩ else 0
  have hβ' : ∀ i < r, 0 < β' i ∧ ∃ f : R, v f = β' i := fun i hi => by
    simp only [β', hi, ↓reduceDIte]
    exact ⟨(hβ _).1, (hβ _).2.2⟩
  have key : ∀ j ≤ r, ∃ T : Fin j → R, (∀ i, v (T i) = β' i) ∧
      ringKrullDim (R ⧸ Ideal.span (Set.range T)) + j ≤ r := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
      rw [Set.range_eq_empty, Ideal.span_empty, Nat.cast_zero, add_zero]
      exact (ringKrullDim_le_of_surjective (Ideal.Quotient.mk ⊥)
        Ideal.Quotient.mk_surjective).trans hdim
    | succ j ih =>
      intro hj
      obtain ⟨T, hT, hdT⟩ := ih (by omega)
      obtain ⟨hβj, hf⟩ := hβ' j (by omega)
      set J := Ideal.span (Set.range T)
      have hx : ∃ x : R, v x = β' j ∧ ringKrullDim (R ⧸ (J ⊔ Ideal.span {x})) + (j + 1 : ℕ) ≤ r := by
        by_cases hm : maximalIdeal R ∈ J.minimalPrimes
        · obtain ⟨f, hf⟩ := hf
          refine ⟨f, hf, ?_⟩
          have h0 := (ringKrullDim_quotient_anti (le_sup_left : J ≤ J ⊔ Ideal.span {f})).trans
            (ringKrullDim_quotient_nonpos hm)
          calc ringKrullDim (R ⧸ (J ⊔ Ideal.span {f})) + ((j + 1 : ℕ) : WithBot ℕ∞)
              ≤ 0 + ((j + 1 : ℕ) : WithBot ℕ∞) := by gcongr
            _ ≤ r := by rw [zero_add]; exact_mod_cast hj
        · obtain ⟨x, hxv, hxp⟩ := exists_mem_eq_of_not_mem_minimalPrimes hv1 hvm hβj hf hm
          exact ⟨x, hxv, add_succ_le_of (ringKrullDim_quotient_sup_add_one_le hxp) hdT⟩
      obtain ⟨x, hxv, hxd⟩ := hx
      refine ⟨Fin.snoc T x, fun i => ?_, ?_⟩
      · induction i using Fin.lastCases with
        | last => simpa using hxv
        | cast i => simpa using hT i
      · rwa [Fin.range_snoc, Ideal.span_insert, sup_comm]
  obtain ⟨T, hT, hd⟩ := key r le_rfl
  refine ⟨T, fun i => by simpa [β', i.2] using hT i, ?_⟩
  have hle : Ideal.span (Set.range T) ≤ maximalIdeal R := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    apply mem_maximalIdeal_of_lt_one hv1
    rw [hT i]
    simp only [β', i.2, ↓reduceDIte]
    exact (hβ _).2.1
  have : Nontrivial (R ⧸ Ideal.span (Set.range T)) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hle)
  exact eq_zero_of_add_le ringKrullDim_nonneg_of_nontrivial hd

/-- **Lemma 3.2 of the note (a system of parameters with prescribed values).** Let `R` be a noetherian local ring of dimension `d`, and let `v` be a valuation with real values that dominates `R`: `v(x) ≤ 1` on `R` and `v(x) < 1` on the maximal ideal. Let `β_1, ..., β_d` be values of elements of `R`, with `0 < β_i < 1`. Then there is a system of parameters `T_1, ..., T_d` of `R` with `v(T_i) = β_i`: the ideal `(T_1, ..., T_d)` has `dim R/(T_1, ..., T_d) = 0`, so it is primary to the maximal ideal. -/
theorem exists_parameters_with_values [IsNoetherianRing R] [IsLocalRing R]
    (v : Valuation R ℝ≥0) (hv1 : ∀ x, v x ≤ 1) (hvm : ∀ x ∈ maximalIdeal R, v x < 1) {d : ℕ}
    (hdim : ringKrullDim R = d) (β : Fin d → ℝ≥0)
    (hβ : ∀ i, 0 < β i ∧ β i < 1 ∧ ∃ f : R, v f = β i) :
    ∃ T : Fin d → R, (∀ i, v (T i) = β i) ∧
      ringKrullDim (R ⧸ Ideal.span (Set.range T)) = 0 :=
  exists_values_eq_ringKrullDim_quotient_eq_zero v hv1 hvm hdim.le β hβ

end Valuation

end Singularity.ParametersPrescribedValues
