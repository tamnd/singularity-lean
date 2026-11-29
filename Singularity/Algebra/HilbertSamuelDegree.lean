/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.CompletionCores

/-!
# The degree of the Hilbert-Samuel polynomial is the dimension

This file proves the part of Volume 1, Remark 3.1.7 of the handbook that `CompletionCores.lean` does not prove. Let `(R, m)` be a Noetherian local ring and let `I` be an `m`-primary ideal. The Hilbert-Samuel function `n ↦ ℓ(R / I^n)` agrees for large `n` with a polynomial `P`. We prove that the degree of `P` is `dim R` [AM69, Theorem 11.14], [Mat, Theorem 13.4]. In the file, an ideal `I` is `m`-primary when `m^k ≤ I ≤ m` for some `k`.

The plan is as follows.

* A comparison lemma for functions `ℕ → ℤ`. Let `0 ≤ f ≤ g` for large `n`, let `f` be eventually polynomial and let `g` be eventually polynomial of degree less than `d`. Then `f` is eventually polynomial of degree less than `d`. The proof uses the forward difference `Δ^k` with `k` the degree of the polynomial of `f`.
* The independence of the ideal. If `m^k ≤ I ≤ m`, then `χ_m(n) ≤ χ_I(n) ≤ χ_m(k n)`. The comparison lemma shows that `χ_I` and `χ_m` have the same bounds on the degree.
* The lower bound `dim R ≤ deg P`, by induction on the degree. We prove a stronger claim inside `R`. Let `J` be an ideal and let `p_0 < p_1 < ... < p_r` be a chain of primes with `J ≤ p_0`. If `n ↦ ℓ(R / (J + m^n))` is eventually polynomial of degree less than `d`, then `r + 1 ≤ d`. For the step, choose `x ∈ p_1` with `x ∉ p_0`. The function of `p_0` is at most the function of `J`. The lemma of Artin-Rees gives `c` with `m^(n+c) ∩ (p_0 + x R) ≤ m^n (p_0 + x R)`. Thus `x r ∈ p_0 + m^(n+c)` implies `r ∈ p_0 + m^n`. Since `p_0` is prime and `x ∉ p_0`, this gives `ℓ(R / (p_0 + x R + m^(n+c))) + ℓ(R / (p_0 + m^n)) ≤ ℓ(R / (p_0 + m^(n+c)))`. The right side minus the second term is eventually polynomial of degree less than `d - 1`. Thus the function of `p_0 + x R` is eventually polynomial of degree less than `d - 1`, and the chain `p_1 < ... < p_r` gives `r ≤ d - 1` by induction.
* The upper bound `deg P ≤ dim R` is `exists_primary_isEventuallyPolynomial_hilbertSamuel` of `CompletionCores.lean`, together with the independence of the ideal.

## Main results

* `Singularity.Algebra.IsEventuallyPolynomial.of_le`: the comparison lemma.
* `Singularity.Algebra.isEventuallyPolynomial_hilbertSamuel_iff_of_pow_le`: the Hilbert-Samuel functions of two `m`-primary ideals on a finite module have the same bounds on the degree.
* `Singularity.Algebra.ringKrullDim_le_of_isEventuallyPolynomial_hilbertSamuel`: if the Hilbert-Samuel function of an `m`-primary ideal on `R` is eventually polynomial of degree less than `d + 1`, then `dim R ≤ d`.
* `Singularity.Algebra.isEventuallyPolynomial_hilbertSamuel_iff_ringKrullDim_le`: the two conditions are equivalent.
* `Singularity.Algebra.natDegree_eq_ringKrullDim_of_hilbertSamuel`: the degree of the Hilbert-Samuel polynomial of `R` is `dim R`.
* `Singularity.Algebra.exists_hilbertSamuel_polynomial_natDegree_eq_ringKrullDim`: the Hilbert-Samuel polynomial exists and its degree is `dim R`.
* `Singularity.Algebra.not_eventually_hilbertSamuel_le_of_lt_ringKrullDim`: if `e < dim R`, then `ℓ(R / I^n)` is not bounded by `c n^e` for large `n`.

## References

* [AM69] M. F. Atiyah, I. G. Macdonald, *Introduction to Commutative Algebra*, Theorem 11.14.
* [Mat] H. Matsumura, *Commutative Ring Theory*, Theorem 13.4.
-/

namespace Singularity.Algebra

open Polynomial Filter fwdDiff IsLocalRing Module

section Comparison

/-- Let `0 ≤ f ≤ g` for large `n`. Let `f` be eventually polynomial of some degree, and let `g` be eventually polynomial of degree less than `d`. Then `f` is eventually polynomial of degree less than `d`. -/
theorem IsEventuallyPolynomial.of_le {f g : ℕ → ℤ} {d e : ℕ} (hf : IsEventuallyPolynomial f e)
    (hg : IsEventuallyPolynomial g d) (h0 : ∀ᶠ n in atTop, 0 ≤ f n)
    (hle : ∀ᶠ n in atTop, f n ≤ g n) : IsEventuallyPolynomial f d := by
  obtain ⟨P, -, hP⟩ := hf
  by_cases hlt : P.degree < d
  · exact ⟨P, hlt, hP⟩
  exfalso
  have hP0 : P ≠ 0 := by
    rintro rfl
    exact hlt (by rw [degree_zero]; exact WithBot.bot_lt_coe d)
  have hdk : d ≤ P.natDegree := by
    rw [not_lt, degree_eq_natDegree hP0] at hlt
    exact_mod_cast hlt
  have h1 := IsEventuallyPolynomial.eventually_fwdDiff_iter_eq (d := P.natDegree) (f := f)
    (degree_lt_succ_iff.mpr degree_le_natDegree) hP
  obtain ⟨N, hN⟩ := eventually_atTop.mp h1
  have hconst : ∀ᶠ n in atTop, Δ_[1] ^[P.natDegree] f n = Δ_[1] ^[P.natDegree] f N :=
    eventually_atTop.mpr ⟨N, fun n hn => Int.cast_injective (α := ℚ) (by
      rw [hN n hn, hN N le_rfl])⟩
  have hc : ((Δ_[1] ^[P.natDegree] f N : ℤ) : ℚ) ≠ 0 := by
    rw [hN N le_rfl, coeff_natDegree]
    exact mul_ne_zero (by exact_mod_cast (Nat.factorial_pos _).ne')
      (leadingCoeff_ne_zero.mpr hP0)
  have hc' : Δ_[1] ^[P.natDegree] f N ≠ 0 := fun h => hc (by rw [h, Int.cast_zero])
  have hgk := isEventuallyPolynomial_iff_fwdDiff.mp (hg.mono hdk)
  have hpos := nonneg_of_eventually_fwdDiff_iter_eq h0 hconst
  have hneg := nonneg_of_eventually_fwdDiff_iter_eq (f := g - f) (d := P.natDegree)
    (c := -Δ_[1] ^[P.natDegree] f N) (hle.mono fun n h => by simp only [Pi.sub_apply]; omega)
    ((hconst.and hgk).mono fun n h => by
      rw [fwdDiff_iter_sub, Pi.sub_apply, h.1, h.2, zero_sub])
  omega

/-- If the shift `n ↦ f (n + k)` is eventually polynomial of degree less than `d`, then `f` is eventually polynomial of degree less than `d`. -/
theorem IsEventuallyPolynomial.of_comp_add {f : ℕ → ℤ} {d : ℕ} (k : ℕ)
    (hf : IsEventuallyPolynomial (fun n => f (n + k)) d) : IsEventuallyPolynomial f d := by
  rw [isEventuallyPolynomial_iff_fwdDiff] at hf ⊢
  obtain ⟨N, hN⟩ := eventually_atTop.mp hf
  refine eventually_atTop.mpr ⟨N + k, fun n hn => ?_⟩
  have h := hN (n - k) (by omega)
  rw [fwdDiff_iter_comp_add, Nat.sub_add_cancel (by omega)] at h
  exact h

/-- Let `g` be eventually polynomial of degree less than `d + 1`. Then `n ↦ g (n + c) - g n` is eventually polynomial of degree less than `d`. -/
theorem IsEventuallyPolynomial.sub_comp_add {g : ℕ → ℤ} {d : ℕ}
    (hg : IsEventuallyPolynomial g (d + 1)) (c : ℕ) :
    IsEventuallyPolynomial (fun n => g (n + c) - g n) d := by
  induction c with
  | zero => exact isEventuallyPolynomial_of_eventually_zero (Eventually.of_forall fun n => by simp)
  | succ c ih =>
    have h1 := (isEventuallyPolynomial_fwdDiff_iff.mpr hg).comp_add c
    refine (h1.add ih).congr (Eventually.of_forall fun n => ?_)
    simp only [Pi.add_apply, fwdDiff, ← add_assoc]
    ring

/-- Let `f` be eventually polynomial of degree less than `d` and let `1 ≤ k`. Then `n ↦ f (k n)` is eventually polynomial of degree less than `d`. -/
theorem IsEventuallyPolynomial.comp_mul {f : ℕ → ℤ} {d : ℕ} (hf : IsEventuallyPolynomial f d)
    {k : ℕ} (hk : 1 ≤ k) : IsEventuallyPolynomial (fun n => f (k * n)) d := by
  obtain ⟨P, hP, hfP⟩ := hf
  refine ⟨P.comp (C (k : ℚ) * X), ?_, ?_⟩
  · rcases eq_or_ne P 0 with rfl | hP0
    · simp
    have hq : (C (k : ℚ) * X).natDegree = 1 :=
      natDegree_C_mul_X _ (by exact_mod_cast (show k ≠ 0 by omega))
    calc (P.comp (C (k : ℚ) * X)).degree ≤ ((P.comp (C (k : ℚ) * X)).natDegree : WithBot ℕ) :=
          degree_le_natDegree
      _ = P.degree := by rw [natDegree_comp, hq, mul_one, degree_eq_natDegree hP0]
      _ < d := hP
  · obtain ⟨N, hN⟩ := eventually_atTop.mp hfP
    refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    have h := hN (k * n) (le_trans hn (by nlinarith))
    rw [eval_comp, eval_mul, eval_C, eval_X]
    push_cast at h
    exact h

/-- The function `n ↦ c n^e` is eventually polynomial of degree less than `e + 1`. -/
theorem isEventuallyPolynomial_mul_pow (c : ℤ) (e : ℕ) :
    IsEventuallyPolynomial (fun n => c * (n : ℤ) ^ e) (e + 1) :=
  ⟨C (c : ℚ) * X ^ e, lt_of_le_of_lt (degree_C_mul_X_pow_le e _)
      (by exact_mod_cast Nat.lt_succ_self e),
    Eventually.of_forall fun n => by simp⟩

end Comparison

section Quotient

variable {R : Type*} [CommRing R]

/-- The Hilbert-Samuel function of `R / J` is `n ↦ ℓ(R / (J + I^n))`. -/
theorem hilbertSamuel_quotient_eq (I J : Ideal R) (n : ℕ) :
    hilbertSamuel I (R ⧸ J) n = length R (R ⧸ (J ⊔ I ^ n)) := by
  have h : (I ^ n • ⊤ : Submodule R (R ⧸ J)) = Submodule.map J.mkQ (I ^ n) := by
    conv_rhs => rw [← Ideal.mul_top (I ^ n), ← Ideal.smul_eq_mul, Submodule.map_smul'',
      Submodule.map_top, Submodule.range_mkQ]
  rw [hilbertSamuel, h]
  exact (Submodule.quotientQuotientEquivQuotientSup J (I ^ n)).length_eq

/-- The Hilbert-Samuel function of `R` is `n ↦ ℓ(R / I^n)`. -/
theorem hilbertSamuel_self_eq_length (I : Ideal R) (n : ℕ) :
    hilbertSamuel I R n = length R (R ⧸ I ^ n) := by
  rw [hilbertSamuel, Ideal.smul_eq_mul, Ideal.mul_top]

/-- Let `m` be a maximal ideal of a Noetherian ring. Then `ℓ(R / (J + m^n))` is finite. -/
theorem length_quotient_sup_pow_ne_top [IsNoetherianRing R] (m : Ideal R) [m.IsMaximal]
    (J : Ideal R) (n : ℕ) : length R (R ⧸ (J ⊔ m ^ n)) ≠ ⊤ := by
  rw [← hilbertSamuel_quotient_eq]
  exact hilbertSamuel_ne_top_of_isMaximal _ m n

/-- Let `R` be Noetherian, let `M` be a finite module, let `m` be a maximal ideal and let `m^k ≤ I`. Then the Hilbert-Samuel function of `M` with respect to `I` is eventually polynomial of some degree. -/
theorem exists_isEventuallyPolynomial_hilbertSamuel [IsNoetherianRing R] (M : Type*)
    [AddCommGroup M] [Module R M] [Module.Finite R M] (m : Ideal R) [m.IsMaximal] {I : Ideal R}
    {k : ℕ} (hk : m ^ k ≤ I) :
    ∃ e, IsEventuallyPolynomial (fun n => ((hilbertSamuel I M n).toNat : ℤ)) e := by
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
  have hfin := hilbertSamuel_ne_top (I := I) M m hk 1
  rw [hilbertSamuel, pow_one] at hfin
  exact ⟨_, isEventuallyPolynomial_hilbertSamuel_of_span (I := I) (M := M) s hs.symm hfin⟩

end Quotient

section Independence

variable {R : Type*} [CommRing R] [IsNoetherianRing R] (M : Type*) [AddCommGroup M] [Module R M]
  [Module.Finite R M] (m : Ideal R) [m.IsMaximal]

/-- Let `m` be a maximal ideal and let `m^k ≤ I ≤ m`. Then the Hilbert-Samuel function of `M` with respect to `I` is eventually polynomial of degree less than `d` if and only if the function with respect to `m` has this property. -/
theorem isEventuallyPolynomial_hilbertSamuel_iff_maximal {I : Ideal R} {k : ℕ} (hk : m ^ k ≤ I)
    (hI : I ≤ m) (d : ℕ) :
    IsEventuallyPolynomial (fun n => ((hilbertSamuel I M n).toNat : ℤ)) d ↔
      IsEventuallyPolynomial (fun n => ((hilbertSamuel m M n).toNat : ℤ)) d := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := exists_isEventuallyPolynomial_hilbertSamuel M m (k := 1) (pow_one m).le
    refine he.of_le h (Eventually.of_forall fun n => Int.natCast_nonneg _)
      (Eventually.of_forall fun n => ?_)
    exact Nat.cast_le.mpr (ENat.toNat_le_toNat (hilbertSamuel_anti M hI n)
      (hilbertSamuel_ne_top (I := I) M m hk n))
  · intro h
    have hk' : m ^ (k + 1) ≤ I := (Ideal.pow_le_pow_right k.le_succ).trans hk
    obtain ⟨e, he⟩ := exists_isEventuallyPolynomial_hilbertSamuel M m hk
    refine he.of_le (h.comp_mul (Nat.le_add_left 1 k))
      (Eventually.of_forall fun n => Int.natCast_nonneg _) (Eventually.of_forall fun n => ?_)
    exact Nat.cast_le.mpr (ENat.toNat_le_toNat (hilbertSamuel_le_of_pow_le M hk' n)
      (hilbertSamuel_ne_top_of_isMaximal M m _))

/-- **Independence of the primary ideal.** Let `m` be a maximal ideal, and let `I` and `J` be ideals between a power of `m` and `m`. Then the Hilbert-Samuel functions of `M` with respect to `I` and to `J` have the same bounds on the degree. -/
theorem isEventuallyPolynomial_hilbertSamuel_iff_of_pow_le {I J : Ideal R} {k l : ℕ}
    (hk : m ^ k ≤ I) (hI : I ≤ m) (hl : m ^ l ≤ J) (hJ : J ≤ m) (d : ℕ) :
    IsEventuallyPolynomial (fun n => ((hilbertSamuel I M n).toNat : ℤ)) d ↔
      IsEventuallyPolynomial (fun n => ((hilbertSamuel J M n).toNat : ℤ)) d :=
  (isEventuallyPolynomial_hilbertSamuel_iff_maximal M m hk hI d).trans
    (isEventuallyPolynomial_hilbertSamuel_iff_maximal M m hl hJ d).symm

end Independence

section LowerBound

variable {R : Type*} [CommRing R] [IsNoetherianRing R]

/-- The lemma of Artin-Rees for ideals. There is `c` such that `m^n ∩ N ≤ m^(n - c) N` for each `n ≥ c`. -/
theorem exists_pow_inf_le_pow_mul (m N : Ideal R) :
    ∃ c, ∀ n ≥ c, m ^ n ⊓ N ≤ m ^ (n - c) * N := by
  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul m (N : Submodule R R)
  refine ⟨c, fun n hn => ?_⟩
  have h := hc n hn
  simp only [Ideal.smul_eq_mul, Ideal.mul_top] at h
  exact h.le.trans (Ideal.mul_mono_right inf_le_right)

omit [IsNoetherianRing R] in
/-- Let `p` be a prime and let `x ∉ p`. Let `c` be a number of the lemma of Artin-Rees for `m` and `p + x R`. Let `x r ∈ p + m^(n + c)`. Then `r ∈ p + m^n`. -/
theorem mem_sup_pow_of_mul_mem (m p : Ideal R) [p.IsPrime] {x : R} (hx : x ∉ p) {c : ℕ}
    (hc : ∀ n ≥ c, m ^ n ⊓ (p ⊔ Ideal.span {x}) ≤ m ^ (n - c) * (p ⊔ Ideal.span {x}))
    (n : ℕ) {r : R} (hr : x * r ∈ p ⊔ m ^ (n + c)) : r ∈ p ⊔ m ^ n := by
  obtain ⟨a, ha, t, ht, hat⟩ := Submodule.mem_sup.mp hr
  have htN : t ∈ p ⊔ Ideal.span {x} := by
    have : t = -a + x * r := by rw [← hat]; ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (p.neg_mem ha))
      (Ideal.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨r, mul_comm r x⟩))
  have h2 : t ∈ m ^ (n + c - c) * (p ⊔ Ideal.span {x}) :=
    hc (n + c) (Nat.le_add_left c n) (Ideal.mem_inf.mpr ⟨ht, htN⟩)
  rw [Nat.add_sub_cancel, Ideal.mul_sup] at h2
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h2
  obtain ⟨s, hs, rfl⟩ := Ideal.mem_mul_span_singleton.mp hv
  have hup : u ∈ p := Ideal.mul_le.mpr (fun a _ b hb => p.mul_mem_left a hb) hu
  have hrs : x * (r - s) ∈ p := by
    have : x * (r - s) = a + u := by rw [mul_sub, ← hat, ← huv]; ring
    rw [this]
    exact p.add_mem ha hup
  have hrs' : r - s ∈ p := (Ideal.IsPrime.mem_or_mem inferInstance hrs).resolve_left hx
  have : r = (r - s) + s := by ring
  rw [this]
  exact Ideal.add_mem _ (Ideal.mem_sup_left hrs') (Ideal.mem_sup_right hs)

/-- The step of the induction. Let `p` be a prime and let `x ∉ p`. There is `c` such that `ℓ(R / (p + x R + m^(n+c))) + ℓ(R / (p + m^n)) ≤ ℓ(R / (p + m^(n+c)))` for each `n`. -/
theorem exists_length_quotient_add_le (m p : Ideal R) [p.IsPrime] {x : R} (hx : x ∉ p) :
    ∃ c, ∀ n, length R (R ⧸ (p ⊔ Ideal.span {x} ⊔ m ^ (n + c))) + length R (R ⧸ (p ⊔ m ^ n)) ≤
      length R (R ⧸ (p ⊔ m ^ (n + c))) := by
  obtain ⟨c, hc⟩ := exists_pow_inf_le_pow_mul m (p ⊔ Ideal.span {x})
  refine ⟨c, fun n => ?_⟩
  set P : Submodule R R := p ⊔ Ideal.span {x} ⊔ m ^ (n + c)
  set N : Submodule R R := p ⊔ m ^ (n + c)
  have hNP : N ≤ P := sup_le_sup_right le_sup_left _
  have hxP : x ∈ P :=
    Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))
  rw [length_quotient_eq_add hNP, add_comm]
  refine add_le_add_left ?_ _
  let K : Submodule R P := Submodule.comap (Submodule.subtype P) N
  let f : R →ₗ[R] P ⧸ K := K.mkQ ∘ₗ LinearMap.toSpanSingleton R P ⟨x, hxP⟩
  have hf : Function.Surjective f := by
    intro y
    induction y using Submodule.Quotient.induction_on with | _ z => ?_
    obtain ⟨z, hz⟩ := z
    obtain ⟨ab, hab, t, ht, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hab
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hb
    refine ⟨r, (Submodule.Quotient.eq K).mpr ?_⟩
    change r • x - (a + r • x + t) ∈ N
    have : r • x - (a + r • x + t) = -(a + t) := by abel
    rw [this]
    exact N.neg_mem (Submodule.add_mem_sup ha ht)
  have hker : LinearMap.ker f ≤ p ⊔ m ^ n := by
    intro r hr
    rw [LinearMap.mem_ker] at hr
    have hr' : r • (⟨x, hxP⟩ : P) ∈ K := (Submodule.Quotient.mk_eq_zero K).mp hr
    have hr'' : r * x ∈ N := hr'
    exact mem_sup_pow_of_mul_mem m p hx hc n (by rwa [mul_comm] at hr'')
  rw [← (f.quotKerEquivOfSurjective hf).length_eq]
  exact length_le_of_surjective (Submodule.factor hker) (Submodule.factor_surjective hker)

variable [IsLocalRing R]

/-- Let `J ≤ J'`. Then the Hilbert-Samuel function of `R / J'` is at most the Hilbert-Samuel function of `R / J`. -/
theorem hilbertSamuel_quotient_toNat_anti {J J' : Ideal R} (h : J ≤ J') (n : ℕ) :
    ((hilbertSamuel (maximalIdeal R) (R ⧸ J') n).toNat : ℤ) ≤
      ((hilbertSamuel (maximalIdeal R) (R ⧸ J) n).toNat : ℤ) := by
  rw [hilbertSamuel_quotient_eq, hilbertSamuel_quotient_eq]
  have hle : J ⊔ maximalIdeal R ^ n ≤ J' ⊔ maximalIdeal R ^ n := sup_le_sup_right h _
  exact Nat.cast_le.mpr (ENat.toNat_le_toNat
    (length_le_of_surjective (Submodule.factor hle) (Submodule.factor_surjective hle))
    (length_quotient_sup_pow_ne_top _ J n))

/-- The main claim of the lower bound. Let `J` be an ideal and let `q` be a chain of primes that starts at a prime that contains `J`. If the Hilbert-Samuel function of `R / J` is eventually polynomial of degree less than `d`, then the length of `q` plus one is at most `d`. -/
theorem length_add_one_le_of_isEventuallyPolynomial (d : ℕ) :
    ∀ (J : Ideal R) (q : LTSeries (PrimeSpectrum R)), J ≤ q.head.asIdeal →
      IsEventuallyPolynomial (fun n => ((hilbertSamuel (maximalIdeal R) (R ⧸ J) n).toNat : ℤ)) d →
      q.length + 1 ≤ d := by
  induction d with
  | zero =>
    intro J q hJ h
    exfalso
    rw [isEventuallyPolynomial_iff_fwdDiff, Function.iterate_zero, id] at h
    obtain ⟨n, hn, hn1⟩ := (h.and (eventually_ge_atTop 1)).exists
    have h0 : length R (R ⧸ (J ⊔ maximalIdeal R ^ n)) = 0 := by
      rw [← hilbertSamuel_quotient_eq]
      have hne := hilbertSamuel_ne_top_of_isMaximal (R ⧸ J) (maximalIdeal R) n
      have : (hilbertSamuel (maximalIdeal R) (R ⧸ J) n).toNat = 0 := by exact_mod_cast hn
      exact (ENat.toNat_eq_zero.mp this).resolve_right hne
    rw [Module.length_eq_zero_iff, Submodule.Quotient.subsingleton_iff] at h0
    have hle : J ⊔ maximalIdeal R ^ n ≤ maximalIdeal R :=
      sup_le (hJ.trans (le_maximalIdeal q.head.isPrime.ne_top))
        (Ideal.pow_le_self (by omega))
    rw [h0] at hle
    exact (maximalIdeal.isMaximal R).ne_top (top_le_iff.mp hle)
  | succ d ih =>
    intro J q hJ h
    by_cases hq : q.length = 0
    · omega
    set p : Ideal R := q.head.asIdeal with hp
    have hlt : q.head < (q.tail hq).head := by
      rw [RelSeries.head_tail]
      have h01 : (0 : Fin (q.length + 1)) < 1 := by
        rw [Fin.lt_def, Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
        exact Nat.zero_lt_one
      exact LTSeries.strictMono q h01
    obtain ⟨x, hx1, hx0⟩ :=
      IsConcreteLE.exists_of_lt (show q.head.asIdeal < (q.tail hq).head.asIdeal from hlt)
    have hpd : IsEventuallyPolynomial
        (fun n => ((hilbertSamuel (maximalIdeal R) (R ⧸ p) n).toNat : ℤ)) (d + 1) := by
      obtain ⟨e, he⟩ := exists_isEventuallyPolynomial_hilbertSamuel (R ⧸ p) (maximalIdeal R)
        (k := 1) (pow_one _).le
      exact he.of_le h (Eventually.of_forall fun n => Int.natCast_nonneg _)
        (Eventually.of_forall fun n => hilbertSamuel_quotient_toNat_anti hJ n)
    obtain ⟨c, hc⟩ := exists_length_quotient_add_le (maximalIdeal R) p hx0
    set J' : Ideal R := p ⊔ Ideal.span {x}
    have hJ'd : IsEventuallyPolynomial
        (fun n => ((hilbertSamuel (maximalIdeal R) (R ⧸ J') n).toNat : ℤ)) d := by
      obtain ⟨e, he⟩ := exists_isEventuallyPolynomial_hilbertSamuel (R ⧸ J') (maximalIdeal R)
        (k := 1) (pow_one _).le
      refine IsEventuallyPolynomial.of_comp_add c ((he.comp_add c).of_le (hpd.sub_comp_add c)
        (Eventually.of_forall fun n => Int.natCast_nonneg _) (Eventually.of_forall fun n => ?_))
      have h1 := hc n
      have ha := length_quotient_sup_pow_ne_top (maximalIdeal R) J' (n + c)
      have hb := length_quotient_sup_pow_ne_top (maximalIdeal R) p n
      have hab := ENat.toNat_le_toNat h1 (length_quotient_sup_pow_ne_top _ p (n + c))
      rw [ENat.toNat_add ha hb] at hab
      simp only [hilbertSamuel_quotient_eq]
      omega
    have hJ'q : J' ≤ (q.tail hq).head.asIdeal :=
      sup_le (show q.head.asIdeal ≤ (q.tail hq).head.asIdeal from hlt.le)
        ((Ideal.span_singleton_le_iff_mem _).mpr hx1)
    have := ih J' (q.tail hq) hJ'q hJ'd
    rw [RelSeries.tail_length] at this
    omega

/-- **The lower bound.** Let `(R, m)` be a Noetherian local ring. If `n ↦ ℓ(R / m^n)` is eventually polynomial of degree less than `d + 1`, then `dim R ≤ d`. -/
theorem ringKrullDim_le_of_isEventuallyPolynomial_hilbertSamuel_maximalIdeal {d : ℕ}
    (h : IsEventuallyPolynomial (fun n => ((hilbertSamuel (maximalIdeal R) R n).toNat : ℤ))
      (d + 1)) : ringKrullDim R ≤ d := by
  have h' : IsEventuallyPolynomial
      (fun n => ((hilbertSamuel (maximalIdeal R) (R ⧸ (⊥ : Ideal R)) n).toNat : ℤ)) (d + 1) := by
    refine h.congr (Eventually.of_forall fun n => ?_)
    rw [hilbertSamuel_quotient_eq, hilbertSamuel_self_eq_length, bot_sup_eq]
  unfold ringKrullDim Order.krullDim
  refine iSup_le fun q => ?_
  have := length_add_one_le_of_isEventuallyPolynomial (d + 1) ⊥ q bot_le h'
  exact_mod_cast (by omega : q.length ≤ d)

/-- **The lower bound for an `m`-primary ideal**, [AM69, Theorem 11.14], [Mat, Theorem 13.4]. Let `(R, m)` be a Noetherian local ring and let `m^k ≤ I ≤ m`. If the Hilbert-Samuel function of `R` with respect to `I` is eventually polynomial of degree less than `d + 1`, then `dim R ≤ d`. -/
theorem ringKrullDim_le_of_isEventuallyPolynomial_hilbertSamuel {I : Ideal R} {k : ℕ}
    (hk : maximalIdeal R ^ k ≤ I) (hI : I ≤ maximalIdeal R) {d : ℕ}
    (h : IsEventuallyPolynomial (fun n => ((hilbertSamuel I R n).toNat : ℤ)) (d + 1)) :
    ringKrullDim R ≤ d :=
  ringKrullDim_le_of_isEventuallyPolynomial_hilbertSamuel_maximalIdeal
    ((isEventuallyPolynomial_hilbertSamuel_iff_maximal R (maximalIdeal R) hk hI _).mp h)

/-- Let `(R, m)` be a Noetherian local ring and let `m^k ≤ I ≤ m`. If `ℓ(R / I^n) ≤ c n^e` for large `n`, then `dim R ≤ e`. -/
theorem ringKrullDim_le_of_hilbertSamuel_le {I : Ideal R} {k : ℕ} (hk : maximalIdeal R ^ k ≤ I)
    (hI : I ≤ maximalIdeal R) {c : ℤ} {e : ℕ}
    (h : ∀ᶠ n in atTop, ((hilbertSamuel I R n).toNat : ℤ) ≤ c * (n : ℤ) ^ e) :
    ringKrullDim R ≤ e := by
  obtain ⟨e', he'⟩ := exists_isEventuallyPolynomial_hilbertSamuel R (maximalIdeal R) hk
  exact ringKrullDim_le_of_isEventuallyPolynomial_hilbertSamuel hk hI
    (he'.of_le (isEventuallyPolynomial_mul_pow c e)
      (Eventually.of_forall fun n => Int.natCast_nonneg _) h)

/-- Let `(R, m)` be a Noetherian local ring, let `m^k ≤ I ≤ m` and let `e < dim R`. Then `ℓ(R / I^n)` is not bounded by `c n^e` for large `n`. -/
theorem not_eventually_hilbertSamuel_le_of_lt_ringKrullDim {I : Ideal R} {k : ℕ}
    (hk : maximalIdeal R ^ k ≤ I) (hI : I ≤ maximalIdeal R) (c : ℤ) {e : ℕ}
    (he : (e : WithBot ℕ∞) < ringKrullDim R) :
    ¬ ∀ᶠ n in atTop, ((hilbertSamuel I R n).toNat : ℤ) ≤ c * (n : ℤ) ^ e :=
  fun h => (ringKrullDim_le_of_hilbertSamuel_le hk hI h).not_gt he

end LowerBound

section Degree

variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

/-- Let `(R, m)` be a Noetherian local ring and let `m^k ≤ I ≤ m`. The Hilbert-Samuel function of `R` with respect to `I` is eventually polynomial of degree less than `d + 1` if and only if `dim R ≤ d`. -/
theorem isEventuallyPolynomial_hilbertSamuel_iff_ringKrullDim_le {I : Ideal R} {k : ℕ}
    (hk : maximalIdeal R ^ k ≤ I) (hI : I ≤ maximalIdeal R) (d : ℕ) :
    IsEventuallyPolynomial (fun n => ((hilbertSamuel I R n).toNat : ℤ)) (d + 1) ↔
      ringKrullDim R ≤ d := by
  refine ⟨ringKrullDim_le_of_isEventuallyPolynomial_hilbertSamuel hk hI, fun hd => ?_⟩
  obtain ⟨s, hs, hcard, hpoly⟩ := exists_primary_isEventuallyPolynomial_hilbertSamuel (R := R) R
  obtain ⟨l, hl⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (le_of_eq hs.symm)
    (IsNoetherian.noetherian (maximalIdeal R))
  have hsm : Ideal.span (s : Set R) ≤ maximalIdeal R := hs ▸ Ideal.le_radical
  have hsd : s.card ≤ d := by
    rw [← hcard] at hd
    exact_mod_cast hd
  exact ((isEventuallyPolynomial_hilbertSamuel_iff_of_pow_le R (maximalIdeal R) hk hI hl hsm
    _).mpr hpoly).mono (by omega)

/-- **The degree is the dimension**, [AM69, Theorem 11.14]. Let `(R, m)` be a Noetherian local ring and let `m^k ≤ I ≤ m`. Let `P` be a polynomial that agrees with `n ↦ ℓ(R / I^n)` for large `n`. Then the degree of `P` is `dim R`. -/
theorem natDegree_eq_ringKrullDim_of_hilbertSamuel {I : Ideal R} {k : ℕ}
    (hk : maximalIdeal R ^ k ≤ I) (hI : I ≤ maximalIdeal R) {P : ℚ[X]}
    (hP : ∀ᶠ n in atTop, ((hilbertSamuel I R n).toNat : ℚ) = P.eval (n : ℚ)) :
    (P.natDegree : WithBot ℕ∞) = ringKrullDim R := by
  have hP' : ∀ᶠ n in atTop, ((((hilbertSamuel I R n).toNat : ℤ)) : ℚ) = P.eval (n : ℚ) :=
    hP.mono fun n hn => by rw [Int.cast_natCast, hn]
  refine le_antisymm ?_ ((isEventuallyPolynomial_hilbertSamuel_iff_ringKrullDim_le hk hI _).mp
    (isEventuallyPolynomial_succ_iff.mpr ⟨P, le_rfl, hP'⟩))
  obtain ⟨s, -, hcard⟩ := exists_card_eq_ringKrullDim (R := R)
  obtain ⟨Q, hQ, hQP⟩ := isEventuallyPolynomial_succ_iff.mp
    ((isEventuallyPolynomial_hilbertSamuel_iff_ringKrullDim_le hk hI s.card).mpr hcard.ge)
  rw [← hcard, IsEventuallyPolynomial.unique hP' hQP]
  exact_mod_cast hQ

/-- Let `(R, m)` be a Noetherian local ring and let `m^k ≤ I ≤ m`. There is a polynomial `P` of degree `dim R` that agrees with `n ↦ ℓ(R / I^n)` for large `n`. -/
theorem exists_hilbertSamuel_polynomial_natDegree_eq_ringKrullDim {I : Ideal R} {k : ℕ}
    (hk : maximalIdeal R ^ k ≤ I) (hI : I ≤ maximalIdeal R) :
    ∃ P : ℚ[X], (P.natDegree : WithBot ℕ∞) = ringKrullDim R ∧
      ∀ᶠ n in atTop, ((hilbertSamuel I R n).toNat : ℚ) = P.eval (n : ℚ) := by
  obtain ⟨e, he⟩ := exists_isEventuallyPolynomial_hilbertSamuel R (maximalIdeal R) hk
  obtain ⟨P, -, hP⟩ := he
  have hP' : ∀ᶠ n in atTop, ((hilbertSamuel I R n).toNat : ℚ) = P.eval (n : ℚ) :=
    hP.mono fun n hn => by rw [← hn, Int.cast_natCast]
  exact ⟨P, natDegree_eq_ringKrullDim_of_hilbertSamuel hk hI hP', hP'⟩

end Degree

end Singularity.Algebra
