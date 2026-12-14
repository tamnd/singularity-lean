/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.AllFields.ClosureIntersection
import Singularity.AllFields.FiniteType
import Singularity.AllFields.OwnHull

/-!
# A field outside class (FU)

Theorem 23.3.3 and the last sentence of Theorem 23.3.7 of Volume 10 of the handbook. Let `L = 𝔽_p(t₁, t₂, …)`, `K = L((s))`, and for `i ≥ 0` let `a_i = ∑_{m ≥ 0} t_{i+m+1}^{p^{m+1}} s^{(p^m - 1)/(p - 1)}`. Then `a_i = t_{i+1}^p + s a_{i+1}^p`, a subfield of `K` over which `K` is separable and which contains `s` and `a₀` contains every `t_i` and every `a_i` and has infinite `p`-degree, and the hull `C_K({s, a₀})` is an own-hull field of infinite `p`-degree. So `K` is not in class (FU).

## Main definitions

* `InfLaurent.a p i`: the series `a_i ∈ L[[s]]`.

## Main results

* `InfLaurent.coeff_a`, `InfLaurent.coeff_a_of_ne`: the coefficients of `a_i`.
* `InfLaurent.a_eq`: Theorem 23.3.3(a), `a_i = t_{i+1}^p + s a_{i+1}^p`.
* `InfLaurent.mem_of_isSeparablyPlaced`, `InfLaurent.not_isFFiniteField_of_isSeparablyPlaced`: Theorem 23.3.3(b).
* `InfLaurent.isOwnHull_sepHull`, `InfLaurent.not_isFFiniteField_sepHull`, `not_isFU_laurent`: Theorem 23.3.3(c).
* `exists_isOwnHull_not_isFFiniteField`: the last sentence of Theorem 23.3.7, own-hull fields of infinite `p`-degree exist.

## The proof

The proof follows the book. The recursion (a) is a comparison of coefficients in `L[[s]]`, with `f^p = f(s^p)` with coefficients raised to the `p`-th power. For (b), `{s}` is `p`-independent in `K` (`InfLaurent.isPIndependent_s`), so Lemma 23.1.2(c) (`mem_of_expansion`) applied to `a_i = t_{i+1}^p · 1 + a_{i+1}^p · s` gives `t_{i+1}, a_{i+1} ∈ E` from `a_i ∈ E`. Then `E` contains `B₀ = {s, t₁, …, t_N}` for every `N`, which is `p`-independent in `K` by Worked example 23.2.8(i) (`InfLaurent.isPIndependent_closureBasis`), hence in `E`, so `p^N ≤ [E : E^p]` for every `N`. Part (c) is (b) for the hull, with Proposition 23.3.2(a) and Proposition 23.2.6(d).
-/

open Singularity.Algebra

namespace Singularity

variable (p : ℕ) [hp : Fact p.Prime]

/-- The exponent `(p^m - 1)/(p - 1) = 1 + p + ⋯ + p^{m-1}` of Theorem 23.3.3. -/
private def expo (m : ℕ) : ℕ := (p ^ m - 1) / (p - 1)

omit hp in
private theorem expo_zero : expo p 0 = 0 := by simp [expo]

private theorem expo_succ (m : ℕ) : expo p (m + 1) = 1 + p * expo p m := by
  rw [expo, expo, ← Nat.geomSum_eq hp.out.two_le, ← Nat.geomSum_eq hp.out.two_le,
    Finset.sum_range_succ', Finset.mul_sum, pow_zero, add_comm]
  simp only [pow_succ']

private theorem expo_strictMono : StrictMono (expo p) :=
  strictMono_nat_of_lt_succ fun m => by
    rw [expo_succ]
    nlinarith [hp.out.one_lt]

private theorem le_expo (m : ℕ) : m ≤ expo p m :=
  (expo_strictMono p).le_apply

/-- The series `a_i = ∑_{m ≥ 0} t_{i+m+1}^{p^{m+1}} s^{(p^m - 1)/(p - 1)}` in `L[[s]] ⊆ K = L((s))` (Theorem 23.3.3). The coefficient of `s^n` is `t_{i+m+1}^{p^{m+1}}` if `n = (p^m - 1)/(p - 1)` (such an `m` is at most `n`), and `0` if there is no such `m`. -/
noncomputable def InfLaurent.a (i : ℕ) : InfLaurent p :=
  HahnSeries.ofPowerSeries ℤ _ <| PowerSeries.mk fun n =>
    ∑ m ∈ Finset.range (n + 1),
      if (p ^ m - 1) / (p - 1) = n then InfRatFun.t p (i + m).succPNat ^ p ^ (m + 1) else 0

/-- The power series `a_i ∈ L[[s]]`. -/
private noncomputable def aSeries (i : ℕ) : PowerSeries (InfRatFun p) :=
  PowerSeries.mk fun n => ∑ m ∈ Finset.range (n + 1),
    if expo p m = n then InfRatFun.t p (i + m).succPNat ^ p ^ (m + 1) else 0

private theorem coeff_aSeries_expo (i m : ℕ) :
    PowerSeries.coeff (expo p m) (aSeries p i) = InfRatFun.t p (i + m).succPNat ^ p ^ (m + 1) := by
  rw [aSeries, PowerSeries.coeff_mk, Finset.sum_eq_single m]
  · exact ite_eq_left rfl
  · exact fun m' _ hne => ite_eq_right ((expo_strictMono p).injective.ne hne)
  · exact fun hm => absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (le_expo p m))) hm

private theorem coeff_aSeries_of_ne (i : ℕ) {n : ℕ} (h : ∀ m, expo p m ≠ n) :
    PowerSeries.coeff n (aSeries p i) = 0 := by
  rw [aSeries, PowerSeries.coeff_mk]
  exact Finset.sum_eq_zero fun m _ => ite_eq_right (h m)

/-- The recursion of Theorem 23.3.3(a) in `L[[s]]`. -/
private theorem aSeries_eq (i : ℕ) :
    aSeries p i = PowerSeries.C (InfRatFun.t p i.succPNat ^ p) +
      PowerSeries.X * aSeries p (i + 1) ^ p := by
  rw [← PowerSeries.map_frobenius_expand p hp.out.ne_zero]
  ext n
  rcases n with _ | n
  · have h := coeff_aSeries_expo p i 0
    rw [expo_zero] at h
    rw [h, map_add, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_C, ite_eq_left rfl, add_zero,
      add_zero, pow_one]
  rw [map_add, PowerSeries.coeff_C, ite_eq_right n.succ_ne_zero, zero_add,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_map, PowerSeries.coeff_expand]
  by_cases h : ∃ m, expo p m = n + 1
  · obtain ⟨m, hm⟩ := h
    rcases m with _ | m
    · rw [expo_zero] at hm
      exact absurd hm.symm n.succ_ne_zero
    rw [expo_succ] at hm
    obtain rfl : n = p * expo p m := by omega
    rw [show p * expo p m + 1 = expo p (m + 1) by rw [expo_succ]; ring, coeff_aSeries_expo,
      ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp.out.pos, coeff_aSeries_expo,
      frobenius_def, ← pow_mul, ← pow_succ, show i + 1 + m = i + (m + 1) by ring]
  · rw [not_exists] at h
    rw [coeff_aSeries_of_ne p i h]
    split_ifs with hd
    · obtain ⟨k, rfl⟩ := hd
      rw [Nat.mul_div_cancel_left _ hp.out.pos, coeff_aSeries_of_ne p (i + 1), map_zero]
      intro m hm
      exact h (m + 1) (by rw [expo_succ, hm]; ring)
    · rw [map_zero]

private theorem a_eq_aSeries (i : ℕ) :
    InfLaurent.a p i = HahnSeries.ofPowerSeries ℤ _ (aSeries p i) :=
  rfl

/-- The coefficient of `s^{(p^m - 1)/(p - 1)}` in `a_i` is `t_{i+m+1}^{p^{m+1}}`. -/
theorem InfLaurent.coeff_a (i m : ℕ) :
    (InfLaurent.a p i).coeff ((p ^ m - 1) / (p - 1) : ℕ) =
      InfRatFun.t p (i + m).succPNat ^ p ^ (m + 1) := by
  rw [a_eq_aSeries, HahnSeries.ofPowerSeries_apply_coeff]
  exact coeff_aSeries_expo p i m

/-- The coefficient of `s^n` in `a_i` is `0` if `n` is not of the form `(p^m - 1)/(p - 1)`. -/
theorem InfLaurent.coeff_a_of_ne (i : ℕ) {n : ℤ}
    (h : ∀ m : ℕ, ((p ^ m - 1) / (p - 1) : ℕ) ≠ n) :
    (InfLaurent.a p i).coeff n = 0 := by
  rw [a_eq_aSeries, PowerSeries.coeff_coe]
  split_ifs with hn
  · rfl
  refine coeff_aSeries_of_ne p i fun m hm => h m ?_
  rw [expo] at hm
  rw [hm]
  exact Int.natAbs_of_nonneg (not_lt.1 hn)

/-- **Theorem 23.3.3(a).** `a_i = t_{i+1}^p + s a_{i+1}^p`. -/
theorem InfLaurent.a_eq (i : ℕ) :
    InfLaurent.a p i = HahnSeries.C (InfRatFun.t p i.succPNat) ^ p +
      InfLaurent.s p * InfLaurent.a p (i + 1) ^ p := by
  rw [a_eq_aSeries, aSeries_eq, map_add, map_mul, map_pow, map_pow, HahnSeries.ofPowerSeries_C,
    HahnSeries.ofPowerSeries_X, map_pow, a_eq_aSeries, InfLaurent.s]

variable {p}

/-- One step of the induction of Theorem 23.3.3(b): `a_i ∈ E` gives `t_{i+1}, a_{i+1} ∈ E`. -/
private theorem mem_of_mem_a {E : Subfield (InfLaurent p)} (hE : IsSeparablyPlaced p E)
    (hs : InfLaurent.s p ∈ E) {i : ℕ} (ha : InfLaurent.a p i ∈ E) :
    HahnSeries.C (InfRatFun.t p i.succPNat) ∈ E ∧ InfLaurent.a p (i + 1) ∈ E := by
  classical
  set B₀ : Finset (InfLaurent p) := {InfLaurent.s p}
  set α₀ : B₀ → Fin p := fun _ => ⟨0, hp.out.pos⟩
  set α₁ : B₀ → Fin p := fun _ => ⟨1, hp.out.one_lt⟩
  have hne : α₀ ≠ α₁ := fun h => by
    simpa [α₀, α₁] using congrFun h ⟨InfLaurent.s p, Finset.mem_singleton_self _⟩
  set c : (B₀ → Fin p) → InfLaurent p := fun α =>
    if α = α₀ then HahnSeries.C (InfRatFun.t p i.succPNat)
    else if α = α₁ then InfLaurent.a p (i + 1) else 0
  have hc₀ : c α₀ = HahnSeries.C (InfRatFun.t p i.succPNat) := ite_eq_left rfl
  have hc₁ : c α₁ = InfLaurent.a p (i + 1) := (ite_eq_right hne.symm).trans (ite_eq_left rfl)
  have hexp : InfLaurent.a p i = ∑ α, c α ^ p * pMonomial B₀ α := by
    rw [Fintype.sum_eq_add α₀ α₁ hne fun α hα => by
      simp [c, hα.1, hα.2, hp.out.ne_zero], hc₀, hc₁, InfLaurent.a_eq]
    simp only [pMonomial, α₀, α₁, pow_zero, Finset.prod_const_one, pow_one]
    have hprod : ∏ x : B₀, (x : InfLaurent p) = InfLaurent.s p :=
      (Finset.prod_coe_sort B₀ id).trans (Finset.prod_singleton id _)
    rw [hprod, mul_one, mul_comm]
  have hB₀E : (B₀ : Set (InfLaurent p)) ⊆ E := by simpa [B₀] using hs
  exact ⟨hc₀ ▸ mem_of_expansion hE hB₀E (InfLaurent.isPIndependent_s p) ha hexp α₀,
    hc₁ ▸ mem_of_expansion hE hB₀E (InfLaurent.isPIndependent_s p) ha hexp α₁⟩

/-- **Theorem 23.3.3(b)**, first part. A subfield `E ⊆ K` with `K/E` separable and `s, a₀ ∈ E` contains every `t_i` and every `a_i`. -/
theorem InfLaurent.mem_of_isSeparablyPlaced {E : Subfield (InfLaurent p)}
    (hE : IsSeparablyPlaced p E) (hs : InfLaurent.s p ∈ E) (ha : InfLaurent.a p 0 ∈ E) :
    (∀ i : ℕ+, HahnSeries.C (InfRatFun.t p i) ∈ E) ∧ ∀ i, InfLaurent.a p i ∈ E := by
  have hai : ∀ i, InfLaurent.a p i ∈ E := fun i => by
    induction i with
    | zero => exact ha
    | succ i ih => exact (mem_of_mem_a hE hs ih).2
  refine ⟨fun i => ?_, hai⟩
  rw [← PNat.succPNat_natPred i]
  exact (mem_of_mem_a hE hs (hai _)).1

/-- **Theorem 23.3.3(b)**, second part. A subfield `E ⊆ K` with `K/E` separable and `s, a₀ ∈ E` has infinite `p`-degree. -/
theorem InfLaurent.not_isFFiniteField_of_isSeparablyPlaced {E : Subfield (InfLaurent p)}
    (hE : IsSeparablyPlaced p E) (hs : InfLaurent.s p ∈ E) (ha : InfLaurent.a p 0 ∈ E) :
    ¬ IsFFiniteField E p := by
  classical
  intro hF
  set d := Module.finrank (frobenius E p).range E
  set B := InfLaurent.closureBasis p d
  have hBE : ∀ x ∈ B, x ∈ E := fun x hx => by
    simp only [B, InfLaurent.closureBasis, InfRatFun.tSet, Finset.mem_insert, Finset.mem_image,
      Finset.mem_range] at hx
    rcases hx with rfl | ⟨_, ⟨k, -, rfl⟩, rfl⟩
    exacts [hs, (InfLaurent.mem_of_isSeparablyPlaced hE hs ha).1 _]
  have himg : (B.subtype (· ∈ E)).image (algebraMap E (InfLaurent p)) = B := by
    ext x
    simp only [Subfield.algebraMap_ofSubfield, Subfield.coe_subtype, Finset.mem_image,
      Finset.mem_subtype]
    exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, hBE x hx⟩, hx, rfl⟩⟩
  have hind : IsPIndependent (⊥ : Subfield E) p (B.subtype (· ∈ E)) := by
    refine IsPIndependent.of_image (K := InfLaurent p) ?_
    rw [himg]
    exact InfLaurent.isPIndependent_closureBasis p d
  have hcard : d ≤ (B.subtype (· ∈ E)).card := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem hBE]
    have ht : Function.Injective fun i : ℕ => InfRatFun.t p i.succPNat :=
      (IsFractionRing.injective _ _).comp (MvPolynomial.X_injective.comp Nat.succPNat_injective)
    calc d = ((InfRatFun.tSet p d).image (HahnSeries.C (Γ := ℤ))).card := by
          rw [Finset.card_image_of_injective _ HahnSeries.C_injective, InfRatFun.tSet,
            Finset.card_image_of_injective _ ht, Finset.card_range]
      _ ≤ B.card := Finset.card_le_card (Finset.subset_insert _ _)
  exact (Nat.lt_pow_self hp.out.one_lt).not_ge
    ((Nat.pow_le_pow_right hp.out.pos hcard).trans (IsPIndependent.pow_card_le hF hind))

/-- **Theorem 23.3.3(c)**, first part. The hull `C_K({s, a₀})` is an own-hull field. -/
theorem InfLaurent.isOwnHull_sepHull :
    IsOwnHull p (sepHull p {InfLaurent.s p, InfLaurent.a p 0}) := by
  classical
  have h := Singularity.isOwnHull_sepHull (p := p)
    ({InfLaurent.s p, InfLaurent.a p 0} : Finset (InfLaurent p))
  rwa [Finset.coe_pair] at h

/-- **Theorem 23.3.3(c)**, second part. The hull `C_K({s, a₀})` has infinite `p`-degree. -/
theorem InfLaurent.not_isFFiniteField_sepHull :
    ¬ IsFFiniteField (sepHull p {InfLaurent.s p, InfLaurent.a p 0}) p :=
  InfLaurent.not_isFFiniteField_of_isSeparablyPlaced (sepHull_spec _).1.2
    (subset_sepHull _ (Set.mem_insert _ _)) (subset_sepHull _ (Set.mem_insert_of_mem _ rfl))

/-- **Theorem 23.3.3(c)**, last part. The field `K = 𝔽_p(t₁, t₂, …)((s))` is not in class (FU). -/
theorem not_isFU_laurent : ¬ IsFU p (InfLaurent p) := by
  classical
  rw [isFU_iff_sepHull_fFinite]
  intro h
  have h' := h {InfLaurent.s p, InfLaurent.a p 0}
  rw [Finset.coe_pair] at h'
  exact InfLaurent.not_isFFiniteField_sepHull h'

variable (p)

/-- **Theorem 23.3.7**, last sentence. There is an own-hull field of characteristic `p` of infinite `p`-degree, for instance `C_K({s, a₀})` of Theorem 23.3.3. -/
theorem exists_isOwnHull_not_isFFiniteField :
    ∃ (E : Type) (_ : Field E) (_ : CharP E p), IsOwnHull p E ∧ ¬ IsFFiniteField E p :=
  ⟨_, inferInstance, inferInstance, InfLaurent.isOwnHull_sepHull,
    InfLaurent.not_isFFiniteField_sepHull⟩

end Singularity
