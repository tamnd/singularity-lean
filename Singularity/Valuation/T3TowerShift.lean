/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3FrobeniusLink

/-!
# The shift of the tower and the second claim of Corollary 7.4.20

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B8 of the proof tree. It proves the step of the proof of Corollary 7.4.20 of Volume 9 of the handbook (Corollary 6.9.10) that carries HR from the tower of `E_r` to the tower of `F`. This is the second claim of the corollary, from the conclusion of Theorem 7.4.19 for `E_r`.

## Main results

* `Singularity.T3TowerShift.closure_map_iterateFrobenius_union_eq`: `K.E_r^{p^n} = E_{r+n}`. The field that the `p ^ n`-th powers of `E_r` and `x` generate is `E_{r+n}`.
* `Singularity.T3TowerShift.closure_map_union_eq`: the same equality for the images of the fields in `Ω`.
* `Singularity.T3TowerShift.exists_hrWith_closure_iff`: HR(`F_n`) holds if and only if HR(`E_n`) holds.
* `Singularity.T3TowerShift.hrWith_of_hrWith_shift`: the second claim of Corollary 7.4.20. If HR(`K.E_r^{p^n}`) holds for each `n ≥ n₀`, then HR(`F_N`) and HR(`E_N`) hold for each `N ≥ r + n₀`.

## The proof

The field `E_r = F^{p^r}(x)` has the `p ^ n`-th powers `F^{p^{r+n}}(x^{p^n})`. Together with `x` they generate `F^{p^{r+n}}(x) = E_{r+n}`. So HR(`K.E_r^{p^n}`) is HR(`E_N`) for `N = r + n`. Lemma 7.4.12, parts 1 and 4 (`T3FrobeniusLink.map_closure_eq_towerField` and `T3FrobeniusLink.exists_hrWith_frobenius_iff`), say that `φ_N(F_N) = E_N` and that HR(`F_N`) holds if and only if HR(`φ_N(F_N)`) holds. So HR(`F_N`) holds too.

## The scope

* The hypothesis is HR(`K.E_r^{p^n}`) for each `n ≥ n₀`. In the handbook it is the conclusion of Theorem 7.4.19 for the field `E_r`, which is separable over `K` for a suitable `r` by the first claim of the corollary (`T3SeparableBase.exists_isSeparable_towerField`). Theorem 7.4.19 is not in the library: its case `d ≤ m` needs Theorem 7.3.12 (box B4), and its case `d = m + 1` needs Proposition 7.4.18 and an analytic bound from Theorem 7.2.15 (see `T3PerturbStep`). So the second claim of Corollary 7.4.20 is proved here from the conclusion of Theorem 7.4.19 for `E_r` as an explicit hypothesis.
* The handbook goes through the field `E_r(x^{1/p^n}) = φ_r(F_N)`. This file goes through `E_N` and Lemma 7.4.12, part 4, for `φ_N` instead. It needs only the half of the conclusion of Theorem 7.4.19 that is on `K.E_r^{p^n}`.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.4: Lemma 7.4.12, Theorem 7.4.19 and Corollary 7.4.20.
* The handbook, Volume 9, Section 6.9: Lemma 6.9.1, Theorem 6.9.9 and Corollary 6.9.10.
-/

namespace Singularity

namespace T3TowerShift

open T3FrobeniusLink T3InseparableBase

section Field

variable {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p] {m : ℕ} {x : Fin m → F}

/-- **`K.E_r^{p^n} = E_{r+n}`** (Volume 9, the proof of Corollary 7.4.20 of the handbook, which is Corollary 6.9.10). The field that the `p ^ n`-th powers of `E_r = F^{p^r}(x)` and `x` generate is `E_{r+n} = F^{p^{r+n}}(x)`. -/
theorem closure_map_iterateFrobenius_union_eq (r n : ℕ) :
    Subfield.closure (((towerField p x r).map (iterateFrobenius F p n) : Set F) ∪ Set.range x) =
      towerField p x (r + n) := by
  have hmap : (towerField p x r).map (iterateFrobenius F p n) ≤ towerField p x (r + n) := by
    rw [towerField, RingHom.map_field_closure]
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨a, ha | ⟨i, rfl⟩, rfl⟩
    · obtain ⟨b, rfl⟩ := mem_powField.1 ha
      rw [iterateFrobenius_def, ← pow_mul, ← pow_add]
      exact powField_le_towerField _ (pow_mem_powField _ b)
    · rw [iterateFrobenius_def]
      exact pow_mem (mem_towerField _ i) _
  refine le_antisymm (Subfield.closure_le.2 (Set.union_subset hmap ?_)) (Subfield.closure_le.2 ?_)
  · rintro _ ⟨i, rfl⟩
    exact mem_towerField _ i
  · rintro a (ha | ha)
    · obtain ⟨b, rfl⟩ := mem_powField.1 ha
      refine Subfield.subset_closure (Or.inl (Subfield.mem_map.2 ⟨b ^ p ^ r,
        powField_le_towerField _ (pow_mem_powField r b), ?_⟩))
      rw [iterateFrobenius_def, ← pow_mul, ← pow_add]
    · exact Subfield.subset_closure (Or.inr ha)

end Field

section Omega

variable {k F Ω : Type*} [Field k] [Field F] [Field Ω] [Algebra k Ω] [Algebra F Ω]
  {W : ValuationSubring Ω} {p : ℕ} [Fact p.Prime] [CharP F p] [CharP Ω p] [CharP k p]
  [PerfectRing k p] [IsAlgClosed Ω] {m : ℕ} {x : Fin m → F}

omit [IsAlgClosed Ω] in
/-- **`K.E_r^{p^n} = E_{r+n}` in `Ω`** (Volume 9, the proof of Corollary 7.4.20 of the handbook). The field that the `p ^ n`-th powers of the image of `E_r` in `Ω` and `x` generate is the image of `E_{r+n}`. -/
theorem closure_map_union_eq (r n : ℕ) :
    Subfield.closure ((((towerField p x r).map (algebraMap F Ω)).map (iterateFrobenius Ω p n) :
        Set Ω) ∪ Set.range fun i => algebraMap F Ω (x i)) =
      (towerField p x (r + n)).map (algebraMap F Ω) := by
  have hc : (iterateFrobenius Ω p n).comp (algebraMap F Ω) =
      (algebraMap F Ω).comp (iterateFrobenius F p n) := by
    ext c
    simp only [RingHom.comp_apply, iterateFrobenius_def, map_pow]
  rw [← closure_map_iterateFrobenius_union_eq r n, RingHom.map_field_closure, Set.image_union,
    Subfield.map_map, hc, ← Subfield.map_map]
  congr 2
  exact Set.range_comp (algebraMap F Ω) x

/-- **HR(`F_n`) if and only if HR(`E_n`)** (Volume 9, Lemma 7.4.12, parts 1 and 4, of the handbook, which is Lemma 6.9.1). Let `u_i ^ p ^ n = x_i` in `Ω`, and let `F_n = F(u)`. Then HR(`F_n`) holds for some pair if and only if HR(`E_n`) holds for some pair. -/
theorem exists_hrWith_closure_iff (n : ℕ) {u : Fin m → Ω}
    (hu : ∀ i, u i ^ p ^ n = algebraMap F Ω (x i)) :
    (∃ (y : Fin m → Ω) (t : Ω),
        HRWith k W (Subfield.closure (Set.range (algebraMap F Ω) ∪ Set.range u)) y t) ↔
      ∃ (y : Fin m → Ω) (t : Ω), HRWith k W ((towerField p x n).map (algebraMap F Ω)) y t := by
  rw [exists_hrWith_frobenius_iff n, map_closure_eq_towerField n hu]

/-- **HR on the tower of `F` from HR on the tower of `E_r`** (Volume 9, Corollary 7.4.20 of the handbook, which is Corollary 6.9.10, the second claim, from the conclusion of Theorem 7.4.19 for `E_r`). Let `u_N` be the roots with `u_{N,i} ^ p ^ N = x_i` in `Ω`, and let `F_N = F(u_N)`. Let `r, n₀ ≥ 0`, and assume that HR(`K.E_r^{p^n}`) holds for each `n ≥ n₀`. Then HR(`F_N`) and HR(`E_N`) hold for each `N ≥ r + n₀`. -/
theorem hrWith_of_hrWith_shift (r n₀ : ℕ) (u : ℕ → Fin m → Ω)
    (hu : ∀ N i, u N i ^ p ^ N = algebraMap F Ω (x i))
    (h : ∀ n ≥ n₀, ∃ (y : Fin m → Ω) (t : Ω), HRWith k W (Subfield.closure
      ((((towerField p x r).map (algebraMap F Ω)).map (iterateFrobenius Ω p n) : Set Ω) ∪
        Set.range fun i => algebraMap F Ω (x i))) y t) :
    ∀ N ≥ r + n₀,
      (∃ (y : Fin m → Ω) (t : Ω),
        HRWith k W (Subfield.closure (Set.range (algebraMap F Ω) ∪ Set.range (u N))) y t) ∧
      ∃ (y : Fin m → Ω) (t : Ω), HRWith k W ((towerField p x N).map (algebraMap F Ω)) y t := by
  intro N hN
  obtain ⟨n, hn, rfl⟩ : ∃ n ≥ n₀, N = r + n := ⟨N - r, by omega, by omega⟩
  have hE := h n hn
  rw [closure_map_union_eq r n] at hE
  exact ⟨(exists_hrWith_closure_iff (r + n) (hu (r + n))).2 hE, hE⟩

end Omega

end T3TowerShift

end Singularity
