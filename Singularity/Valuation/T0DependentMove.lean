/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T0ExceptionalPrimes
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Algebra.Polynomial.Derivation

/-!
# The descent along the move of a dependent step

This file is part of the Lean work on Target T0 (milestone S17, issue #702). It formalizes the commutative algebra of some results of Volume 9, Section 14.30 of the handbook, the descent along the move of a dependent step.

Let `R` be a commutative ring of prime characteristic `p` and let `c ∈ R`. We write `R[η] = R[X]/(X^p - c)` (`AdjoinRoot (X ^ p - C c)`) and `η` for the class of `X`. If `R = F` is a field and `c` is not a `p`-th power in `F`, then `R[η]` is the field `F^♮ = F(η)` of the handbook. The results on the derivation hold for each `R`.

## Main results

* Property (P3) and Lemma 14.30.3, the derivation `∂`.
  * `derivation`: if `g' = 0`, then `d/dX` gives an `R`-linear derivation of `R[X]/(g)`. `derivation_mk` and `derivation_root` give its values.
  * `derivative_X_pow_sub_C`: in characteristic `p`, the derivative of `X^p - c` is `0`.
  * `rootDerivation`: the derivation `∂` of `R[η]` with `∂(R) = 0` (`rootDerivation_algebraMap`) and `∂(η) = 1` (`rootDerivation_root`).
  * `eq_smul_rootDerivation` and `derivation_ext`: each `R`-linear derivation `G` of `R[η]` is `G(η) ∂`.
* Property (P4): `rootDerivation_eq_zero_iff`. The kernel of `∂` is `R`.
* The fact (F2) of Section 14.12, for a derivation `D` of a ring `L` over `F` with `D(η) = 1` and a subring `B ∋ η` of `L` with `D(B) ⊆ B`.
  * `algebraMap_mem_of_sum_mem`: if `∑_{i<n} fᵢ ηⁱ ∈ B` with `fᵢ ∈ F` and `n ≤ p`, then each `fᵢ` lies in `B`.
  * `eq_closure_of_derivation_mem`: if each element of `L` is `∑_{i<p} fᵢ ηⁱ`, then `B = (B ∩ F)[η]`.
* Theorem 14.30.4, part 2.
  * `derivation_mem_closure`: the ring `R₀[η]` is stable under `D`, for each `R₀ ⊆ F`.
  * `derivation_mem_iff` and `derivation_mem_iff_eq_closure`: if `B ∩ F = R₀`, then `D(B) ⊆ B` if and only if `B = R₀[η]`.
  * `rootDerivation_mem_iff`: the case `L = R[η]` and `D = ∂`. `exists_eq_sum` gives the expansion in powers of `η`.
* Theorem 14.30.4, parts 1, 3 and 4, for a noetherian local ring `R` of characteristic `p` and `b, a ∈ R` with `b̄ = āᵖ`.
  * `root_sub_mem_maximalIdeal`: the residue of `η` is `a`.
  * `isRegularLocalRing_of_isRegularLocalRing_adjoinRoot_X_pow_sub_C` and `isRegularLocalRing_of_isRegularLocalRing_adjoinRoot`: if `R[η]` is regular, then `R` is regular.
  * `isRegularLocalRing_adjoinRoot_iff_and`: `R[η]` is regular if and only if `R` is regular and `b - aᵖ ∉ 𝔪²`.
* Theorem 14.30.5, the step `x ∉ Fᵖ` of the proof of "(Stab) implies (Par)": `sub_pow_ne_pow`.

## The proof

Since `g' = 0`, the derivation `d/dX` of `R[X]` maps the ideal `(g)` into itself, so it gives a derivation of `R[X]/(g)` (`Derivation.liftOfSurjective`). A derivation that kills `R` is fixed by its value at `η`, by the chain rule `G(q(η)) = q'(η) G(η)`.

For (F2), let `b = ∑_{i<n} fᵢ ηⁱ ∈ B`. Then `D(b) = ∑_{i<n-1} (i + 1) f_{i+1} ηⁱ` lies in `B`. By induction on `n`, each `(i + 1) f_{i+1}` lies in `B`. For `i + 1 < p` the number `i + 1` has an inverse `m ∈ ℕ` modulo `p`, so `f_{i+1} = m (i + 1) f_{i+1} ∈ B`. Then `f₀ = b - ∑_{0<i<n} fᵢ ηⁱ ∈ B`. The handbook uses `∂^{p-1}(∑ rᵢ ηⁱ) = (p-1)! r_{p-1}` instead. The two arguments are the same.

For the kernel of `∂`, write `x = q(η)` with `deg q < p`. If `∂(x) = 0`, then `X^p - c` divides `q'`, and `deg q' < p`, so `q' = 0`. In characteristic `p`, each coefficient of `q` of degree `1, …, p - 1` is then `0`, so `x ∈ R`.

For Theorem 14.30.4, part 4, put `x = b - aᵖ ∈ 𝔪` and `z = η - a`, so that `R[η] = R[z]/(zᵖ - x)` (`Singularity.T0ExceptionalPrimes.shiftEquiv`). If `R[z]` is regular, then `z` lies in `𝔫 \ 𝔫²`, by Nakayama's lemma, so `R[z]/(z) = R/(x)` is regular. The ring `R` is a subring of the domain `R[z]`, and `x = zᵖ ≠ 0`, so `x` is a nonzerodivisor of `R`. So `R` is regular (`Singularity.Algebra.of_quotient_span_singleton`). Then the `p`-th root test `Singularity.T0ExceptionalPrimes.isRegularLocalRing_adjoinRoot_iff` gives the condition on `b - aᵖ`.

## Differences from the handbook

* The handbook works with the fields `F ⊆ F^♮` and the local rings `R₀ ⊆ R'` of a model. Here the derivation lives on `R[X]/(X^p - c)` for each ring `R` of characteristic `p`. For (F2) and Theorem 14.30.4, part 2, the ring `L` with the derivation `D` and the element `η` is abstract, and the hypothesis that `1, η, …, η^{p-1}` span `L` over `F` replaces the field `F^♮`. The handbook gets `R' ∩ F = R₀` from Lemma 14.10.9, part 5. Here it is the hypothesis `B.comap (algebraMap F L) = R₀`.
* Theorem 14.30.4, part 4, is stated for the ring `R₀[η] = R₀[X]/(X^p - c)`. The handbook gets that `R₀` is regular from [Mat, Theorem 23.7 (i)], the descent of regularity along a flat local map. Here the proof uses the special form of `R₀[η]` and does not need flatness.
* Part 3 of Theorem 14.30.4 is `isRegularLocalRing_adjoinRoot_iff_and` and `Singularity.T0ExceptionalPrimes.maximalIdeal_adjoinRoot_of_residue_eq_pow`. The claim `R' = R₀[η]` of part 3 needs that a regular local ring is normal and that `R'` is integral over `R₀` (Lemma 14.10.9, part 4). It is not in Lean. The uniqueness of `a` in part 1 is not in Lean.
* Of Theorem 14.30.5, the claim `A' = (A' ∩ F)[y]` is `eq_closure_of_derivation_mem` with `D = G` and `η = y`, given the expansion in powers of `y`. The stability of `A[y]` under `G` is `derivation_mem_closure`. The regularity of `R₀[y]` is `isRegularLocalRing_adjoinRoot_iff_and`, and `x ∉ Fᵖ` is `sub_pow_ne_pow`. The models, the uniformizing models and Proposition 14.10.10 are not in Lean. So Theorem 14.30.5 itself is not in Lean.
* Definition 14.30.1, Lemma 14.30.2, Proposition 14.30.6 to Theorem 14.30.9 and Example 14.30.10 are not in Lean.

## References

* [Mat] H. Matsumura, *Commutative ring theory*, 1989, Theorem 23.7.
* Volume 9, Sections 14.12, 14.20 and 14.30 of the handbook.
-/

open IsLocalRing Ideal Polynomial

universe u

namespace Singularity.T0DependentMove

/-! ### Inverses of small numbers in characteristic `p` -/

section Units

variable {L : Type*} [CommRing L] {p : ℕ} [hp : Fact p.Prime] [CharP L p]

/-- In characteristic `p`, a natural number `n` with `0 < n < p` has an inverse that is again a natural number. -/
theorem exists_natCast_mul_eq_one {n : ℕ} (h0 : 0 < n) (hn : n < p) :
    ∃ m : ℕ, (m : L) * n = 1 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hcop : n.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr
    fun h => absurd (Nat.le_of_dvd h0 h) (not_le.mpr hn)).symm
  set u := ZMod.unitOfCoprime n hcop
  have hu : (u : ZMod p) = n := ZMod.coe_unitOfCoprime n hcop
  refine ⟨((u⁻¹ : (ZMod p)ˣ) : ZMod p).val, ?_⟩
  have h1 : ((((u⁻¹ : (ZMod p)ˣ) : ZMod p).val * n : ℕ) : ZMod p) = 1 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← hu, Units.inv_mul]
  have := congrArg (ZMod.castHom (dvd_refl p) L) h1
  rw [map_natCast, map_one] at this
  exact_mod_cast this

/-- In characteristic `p`, a natural number `n` with `0 < n < p` is a unit. -/
theorem isUnit_natCast {n : ℕ} (h0 : 0 < n) (hn : n < p) : IsUnit (n : L) := by
  obtain ⟨m, hm⟩ := exists_natCast_mul_eq_one (L := L) h0 hn
  exact IsUnit.of_mul_eq_one (m : L) (by rw [mul_comm, hm])

end Units

/-! ### Property (P3): the derivation `∂` -/

section Derivation

variable {R : Type u} [CommRing R]

/-- If `g' = 0` and `g` divides `q`, then `g` divides `q'`. -/
theorem mk_derivative_eq_zero {g : R[X]} (hg : derivative g = 0) {q : R[X]}
    (hq : AdjoinRoot.mk g q = 0) : AdjoinRoot.mk g (derivative q) = 0 := by
  obtain ⟨h, rfl⟩ := AdjoinRoot.mk_eq_zero.mp hq
  rw [derivative_mul, hg, zero_mul, zero_add, AdjoinRoot.mk_eq_zero]
  exact dvd_mul_right g _

theorem aeval_root_surjective (g : R[X]) : Function.Surjective (aeval (R := R) (AdjoinRoot.root g)) :=
  fun x => by
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
    exact ⟨q, AdjoinRoot.aeval_eq q⟩

/-- If `g' = 0`, then `d/dX` gives an `R`-linear derivation of `R[X]/(g)`. -/
noncomputable def derivation (g : R[X]) (hg : derivative g = 0) :
    Derivation R (AdjoinRoot g) (AdjoinRoot g) :=
  Derivation.liftOfSurjective (aeval_root_surjective g) (d := derivative') (fun q hq => by
    rw [AdjoinRoot.aeval_eq] at hq ⊢
    exact mk_derivative_eq_zero hg hq)

theorem derivation_mk (g : R[X]) (hg : derivative g = 0) (q : R[X]) :
    derivation g hg (AdjoinRoot.mk g q) = AdjoinRoot.mk g (derivative q) := by
  unfold derivation
  rw [← AdjoinRoot.aeval_eq q, Derivation.liftOfSurjective_apply, derivative'_apply,
    AdjoinRoot.aeval_eq]

theorem derivation_root (g : R[X]) (hg : derivative g = 0) :
    derivation g hg (AdjoinRoot.root g) = 1 := by
  rw [← AdjoinRoot.mk_X, derivation_mk, derivative_X, map_one]

/-- **Property (P3), uniqueness.** If `g' = 0`, then each `R`-linear derivation `G` of `R[X]/(g)` is `G(η) ∂`. -/
theorem derivation_eq_smul (g : R[X]) (hg : derivative g = 0)
    (G : Derivation R (AdjoinRoot g) (AdjoinRoot g)) :
    G = G (AdjoinRoot.root g) • derivation g hg := by
  ext x
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [Derivation.smul_apply, derivation_mk, ← AdjoinRoot.aeval_eq q,
    ← AdjoinRoot.aeval_eq (derivative q), Derivation.map_aeval, smul_eq_mul, smul_eq_mul, mul_comm]

/-- In characteristic `p`, the derivative of `X^p - c` is `0`. -/
theorem derivative_X_pow_sub_C (p : ℕ) [CharP R p] (c : R) :
    derivative (X ^ p - C c : R[X]) = 0 := by
  simp [derivative_X_pow]

variable (p : ℕ) [CharP R p] (c : R)

/-- **Property (P3).** The derivation `∂` of `R[η] = R[X]/(X^p - c)` with `∂(R) = 0` and `∂(η) = 1`. -/
noncomputable def rootDerivation :
    Derivation R (AdjoinRoot (X ^ p - C c : R[X])) (AdjoinRoot (X ^ p - C c : R[X])) :=
  derivation _ (derivative_X_pow_sub_C p c)

theorem rootDerivation_mk (q : R[X]) :
    rootDerivation p c (AdjoinRoot.mk _ q) = AdjoinRoot.mk _ (derivative q) :=
  derivation_mk _ _ q

/-- **Property (P3).** `∂(η) = 1`. -/
theorem rootDerivation_root : rootDerivation p c (AdjoinRoot.root _) = 1 :=
  derivation_root _ _

/-- **Property (P3).** `∂(R) = 0`. -/
theorem rootDerivation_algebraMap (r : R) :
    rootDerivation p c (algebraMap R (AdjoinRoot (X ^ p - C c : R[X])) r) = 0 :=
  Derivation.map_algebraMap _ r

/-- **Property (P3), uniqueness.** Each `R`-linear derivation `G` of `R[η]` is `G(η) ∂`. -/
theorem eq_smul_rootDerivation
    (G : Derivation R (AdjoinRoot (X ^ p - C c : R[X])) (AdjoinRoot (X ^ p - C c : R[X]))) :
    G = G (AdjoinRoot.root _) • rootDerivation p c :=
  derivation_eq_smul _ _ G

/-- **Property (P3), uniqueness.** An `R`-linear derivation of `R[η]` is fixed by its value at `η`. -/
theorem derivation_ext
    {G₁ G₂ : Derivation R (AdjoinRoot (X ^ p - C c : R[X])) (AdjoinRoot (X ^ p - C c : R[X]))}
    (h : G₁ (AdjoinRoot.root _) = G₂ (AdjoinRoot.root _)) : G₁ = G₂ := by
  rw [eq_smul_rootDerivation p c G₁, eq_smul_rootDerivation p c G₂, h]

variable [hp : Fact p.Prime]

omit [CharP R p] in
theorem monic_X_pow_sub_C' : (X ^ p - C c : R[X]).Monic :=
  monic_X_pow_sub_C c hp.out.ne_zero

theorem natDegree_X_pow_sub_C' : (X ^ p - C c : R[X]).natDegree = p := by
  have := CharP.nontrivial_of_char_ne_one (R := R) hp.out.ne_one
  exact natDegree_X_pow_sub_C

/-- Each element of `R[η]` is `q(η)` with `deg q < p`. -/
theorem exists_mk_eq (x : AdjoinRoot (X ^ p - C c : R[X])) :
    ∃ q : R[X], q.natDegree < p ∧ AdjoinRoot.mk _ q = x := by
  have hmon := monic_X_pow_sub_C' p c
  have hdeg := natDegree_X_pow_sub_C' (R := R) p c
  have hg1 : (X ^ p - C c : R[X]) ≠ 1 := by
    intro h
    rw [h, natDegree_one] at hdeg
    exact hp.out.ne_zero hdeg.symm
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
  refine ⟨q %ₘ (X ^ p - C c), hdeg ▸ natDegree_modByMonic_lt q hmon hg1, ?_⟩
  have := AdjoinRoot.mk_leftInverse hmon (AdjoinRoot.mk _ q)
  rwa [AdjoinRoot.modByMonicHom_mk] at this

/-- The expansion in powers of `η`: each element of `R[η]` is `∑_{i<p} rᵢ ηⁱ`. -/
theorem exists_eq_sum (x : AdjoinRoot (X ^ p - C c : R[X])) :
    ∃ f : ℕ → R, x = ∑ i ∈ Finset.range p,
      algebraMap R (AdjoinRoot (X ^ p - C c : R[X])) (f i) * AdjoinRoot.root _ ^ i := by
  obtain ⟨q, hq, rfl⟩ := exists_mk_eq p c x
  refine ⟨q.coeff, ?_⟩
  rw [← AdjoinRoot.aeval_eq, aeval_eq_sum_range' hq]
  simp only [Algebra.smul_def]

/-- **Property (P4).** The kernel of `∂` is `R`. -/
theorem rootDerivation_eq_zero_iff {x : AdjoinRoot (X ^ p - C c : R[X])} :
    rootDerivation p c x = 0 ↔ x ∈ Set.range (algebraMap R (AdjoinRoot (X ^ p - C c : R[X]))) := by
  refine ⟨fun hx => ?_, fun ⟨r, hr⟩ => hr ▸ rootDerivation_algebraMap p c r⟩
  obtain ⟨q, hq, rfl⟩ := exists_mk_eq p c x
  rw [rootDerivation_mk, AdjoinRoot.mk_eq_zero] at hx
  have hq' : derivative q = 0 := by
    by_contra h0
    refine (monic_X_pow_sub_C' p c).not_dvd_of_natDegree_lt h0 ?_ hx
    rw [natDegree_X_pow_sub_C' p c]
    exact lt_of_le_of_lt ((natDegree_derivative_le q).trans (Nat.sub_le _ _)) hq
  have hcoeff : ∀ n, q.coeff (n + 1) = 0 := by
    intro n
    by_cases hn : n + 1 < p
    · have h := congrArg (fun r => coeff r n) hq'
      simp only [coeff_derivative, coeff_zero] at h
      obtain ⟨m, hm⟩ := exists_natCast_mul_eq_one (L := R) (Nat.succ_pos n) hn
      push_cast at hm
      linear_combination (m : R) * h - q.coeff (n + 1) * hm
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hC : q = C (q.coeff 0) := by
    ext n
    rcases n with _ | n
    · simp
    · rw [hcoeff, coeff_C]
      simp
  refine ⟨q.coeff 0, ?_⟩
  rw [hC, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]
  simp

end Derivation

/-! ### The fact (F2) and Theorem 14.30.4, part 2 -/

section Stable

variable {F L : Type*} [CommRing F] [CommRing L] [Algebra F L] {p : ℕ} [hp : Fact p.Prime]
  [CharP F p] (D : Derivation F L L) {η : L} (B : Subring L)

/-- The derivative of `∑_{i ≤ n} fᵢ ηⁱ` is `∑_{i < n} (i + 1) f_{i+1} ηⁱ` if `D(η) = 1`. -/
theorem derivation_sum (hη : D η = 1) (f : ℕ → F) (n : ℕ) :
    D (∑ i ∈ Finset.range (n + 1), algebraMap F L (f i) * η ^ i) =
      ∑ i ∈ Finset.range n, algebraMap F L (((i + 1 : ℕ) : F) * f (i + 1)) * η ^ i := by
  rw [map_sum, Finset.sum_range_succ']
  simp only [pow_zero, mul_one, Derivation.map_algebraMap, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_algebraMap, hη, map_mul,
    map_natCast]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, mul_one]
  ring

/-- **The fact (F2), the coefficients.** Let `D` be a derivation of `L` over `F` with `D(η) = 1`, and let `B` be a subring of `L` with `η ∈ B` and `D(B) ⊆ B`. If `n ≤ p` and `∑_{i<n} fᵢ ηⁱ ∈ B` with `fᵢ ∈ F`, then each `fᵢ` lies in `B`. -/
theorem algebraMap_mem_of_sum_mem (hη : D η = 1) (hηB : η ∈ B) (hB : ∀ b ∈ B, D b ∈ B) :
    ∀ n ≤ p, ∀ f : ℕ → F, (∑ i ∈ Finset.range n, algebraMap F L (f i) * η ^ i) ∈ B →
      ∀ i < n, algebraMap F L (f i) ∈ B := by
  intro n
  induction n with
  | zero => intro _ _ _ i hi; omega
  | succ n ih =>
    intro hn f hf
    have hD := hB _ hf
    rw [derivation_sum D hη] at hD
    have h1 : ∀ i < n, algebraMap F L (f (i + 1)) ∈ B := by
      intro i hi
      have h := ih (by omega) (fun i => ((i + 1 : ℕ) : F) * f (i + 1)) hD i hi
      obtain ⟨m, hm⟩ := exists_natCast_mul_eq_one (L := F) (p := p) (n := i + 1) (by omega)
        (by omega)
      rw [map_mul, map_natCast] at h
      have hm' : (m : L) * ((i + 1 : ℕ) : L) = 1 := by
        rw [← map_natCast (algebraMap F L), ← map_natCast (algebraMap F L) (i + 1), ← map_mul,
          hm, map_one]
      have : algebraMap F L (f (i + 1)) =
          (m : L) * (((i + 1 : ℕ) : L) * algebraMap F L (f (i + 1))) := by
        rw [← mul_assoc, hm', one_mul]
      rw [this]
      exact B.mul_mem (natCast_mem B m) h
    have h0 : algebraMap F L (f 0) ∈ B := by
      rw [Finset.sum_range_succ'] at hf
      simp only [pow_zero, mul_one] at hf
      have hrest : (∑ i ∈ Finset.range n, algebraMap F L (f (i + 1)) * η ^ (i + 1)) ∈ B :=
        B.sum_mem fun i hi => B.mul_mem (h1 i (Finset.mem_range.mp hi)) (B.pow_mem hηB _)
      have := B.sub_mem hf hrest
      rwa [add_sub_cancel_left] at this
    intro i hi
    rcases i with _ | i
    · exact h0
    · exact h1 i (by omega)

omit [Fact p.Prime] [CharP F p] in
/-- **Theorem 14.30.4, part 2, the direction "only if".** Let `D` be a derivation of `L` over `F` with `D(η) = 1`. For each subset `S` of the image of `F`, the ring `S[η]` generated by `S` and `η` is stable under `D`. -/
theorem derivation_mem_closure (hη : D η = 1) {S : Set L} (hS : S ⊆ Set.range (algebraMap F L))
    {x : L} (hx : x ∈ Subring.closure (insert η S)) : D x ∈ Subring.closure (insert η S) := by
  induction hx using Subring.closure_induction with
  | mem y hy =>
    rcases hy with rfl | hy
    · rw [hη]; exact Subring.one_mem _
    · obtain ⟨r, rfl⟩ := hS hy
      rw [Derivation.map_algebraMap]; exact Subring.zero_mem _
  | zero => rw [map_zero]; exact Subring.zero_mem _
  | one => rw [Derivation.map_one_eq_zero]; exact Subring.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Subring.add_mem _ hy hz
  | neg y _ hy => rw [map_neg]; exact Subring.neg_mem _ hy
  | mul y z hy' hz' hy hz =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Subring.add_mem _ (Subring.mul_mem _ hy' hz)
      (Subring.mul_mem _ hz' hy)

/-- **The fact (F2).** Let `D` be a derivation of `L` over `F` with `D(η) = 1`, and assume that each element of `L` is `∑_{i<p} fᵢ ηⁱ` with `fᵢ ∈ F`. If `B` is a subring of `L` with `η ∈ B` and `D(B) ⊆ B`, then `B = (B ∩ F)[η]`. -/
theorem eq_closure_of_derivation_mem (hη : D η = 1)
    (hspan : ∀ x : L, ∃ f : ℕ → F, x = ∑ i ∈ Finset.range p, algebraMap F L (f i) * η ^ i)
    (hηB : η ∈ B) (hB : ∀ b ∈ B, D b ∈ B) :
    B = Subring.closure (insert η ((B : Set L) ∩ Set.range (algebraMap F L))) := by
  refine le_antisymm (fun b hb => ?_) ?_
  · obtain ⟨f, rfl⟩ := hspan b
    refine Subring.sum_mem _ fun i hi => Subring.mul_mem _ (Subring.subset_closure
      (Set.mem_insert_of_mem _ ⟨?_, f i, rfl⟩)) (Subring.pow_mem _ (Subring.subset_closure
        (Set.mem_insert _ _)) _)
    exact algebraMap_mem_of_sum_mem D B hη hηB hB p le_rfl f hb i (Finset.mem_range.mp hi)
  · rw [Subring.closure_le]
    rintro x (rfl | ⟨hx, _⟩)
    · exact hηB
    · exact hx

/-- **Theorem 14.30.4, part 2, in the form with `B ∩ F`.** In the setting of `eq_closure_of_derivation_mem`, `D(B) ⊆ B` if and only if `B = (B ∩ F)[η]`. -/
theorem derivation_mem_iff (hη : D η = 1)
    (hspan : ∀ x : L, ∃ f : ℕ → F, x = ∑ i ∈ Finset.range p, algebraMap F L (f i) * η ^ i)
    (hηB : η ∈ B) :
    (∀ b ∈ B, D b ∈ B) ↔
      B = Subring.closure (insert η ((B : Set L) ∩ Set.range (algebraMap F L))) := by
  refine ⟨eq_closure_of_derivation_mem D B hη hspan hηB, fun h b hb => ?_⟩
  rw [h] at hb ⊢
  exact derivation_mem_closure D hη Set.inter_subset_right hb

/-- **Theorem 14.30.4, part 2.** Let `D` be a derivation of `L` over `F` with `D(η) = 1`, and assume that each element of `L` is `∑_{i<p} fᵢ ηⁱ` with `fᵢ ∈ F`. Let `B` be a subring of `L` with `η ∈ B`, and let `R₀ = B ∩ F`. Then `B = R₀[η]` if and only if `D(B) ⊆ B`. -/
theorem derivation_mem_iff_eq_closure (hη : D η = 1)
    (hspan : ∀ x : L, ∃ f : ℕ → F, x = ∑ i ∈ Finset.range p, algebraMap F L (f i) * η ^ i)
    (hηB : η ∈ B) (R₀ : Subring F) (hR₀ : B.comap (algebraMap F L) = R₀) :
    (∀ b ∈ B, D b ∈ B) ↔ B = Subring.closure (insert η (R₀.map (algebraMap F L) : Set L)) := by
  have hset : (R₀.map (algebraMap F L) : Set L) = (B : Set L) ∩ Set.range (algebraMap F L) := by
    rw [Subring.coe_map, ← hR₀, Subring.coe_comap, Set.image_preimage_eq_inter_range]
  rw [hset]
  exact derivation_mem_iff D B hη hspan hηB

variable {R : Type u} [CommRing R] [CharP R p] (c : R)

/-- **Theorem 14.30.4, part 2, for `R[η]` and `∂`.** Let `B` be a subring of `R[η] = R[X]/(X^p - c)` with `η ∈ B`. Then `∂(B) ⊆ B` if and only if `B = (B ∩ R)[η]`. -/
theorem rootDerivation_mem_iff (B : Subring (AdjoinRoot (X ^ p - C c : R[X])))
    (hηB : AdjoinRoot.root _ ∈ B) :
    (∀ b ∈ B, rootDerivation p c b ∈ B) ↔
      B = Subring.closure (insert (AdjoinRoot.root _)
        ((B : Set (AdjoinRoot (X ^ p - C c : R[X]))) ∩
          Set.range (algebraMap R (AdjoinRoot (X ^ p - C c : R[X]))))) :=
  derivation_mem_iff (rootDerivation p c) B (rootDerivation_root p c) (exists_eq_sum p c) hηB

omit [CharP F p] in
/-- **Theorem 14.30.5, the step `x ∉ Fᵖ`.** Let `L` be a reduced ring of characteristic `p` over `F`, and let `y ∈ L` not lie in the image of `F`. Then `(y - a)ᵖ` is not the `p`-th power of an element of `F`, for each `a ∈ F`. -/
theorem sub_pow_ne_pow [IsReduced L] [CharP L p] {y : L} (hy : y ∉ Set.range (algebraMap F L))
    (a f : F) : (y - algebraMap F L a) ^ p ≠ algebraMap F L f ^ p := by
  intro h
  have h' : y - algebraMap F L a = algebraMap F L f := frobenius_inj L p h
  exact hy ⟨a + f, by rw [map_add]; linear_combination -h'⟩

end Stable

/-! ### Theorem 14.30.4, parts 1, 3 and 4: the regularity of `R₀[η]` -/

section Regular

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

omit [IsNoetherianRing R] in
/-- Let `R` be a local ring, let `x ∈ 𝔪`, let `m ≥ 2`, and let `S = R[z]/(z^m - x)` be a noetherian local ring. Then `z ∉ 𝔫²`, by Nakayama's lemma. -/
theorem root_notMem_maximalIdeal_sq {x : R} (hx : x ∈ maximalIdeal R) {m : ℕ} (hm : 2 ≤ m)
    [IsLocalRing (AdjoinRoot (X ^ m - C x : R[X]))]
    [IsNoetherianRing (AdjoinRoot (X ^ m - C x : R[X]))] :
    AdjoinRoot.root (X ^ m - C x : R[X]) ∉ maximalIdeal (AdjoinRoot (X ^ m - C x : R[X])) ^ 2 := by
  have hm0 : m ≠ 0 := by omega
  set S := AdjoinRoot (X ^ m - C x : R[X])
  set z := AdjoinRoot.root (X ^ m - C x : R[X])
  have hz0 := T0ExceptionalPrimes.root_notMem_map_maximalIdeal hx hm
  have hmax := Singularity.Algebra.maximalIdeal_adjoinRoot_X_pow_sub_C hx hm0 (R := R)
  have hzm : z ∈ maximalIdeal S := by
    rw [hmax]; exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self z)
  intro hz2
  have hle : maximalIdeal S ≤ (maximalIdeal R).map (algebraMap R S) := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (maximalIdeal S).fg_of_isNoetherianRing
      (le_of_eq (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).symm) ?_
    have hzsq : z ∈ maximalIdeal S • maximalIdeal S := by
      rw [smul_eq_mul, ← sq]; exact hz2
    conv_lhs => rw [hmax]
    exact sup_le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr hzsq) _
  exact hz0 (hle hzm)

/-- **Theorem 14.30.4, part 4, the regularity of `R`, in the form `T^m = x`.** Let `R` be a noetherian local ring, let `x ∈ 𝔪` and let `m ≥ 2`. If `R[T]/(T^m - x)` is a regular local ring, then `R` is a regular local ring. -/
theorem isRegularLocalRing_of_isRegularLocalRing_adjoinRoot_X_pow_sub_C {x : R}
    (hx : x ∈ maximalIdeal R) {m : ℕ} (hm : 2 ≤ m)
    [IsRegularLocalRing (AdjoinRoot (X ^ m - C x : R[X]))] : IsRegularLocalRing R := by
  have hm0 : m ≠ 0 := by omega
  set S := AdjoinRoot (X ^ m - C x : R[X])
  set z := AdjoinRoot.root (X ^ m - C x : R[X])
  have hz0 := T0ExceptionalPrimes.root_notMem_map_maximalIdeal hx hm
  have hmax := Singularity.Algebra.maximalIdeal_adjoinRoot_X_pow_sub_C hx hm0 (R := R)
  have hzm : z ∈ maximalIdeal S := by
    rw [hmax]; exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self z)
  have hz2 := root_notMem_maximalIdeal_sq hx hm (R := R)
  have hQ := (Singularity.Algebra.quotient_span_singleton hzm hz2).1
  have hRQ : IsRegularLocalRing (R ⧸ Ideal.span {x}) :=
    IsRegularLocalRing.of_ringEquiv (T0ExceptionalPrimes.quotientRootEquiv x hm0)
  have hdom : IsDomain S := Singularity.Algebra.isDomain_of_isRegularLocalRing S
  have hinj : Function.Injective (algebraMap R S) :=
    AdjoinRoot.of.injective_of_monic_of_degree_pos (monic_X_pow_sub_C x hm0) (by
      rw [degree_X_pow_sub_C (by omega)]
      exact_mod_cast (by omega : 0 < m))
  have hxS : algebraMap R S x ≠ 0 := by
    rw [← Singularity.Algebra.root_pow_eq_algebraMap]
    exact pow_ne_zero _ (fun h => hz0 (h ▸ Ideal.zero_mem _))
  have hRdom : IsDomain R := hinj.isDomain (algebraMap R S)
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hxS (map_zero _)
  exact (Singularity.Algebra.of_quotient_span_singleton hx
    (mem_nonZeroDivisors_of_ne_zero hx0) hRQ).1

variable {p : ℕ} [hp : Fact p.Prime] [CharP R p]

omit [IsNoetherianRing R] in
/-- **Theorem 14.30.4, part 1, the residue of `η`.** Let `R` be a local ring of characteristic `p` and let `b̄ = āᵖ` in the residue field. Then `η - a` lies in the maximal ideal of `R[η] = R[X]/(X^p - b)`. So the residue of `η` is `ā`. -/
theorem root_sub_mem_maximalIdeal {b a : R} (hba : residue R b = residue R a ^ p)
    [IsLocalRing (AdjoinRoot (X ^ p - C b : R[X]))] :
    AdjoinRoot.root (X ^ p - C b : R[X]) - algebraMap R _ a ∈
      maximalIdeal (AdjoinRoot (X ^ p - C b : R[X])) := by
  rw [T0ExceptionalPrimes.maximalIdeal_adjoinRoot_of_residue_eq_pow hba]
  exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)

/-- **Theorem 14.30.4, part 4, the regularity of `R₀`.** Let `R` be a noetherian local ring of characteristic `p` and let `b̄ = āᵖ` in the residue field. If `R[η] = R[X]/(X^p - b)` is a regular local ring, then `R` is a regular local ring. -/
theorem isRegularLocalRing_of_isRegularLocalRing_adjoinRoot {b a : R}
    (hba : residue R b = residue R a ^ p) [IsRegularLocalRing (AdjoinRoot (X ^ p - C b : R[X]))] :
    IsRegularLocalRing R := by
  have : IsRegularLocalRing (AdjoinRoot (X ^ p - C (b - a ^ p) : R[X])) :=
    IsRegularLocalRing.of_ringEquiv (T0ExceptionalPrimes.shiftEquiv (p := p) b a).toRingEquiv
  exact isRegularLocalRing_of_isRegularLocalRing_adjoinRoot_X_pow_sub_C
    (T0ExceptionalPrimes.sub_pow_mem_maximalIdeal hba) hp.out.two_le

/-- **Theorem 14.30.4, parts 3 and 4.** Let `R₀` be a noetherian local ring of characteristic `p` and let `c̄ = āᵖ` in the residue field. Then `R₀[η] = R₀[X]/(X^p - c)` is a regular local ring if and only if `R₀` is a regular local ring and `c - aᵖ ∉ 𝔪₀²`. -/
theorem isRegularLocalRing_adjoinRoot_iff_and {c a : R} (hca : residue R c = residue R a ^ p) :
    IsRegularLocalRing (AdjoinRoot (X ^ p - C c : R[X])) ↔
      IsRegularLocalRing R ∧ c - a ^ p ∉ maximalIdeal R ^ 2 := by
  constructor
  · intro h
    have hR := isRegularLocalRing_of_isRegularLocalRing_adjoinRoot hca
    exact ⟨hR, (T0ExceptionalPrimes.isRegularLocalRing_adjoinRoot_iff hca).1 h⟩
  · rintro ⟨hR, h2⟩
    exact (T0ExceptionalPrimes.isRegularLocalRing_adjoinRoot_iff hca).2 h2

end Regular

end Singularity.T0DependentMove
