/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.ExcellentPermanence
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# The dimension formula, catenary rings and regular rings

This file proves the formal part of Volume 1, Theorem 5.2.5 of the handbook. The theorem says that a Cohen-Macaulay ring is universally catenary, and that a regular ring is universally catenary.

The proof in [Mat, Section 17] has two parts. The first part is local and uses the theory of regular sequences. It shows that a Cohen-Macaulay local ring `S` satisfies the dimension formula `ht P + dim S/P = dim S` for each prime `P`, and that a regular local ring is Cohen-Macaulay. The second part is formal. This file proves the second part. The first part is a hypothesis here.

Let `A` be a Noetherian ring such that each local ring `A_q` at a prime `q` satisfies the dimension formula. Let `p ⋖ q` be primes of `A` such that no prime is strictly between them. In `A_q`, the prime `P = p A_q` has `dim A_q/P = 1`. The dimension formula then gives `ht q = ht p + 1`. So along a maximal chain of primes the height goes up by `1` at each step. The length of a maximal chain from `p` to `q` is thus `ht q - ht p`, and `A` is catenary.

A quotient of a catenary ring is catenary. A finitely generated `A`-algebra is a quotient of a polynomial ring `A[X_1, ..., X_n]`. So `A` is universally catenary if each polynomial ring `A[X_1, ..., X_n]` is catenary. Mathlib proves that a polynomial ring in finitely many variables over a regular ring is regular. Each local ring of a regular ring is a regular local ring. So if each regular local ring satisfies the dimension formula, then each regular ring is universally catenary.

## Main results

* `Singularity.Algebra.LTSeries.height_last_of_covBy`: if a function `h` goes up by `1` along each covering relation, then `h` goes up by the length along a maximal chain.
* `Singularity.Algebra.isCatenary_of_height_covBy`: a ring in which each prime has finite height, and in which `ht q = ht p + 1` when `q` covers `p`, is catenary.
* `Singularity.Algebra.HasHeightDimFormula`: the dimension formula `ht P + dim S/P = dim S` for all primes `P` of `S`.
* `Singularity.Algebra.height_eq_height_add_one_of_covBy`: if `q` covers `p` and `A_q` satisfies the dimension formula, then `ht q = ht p + 1`.
* `Singularity.Algebra.isCatenary_of_hasHeightDimFormula`: a Noetherian ring whose local rings satisfy the dimension formula is catenary.
* `Singularity.Algebra.IsCatenary.of_surjective`, `Singularity.Algebra.IsCatenary.quotient`: a quotient of a catenary ring is catenary.
* `Singularity.Algebra.isUniversallyCatenary_iff_forall_mvPolynomial`: a ring `A` is universally catenary if and only if each polynomial ring `A[X_1, ..., X_n]` is catenary.
* `Singularity.Algebra.IsRegularRing.isCatenary_of_hasHeightDimFormula`, `Singularity.Algebra.IsRegularRing.isUniversallyCatenary_of_hasHeightDimFormula`: if each regular local ring satisfies the dimension formula, then each regular ring is catenary and universally catenary.

## What is not proved

The local part of Theorem 5.2.5 is not proved. This is the statement that a Cohen-Macaulay local ring satisfies the dimension formula, and that a regular local ring is Cohen-Macaulay. Mathlib has no definition of a Cohen-Macaulay ring. The file `Singularity/Algebra/RegularSequenceLength.lean` shows that two maximal regular sequences have the same length, and that `depth M ≤ dim R/p` for each associated prime `p`. The behaviour of depth under localization is not in Lean yet. So the theorems about regular rings in this file take the dimension formula for regular local rings as a hypothesis. When the local part is proved, the hypothesis can be removed.

## References

* [Mat] H. Matsumura, Commutative Ring Theory, Section 17 and Section 31.
-/

universe u

open IsLocalRing

namespace Singularity.Algebra

/-! ### Heights along maximal chains -/

/-- Let `h` be a function on a preorder that goes up by `1` along each covering relation. Then along a chain whose steps are covering relations, `h` goes up by the length of the chain. -/
theorem LTSeries.height_last_of_covBy {α : Type*} [Preorder α] (h : α → ℕ∞)
    (hh : ∀ a b : α, a ⋖ b → h b = h a + 1) (s : LTSeries α)
    (hs : ∀ i : Fin s.length, s.toFun i.castSucc ⋖ s.toFun i.succ) :
    h s.last = h s.head + s.length := by
  have key : ∀ n : ℕ, ∀ hn : n < s.length + 1, h (s.toFun ⟨n, hn⟩) = h s.head + n := by
    intro n
    induction n with
    | zero =>
      intro hn
      rw [show (⟨0, hn⟩ : Fin (s.length + 1)) = 0 from Fin.ext (by simp)]
      simp [RelSeries.head]
    | succ n ih =>
      intro hn
      have hn' : n < s.length := by omega
      have hc := hh _ _ (hs ⟨n, hn'⟩)
      have e1 : (⟨n, hn'⟩ : Fin s.length).succ = ⟨n + 1, hn⟩ := rfl
      have e2 : (⟨n, hn'⟩ : Fin s.length).castSucc = ⟨n, by omega⟩ := rfl
      rw [e1, e2] at hc
      rw [hc, ih (by omega)]
      push_cast
      rw [add_assoc]
  exact key s.length (Nat.lt_succ_self _)

/-- Let `A` be a ring in which each prime has finite height. Assume that `ht q = ht p + 1` when the prime `q` covers the prime `p`. Then `A` is catenary. The length of a maximal chain of primes from `p` to `q` is `ht q - ht p`. -/
theorem isCatenary_of_height_covBy {A : Type u} [CommRing A]
    (hfin : ∀ p : PrimeSpectrum A, p.asIdeal.height ≠ ⊤)
    (hcov : ∀ p q : PrimeSpectrum A, p ⋖ q → q.asIdeal.height = p.asIdeal.height + 1) :
    IsCatenary A := by
  intro s t hs ht hh hl
  have e1 := LTSeries.height_last_of_covBy (fun p : PrimeSpectrum A => p.asIdeal.height) hcov s hs
  have e2 := LTSeries.height_last_of_covBy (fun p : PrimeSpectrum A => p.asIdeal.height) hcov t ht
  beta_reduce at e1 e2
  rw [hh, hl, e2] at e1
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (hfin t.head)
  rw [← hn] at e1
  have e3 : n + t.length = n + s.length := by exact_mod_cast e1
  omega

/-! ### The dimension formula -/

/-- A ring `S` satisfies the dimension formula if `ht P + dim S/P = dim S` for each prime `P` of `S`. A Cohen-Macaulay local ring satisfies the dimension formula [Mat, Theorem 17.4]. -/
def HasHeightDimFormula (S : Type*) [CommRing S] : Prop :=
  ∀ P : Ideal S, P.IsPrime → (P.height : WithBot ℕ∞) + ringKrullDim (S ⧸ P) = ringKrullDim S

/-- Let `f : A → B` be a surjective homomorphism. Then the map `Spec B → Spec A` is strictly monotone. -/
theorem strictMono_comap_of_surjective {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Surjective f) : StrictMono (PrimeSpectrum.comap f) := by
  have hle : ∀ X Y : PrimeSpectrum B, PrimeSpectrum.comap f X ≤ PrimeSpectrum.comap f Y ↔ X ≤ Y :=
    fun X Y => Ideal.comap_le_comap_iff_of_surjective f hf X.asIdeal Y.asIdeal
  exact fun X Y hXY =>
    lt_of_le_not_ge ((hle X Y).mpr hXY.le) fun h' => hXY.not_ge ((hle Y X).mp h')

/-- Let `A` be a Noetherian ring and let `q` cover `p` in `Spec A`. If the local ring `A_q` satisfies the dimension formula, then `ht q = ht p + 1`. In `A_q` the prime `P = p A_q` has `dim A_q/P ≤ 1`, because a chain of length `2` above `P` gives a prime of `A` strictly between `p` and `q`. -/
theorem height_eq_height_add_one_of_covBy {A : Type u} [CommRing A] [IsNoetherianRing A]
    {p q : PrimeSpectrum A} (hpq : p ⋖ q)
    (hf : HasHeightDimFormula (Localization.AtPrime q.asIdeal)) :
    q.asIdeal.height = p.asIdeal.height + 1 := by
  let S := Localization.AtPrime q.asIdeal
  have hpq' : p.asIdeal ≤ q.asIdeal := (PrimeSpectrum.asIdeal_le_asIdeal p q).mpr hpq.le
  have hdisj : Disjoint (q.asIdeal.primeCompl : Set A) p.asIdeal := by
    rw [Set.disjoint_left]
    intro a ha hap
    exact ha (hpq' hap)
  let P : Ideal S := p.asIdeal.map (algebraMap A S)
  have hP : P.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint q.asIdeal.primeCompl S p.asIdeal p.2 hdisj
  have hPh : P.height = p.asIdeal.height :=
    IsLocalization.height_map_of_disjoint q.asIdeal.primeCompl p.asIdeal hdisj
  have hS : ringKrullDim S = q.asIdeal.height :=
    IsLocalization.AtPrime.ringKrullDim_eq_height q.asIdeal S
  have hd : ringKrullDim (S ⧸ P) ≤ 1 := by
    rw [ringKrullDim, Order.krullDim_le_one_iff]
    intro x
    by_contra hx
    rw [not_or, not_isMin_iff, not_isMax_iff] at hx
    obtain ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ := hx
    let F : PrimeSpectrum (S ⧸ P) → PrimeSpectrum A := fun w =>
      PrimeSpectrum.comap (algebraMap A S) (PrimeSpectrum.comap (Ideal.Quotient.mk P) w)
    have hF : StrictMono F :=
      (strictMono_comap_of_isLocalization (C := S) q.asIdeal.primeCompl).comp
        (strictMono_comap_of_surjective _ Ideal.Quotient.mk_surjective)
    have h1 : p ≤ F y := by
      rw [← PrimeSpectrum.asIdeal_le_asIdeal]
      intro a ha
      show (Ideal.Quotient.mk P) (algebraMap A S a) ∈ y.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)]
      exact zero_mem _
    have h2 : F z ≤ q := by
      rw [← PrimeSpectrum.asIdeal_le_asIdeal]
      intro a ha
      by_contra haq
      have hu : IsUnit ((Ideal.Quotient.mk P) (algebraMap A S a)) :=
        (IsLocalization.map_units S (⟨a, haq⟩ : q.asIdeal.primeCompl)).map _
      exact z.2.ne_top (Ideal.eq_top_of_isUnit_mem _ ha hu)
    exact hpq.2 (lt_of_le_of_lt h1 (hF hy)) (lt_of_lt_of_le (hF hz) h2)
  have hle := (hf P hP).symm.le
  rw [hS, hPh] at hle
  have hup' : (q.asIdeal.height : WithBot ℕ∞) ≤ ((p.asIdeal.height + 1 : ℕ∞) : WithBot ℕ∞) := by
    calc (q.asIdeal.height : WithBot ℕ∞) ≤ (p.asIdeal.height : WithBot ℕ∞) + ringKrullDim (S ⧸ P) :=
          hle
      _ ≤ (p.asIdeal.height : WithBot ℕ∞) + 1 := by gcongr
      _ = ((p.asIdeal.height + 1 : ℕ∞) : WithBot ℕ∞) := by push_cast; rfl
  have hup : q.asIdeal.height ≤ p.asIdeal.height + 1 := WithBot.coe_le_coe.mp hup'
  have hlow : p.asIdeal.height + 1 ≤ q.asIdeal.height :=
    Ideal.height_add_one_le_of_lt_of_isPrime ((PrimeSpectrum.asIdeal_lt_asIdeal p q).mpr hpq.lt)
  exact le_antisymm hup hlow

/-- Let `A` be a Noetherian ring such that each local ring `A_q` at a prime `q` satisfies the dimension formula. Then `A` is catenary. This is the formal part of the proof that a Cohen-Macaulay ring is catenary [Mat, Theorem 17.9]. -/
theorem isCatenary_of_hasHeightDimFormula {A : Type u} [CommRing A] [IsNoetherianRing A]
    (h : ∀ q : PrimeSpectrum A, HasHeightDimFormula (Localization.AtPrime q.asIdeal)) :
    IsCatenary A :=
  isCatenary_of_height_covBy (fun _ => Ideal.height_ne_top_of_isPrime)
    fun _ q hpq => height_eq_height_add_one_of_covBy hpq (h q)

/-! ### Quotients and polynomial rings -/

/-- Let `A` be a catenary ring and let `f : A → B` be a surjective homomorphism. Then `B` is catenary. The primes of `B` are the primes of `A` that contain the kernel of `f`, so a maximal chain of primes of `B` gives a maximal chain of primes of `A` with the same length. -/
theorem IsCatenary.of_surjective {A B : Type u} [CommRing A] [CommRing B] (h : IsCatenary A)
    (f : A →+* B) (hf : Function.Surjective f) : IsCatenary B := by
  have hle : ∀ X Y : PrimeSpectrum B, PrimeSpectrum.comap f X ≤ PrimeSpectrum.comap f Y ↔ X ≤ Y :=
    fun X Y => Ideal.comap_le_comap_iff_of_surjective f hf X.asIdeal Y.asIdeal
  have hm := strictMono_comap_of_surjective f hf
  have hlt : ∀ X Y : PrimeSpectrum B, PrimeSpectrum.comap f X < PrimeSpectrum.comap f Y → X < Y :=
    fun X Y hXY => lt_of_le_not_ge ((hle X Y).mp hXY.le) fun h' => hXY.not_ge ((hle Y X).mpr h')
  have hcov : ∀ X Y : PrimeSpectrum B, X ⋖ Y →
      PrimeSpectrum.comap f X ⋖ PrimeSpectrum.comap f Y := by
    intro X Y hXY
    refine ⟨hm hXY.lt, fun r hXr hrY => ?_⟩
    have hr : r ∈ Set.range (PrimeSpectrum.comap f) := by
      rw [range_comap_of_surjective B f hf, PrimeSpectrum.mem_zeroLocus]
      intro a ha
      have hXr' : (PrimeSpectrum.comap f X).asIdeal ≤ r.asIdeal :=
        (PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr hXr.le
      apply hXr'
      show f a ∈ X.asIdeal
      rw [RingHom.mem_ker.mp ha]
      exact zero_mem _
    obtain ⟨R, rfl⟩ := hr
    exact hXY.2 (hlt _ _ hXr) (hlt _ _ hrY)
  intro s t hs ht hh hl
  exact h (s.map _ hm) (t.map _ hm) (fun i => hcov _ _ (hs i)) (fun i => hcov _ _ (ht i))
    (by simp [hh]) (by simp [hl])

/-- Let `A` be a catenary ring and let `I` be an ideal of `A`. Then `A ⧸ I` is catenary. -/
theorem IsCatenary.quotient {A : Type u} [CommRing A] (h : IsCatenary A) (I : Ideal A) :
    IsCatenary (A ⧸ I) :=
  h.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

/-- A ring `A` is universally catenary if and only if each polynomial ring `A[X_1, ..., X_n]` is catenary. A finitely generated `A`-algebra is a quotient of such a polynomial ring. -/
theorem isUniversallyCatenary_iff_forall_mvPolynomial {A : Type u} [CommRing A] :
    IsUniversallyCatenary A ↔ ∀ n : ℕ, IsCatenary (MvPolynomial (Fin n) A) := by
  refine ⟨fun h n => h _, fun h B _ _ hB => ?_⟩
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hB
  exact (h n).of_surjective f.toRingHom hf

/-! ### Regular rings -/

/-- Assume that each regular local ring in the universe `u` satisfies the dimension formula. Then each regular ring `A` in the universe `u` is catenary. Each local ring of `A` at a prime is a regular local ring. -/
theorem IsRegularRing.isCatenary_of_hasHeightDimFormula
    (H : ∀ (S : Type u) [CommRing S] [IsRegularLocalRing S], HasHeightDimFormula S)
    (A : Type u) [CommRing A] [IsRegularRing A] : IsCatenary A :=
  Singularity.Algebra.isCatenary_of_hasHeightDimFormula fun q =>
    H (Localization.AtPrime q.asIdeal)

/-- Assume that each regular local ring in the universe `u` satisfies the dimension formula. Then each regular ring `A` in the universe `u` is universally catenary (Theorem 5.2.5, the regular case). A polynomial ring in finitely many variables over `A` is regular, so it is catenary. -/
theorem IsRegularRing.isUniversallyCatenary_of_hasHeightDimFormula
    (H : ∀ (S : Type u) [CommRing S] [IsRegularLocalRing S], HasHeightDimFormula S)
    (A : Type u) [CommRing A] [IsRegularRing A] : IsUniversallyCatenary A :=
  isUniversallyCatenary_iff_forall_mvPolynomial.mpr fun n =>
    IsRegularRing.isCatenary_of_hasHeightDimFormula H (MvPolynomial (Fin n) A)

end Singularity.Algebra
