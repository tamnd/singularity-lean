/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.PBasis.Basic
import Singularity.Algebra.PBasisRing
import Mathlib.RingTheory.MvPowerSeries.Order

/-!
# Lifting along thickenings and the absolute Taylor map

This file proves Lemma 3.2.11 and Theorem 3.3.5(a), (c) and (d) of Volume 10 of the handbook. Let `p` be a prime and `K` a field of characteristic `p` with a finite `p`-basis `x : ι → K`, in the form `IsRingPBasis p x` of `Singularity/Algebra/PBasisRing.lean`. A finite `p`-basis `B` in the sense of Definition 3.2.1 is such a family (`IsPBasis.isRingPBasis`).

## Main results

* `Singularity.IsPBasis.isRingPBasis`: a finite `p`-basis of a field is a `p`-basis of the ring.
* `Singularity.IsRingPBasis.existsUnique_lift`: Lemma 3.2.11. Let `π : A → A'` be a surjective ring map of rings of characteristic `p` with `a ^ p = 0` for every `a` in its kernel. A ring map `φ₀ : K → A'` with prescribed lifts `β i` of the `φ₀ (x i)` lifts uniquely to a ring map `φ : K → A` with `φ (x i) = β i`. The book's case is `π = Ideal.Quotient.mk I`.
* `Singularity.orderIdeal σ K n`: the ideal of the power series of order at least `n`, which is `(T)^n`.
* `Singularity.IsRingPBasis.existsUnique_ringHom_mvPowerSeries`: Theorem 3.3.5(c). For every family `P i` of power series with constant terms `x i` there is a unique ring map `θ : K → K[[T]]` with constant term the identity and `θ (x i) = P i`.
* `Singularity.IsRingPBasis.ringHomEquiv`: the same statement as a bijection `θ ↦ (θ (x i))_i`.
* `Singularity.IsRingPBasis.taylor`: the absolute Taylor map `T_B : K → K[[X_b]]` of Definition 3.3.2, the case `P b = b + X_b`. It is characterized by `taylor_constantCoeff`, `taylor_coord` and `eq_taylor` (Theorem 3.3.5(a)).
* `Singularity.IsRingPBasis.coeff_single_taylor`: the coefficient of `X_b` in `T_B f` is `∂_b f` (Theorem 3.3.5(a)).
* `Singularity.map_eq_C_of_perfectRing`: a ring map `θ : D → D'[[T]]` with constant term `i : D → D'` agrees with `i` on the image of a perfect ring `k` (Theorem 3.3.5(d) for `D = D' = K`, and Lemma 20.3.7(b)).

## The proof

For Lemma 3.2.11, the Frobenius of `A` kills the kernel of `π`, so it factors as `F ∘ π` with a ring map `F : A' → A`, and `ψ = F ∘ φ₀` sends `a` to `y ^ p` for every lift `y` of `φ₀ a`. Write `f = ∑_c g_c ^ p x^c` uniquely and put `φ f = ∑_c ψ(g_c) β^c`. The key step is `φ (a ^ p x^e) = ψ(a) β^e` for every exponent `e`, also when some `e_l ≥ p`: with `e = p q + r` and `0 ≤ r_l < p`, we have `a ^ p x^e = (a x^q)^p x^r` and `ψ(x^q) = (β^q)^p`. Multiplicativity follows by expanding a product of two sums.

For Theorem 3.3.5(c), apply the lemma to the maps `K[[T]]/(T)^{n+2} → K[[T]]/(T)^{n+1}`, whose kernels have square zero. This gives unique compatible maps `θ_n : K → K[[T]]/(T)^{n+1}`. The coefficient of `T^d` in `θ f` is that of a lift of `θ_n f` for any `n ≥ |d|`. Two power series that agree modulo every `(T)^n` are equal.

## What is not here

The group law, Theorem 3.3.5(b), is proved in `Singularity/Flows/Taylor.lean` (`IsRingPBasis.taylor_comp` and `IsRingPBasis.coeff_taylor_coeff_taylor`). The Hasse derivatives `D_B^{(γ)}` of Definition 3.3.2 are the coefficients `coeff γ (taylor f)`; they are not given a separate name. Lemma 3.2.11 for a `p`-basis of any cardinality is `Singularity.IsPBasisSet.existsUnique_lift` in `Singularity/Monomialization/PBasis/RelativeFrobenius.lean`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Finset Singularity.Algebra

namespace Singularity

section Lift

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- A finite `p`-basis `B` of a field `K` (Definition 3.2.1) is a `p`-basis of the ring `K`: each element is a sum `∑_c g_c ^ p b^c` over `c ∈ {0, …, p - 1}^B`, with unique coefficients `g_c ^ p`. -/
theorem IsPBasis.isRingPBasis [DecidableEq K] {B : Finset K} (hB : IsPBasis (⊥ : Subfield K) p B) :
    IsRingPBasis p ((↑) : B → K) := by
  classical
  have hmem : ∀ a : K, a ^ p ∈ pSubring (⊥ : Subfield K) p := fun a =>
    Subring.subset_closure (Or.inr ⟨a, rfl⟩)
  refine ⟨fun f => ?_, fun g g' h c => ?_⟩
  · have hf : f ∈ Submodule.span (pSubring (⊥ : Subfield K) p)
        (Set.range (pMonomial (p := p) B)) := hB.2 trivial
    induction hf using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨α, rfl⟩ := hy
      exact taylorMonomial_mem_frobeniusAdjoin p _ _
    | zero => exact Subring.zero_mem _
    | add y z _ _ hy hz => exact Subring.add_mem _ hy hz
    | smul c y _ hy =>
      obtain ⟨a, ha⟩ := (SetLike.ext_iff.mp (pSubring_bot p (K := K)) (c : K)).mp c.2
      rw [Subring.smul_def, smul_eq_mul, ← ha, frobenius_def]
      exact pow_mul_mem_frobeniusAdjoin p a hy
  · have hli := Fintype.linearIndependent_iff.mp hB.1
      (fun c => ⟨g c ^ p - g' c ^ p, Subring.sub_mem _ (hmem _) (hmem _)⟩) ?_ c
    · exact sub_eq_zero.mp (congrArg Subtype.val hli)
    · rw [← sub_eq_zero, ← sum_sub_distrib] at h
      rw [← h]
      refine sum_congr rfl fun c _ => ?_
      rw [Subring.smul_def, smul_eq_mul, sub_mul]
      rfl

/-- A ring map sends a monomial `x^c` to the monomial `φ(x)^c`. -/
theorem map_taylorMonomial {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι] (φ : R →+* S)
    (x : ι → R) (c : ι → ℕ) : φ (taylorMonomial x c) = taylorMonomial (fun i => φ (x i)) c := by
  simp [taylorMonomial, map_prod, map_pow]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → K}

/-- **Lifting along thickenings** (Lemma 3.2.11). Let `x` be a finite `p`-basis of `K`, and let `π : A → A'` be a surjective ring map of rings of characteristic `p` such that `a ^ p = 0` for each `a` in the kernel of `π`. Let `φ₀ : K → A'` be a ring map and `β i ∈ A` a lift of `φ₀ (x i)` for each `i`. Then there is a unique ring map `φ : K → A` with `π ∘ φ = φ₀` and `φ (x i) = β i`. The book states the case `A' = A / I` and `π = Ideal.Quotient.mk I`. -/
theorem IsRingPBasis.existsUnique_lift {A A' : Type*} [CommRing A] [CommRing A'] [CharP A p]
    (hx : IsRingPBasis p x) (π : A →+* A') (hs : Function.Surjective π)
    (hπ : ∀ a ∈ RingHom.ker π, a ^ p = 0) (φ₀ : K →+* A') (β : ι → A)
    (hβ : ∀ i, π (β i) = φ₀ (x i)) :
    ∃! φ : K →+* A, π.comp φ = φ₀ ∧ ∀ i, φ (x i) = β i := by
  classical
  let F : A' →+* A := π.liftOfRightInverse (Function.surjInv hs)
    (Function.rightInverse_surjInv hs)
    ⟨frobenius A p, fun a ha => by rw [RingHom.mem_ker, frobenius_def]; exact hπ a ha⟩
  have hF : ∀ a, F (π a) = a ^ p := fun a => π.liftOfRightInverse_comp_apply _ _ _ a
  let ψ : K →+* A := F.comp φ₀
  have hψ : ∀ a y, π y = φ₀ a → ψ a = y ^ p := fun a y h => by
    simp only [ψ, RingHom.comp_apply, ← h, hF]
  have hπψ : ∀ a, π (ψ a) = φ₀ a ^ p := fun a => by
    obtain ⟨y, hy⟩ := hs (φ₀ a)
    rw [hψ a y hy, map_pow, hy]
  have hπβ : ∀ c, π (taylorMonomial β c) = φ₀ (taylorMonomial x c) := fun c => by
    rw [map_taylorMonomial, map_taylorMonomial]
    simp only [hβ]
  let g : K → (ι → Fin p) → K := fun f => (mem_frobeniusAdjoin.mp (hx.mem f)).choose
  have hg : ∀ f, f = ∑ c, g f c ^ p * taylorMonomial x fun l => (c l : ℕ) := fun f =>
    (mem_frobeniusAdjoin.mp (hx.mem f)).choose_spec
  let Φ : K → A := fun f => ∑ c, ψ (g f c) * taylorMonomial β fun l => (c l : ℕ)
  have hΦ : ∀ h : (ι → Fin p) → K,
      Φ (∑ c, h c ^ p * taylorMonomial x fun l => (c l : ℕ)) =
        ∑ c, ψ (h c) * taylorMonomial β fun l => (c l : ℕ) := fun h => by
    have e := hx.unique _ h (hg _).symm
    refine sum_congr rfl fun c _ => ?_
    rw [show g _ c = h c from (frobenius K p).injective (by simpa [frobenius_def] using e c)]
  have hadd : ∀ f f', Φ (f + f') = Φ f + Φ f' := fun f f' => by
    have e : f + f' = ∑ c, (g f c + g f' c) ^ p * taylorMonomial x fun l => (c l : ℕ) := by
      refine (congrArg₂ (· + ·) (hg f) (hg f')).trans ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl fun c _ => by rw [add_pow_char, add_mul]
    rw [e, hΦ]
    simp only [Φ, map_add, add_mul, sum_add_distrib]
  -- the key step: `φ (a ^ p x^e) = ψ(a) β^e` for every exponent `e`
  have hmono : ∀ (a : K) (e : ι → ℕ), Φ (a ^ p * taylorMonomial x e) =
      ψ a * taylorMonomial β e := fun a e => by
    let q : ι → ℕ := fun l => e l / p
    let r : ι → Fin p := fun l => ⟨e l % p, Nat.mod_lt _ hp.out.pos⟩
    have he : e = fun l => q l * p + (r l : ℕ) := funext fun l => (Nat.div_add_mod' (e l) p).symm
    have hsum : a ^ p * taylorMonomial x e = ∑ c, (if c = r then a * taylorMonomial x q else 0) ^ p *
        taylorMonomial x fun l => (c l : ℕ) := by
      rw [sum_eq_single r (fun c _ hc => by simp [hc, zero_pow hp.out.ne_zero])
        (fun h => absurd (mem_univ r) h)]
      simp only [↓reduceIte]
      rw [mul_pow, mul_assoc, taylorMonomial_pow_mul, ← he]
    have hq : ψ (taylorMonomial x q) = taylorMonomial β q ^ p :=
      hψ _ _ (hπβ q)
    rw [hsum, hΦ, sum_eq_single r (fun c _ hc => by simp [hc])
      (fun h => absurd (mem_univ r) h)]
    simp only [↓reduceIte]
    rw [map_mul, hq, mul_assoc, taylorMonomial_pow_mul, ← he]
  let Φ' : K →+ A := AddMonoidHom.mk' Φ hadd
  let φ : K →+* A :=
    { Φ' with
      map_one' := by
        have h1 := hmono 1 0
        change Φ 1 = 1
        simpa [taylorMonomial] using h1
      map_mul' := fun f f' => by
        have e : f * f' = ∑ cd : (ι → Fin p) × (ι → Fin p), (g f cd.1 * g f' cd.2) ^ p *
            taylorMonomial x ((fun l => (cd.1 l : ℕ)) + fun l => (cd.2 l : ℕ)) := by
          refine (congrArg₂ (· * ·) (hg f) (hg f')).trans ?_
          rw [sum_mul_sum, ← sum_product']
          refine sum_congr rfl fun cd _ => ?_
          rw [mul_pow, taylorMonomial_add]
          ring
        change Φ' (f * f') = Φ' f * Φ' f'
        rw [e, map_sum]
        simp only [Φ', AddMonoidHom.mk'_apply, hmono]
        change _ = (∑ c, ψ (g f c) * taylorMonomial β fun l => (c l : ℕ)) *
          ∑ c, ψ (g f' c) * taylorMonomial β fun l => (c l : ℕ)
        rw [sum_mul_sum, ← sum_product']
        refine sum_congr rfl fun cd _ => ?_
        rw [map_mul, taylorMonomial_add]
        ring }
  have hφ : ∀ f, φ f = Φ f := fun _ => rfl
  refine ⟨φ, ⟨RingHom.ext fun f => ?_, fun i => ?_⟩, fun φ' ⟨h1, h2⟩ => RingHom.ext fun f => ?_⟩
  · rw [RingHom.comp_apply, hφ]
    conv_rhs => rw [hg f]
    simp only [Φ, map_sum, map_mul, hπψ, hπβ, map_pow]
  · have h := hmono 1 (Pi.single i 1)
    rw [one_pow, one_mul, taylorMonomial_single, map_one, one_mul, taylorMonomial_single] at h
    rw [hφ, h]
  · rw [hφ, show φ' f = φ' (∑ c, g f c ^ p * taylorMonomial x fun l => (c l : ℕ)) from
      congrArg φ' (hg f)]
    simp only [Φ, map_sum, map_mul, map_pow, map_taylorMonomial, h2]
    refine sum_congr rfl fun c _ => ?_
    rw [hψ (g f c) (φ' (g f c)) (by rw [← RingHom.comp_apply, h1])]

end Lift

section OrderIdeal

open MvPowerSeries

variable (σ K : Type*) [CommRing K]

/-- The ideal of the power series of order at least `n`. For finitely many variables `T` it is the ideal `(T)^n`. -/
def orderIdeal (n : ℕ) : Ideal (MvPowerSeries σ K) where
  carrier := {f | (n : ℕ∞) ≤ f.order}
  add_mem' ha hb := le_trans (le_min ha hb) min_order_le_add
  zero_mem' := by simp
  smul_mem' c f hf := le_trans (le_add_left hf) le_order_mul

variable {σ K}

/-- Membership in `orderIdeal σ K n`. -/
theorem mem_orderIdeal {n : ℕ} {f : MvPowerSeries σ K} :
    f ∈ orderIdeal σ K n ↔ (n : ℕ∞) ≤ f.order :=
  Iff.rfl

/-- The ideals `orderIdeal σ K n` decrease. -/
theorem orderIdeal_anti {m n : ℕ} (h : m ≤ n) : orderIdeal σ K n ≤ orderIdeal σ K m :=
  fun _ hf => mem_orderIdeal.mpr (le_trans (Nat.cast_le.mpr h) (mem_orderIdeal.mp hf))

/-- A power series of order at least `1` has constant term zero. -/
theorem mem_orderIdeal_one {f : MvPowerSeries σ K} :
    f ∈ orderIdeal σ K 1 ↔ constantCoeff f = 0 := by
  rw [mem_orderIdeal, Nat.cast_one, one_le_order_iff_constCoeff_eq_zero]

/-- A power series that lies in every `orderIdeal σ K n` is zero. -/
theorem eq_zero_of_forall_mem_orderIdeal {f : MvPowerSeries σ K}
    (h : ∀ n, f ∈ orderIdeal σ K n) : f = 0 :=
  order_eq_top_iff.mp (ENat.eq_top_iff_forall_ge.mpr h)

/-- Two power series that agree modulo every `orderIdeal σ K (n + 1)` are equal. -/
theorem eq_of_forall_mk_orderIdeal {f f' : MvPowerSeries σ K}
    (h : ∀ n, Ideal.Quotient.mk (orderIdeal σ K (n + 1)) f =
      Ideal.Quotient.mk (orderIdeal σ K (n + 1)) f') : f = f' := by
  refine sub_eq_zero.mp (eq_zero_of_forall_mem_orderIdeal fun n => ?_)
  exact orderIdeal_anti (Nat.le_succ n) (Ideal.Quotient.eq.mp (h n))

/-- Two power series that agree modulo `orderIdeal σ K (m + 1)` have the same coefficients in degrees at most `m`. -/
theorem coeff_eq_of_mk_orderIdeal {m : ℕ} {f f' : MvPowerSeries σ K}
    (h : Ideal.Quotient.mk (orderIdeal σ K (m + 1)) f = Ideal.Quotient.mk (orderIdeal σ K (m + 1)) f')
    {d : σ →₀ ℕ} (hd : d.degree ≤ m) : coeff d f = coeff d f' := by
  rw [← sub_eq_zero, ← map_sub]
  refine coeff_of_lt_order (lt_of_lt_of_le ?_ (Ideal.Quotient.eq.mp h))
  exact_mod_cast Nat.lt_succ_of_le hd

/-- The `k`-th power of a power series of order at least `m` has order at least `k m`. -/
theorem pow_mem_orderIdeal {m : ℕ} {f : MvPowerSeries σ K} (hf : f ∈ orderIdeal σ K m) (k : ℕ) :
    f ^ k ∈ orderIdeal σ K (k * m) := by
  rw [mem_orderIdeal] at hf ⊢
  refine le_trans ?_ (le_order_pow k)
  rw [Nat.cast_mul, ← nsmul_eq_mul]
  exact nsmul_le_nsmul_right hf k

/-- The coefficient of `T_i` in a product: `(F G)_i = F_0 G_i + F_i G_0`. -/
theorem coeff_single_one_mul [DecidableEq σ] (i : σ) (F G : MvPowerSeries σ K) :
    coeff (Finsupp.single i 1) (F * G) =
      constantCoeff F * coeff (Finsupp.single i 1) G + coeff (Finsupp.single i 1) F * constantCoeff G := by
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.antidiagonal_succ]

private theorem factor_factor {R : Type*} [CommRing R] {I J L : Ideal R} (h : I ≤ J) (h' : J ≤ L)
    (y : R ⧸ I) : Ideal.Quotient.factor h' (Ideal.Quotient.factor h y) =
      Ideal.Quotient.factor (h.trans h') y := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  simp only [Ideal.Quotient.factor_mk]

end OrderIdeal

section Taylor

open MvPowerSeries

variable {σ K : Type*} [Field K]

/-- The ring `K[[T]]/(T)^{n+1}` has characteristic `p` if `K` has. -/
theorem charP_quotient_orderIdeal (p : ℕ) [CharP K p] (n : ℕ) :
    CharP (MvPowerSeries σ K ⧸ orderIdeal σ K (n + 1)) p := by
  have hne : orderIdeal σ K (n + 1) ≠ ⊤ := fun h => by
    have h1 := mem_orderIdeal.mp ((Ideal.eq_top_iff_one _).mp h)
    have h2 : (1 : MvPowerSeries σ K).order ≤ (0 : σ →₀ ℕ).degree := order_le (by simp)
    have := h1.trans h2
    simp at this
  have := Ideal.Quotient.nontrivial_iff.mpr hne
  exact charP_of_injective_ringHom ((Ideal.Quotient.mk _).comp C).injective p

variable {p : ℕ} [hp : Fact p.Prime] [CharP K p] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {x : ι → K}

/-- The finite levels of Theorem 3.3.5(c): for each `n` there is a unique ring map `θ_n : K → K[[T]]/(T)^{n+1}` that lifts the identity of `K = K[[T]]/(T)` and sends `x i` to the class of `P i`. -/
private theorem existsUnique_level (hx : IsRingPBasis p x) (P : ι → MvPowerSeries σ K)
    (hP : ∀ i, constantCoeff (P i) = x i) (n : ℕ) :
    ∃! φ : K →+* MvPowerSeries σ K ⧸ orderIdeal σ K (n + 1),
      (Ideal.Quotient.factor (orderIdeal_anti (Nat.le_add_left 1 n))).comp φ =
        (Ideal.Quotient.mk (orderIdeal σ K 1)).comp C ∧
      ∀ i, φ (x i) = Ideal.Quotient.mk _ (P i) := by
  have hCP : ∀ i, Ideal.Quotient.mk (orderIdeal σ K 1) (C (x i)) =
      Ideal.Quotient.mk (orderIdeal σ K 1) (P i) := fun i => by
    rw [Ideal.Quotient.eq, mem_orderIdeal_one, map_sub, constantCoeff_C, hP, sub_self]
  induction n with
  | zero =>
    have hid : ∀ y : MvPowerSeries σ K ⧸ orderIdeal σ K (0 + 1),
        Ideal.Quotient.factor (orderIdeal_anti (Nat.le_add_left 1 0)) y = y := fun y => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [Ideal.Quotient.factor_mk]
    refine ⟨(Ideal.Quotient.mk (orderIdeal σ K 1)).comp C, ⟨RingHom.ext fun f => by rw [RingHom.comp_apply]; exact hid _,
      fun i => hCP i⟩, fun φ ⟨h1, _⟩ => RingHom.ext fun f => ?_⟩
    rw [← hid (φ f), ← RingHom.comp_apply, h1]
  | succ n ih =>
    obtain ⟨φ, ⟨h1, h2⟩, huniq⟩ := ih
    have hle : orderIdeal σ K (n + 1 + 1) ≤ orderIdeal σ K (n + 1) :=
      orderIdeal_anti (Nat.le_succ _)
    have hker : ∀ a ∈ RingHom.ker (Ideal.Quotient.factor hle), a ^ p = 0 := fun a ha => by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at ha
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact orderIdeal_anti (by nlinarith [hp.out.two_le]) (pow_mem_orderIdeal ha p)
    have := charP_quotient_orderIdeal (σ := σ) (K := K) p (n + 1)
    obtain ⟨φ', ⟨h1', h2'⟩, huniq'⟩ := hx.existsUnique_lift (Ideal.Quotient.factor hle)
      (Ideal.Quotient.factor_surjective hle) hker φ (fun i => Ideal.Quotient.mk _ (P i))
      (fun i => by rw [Ideal.Quotient.factor_mk, h2])
    refine ⟨φ', ⟨RingHom.ext fun f => ?_, h2'⟩, fun ψ ⟨k1, k2⟩ => huniq' ψ ⟨?_, k2⟩⟩
    · rw [← h1, RingHom.comp_apply, RingHom.comp_apply, ← h1', RingHom.comp_apply, factor_factor]
    · refine huniq _ ⟨RingHom.ext fun f => ?_, fun i => ?_⟩
      · rw [RingHom.comp_apply, RingHom.comp_apply, factor_factor, ← RingHom.comp_apply, k1]
      · rw [RingHom.comp_apply, k2, Ideal.Quotient.factor_mk]

/-- **Theorem 3.3.5(c).** Let `x` be a finite `p`-basis of `K`. For every family `P i` of power series over `K` with constant terms `x i` there is a unique ring map `θ : K → K[[T]]` such that `θ f` has constant term `f` for every `f`, and `θ (x i) = P i`. -/
theorem IsRingPBasis.existsUnique_ringHom_mvPowerSeries (hx : IsRingPBasis p x)
    (P : ι → MvPowerSeries σ K) (hP : ∀ i, constantCoeff (P i) = x i) :
    ∃! θ : K →+* MvPowerSeries σ K, (∀ f, constantCoeff (θ f) = f) ∧ ∀ i, θ (x i) = P i := by
  have hU := existsUnique_level hx P hP
  choose θs hθ1 hθ2 using fun n => (hU n).exists
  have hcompat : ∀ m n (h : m ≤ n) f,
      Ideal.Quotient.factor (orderIdeal_anti (K := K) (σ := σ) (Nat.succ_le_succ h)) (θs n f) =
        θs m f := fun m n h f => by
    have hm : (Ideal.Quotient.factor (orderIdeal_anti (K := K) (σ := σ) (Nat.succ_le_succ h))).comp
        (θs n) = θs m := (hU m).unique ⟨RingHom.ext fun g => ?_, fun i => ?_⟩ ⟨hθ1 m, hθ2 m⟩
    · exact RingHom.congr_fun hm f
    · rw [RingHom.comp_apply, RingHom.comp_apply, factor_factor, ← RingHom.comp_apply, hθ1 n]
    · rw [RingHom.comp_apply, hθ2 n, Ideal.Quotient.factor_mk]
  choose lift hlift using fun n f => Ideal.Quotient.mk_surjective (θs n f)
  let θf : K → MvPowerSeries σ K := fun f d => coeff d (lift d.degree f)
  have hkey : ∀ n f, Ideal.Quotient.mk (orderIdeal σ K (n + 1)) (θf f) = θs n f := fun n f => by
    rw [← hlift n f, Ideal.Quotient.eq]
    refine mem_orderIdeal.mpr (nat_le_order fun d hd => ?_)
    rw [map_sub, sub_eq_zero]
    change coeff d (lift d.degree f) = _
    refine coeff_eq_of_mk_orderIdeal (m := d.degree) ?_ le_rfl
    rw [hlift, ← hcompat _ n (Nat.lt_succ_iff.mp hd) f, ← hlift n f, Ideal.Quotient.factor_mk]
  let θ : K →+* MvPowerSeries σ K :=
    { toFun := θf
      map_one' := eq_of_forall_mk_orderIdeal fun n => by rw [hkey, map_one, map_one]
      map_mul' := fun f g => eq_of_forall_mk_orderIdeal fun n => by
        rw [map_mul, hkey, hkey, hkey, map_mul]
      map_zero' := eq_of_forall_mk_orderIdeal fun n => by rw [hkey, map_zero, map_zero]
      map_add' := fun f g => eq_of_forall_mk_orderIdeal fun n => by
        rw [map_add, hkey, hkey, hkey, map_add] }
  have hθ : ∀ n f, Ideal.Quotient.mk (orderIdeal σ K (n + 1)) (θ f) = θs n f := hkey
  refine ⟨θ, ⟨fun f => ?_, fun i => eq_of_forall_mk_orderIdeal fun n => by rw [hθ, hθ2]⟩,
    fun θ' ⟨h1, h2⟩ => RingHom.ext fun f => eq_of_forall_mk_orderIdeal fun n => ?_⟩
  · have h := RingHom.congr_fun (hθ1 0) f
    rw [RingHom.comp_apply, ← hθ 0 f, Ideal.Quotient.factor_mk, RingHom.comp_apply,
      Ideal.Quotient.eq, mem_orderIdeal_one, map_sub, constantCoeff_C, sub_eq_zero] at h
    exact h
  · have h : (Ideal.Quotient.mk (orderIdeal σ K (n + 1))).comp θ' = θs n := by
      refine (hU n).unique ⟨RingHom.ext fun g => ?_, fun i => ?_⟩ ⟨hθ1 n, hθ2 n⟩
      · simp only [RingHom.comp_apply, Ideal.Quotient.factor_mk]
        rw [Ideal.Quotient.eq, mem_orderIdeal_one, map_sub, h1, constantCoeff_C, sub_self]
      · rw [RingHom.comp_apply, h2]
    rw [← RingHom.comp_apply, h, hθ]

/-- **Theorem 3.3.5(c)**, as a bijection: the ring maps `θ : K → K[[T]]` with constant term the identity correspond to the families `P i` with constant terms `x i`, by `θ ↦ (θ (x i))_i`. -/
noncomputable def IsRingPBasis.ringHomEquiv (hx : IsRingPBasis p x) :
    {θ : K →+* MvPowerSeries σ K // ∀ f, constantCoeff (θ f) = f} ≃
      {P : ι → MvPowerSeries σ K // ∀ i, constantCoeff (P i) = x i} where
  toFun θ := ⟨fun i => θ.1 (x i), fun i => θ.2 _⟩
  invFun P := ⟨(hx.existsUnique_ringHom_mvPowerSeries P.1 P.2).exists.choose,
    (hx.existsUnique_ringHom_mvPowerSeries P.1 P.2).exists.choose_spec.1⟩
  left_inv θ := by
    have hu := hx.existsUnique_ringHom_mvPowerSeries (fun i => θ.1 (x i)) fun i => θ.2 _
    exact Subtype.ext (hu.unique hu.exists.choose_spec ⟨θ.2, fun _ => rfl⟩)
  right_inv P := Subtype.ext <| funext (hx.existsUnique_ringHom_mvPowerSeries P.1 P.2).exists.choose_spec.2

omit [Fintype ι] [DecidableEq ι] in
/-- The constant terms of the family `b + X_b` of Definition 3.3.2. -/
theorem constantCoeff_C_add_X (i : ι) : constantCoeff (C (x i) + X i : MvPowerSeries ι K) = x i := by
  simp

/-- **The absolute Taylor map** `T_B : K → K[[X_b : b ∈ B]]` of a finite `p`-basis (Definition 3.3.2): the unique ring map with constant term the identity and `T_B b = b + X_b` (Theorem 3.3.5(a)). -/
noncomputable def IsRingPBasis.taylor (hx : IsRingPBasis p x) : K →+* MvPowerSeries ι K :=
  (hx.existsUnique_ringHom_mvPowerSeries (fun i => C (x i) + X i) constantCoeff_C_add_X).exists.choose

/-- The Taylor map has constant term the identity: `T_B f ≡ f` modulo `(X)`. -/
theorem IsRingPBasis.taylor_constantCoeff (hx : IsRingPBasis p x) (f : K) :
    constantCoeff (hx.taylor f) = f :=
  (hx.existsUnique_ringHom_mvPowerSeries _ constantCoeff_C_add_X).exists.choose_spec.1 f

/-- The Taylor map sends `b` to `b + X_b`. -/
theorem IsRingPBasis.taylor_coord (hx : IsRingPBasis p x) (i : ι) :
    hx.taylor (x i) = C (x i) + X i :=
  (hx.existsUnique_ringHom_mvPowerSeries _ constantCoeff_C_add_X).exists.choose_spec.2 i

/-- The Taylor map is unique: a ring map `θ : K → K[[X]]` with constant term the identity and `θ b = b + X_b` is `T_B` (Theorem 3.3.5(a)). -/
theorem IsRingPBasis.eq_taylor (hx : IsRingPBasis p x) {θ : K →+* MvPowerSeries ι K}
    (h1 : ∀ f, constantCoeff (θ f) = f) (h2 : ∀ i, θ (x i) = C (x i) + X i) : θ = hx.taylor :=
  (hx.existsUnique_ringHom_mvPowerSeries _ constantCoeff_C_add_X).unique ⟨h1, h2⟩
    ⟨hx.taylor_constantCoeff, hx.taylor_coord⟩

/-- **Theorem 3.3.5(a)**, the derivatives: the coefficient of `X_b` in `T_B f` is `∂_b f`, the derivation of the `p`-basis with `∂_b b' = δ_{b b'}`. -/
theorem IsRingPBasis.coeff_single_taylor (hx : IsRingPBasis p x) (i : ι) (f : K) :
    coeff (Finsupp.single i 1) (hx.taylor f) = hx.derivFun i f := by
  have hk : ∀ a : ℤ, ∃ b : K, b ^ p = algebraMap ℤ K a := fun a =>
    ⟨a, by rw [algebraMap_int_eq, eq_intCast, ← frobenius_def, map_intCast]⟩
  let e : K →+ K := (coeff (Finsupp.single i 1)).toAddMonoidHom.comp hx.taylor.toAddMonoidHom
  have he : ∀ g, e g = coeff (Finsupp.single i 1) (hx.taylor g) := fun _ => rfl
  let E : Derivation ℤ K K := Derivation.mk' e.toIntLinearMap fun a b => by
    change e (a * b) = a • e b + b • e a
    rw [he, he, he, map_mul, coeff_single_one_mul, hx.taylor_constantCoeff, hx.taylor_constantCoeff,
      smul_eq_mul, smul_eq_mul]
    ring
  have hE : ∀ g, E g = coeff (Finsupp.single i 1) (hx.taylor g) := fun _ => rfl
  have h := derivation_eq_zero_of_mem_frobeniusAdjoin p (E - hx.derivation hk i)
    (fun j => by
      rw [Derivation.sub_apply, hE, hx.taylor_coord, hx.derivation_coord]
      simp [coeff_C, coeff_X, Finsupp.single_left_inj]) (hx.mem f)
  rw [Derivation.sub_apply, sub_eq_zero, hE] at h
  exact h

omit [Fintype ι] [DecidableEq ι] in
/-- **Theorem 3.3.5(d)** and **Lemma 20.3.7(b).** Let `i : D → D'` be a ring map to a ring of characteristic `p`, and `θ : D → D'[[T]]` a ring map with constant term `i`. Then `θ` agrees with `i` on the image of every perfect ring `k`: `θ (j c) = i (j c)` for a ring map `j : k → D`. For `D = D' = K` a field and `k` a subfield, a ring map `K → K[[T]]` with constant term the identity fixes `k`, so it is `k`-linear. Write `c = d^{p^e}`: then `θ c - c = (θ d - d)^{p^e}` has order at least `p^e`. -/
theorem map_eq_C_of_perfectRing {D D' k : Type*} [CommRing D] [CommRing D'] [CharP D' p]
    [CommRing k] [ExpChar k p] [PerfectRing k p] (i : D →+* D') (θ : D →+* MvPowerSeries σ D')
    (hθ : ∀ f, constantCoeff (θ f) = i f) (j : k →+* D) (c : k) : θ (j c) = C (i (j c)) := by
  have : CharP (MvPowerSeries σ D') p := charP_of_injective_ringHom (C_injective (σ := σ) (R := D')) p
  refine sub_eq_zero.mp (eq_zero_of_forall_mem_orderIdeal fun e => ?_)
  obtain ⟨d, rfl⟩ := (iterateFrobeniusEquiv k p e).surjective c
  have h1 : θ (j d) - C (i (j d)) ∈ orderIdeal σ D' 1 := by
    rw [mem_orderIdeal_one, map_sub, hθ, constantCoeff_C, sub_self]
  rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def, map_pow, map_pow, map_pow, map_pow,
    ← sub_pow_char_pow]
  exact orderIdeal_anti (by simpa using (Nat.lt_pow_self hp.out.one_lt).le)
    (pow_mem_orderIdeal h1 (p ^ e))

end Taylor

end Singularity
