/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7ToricStep
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas

/-!
# Bounded arcs and the toric process (Target T7)

MODULE DOC PLACEHOLDER
-/

open Finset AddMonoidAlgebra

open scoped Pointwise

namespace Singularity

namespace T7BoundedArcs

open T7NewtonHeight T7ToricStep

/-! ### Supports -/

section Support

variable {k M : Type*} [Field k]

/-- All exponents of `P` have the property `S`. -/
def SuppIn (S : M → Prop) (P : k[M]) : Prop :=
  ∀ a ∈ P.coeff.support, S a

theorem suppIn_zero (S : M → Prop) : SuppIn S (0 : k[M]) := by
  intro a ha
  simp at ha

theorem SuppIn.mono {S S' : M → Prop} {P : k[M]} (h : SuppIn S P) (hS : ∀ a, S a → S' a) :
    SuppIn S' P :=
  fun a ha => hS a (h a ha)

theorem SuppIn.add {S : M → Prop} {P Q : k[M]} (hP : SuppIn S P) (hQ : SuppIn S Q) :
    SuppIn S (P + Q) := by
  classical
  intro a ha
  rw [coeff_add] at ha
  rcases Finset.mem_union.1 (Finsupp.support_add ha) with h | h
  · exact hP a h
  · exact hQ a h

theorem SuppIn.neg {S : M → Prop} {P : k[M]} (hP : SuppIn S P) : SuppIn S (-P) := by
  intro a ha
  rw [coeff_neg, Finsupp.support_neg] at ha
  exact hP a ha

theorem SuppIn.sub {S : M → Prop} {P Q : k[M]} (hP : SuppIn S P) (hQ : SuppIn S Q) :
    SuppIn S (P - Q) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.neg

theorem suppIn_single {S : M → Prop} {a : M} (ha : S a) (r : k) : SuppIn S (single a r) := by
  intro b hb
  rw [coeff_single] at hb
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hb)]
  exact ha

section Monoid

variable [AddCommMonoid M]

theorem SuppIn.mul {S S' S'' : M → Prop} {P Q : k[M]} (hP : SuppIn S P) (hQ : SuppIn S' Q)
    (h : ∀ a b, S a → S' b → S'' (a + b)) : SuppIn S'' (P * Q) := by
  classical
  intro c hc
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_coeff_mul_subset P Q hc)
  exact h a b (hP a ha) (hQ b hb)

theorem suppIn_one {S : M → Prop} (h0 : S 0) : SuppIn S (1 : k[M]) := by
  rw [one_def]
  exact suppIn_single h0 1

theorem SuppIn.pow {S : M → Prop} (h0 : S 0) (hS : ∀ a b, S a → S b → S (a + b)) {P : k[M]}
    (hP : SuppIn S P) (n : ℕ) : SuppIn S (P ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact suppIn_one h0
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hP hS

end Monoid

theorem suppIn_sum {ι : Type*} (s : Finset ι) (f : ι → k[M]) {S : M → Prop}
    (h : ∀ i ∈ s, SuppIn S (f i)) : SuppIn S (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact suppIn_zero S
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem eq_sum_single (P : k[M]) : P = ∑ a ∈ P.coeff.support, single a (P.coeff a) :=
  (sum_coeff_single P).symm

theorem eq_zero_of_suppIn_false {P : k[M]} (h : SuppIn (fun _ => False) P) : P = 0 := by
  ext a
  by_contra hne
  exact h a (Finsupp.mem_support_iff.2 hne)

end Support

/-! ### The lattice `p ℤ ^ (m + 1)` and the map `π` -/

section Lattice

variable {κ : Type*}

/-- The exponent `(A, l)` of `x ^ A t ^ l` lies in `p ℤ ^ (m + 1)`. -/
def IsLat (p : ℕ) (a : (κ → ℤ) × ℕ) : Prop :=
  (∀ i, (p : ℤ) ∣ a.1 i) ∧ p ∣ a.2

theorem isLat_zero (p : ℕ) : IsLat p (0 : (κ → ℤ) × ℕ) :=
  ⟨fun _ => dvd_zero _, dvd_zero _⟩

theorem IsLat.add {p : ℕ} {a b : (κ → ℤ) × ℕ} (ha : IsLat p a) (hb : IsLat p b) :
    IsLat p (a + b) :=
  ⟨fun i => dvd_add (ha.1 i) (hb.1 i), dvd_add ha.2 hb.2⟩

theorem IsLat.add_iff {p : ℕ} {a b : (κ → ℤ) × ℕ} (ha : IsLat p a) :
    IsLat p (a + b) ↔ IsLat p b :=
  ⟨fun h => ⟨fun i => (dvd_add_right (ha.1 i)).1 (h.1 i), (Nat.dvd_add_right ha.2).1 h.2⟩,
    fun hb => ha.add hb⟩

theorem isLat_nsmul (p : ℕ) (a : (κ → ℤ) × ℕ) : IsLat p (p • a) :=
  ⟨fun i => Dvd.intro (a.1 i) (by simp), Dvd.intro a.2 (by simp)⟩

variable {k : Type*} [Field k]

open scoped Classical in
/-- **The map `π`** (Volume 9, Section 11.45, the setting, of the handbook). It removes the terms of `P ∈ k[x^{±1}, t]` whose exponents lie in `p ℤ ^ (m + 1)`. So `F' = π(F)`. -/
noncomputable def piPart (p : ℕ) (P : k[(κ → ℤ) × ℕ]) : k[(κ → ℤ) × ℕ] :=
  ofCoeff (P.coeff.filter fun a => ¬ IsLat p a)

open scoped Classical in
theorem coeff_piPart (p : ℕ) (P : k[(κ → ℤ) × ℕ]) (a : (κ → ℤ) × ℕ) :
    (piPart p P).coeff a = if IsLat p a then 0 else P.coeff a := by
  by_cases h : IsLat p a <;> simp [piPart, h]

theorem piPart_add (p : ℕ) (P Q : k[(κ → ℤ) × ℕ]) :
    piPart p (P + Q) = piPart p P + piPart p Q := by
  ext a
  simp only [coeff_add, Finsupp.add_apply, coeff_piPart]
  split_ifs <;> simp

theorem piPart_sub (p : ℕ) (P Q : k[(κ → ℤ) × ℕ]) :
    piPart p (P - Q) = piPart p P - piPart p Q := by
  ext a
  simp only [coeff_sub, Finsupp.sub_apply, coeff_piPart]
  split_ifs <;> simp

theorem suppIn_piPart (p : ℕ) (P : k[(κ → ℤ) × ℕ]) :
    SuppIn (fun a => ¬ IsLat p a) (piPart p P) := by
  intro a ha h
  rw [Finsupp.mem_support_iff, coeff_piPart] at ha
  simp [h] at ha

theorem piPart_eq_self {p : ℕ} {P : k[(κ → ℤ) × ℕ]} (h : SuppIn (fun a => ¬ IsLat p a) P) :
    piPart p P = P := by
  ext a
  rw [coeff_piPart]
  split_ifs with ha
  · by_contra hne
    exact h a (Finsupp.mem_support_iff.2 (Ne.symm hne)) ha
  · rfl

/-- `π(P) = 0` if and only if `P ∈ k[x^{±p}, t^p]`. -/
theorem piPart_eq_zero_iff {p : ℕ} {P : k[(κ → ℤ) × ℕ]} :
    piPart p P = 0 ↔ SuppIn (IsLat p) P := by
  constructor
  · intro h a ha
    by_contra hl
    have h' := congrArg (fun Q : k[(κ → ℤ) × ℕ] => Q.coeff a) h
    simp only [coeff_piPart, hl, ↓reduceIte, coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h'
    exact Finsupp.mem_support_iff.1 ha h'
  · intro h
    ext a
    rw [coeff_piPart]
    split_ifs with ha
    · simp
    · by_contra hne
      exact ha (h a (Finsupp.mem_support_iff.2 hne))

theorem suppIn_sub_piPart (p : ℕ) (P : k[(κ → ℤ) × ℕ]) : SuppIn (IsLat p) (P - piPart p P) := by
  rw [← piPart_eq_zero_iff, piPart_sub, piPart_eq_self (suppIn_piPart p P), sub_self]

/-- **Exercise 1, the first claim** (Volume 9, Section 11.45, of the handbook). The map `π` is linear over `k[x^{±p}, t^p]`: `π(R P) = R π(P)`. -/
theorem piPart_mul {p : ℕ} {R : k[(κ → ℤ) × ℕ]} (hR : SuppIn (IsLat p) R) (P : k[(κ → ℤ) × ℕ]) :
    piPart p (R * P) = R * piPart p P := by
  have h1 : SuppIn (fun a => ¬ IsLat p a) (R * piPart p P) :=
    hR.mul (suppIn_piPart p P) fun a b ha hb h => hb (ha.add_iff.1 h)
  have h2 : SuppIn (IsLat p) (R * (P - piPart p P)) :=
    hR.mul (suppIn_sub_piPart p P) fun a b ha hb => ha.add hb
  have : R * P = R * piPart p P + R * (P - piPart p P) := by ring
  rw [this, piPart_add, piPart_eq_self h1, piPart_eq_zero_iff.2 h2, add_zero]

/-- A `p`-th power lies in `k[x^{±p}, t^p]`. -/
theorem suppIn_pow_char {p : ℕ} [Fact p.Prime] [CharP k p] (P : k[(κ → ℤ) × ℕ]) :
    SuppIn (IsLat p) (P ^ p) := by
  have : CharP k[(κ → ℤ) × ℕ] p := charP_of_injective_algebraMap (algebraMap k _).injective p
  rw [eq_sum_single P, sum_pow_char]
  refine suppIn_sum _ _ fun a _ => ?_
  rw [single_pow]
  exact suppIn_single (isLat_nsmul p a) _

end Lattice

/-! ### The substitution of `t` -/

section Subst

variable {κ : Type*} {k : Type*} [Field k]

/-- The monomial map `x ^ A t ^ l ↦ x ^ A Y ^ l`. -/
noncomputable def substMon (Y : k[(κ → ℤ) × ℕ]) :
    Multiplicative ((κ → ℤ) × ℕ) →* k[(κ → ℤ) × ℕ] where
  toFun a := single ((Multiplicative.toAdd a).1, 0) 1 * Y ^ (Multiplicative.toAdd a).2
  map_one' := by
    simp only [toAdd_one, Prod.fst_zero, Prod.snd_zero, pow_zero, mul_one]
    rfl
  map_mul' a b := by
    have h : single ((Multiplicative.toAdd a).1 + (Multiplicative.toAdd b).1, 0) (1 : k) =
        single ((Multiplicative.toAdd a).1, 0) 1 * single ((Multiplicative.toAdd b).1, 0) 1 := by
      rw [single_mul_single, mul_one, Prod.mk_add_mk, add_zero]
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, pow_add, h]
    ring

/-- **The substitution of `t`.** The algebra map of `k[x^{±1}, t]` that fixes `x` and sends `t` to `Y`. -/
noncomputable def substT (Y : k[(κ → ℤ) × ℕ]) : k[(κ → ℤ) × ℕ] →ₐ[k] k[(κ → ℤ) × ℕ] :=
  AddMonoidAlgebra.lift k k[(κ → ℤ) × ℕ] ((κ → ℤ) × ℕ) (substMon Y)

theorem substT_single (Y : k[(κ → ℤ) × ℕ]) (a : (κ → ℤ) × ℕ) (r : k) :
    substT Y (single a r) = single (a.1, 0) r * Y ^ a.2 := by
  rw [substT, lift_single]
  simp only [substMon, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rw [← smul_mul_assoc, smul_single', mul_one]

theorem substT_eq_sum (Y P : k[(κ → ℤ) × ℕ]) :
    substT Y P = ∑ a ∈ P.coeff.support, single (a.1, 0) (P.coeff a) * Y ^ a.2 := by
  conv_lhs => rw [eq_sum_single P]
  rw [map_sum]
  exact sum_congr rfl fun a _ => substT_single Y a _

theorem substT_substT (Y Z P : k[(κ → ℤ) × ℕ]) :
    substT Y (substT Z P) = substT (substT Y Z) P := by
  rw [substT_eq_sum Z, substT_eq_sum (substT Y Z), map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [map_mul, map_pow, substT_single, pow_zero, mul_one]

/-- The image `Y = x ^ n (c + t)` of `t` under the substitution `t = x ^ n (c + t')` of a toric step. -/
noncomputable def chainY (n : κ → ℤ) (c : k) : k[(κ → ℤ) × ℕ] :=
  single (n, 0) c + single (n, 1) 1

theorem suppIn_chainY_pow (n : κ → ℤ) (c : k) (l : ℕ) :
    SuppIn (fun b => b.1 = l • n ∧ b.2 ≤ l) (chainY n c ^ l) := by
  induction l with
  | zero =>
    rw [pow_zero]
    exact suppIn_one (by simp)
  | succ l ih =>
    rw [pow_succ]
    refine ih.mul (S' := fun b => b.1 = n ∧ b.2 ≤ 1)
      ((suppIn_single (by simp) _).add (suppIn_single (by simp) _)) ?_
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨?_, ?_⟩
    · rw [Prod.fst_add, ha1, hb1, succ_nsmul]
    · rw [Prod.snd_add]
      omega

/-- **The exponents under a toric step** (Volume 9, the proof of Lemma 11.45.1, part 2, of the handbook). Each exponent of `σ(P)`, for `σ(t) = x ^ n (c + t')`, is `(A + l n, r)` with `r ≤ l` for an exponent `(A, l)` of `P`. -/
theorem suppIn_substT (n : κ → ℤ) (c : k) (P : k[(κ → ℤ) × ℕ]) :
    SuppIn (fun b => ∃ a ∈ P.coeff.support, b.1 = a.1 + a.2 • n ∧ b.2 ≤ a.2)
      (substT (chainY n c) P) := by
  rw [substT_eq_sum]
  refine suppIn_sum _ _ fun a ha => ?_
  refine ((suppIn_single (S := fun b => b = (a.1, 0)) rfl _).mul (suppIn_chainY_pow n c a.2)
    ?_)
  rintro b d rfl ⟨h1, h2⟩
  exact ⟨a, ha, by rw [Prod.fst_add, h1], by simpa using h2⟩

/-- **Exercise 1, the second and the third claims** (Volume 9, Section 11.45, of the handbook). The map `σ` sends `k[x^{±p}, t^p]` into `k[x^{±p}, t'^p]`, and `π(σ(π(P))) = π(σ(P))`. -/
theorem suppIn_isLat_substT {p : ℕ} [Fact p.Prime] [CharP k p] (Y : k[(κ → ℤ) × ℕ])
    {P : k[(κ → ℤ) × ℕ]} (hP : SuppIn (IsLat p) P) : SuppIn (IsLat p) (substT Y P) := by
  rw [substT_eq_sum]
  refine suppIn_sum _ _ fun a ha => ?_
  obtain ⟨h1, h2⟩ := hP a ha
  obtain ⟨l, hl⟩ := h2
  have hY : SuppIn (IsLat p) ((Y ^ p) ^ l) :=
    (suppIn_pow_char Y).pow (isLat_zero p) (fun _ _ h h' => IsLat.add h h') l
  have hA : SuppIn (IsLat p) (single (a.1, (0 : ℕ)) (P.coeff a)) :=
    suppIn_single (S := IsLat p) (a := (a.1, 0)) ⟨h1, dvd_zero p⟩ _
  have hpow : Y ^ a.2 = (Y ^ p) ^ l := by rw [hl, pow_mul]
  rw [hpow]
  exact hA.mul hY fun _ _ h h' => IsLat.add h h'

theorem piPart_substT_piPart {p : ℕ} [Fact p.Prime] [CharP k p] (Y P : k[(κ → ℤ) × ℕ]) :
    piPart p (substT Y (piPart p P)) = piPart p (substT Y P) := by
  have h := suppIn_isLat_substT Y (suppIn_sub_piPart p P)
  rw [map_sub, ← piPart_eq_zero_iff, piPart_sub, sub_eq_zero] at h
  exact h.symm

end Subst

/-! ### The normal form (Lemma 11.45.1, part 1) -/

section NormalForm

variable {κ : Type*} {k : Type*} [Field k]

variable (n : ℕ → κ → ℤ) (c : ℕ → k)

/-- The exponent `M_j = n_0 + ... + n_{j-1}` of an arc. -/
def arcM (j : ℕ) : κ → ℤ :=
  ∑ i ∈ range j, n i

/-- The partial sum `ψ_{<j} = ∑_{i < j} c_i x ^ {M_{i+1}}` of an arc. -/
noncomputable def arcPart (j : ℕ) : k[(κ → ℤ) × ℕ] :=
  ∑ i ∈ range j, single (arcM n (i + 1), 0) (c i)

/-- **The Taylor polynomial** `Ψ_j(T) = F₀(x, ψ_{<j} + x ^ {M_j} T)` (Volume 9, Lemma 11.45.1, of the handbook). -/
noncomputable def taylorPoly (F₀ : k[(κ → ℤ) × ℕ]) (j : ℕ) : k[(κ → ℤ) × ℕ] :=
  substT (arcPart n c j + single (arcM n j, 1) 1) F₀

theorem arcM_succ (j : ℕ) : arcM n (j + 1) = arcM n j + n j := by
  rw [arcM, arcM, sum_range_succ]

theorem substT_single_X (P : k[(κ → ℤ) × ℕ]) : substT (single ((0 : κ → ℤ), 1) (1 : k)) P = P := by
  rw [substT_eq_sum]
  conv_rhs => rw [eq_sum_single P]
  refine sum_congr rfl fun a _ => ?_
  rw [single_pow, one_pow, single_mul_single, mul_one]
  congr 1
  ext <;> simp

theorem taylorPoly_zero (F₀ : k[(κ → ℤ) × ℕ]) : taylorPoly n c F₀ 0 = F₀ := by
  simp [taylorPoly, arcPart, arcM, substT_single_X]

/-- **The Taylor polynomials under a toric step** (Volume 9, the proof of Lemma 11.45.1, of the handbook): `Ψ_j ∘ σ_j = Ψ_{j+1}`. -/
theorem taylorPoly_succ (F₀ : k[(κ → ℤ) × ℕ]) (j : ℕ) :
    taylorPoly n c F₀ (j + 1) = substT (chainY (n j) (c j)) (taylorPoly n c F₀ j) := by
  rw [taylorPoly, taylorPoly, substT_substT]
  congr 1
  simp only [arcPart, map_add, map_sum, substT_single, chainY, pow_zero, mul_one, pow_one,
    mul_add, single_mul_single, one_mul, Prod.mk_add_mk, add_zero, zero_add, sum_range_succ,
    arcM_succ]
  abel_nf

variable (N : ℕ → ℕ)

/-- The factor `(c + t') ^ N` of a toric step, with `t'` the new variable. -/
noncomputable def chainC (c : k) : k[(κ → ℤ) × ℕ] :=
  single 0 c + single (0, 1) 1

/-- **The formal toric process** (Volume 9, Definition 11.42.1, part 3, of the handbook): `F_{j+1} = (c_j + t_{j+1}) ^ {p N_j} F_j'(x, x ^ {n_j} (c_j + t_{j+1}))`. Here the sequence does not stop, so that it is defined for each `j`, as in Lemma 11.45.1. -/
noncomputable def toricSeq (p : ℕ) (F₀ : k[(κ → ℤ) × ℕ]) : ℕ → k[(κ → ℤ) × ℕ]
  | 0 => F₀
  | j + 1 => chainC (c j) ^ (p * N j) * substT (chainY (n j) (c j)) (piPart p (toricSeq p F₀ j))

/-- **The unit factor** `U_j` of Lemma 11.45.1: `U_0 = 1` and `U_{j+1} = (c_j + t_{j+1}) ^ {N_j} U_j(x, x ^ {n_j} (c_j + t_{j+1}))`. -/
noncomputable def unitSeq : ℕ → k[(κ → ℤ) × ℕ]
  | 0 => 1
  | j + 1 => chainC (c j) ^ N j * substT (chainY (n j) (c j)) (unitSeq j)

/-- **Lemma 11.45.1, part 1** (Volume 9 of the handbook). Let `F_j` be the formal toric process of `F₀` with the choices `N_j`, and let `Ψ_j` be the Taylor polynomials. Then `F_j' = U_j ^ p π(Ψ_j)`. -/
theorem piPart_toricSeq {p : ℕ} [Fact p.Prime] [CharP k p] (F₀ : k[(κ → ℤ) × ℕ]) (j : ℕ) :
    piPart p (toricSeq n c N p F₀ j) = unitSeq n c N j ^ p * piPart p (taylorPoly n c F₀ j) := by
  induction j with
  | zero => rw [toricSeq, unitSeq, taylorPoly_zero, one_pow, one_mul]
  | succ j ih =>
    rw [toricSeq, ih, map_mul, map_pow, mul_comm p (N j), pow_mul, ← mul_assoc, ← mul_pow,
      piPart_mul (suppIn_pow_char _), piPart_substT_piPart, ← taylorPoly_succ, unitSeq]

end NormalForm

end T7BoundedArcs

end Singularity
