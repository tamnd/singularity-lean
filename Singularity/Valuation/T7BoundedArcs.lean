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

/-! ### The unit factor (Lemma 11.45.1, parts 2 to 4) -/

section Unit

variable {k M Γ : Type*} [Field k] [AddCommMonoid M] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ]

omit [AddCommMonoid M] in
theorem SuppIn.coeff_eq_zero {S : M → Prop} {P : k[M]} (h : SuppIn S P) {a : M} (ha : ¬ S a) :
    P.coeff a = 0 := by
  by_contra hne
  exact ha (h a (Finsupp.mem_support_iff.2 hne))

/-- **A unit form** for the weight `W`. The constant term of `U` is `u`, and each other term of `U` has a positive value. This is the shape of `U_j` in Lemma 11.45.1, part 2. -/
def IsUnitForm (W : M →+ Γ) (u : k) (U : k[M]) : Prop :=
  SuppIn (fun a => 0 < W a) (U - single 0 u)

omit [IsOrderedAddMonoid Γ] in
theorem isUnitForm_single (W : M →+ Γ) (u : k) : IsUnitForm W u (single 0 u) := by
  rw [IsUnitForm, sub_self]
  exact suppIn_zero _

omit [IsOrderedAddMonoid Γ] in
theorem isUnitForm_one (W : M →+ Γ) : IsUnitForm W (1 : k) 1 := by
  rw [one_def]
  exact isUnitForm_single W 1

theorem IsUnitForm.mul {W : M →+ Γ} {u v : k} {U V : k[M]} (hU : IsUnitForm W u U)
    (hV : IsUnitForm W v V) : IsUnitForm W (u * v) (U * V) := by
  have hs : single (0 : M) (u * v) = single 0 u * single 0 v := by
    rw [single_mul_single, zero_add]
  have h : U * V - single 0 (u * v) = single 0 u * (V - single 0 v) +
      (U - single 0 u) * single 0 v + (U - single 0 u) * (V - single 0 v) := by
    rw [hs]
    ring
  rw [IsUnitForm, h]
  refine (((suppIn_single (S := fun a : M => a = 0) rfl u).mul hV ?_).add
    (SuppIn.mul hU (suppIn_single (S := fun a : M => a = 0) rfl v) ?_)).add
    (SuppIn.mul hU hV ?_)
  · rintro a b rfl hb
    rwa [zero_add]
  · rintro a b ha rfl
    rwa [add_zero]
  · intro a b ha hb
    rw [map_add]
    exact add_pos ha hb

theorem IsUnitForm.pow {W : M →+ Γ} {u : k} {U : k[M]} (hU : IsUnitForm W u U) (n : ℕ) :
    IsUnitForm W (u ^ n) (U ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact isUnitForm_one W
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul hU

/-- The product with a unit form keeps the lower bound `m` of the values. -/
theorem IsUnitForm.suppIn_mul {W : M →+ Γ} {u : k} {U P : k[M]} (hU : IsUnitForm W u U) {m : Γ}
    (hP : SuppIn (fun a => m ≤ W a) P) : SuppIn (fun a => m ≤ W a) (U * P) := by
  have h : U * P = single 0 u * P + (U - single 0 u) * P := by ring
  rw [h]
  refine ((suppIn_single (S := fun a : M => a = 0) rfl u).mul hP ?_).add (SuppIn.mul hU hP ?_)
  · rintro a b rfl hb
    rwa [zero_add]
  · intro a b ha hb
    rw [map_add]
    exact (lt_add_of_pos_of_le ha hb).le

/-- **The terms of smallest value** (Volume 9, the proof of Lemma 11.45.1, part 3, of the handbook). If each term of `P` has a value at least `m`, then the terms of `U P` of a value at most `m` are those of `u P`. -/
theorem IsUnitForm.coeff_mul {W : M →+ Γ} {u : k} {U P : k[M]} (hU : IsUnitForm W u U) {m : Γ}
    (hP : SuppIn (fun a => m ≤ W a) P) {a : M} (ha : W a ≤ m) :
    (U * P).coeff a = u * P.coeff a := by
  have h : U * P = single 0 u * P + (U - single 0 u) * P := by ring
  have h2 : ((U - single 0 u) * P).coeff a = 0 := by
    refine (SuppIn.mul hU hP (S'' := fun a => m < W a) fun b d hb hd => ?_).coeff_eq_zero
      (not_lt.2 ha)
    rw [map_add]
    exact lt_add_of_pos_of_le hb hd
  rw [h, coeff_add, Finsupp.add_apply, h2, add_zero, coeff_single_zero_mul]

theorem IsUnitForm.coeff_mul_of_mem {W : M →+ Γ} {u : k} {U P : k[M]} (hU : IsUnitForm W u U)
    {a : M} (ha : a ∈ leadingLine W P.coeff.support) : (U * P).coeff a = u * P.coeff a :=
  hU.coeff_mul (fun b hb => (mem_leadingLine.1 ha).2 b hb) le_rfl

/-- **Lemma 11.45.1, part 3, the leading line** (Volume 9 of the handbook). If `U` is a unit form with `u ≠ 0`, then `U P` and `P` have the same leading line. -/
theorem IsUnitForm.leadingLine_mul {W : M →+ Γ} {u : k} (hu : u ≠ 0) {U : k[M]}
    (hU : IsUnitForm W u U) (P : k[M]) :
    leadingLine W (U * P).coeff.support = leadingLine W P.coeff.support := by
  rcases P.coeff.support.eq_empty_or_nonempty with h0 | hne
  · have hP : P = 0 := by
      ext a
      simp [Finsupp.support_eq_empty.1 h0]
    rw [hP, mul_zero]
  obtain ⟨a₀, ha₀, hmin⟩ := exists_min_image P.coeff.support W hne
  have hP : SuppIn (fun a => W a₀ ≤ W a) P := hmin
  have hUP := hU.suppIn_mul hP
  have key : ∀ Q : k[M], SuppIn (fun a => W a₀ ≤ W a) Q → a₀ ∈ Q.coeff.support →
      ∀ a, a ∈ leadingLine W Q.coeff.support ↔ a ∈ Q.coeff.support ∧ W a = W a₀ := by
    intro Q hQ h₀ a
    rw [mem_leadingLine]
    constructor
    · rintro ⟨ha, h⟩
      exact ⟨ha, le_antisymm (h a₀ h₀) (hQ a ha)⟩
    · rintro ⟨ha, hm⟩
      exact ⟨ha, fun b hb => hm ▸ hQ b hb⟩
  have h₀ : a₀ ∈ (U * P).coeff.support := by
    rw [Finsupp.mem_support_iff, hU.coeff_mul hP le_rfl]
    exact mul_ne_zero hu (Finsupp.mem_support_iff.1 ha₀)
  ext a
  rw [key _ hUP h₀, key P hP ha₀]
  refine and_congr_left fun hm => ?_
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, hU.coeff_mul hP hm.le]
  exact ⟨fun h h0 => h (by rw [h0, mul_zero]), fun h => mul_ne_zero hu h⟩

/-- **Lemma 11.45.1, part 4, the second claim** (Volume 9 of the handbook). If `U` is a unit form with `u ≠ 0`, then `U P = 0` if and only if `P = 0`. -/
theorem IsUnitForm.mul_eq_zero_iff {W : M →+ Γ} {u : k} (hu : u ≠ 0) {U : k[M]}
    (hU : IsUnitForm W u U) (P : k[M]) : U * P = 0 ↔ P = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, mul_zero]⟩
  by_contra hP
  obtain ⟨a₀, ha₀, hmin⟩ := exists_min_image P.coeff.support W
    (Finsupp.support_nonempty_iff.2 fun h' => hP (by ext a; simp [h']))
  have h1 := hU.coeff_mul (m := W a₀) hmin (a := a₀) le_rfl
  rw [h, coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
  exact mul_ne_zero hu (Finsupp.mem_support_iff.1 ha₀) h1.symm

end Unit

section Weight

variable {κ : Type*} {Γ : Type*} [AddCommGroup Γ]

/-- **The weight `w_{1,j}` of the chart `j`** (Volume 9, Section 11.42, of the handbook). The value of `x ^ A t ^ l` is `w(A) + l τ`, with `τ = w(n_j)` for the pair `j`. -/
def rowWeight (w : (κ → ℤ) →+ Γ) (τ : Γ) : (κ → ℤ) × ℕ →+ Γ :=
  AddMonoidHom.mk' (fun a => w a.1 + a.2 • τ) fun a b => by
    simp only [Prod.fst_add, Prod.snd_add, map_add, add_nsmul]
    abel

theorem rowWeight_apply (w : (κ → ℤ) →+ Γ) (τ : Γ) (a : (κ → ℤ) × ℕ) :
    rowWeight w τ a = w a.1 + a.2 • τ :=
  rfl

end Weight

section UnitSeq

variable {κ : Type*} {k : Type*} [Field k] {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ]

/-- **Lemma 11.45.1, part 2, the step** (Volume 9 of the handbook). The substitution `t = x ^ n (c + t')` sends a unit form for `w_{1}` with `τ = w(n)` to a unit form for each `τ' ≥ 0`, with the same constant term. -/
theorem IsUnitForm.substT_chainY {w : (κ → ℤ) →+ Γ} {u : k} {U : k[(κ → ℤ) × ℕ]} (n : κ → ℤ) (c : k)
    (hU : IsUnitForm (rowWeight w (w n)) u U) {τ : Γ} (hτ : 0 ≤ τ) :
    IsUnitForm (rowWeight w τ) u (substT (chainY n c) U) := by
  have h : substT (chainY n c) U - single 0 u = substT (chainY n c) (U - single 0 u) := by
    simp only [map_sub, substT_single, Prod.fst_zero, Prod.snd_zero, pow_zero, mul_one,
      Prod.mk_zero_zero]
  rw [IsUnitForm, h]
  refine (suppIn_substT n c _).mono ?_
  rintro b ⟨a, ha, h1, -⟩
  have h2 := hU a ha
  simp only [rowWeight_apply] at h2 ⊢
  rw [h1, map_add, map_nsmul]
  exact lt_add_of_lt_of_nonneg h2 (nsmul_nonneg hτ _)

omit [IsOrderedAddMonoid Γ] in
theorem isUnitForm_chainC {w : (κ → ℤ) →+ Γ} {τ : Γ} (hτ : 0 < τ) (c : k) :
    IsUnitForm (rowWeight w τ) c (chainC c) := by
  rw [IsUnitForm, chainC, add_sub_cancel_left]
  exact suppIn_single (by simpa [rowWeight_apply] using hτ) 1

variable (n : ℕ → κ → ℤ) (c : ℕ → k) (N : ℕ → ℕ)

/-- **Lemma 11.45.1, part 2** (Volume 9 of the handbook). If `w(n_i) > 0` for each `i`, then the constant term of `U_j` is `u_j = ∏_{i < j} c_i ^ {N_i}`, and each other term `x ^ A t_j ^ l` of `U_j` has `w(A) + l w(n_j) > 0`. -/
theorem isUnitForm_unitSeq {w : (κ → ℤ) →+ Γ} (hn : ∀ i, 0 < w (n i)) (j : ℕ) :
    IsUnitForm (rowWeight w (w (n j))) (∏ i ∈ range j, c i ^ N i) (unitSeq n c N j) := by
  induction j with
  | zero =>
    rw [unitSeq, prod_range_zero]
    exact isUnitForm_one _
  | succ j ih =>
    rw [unitSeq, prod_range_succ, mul_comm (∏ i ∈ range j, c i ^ N i)]
    exact ((isUnitForm_chainC (hn (j + 1)) (c j)).pow (N j)).mul
      (ih.substT_chainY (n j) (c j) (hn (j + 1)).le)

theorem prod_ne_zero_of_ne_zero (hc : ∀ i, c i ≠ 0) (j : ℕ) : ∏ i ∈ range j, c i ^ N i ≠ 0 :=
  prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hc i)

/-- **Lemma 11.45.1, part 3, the leading line** (Volume 9 of the handbook). For the weight `w_{1,j}`, the polynomials `F_j'` and `π(Ψ_j)` have the same leading line. -/
theorem leadingLine_piPart_toricSeq {p : ℕ} [Fact p.Prime] [CharP k p] {w : (κ → ℤ) →+ Γ}
    (hn : ∀ i, 0 < w (n i)) (hc : ∀ i, c i ≠ 0) (F₀ : k[(κ → ℤ) × ℕ]) (j : ℕ) :
    leadingLine (rowWeight w (w (n j))) (piPart p (toricSeq n c N p F₀ j)).coeff.support =
      leadingLine (rowWeight w (w (n j))) (piPart p (taylorPoly n c F₀ j)).coeff.support := by
  rw [piPart_toricSeq]
  exact ((isUnitForm_unitSeq n c N hn j).pow p).leadingLine_mul
    (pow_ne_zero _ (prod_ne_zero_of_ne_zero c N hc j)) _

/-- **Lemma 11.45.1, part 3, the coefficients** (Volume 9 of the handbook). On the leading line, the coefficients of `F_j'` are those of `π(Ψ_j)` times `u_j ^ p`. -/
theorem coeff_piPart_toricSeq {p : ℕ} [Fact p.Prime] [CharP k p] {w : (κ → ℤ) →+ Γ}
    (hn : ∀ i, 0 < w (n i)) (F₀ : k[(κ → ℤ) × ℕ]) (j : ℕ) {a : (κ → ℤ) × ℕ}
    (ha : a ∈ leadingLine (rowWeight w (w (n j))) (piPart p (taylorPoly n c F₀ j)).coeff.support) :
    (piPart p (toricSeq n c N p F₀ j)).coeff a =
      (∏ i ∈ range j, c i ^ N i) ^ p * (piPart p (taylorPoly n c F₀ j)).coeff a := by
  rw [piPart_toricSeq]
  exact ((isUnitForm_unitSeq n c N hn j).pow p).coeff_mul_of_mem ha

/-- **Lemma 11.45.1, part 4, the second claim** (Volume 9 of the handbook). `F_j ∈ k[x^{±p}, t_j^p]` if and only if `π(Ψ_j) = 0`. -/
theorem suppIn_toricSeq_iff {p : ℕ} [Fact p.Prime] [CharP k p] {w : (κ → ℤ) →+ Γ}
    (hn : ∀ i, 0 < w (n i)) (hc : ∀ i, c i ≠ 0) (F₀ : k[(κ → ℤ) × ℕ]) (j : ℕ) :
    SuppIn (IsLat p) (toricSeq n c N p F₀ j) ↔ piPart p (taylorPoly n c F₀ j) = 0 := by
  rw [← piPart_eq_zero_iff, piPart_toricSeq]
  exact ((isUnitForm_unitSeq n c N hn j).pow p).mul_eq_zero_iff
    (pow_ne_zero _ (prod_ne_zero_of_ne_zero c N hc j)) _

end UnitSeq

/-! ### The leading line in `ℤ ^ (m + 1)` (Lemma 11.45.1, parts 3 and 4) -/

section Vec

variable {κ : Type*} {Γ : Type*} [AddCommGroup Γ]

/-- The exponent `(A, l)` of `x ^ A t ^ l` as a vector of `ℤ ^ (m + 1)`, with the index `none` for `t`. This is the form of the exponents in `Singularity.T7NewtonHeight`. -/
def toVec (a : (κ → ℤ) × ℕ) : Option κ → ℤ :=
  fun o => o.elim (a.2 : ℤ) a.1

theorem toVec_injective : Function.Injective (toVec (κ := κ)) := by
  intro a b h
  have h1 : a.1 = b.1 := funext fun i => congrFun h (some i)
  have h2 : (a.2 : ℤ) = b.2 := congrFun h none
  exact Prod.ext h1 (by exact_mod_cast h2)

/-- The embedding `toVec`. -/
def toVecEmb : (κ → ℤ) × ℕ ↪ (Option κ → ℤ) :=
  ⟨toVec, toVec_injective⟩

/-- **The weight on `ℤ ^ (m + 1)`** with the value `τ` at `t`. On the exponents of `Singularity.T7NewtonHeight` it is the weight `w_{1,j}` of the chart `j`. -/
def optWeight (w : (κ → ℤ) →+ Γ) (τ : Γ) : (Option κ → ℤ) →+ Γ :=
  AddMonoidHom.mk' (fun α => w (fun i => α (some i)) + α none • τ) fun α β => by
    have h : (fun i => (α + β) (some i)) = (fun i => α (some i)) + fun i => β (some i) := rfl
    show w (fun i => (α + β) (some i)) + (α + β) none • τ =
      (w (fun i => α (some i)) + α none • τ) + (w (fun i => β (some i)) + β none • τ)
    rw [h, map_add, Pi.add_apply, add_zsmul]
    abel

theorem optWeight_toVec (w : (κ → ℤ) →+ Γ) (τ : Γ) (a : (κ → ℤ) × ℕ) :
    optWeight w τ (toVec a) = rowWeight w τ a := by
  show w (fun i => a.1 i) + ((a.2 : ℤ)) • τ = w a.1 + a.2 • τ
  rw [natCast_zsmul]

end Vec

section Bridge

variable {κ : Type*} {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] {k : Type*} [Field k]

/-- The exponents of `P` as a finite set of `ℤ ^ (m + 1)`. -/
def lineData (P : k[(κ → ℤ) × ℕ]) : Finset (Option κ → ℤ) :=
  P.coeff.support.map toVecEmb

/-- The coefficients of `P` as a function on `ℤ ^ (m + 1)`. -/
noncomputable def lineCoeff (P : k[(κ → ℤ) × ℕ]) (α : Option κ → ℤ) : k :=
  P.coeff (fun i => α (some i), (α none).toNat)

theorem lineCoeff_toVec (P : k[(κ → ℤ) × ℕ]) (a : (κ → ℤ) × ℕ) :
    lineCoeff P (toVec a) = P.coeff a := by
  show P.coeff (fun i => a.1 i, ((a.2 : ℤ)).toNat) = P.coeff a
  simp

omit [AddCommGroup Γ] in
theorem leadingLine_map {A B : Type*} (W : B → Γ) (f : A ↪ B) (S : Finset A) :
    leadingLine W (S.map f) = (leadingLine (W ∘ f) S).map f := by
  ext b
  constructor
  · intro hb'
    obtain ⟨hb, h⟩ := mem_leadingLine.1 hb'
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hb
    exact mem_map.2
      ⟨a, mem_leadingLine.2 ⟨ha, fun a' ha' => h (f a') (mem_map_of_mem f ha')⟩, rfl⟩
  · intro hb'
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hb'
    obtain ⟨ha, h⟩ := mem_leadingLine.1 ha
    refine mem_leadingLine.2 ⟨mem_map_of_mem f ha, fun b' hb' => ?_⟩
    obtain ⟨a', ha', rfl⟩ := mem_map.1 hb'
    exact h a' ha'

theorem leadingLine_lineData (w : (κ → ℤ) →+ Γ) (τ : Γ) (P : k[(κ → ℤ) × ℕ]) :
    leadingLine (optWeight w τ) (lineData P) =
      (leadingLine (rowWeight w τ) P.coeff.support).map toVecEmb := by
  have h : (⇑(optWeight w τ) ∘ ⇑toVecEmb) = ⇑(rowWeight w τ) :=
    funext fun a => optWeight_toVec w τ a
  rw [lineData, leadingLine_map, h]

/-- The height of the leading line is at most `d` if each exponent of `P` has `l ≤ d`. -/
theorem height_le_of_suppIn {P : k[(κ → ℤ) × ℕ]} {d : ℕ} (hP : SuppIn (fun a => a.2 ≤ d) P)
    (w : (κ → ℤ) →+ Γ) (τ : Γ) : height none (leadingLine (optWeight w τ) (lineData P)) ≤ d := by
  refine Finset.sup_le fun α hα => ?_
  obtain ⟨a, ha, rfl⟩ := mem_map.1 (mem_leadingLine.1 hα).1
  show ((a.2 : ℤ)).toNat ≤ d
  simpa using hP a ha

variable {ι κ' : Type*} (bs : Module.Basis (Option κ') ℤ (ι → ℤ)) {w : (ι → ℤ) →+ Γ}
  {F F' : Finset (ι → ℤ)} {u u' : (ι → ℤ) → k} {α₀ : ι → ℤ} {a : k}

/-- If two finite sets have the same leading line, with coefficients that differ by the factor `a`, then their polynomials `q` differ by the factor `a`. -/
theorem linePoly_eq_C_mul (hF : leadingLine w F' = leadingLine w F)
    (hu : ∀ α ∈ leadingLine w F, u' α = a * u α) :
    linePoly bs w F' u' α₀ = Polynomial.C a * linePoly bs w F u α₀ := by
  rw [linePoly, linePoly, hF, mul_sum]
  refine sum_congr rfl fun α hα => ?_
  rw [hu α hα, Polynomial.C_mul, mul_assoc]

/-- The nondegeneracy depends only on the leading line and on its polynomial `q` up to a factor `a ≠ 0`. -/
theorem isDegenerate_congr {p : ℕ} {c : k} (ha : a ≠ 0) (hF : leadingLine w F' = leadingLine w F)
    (hu : ∀ α ∈ leadingLine w F, u' α = a * u α) :
    IsDegenerate bs p w F' u' α₀ c ↔ IsDegenerate bs p w F u α₀ c := by
  have h : ∀ x y : k, (chartC bs α₀ : k) * (a * x) + c * (a * y) =
      a * ((chartC bs α₀ : k) * x + c * y) := fun x y => by ring
  simp only [IsDegenerate, linePoly_eq_C_mul bs hF hu, Polynomial.derivative_C_mul,
    Polynomial.eval_mul, Polynomial.eval_C, h, mul_eq_zero, ha, false_or]

end Bridge

section Indep

variable {κ : Type*} {k : Type*} [Field k] {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] (n : ℕ → κ → ℤ) (c : ℕ → k) (N : ℕ → ℕ) {p : ℕ} [Fact p.Prime]
  [CharP k p] {w : (κ → ℤ) →+ Γ}

theorem leadingLine_lineData_toricSeq (hn : ∀ i, 0 < w (n i)) (hc : ∀ i, c i ≠ 0)
    (F₀ : k[(κ → ℤ) × ℕ]) (j : ℕ) :
    leadingLine (optWeight w (w (n j))) (lineData (piPart p (toricSeq n c N p F₀ j))) =
      leadingLine (optWeight w (w (n j))) (lineData (piPart p (taylorPoly n c F₀ j))) := by
  rw [leadingLine_lineData, leadingLine_lineData, leadingLine_piPart_toricSeq n c N hn hc]

theorem lineCoeff_toricSeq (hn : ∀ i, 0 < w (n i)) (F₀ : k[(κ → ℤ) × ℕ]) (j : ℕ)
    {α : Option κ → ℤ}
    (hα : α ∈ leadingLine (optWeight w (w (n j))) (lineData (piPart p (taylorPoly n c F₀ j)))) :
    lineCoeff (piPart p (toricSeq n c N p F₀ j)) α =
      (∏ i ∈ range j, c i ^ N i) ^ p * lineCoeff (piPart p (taylorPoly n c F₀ j)) α := by
  rw [leadingLine_lineData] at hα
  obtain ⟨a, ha, rfl⟩ := mem_map.1 hα
  exact (lineCoeff_toVec _ a).trans
    ((coeff_piPart_toricSeq n c N hn F₀ j ha).trans
      (congrArg (fun x => (∏ i ∈ range j, c i ^ N i) ^ p * x) (lineCoeff_toVec _ a).symm))

/-- **Lemma 11.45.1, part 3** (Volume 9 of the handbook). The pair `j` of the formal toric process is degenerate for the residue `c'` if and only if the leading line of `π(Ψ_j)` is degenerate for `c'`. Here `bs` is the basis of the chart, for example `chainBasis (n j)`. -/
theorem isDegenerate_toricSeq_iff [Fintype κ] (bs : Module.Basis (Option κ) ℤ (Option κ → ℤ))
    (hn : ∀ i, 0 < w (n i)) (hc : ∀ i, c i ≠ 0) (F₀ : k[(κ → ℤ) × ℕ]) (j : ℕ)
    {α₀ : Option κ → ℤ} {c' : k} :
    IsDegenerate bs p (optWeight w (w (n j))) (lineData (piPart p (toricSeq n c N p F₀ j)))
        (lineCoeff (piPart p (toricSeq n c N p F₀ j))) α₀ c' ↔
      IsDegenerate bs p (optWeight w (w (n j))) (lineData (piPart p (taylorPoly n c F₀ j)))
        (lineCoeff (piPart p (taylorPoly n c F₀ j))) α₀ c' :=
  isDegenerate_congr bs (pow_ne_zero _ (prod_ne_zero_of_ne_zero c N hc j))
    (leadingLine_lineData_toricSeq n c N hn hc F₀ j)
    fun _ hα => lineCoeff_toricSeq n c N hn F₀ j hα

/-- **Lemma 11.45.1, part 3, the last claim** (Volume 9 of the handbook). For two families of choices `N` and `N'`, the pairs `j` have the same leading line, so the same kind and the same height, and one is degenerate if and only if the other is. So these data do not depend on the choices `N_i`. -/
theorem toricSeq_indep [Fintype κ] (bs : Module.Basis (Option κ) ℤ (Option κ → ℤ))
    (N' : ℕ → ℕ) (hn : ∀ i, 0 < w (n i)) (hc : ∀ i, c i ≠ 0) (F₀ : k[(κ → ℤ) × ℕ]) (j : ℕ)
    {α₀ : Option κ → ℤ} {c' : k} :
    leadingLine (optWeight w (w (n j))) (lineData (piPart p (toricSeq n c N p F₀ j))) =
        leadingLine (optWeight w (w (n j))) (lineData (piPart p (toricSeq n c N' p F₀ j))) ∧
      (IsDegenerate bs p (optWeight w (w (n j))) (lineData (piPart p (toricSeq n c N p F₀ j)))
          (lineCoeff (piPart p (toricSeq n c N p F₀ j))) α₀ c' ↔
        IsDegenerate bs p (optWeight w (w (n j))) (lineData (piPart p (toricSeq n c N' p F₀ j)))
          (lineCoeff (piPart p (toricSeq n c N' p F₀ j))) α₀ c') :=
  ⟨(leadingLine_lineData_toricSeq n c N hn hc F₀ j).trans
      (leadingLine_lineData_toricSeq n c N' hn hc F₀ j).symm,
    (isDegenerate_toricSeq_iff n c N bs hn hc F₀ j).trans
      (isDegenerate_toricSeq_iff n c N' bs hn hc F₀ j).symm⟩

omit [Fact p.Prime] [CharP k p] [IsOrderedAddMonoid Γ] [LinearOrder Γ] in
theorem suppIn_row_le_pow {Y : k[(κ → ℤ) × ℕ]} (hY : SuppIn (fun b => b.2 ≤ 1) Y) (l : ℕ) :
    SuppIn (fun b => b.2 ≤ l) (Y ^ l) := by
  induction l with
  | zero =>
    rw [pow_zero]
    exact suppIn_one (by simp)
  | succ l ih =>
    rw [pow_succ]
    refine ih.mul hY fun a b ha hb => ?_
    rw [Prod.snd_add]
    omega

omit [Fact p.Prime] [CharP k p] [IsOrderedAddMonoid Γ] [LinearOrder Γ] in
/-- The degree of `Ψ_j` in `T` is at most the degree of `F₀` in `t`. -/
theorem suppIn_row_taylorPoly {F₀ : k[(κ → ℤ) × ℕ]} {d : ℕ} (hd : SuppIn (fun a => a.2 ≤ d) F₀)
    (j : ℕ) : SuppIn (fun a => a.2 ≤ d) (taylorPoly n c F₀ j) := by
  have hY : SuppIn (fun b => b.2 ≤ 1) (arcPart n c j + single (arcM n j, 1) (1 : k)) :=
    (suppIn_sum _ _ fun i _ => suppIn_single (by simp) _).add (suppIn_single (S := fun b : (κ → ℤ) × ℕ => b.2 ≤ 1) le_rfl _)
  rw [taylorPoly, substT_eq_sum]
  refine suppIn_sum _ _ fun a ha => ?_
  refine (suppIn_single (S := fun b => b.2 = 0) rfl _).mul (suppIn_row_le_pow hY a.2) ?_
  intro b e hb he
  rw [Prod.snd_add, hb, zero_add]
  exact he.trans (hd a ha)

omit [Fact p.Prime] [CharP k p] [IsOrderedAddMonoid Γ] [LinearOrder Γ] in
theorem suppIn_of_piPart {S : (κ → ℤ) × ℕ → Prop} {P : k[(κ → ℤ) × ℕ]} (h : SuppIn S P) :
    SuppIn S (piPart p P) := by
  intro a ha
  apply h a
  rw [Finsupp.mem_support_iff] at ha ⊢
  rw [coeff_piPart] at ha
  intro h0
  simp [h0] at ha

/-- **Lemma 11.45.1, part 4, the first claim** (Volume 9 of the handbook). If each exponent `(A, l)` of `F₀` has `l ≤ d`, then the height `h_j` of the leading line of `F_j'` is at most `d`. -/
theorem height_toricSeq_le (hn : ∀ i, 0 < w (n i)) (hc : ∀ i, c i ≠ 0) {F₀ : k[(κ → ℤ) × ℕ]}
    {d : ℕ} (hd : SuppIn (fun a => a.2 ≤ d) F₀) (j : ℕ) :
    height none (leadingLine (optWeight w (w (n j)))
      (lineData (piPart p (toricSeq n c N p F₀ j)))) ≤ d := by
  rw [leadingLine_lineData_toricSeq n c N hn hc]
  exact height_le_of_suppIn (suppIn_of_piPart (suppIn_row_taylorPoly n c hd j)) _ _

end Indep

end T7BoundedArcs

end Singularity
