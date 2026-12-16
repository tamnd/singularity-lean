/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.DerivationGradings
import Mathlib.FieldTheory.Perfect

/-!
# The subring `R^p[x]` and the derivations of a `p`-basis of a ring

This file is general algebra for Target T7 (tamnd/singularity-lean#685, item B3.1). Let `R` be a commutative ring of characteristic `p`, with `p` prime, and let `x : ι → R` be a finite family. The monomials `x^c` with `c ∈ {0, …, p - 1}^ι` are `taylorMonomial x c` of `Singularity/Algebra/DerivationGradings.lean`.

The set of the sums `∑_c g_c ^ p x^c` is a subring of `R`. It is the subring `R^p[x]` that the `p`-th powers and the `x_i` generate. We call `x` a `p`-basis of `R` (`IsRingPBasis`) if this subring is `R` and the coefficients `g_c ^ p` are unique. This is Definition 6.2.1 of Volume 1 of the handbook for a ring in place of a field. For each `p`-basis and each `i` there is a unique derivation `∂_i` of `R` with `∂_i x_j = δ_{ij}`. This is the existence half of Volume 1, Theorem 6.2.3, for a ring. The file `Singularity/Algebra/PBasisExistence.lean` proves it for a field.

## Main definitions

* `Singularity.frobeniusAdjoin p x`: the subring of the sums `∑_c g_c ^ p x^c`.
* `Singularity.IsRingPBasis p x`: the family `x` is a `p`-basis of `R`.
* `Singularity.monomialDeriv x i e`: the element `e_i x^{e - e_i}`, the value of `∂_i` at `x^e`.
* `Singularity.IsRingPBasis.derivation`: the derivation `∂_i` of a `p`-basis.

## Main results

* `Singularity.mem_frobeniusAdjoin`: the elements of `frobeniusAdjoin p x` are the sums `∑_c g_c ^ p x^c`.
* `Singularity.taylorMonomial_mem_frobeniusAdjoin`, `Singularity.coord_mem_frobeniusAdjoin` and `Singularity.pow_mem_frobeniusAdjoin`: each monomial `x^e`, each `x_i` and each `p`-th power is in `frobeniusAdjoin p x`.
* `Singularity.map_mem_frobeniusAdjoin`: a ring map sends `frobeniusAdjoin p x` into `frobeniusAdjoin p (φ ∘ x)`.
* `Singularity.derivation_eq_zero_of_mem_frobeniusAdjoin`: a derivation that kills all the `x_i` kills `frobeniusAdjoin p x`.
* `Singularity.IsRingPBasis.derivation_coord`: `∂_i x_j = δ_{ij}`.
* `Singularity.IsRingPBasis.derivation_pow_mul_taylorMonomial`: `∂_i (b^p x^e) = b^p e_i x^{e - e_i}` for each exponent `e`.

## The proof

The sums `∑_c g_c ^ p x^c` are closed under addition, because `(g + g')^p = g^p + g'^p` in characteristic `p`. They contain each monomial `x^e`: write `e = p q + r` with `0 ≤ r_l < p`, then `x^e = (x^q)^p x^r`. A product of two sums is a sum of terms `(g_c g'_d)^p x^{c + d}`, so the sums are a subring.

For a `p`-basis define `∂_i (∑_c g_c ^ p x^c) = ∑_c g_c ^ p c_i x^{c - e_i}`. This is well defined because the `g_c ^ p` are unique. The map is additive, and it is linear over the `p`-th powers. The key step is the formula `∂_i (b^p x^e) = b^p e_i x^{e - e_i}` for each exponent `e`, also when some `e_l ≥ p`. With `e = p q + r` we have `e_i = r_i` in `R`, and `x^{e - e_i} = (x^q)^p x^{r - e_i}` when `r_i ≥ 1`. The Leibniz rule for two terms is then the identity `(c_i + d_i) y^{c_i + d_i - 1} = c_i y^{c_i - 1} y^{d_i} + d_i y^{c_i} y^{d_i - 1}`, and it extends to all elements by additivity. The derivation is linear over a ring `k` if each element of `k` maps to a `p`-th power, for example if `k` is perfect.

## References

* Volume 1, Section 6.2 of the handbook: Definition 6.2.1 and Theorem 6.2.3.
* Volume 5, Section 4.4 of the handbook: Lemma 4.4.1.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Finset

namespace Singularity

section Monomials

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- The monomial `x^{e_i}` is `x_i`. -/
theorem taylorMonomial_single (x : ι → R) (i : ι) : taylorMonomial x (Pi.single i 1) = x i := by
  rw [taylorMonomial, Fintype.prod_eq_single i fun l hl => by simp [hl]]
  simp

omit [DecidableEq ι] in
/-- `x^{c + d} = x^c x^d`. -/
theorem taylorMonomial_add (x : ι → R) (c d : ι → ℕ) :
    taylorMonomial x (c + d) = taylorMonomial x c * taylorMonomial x d := by
  rw [taylorMonomial, taylorMonomial, taylorMonomial, ← prod_mul_distrib]
  simp only [Pi.add_apply, pow_add]

omit [DecidableEq ι] in
/-- `(x^q)^n x^r = x^{n q + r}`. -/
theorem taylorMonomial_pow_mul (x : ι → R) (n : ℕ) (q r : ι → ℕ) :
    taylorMonomial x q ^ n * taylorMonomial x r = taylorMonomial x fun l => q l * n + r l := by
  rw [taylorMonomial, taylorMonomial, taylorMonomial, ← prod_pow, ← prod_mul_distrib]
  exact prod_congr rfl fun l _ => by rw [← pow_mul, ← pow_add]

/-- `x^{update e i n} = x_i^n x^{update e i 0}`. -/
theorem taylorMonomial_update_eq_mul (x : ι → R) (e : ι → ℕ) (i : ι) (n : ℕ) :
    taylorMonomial x (Function.update e i n) =
      x i ^ n * taylorMonomial x (Function.update e i 0) := by
  rw [← taylorMonomial_update x (Function.update e i 0) i n (Function.update_self i 0 e),
    Function.update_idem]

/-- The element `e_i x^{e - e_i}`: the value of `∂/∂x_i` at the monomial `x^e`. -/
def monomialDeriv (x : ι → R) (i : ι) (e : ι → ℕ) : R :=
  (e i : R) * taylorMonomial x (Function.update e i (e i - 1))

/-- `e_i x^{e - e_i} = e_i x_i^{e_i - 1} x^{update e i 0}`. -/
theorem monomialDeriv_eq (x : ι → R) (i : ι) (e : ι → ℕ) :
    monomialDeriv x i e =
      (e i : R) * x i ^ (e i - 1) * taylorMonomial x (Function.update e i 0) := by
  rw [monomialDeriv, taylorMonomial_update_eq_mul, mul_assoc]

omit [Fintype ι] [DecidableEq ι] in
/-- The Leibniz rule for powers: `(a + b) y^{a + b - 1} = y^a (b y^{b - 1}) + y^b (a y^{a - 1})`. -/
theorem natCast_add_mul_pow_sub_one (y : R) (a b : ℕ) :
    ((a + b : ℕ) : R) * y ^ (a + b - 1) =
      y ^ a * ((b : R) * y ^ (b - 1)) + y ^ b * ((a : R) * y ^ (a - 1)) := by
  rcases a with _ | a <;> rcases b with _ | b
  · simp
  · simp
  · simp
  · rw [show a + 1 + (b + 1) - 1 = a + b + 1 by omega, Nat.add_sub_cancel, Nat.add_sub_cancel]
    push_cast
    ring

/-- The Leibniz rule for monomials: `∂_i x^{c + d} = x^c ∂_i x^d + x^d ∂_i x^c`. -/
theorem monomialDeriv_add (x : ι → R) (i : ι) (c d : ι → ℕ) :
    monomialDeriv x i (c + d) =
      taylorMonomial x c * monomialDeriv x i d + taylorMonomial x d * monomialDeriv x i c := by
  have hu : Function.update (c + d) i 0 = Function.update c i 0 + Function.update d i 0 := by
    ext l
    rcases eq_or_ne l i with rfl | hl
    · simp
    · simp [Function.update_of_ne hl]
  rw [monomialDeriv_eq, monomialDeriv_eq, monomialDeriv_eq, hu, taylorMonomial_add,
    taylorMonomial_eq_mul x c i, taylorMonomial_eq_mul x d i, Pi.add_apply]
  have h := natCast_add_mul_pow_sub_one (x i) (c i) (d i)
  linear_combination taylorMonomial x (Function.update c i 0) *
    taylorMonomial x (Function.update d i 0) * h

end Monomials

section FrobeniusAdjoin

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] [CharP R p]

/-- The sums `∑_c g_c ^ p x^c` are closed under finite sums. -/
theorem exists_sum_pow_mul_of_sum {x : ι → R} {T : Type*} (s : Finset T) (f : T → R)
    (hf : ∀ t ∈ s, ∃ g : (ι → Fin p) → R,
      f t = ∑ c, g c ^ p * taylorMonomial x fun l => (c l : ℕ)) :
    ∃ g : (ι → Fin p) → R, ∑ t ∈ s, f t = ∑ c, g c ^ p * taylorMonomial x fun l => (c l : ℕ) := by
  classical
  have hp := (Fact.out : p.Prime)
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [zero_pow hp.ne_zero]⟩
  | insert t s ht ih =>
    obtain ⟨g, hg⟩ := hf t (mem_insert_self t s)
    obtain ⟨g', hg'⟩ := ih fun t' ht' => hf t' (mem_insert_of_mem ht')
    refine ⟨g + g', ?_⟩
    rw [sum_insert ht, hg, hg', ← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [Pi.add_apply, add_pow_char, add_mul]

omit [Fact p.Prime] [CharP R p] in
/-- A sum `∑_c g_c ^ p x^c` times a `p`-th power `a ^ p` is again such a sum. -/
theorem exists_sum_pow_mul_of_pow_mul {x : ι → R} (a : R) {f : R}
    (hf : ∃ g : (ι → Fin p) → R, f = ∑ c, g c ^ p * taylorMonomial x fun l => (c l : ℕ)) :
    ∃ g : (ι → Fin p) → R, a ^ p * f = ∑ c, g c ^ p * taylorMonomial x fun l => (c l : ℕ) := by
  obtain ⟨g, rfl⟩ := hf
  refine ⟨fun c => a * g c, ?_⟩
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_pow, mul_assoc]

omit [CharP R p] in
/-- Each monomial `x^e` is a sum `∑_c g_c ^ p x^c`: with `e = p q + r` and `0 ≤ r_l < p`, we have `x^e = (x^q)^p x^r`. -/
theorem exists_sum_pow_mul_taylorMonomial (x : ι → R) (e : ι → ℕ) :
    ∃ g : (ι → Fin p) → R,
      taylorMonomial x e = ∑ c, g c ^ p * taylorMonomial x fun l => (c l : ℕ) := by
  have hp := (Fact.out : p.Prime)
  let r : ι → Fin p := fun l => ⟨e l % p, Nat.mod_lt _ hp.pos⟩
  refine ⟨fun c => if c = r then taylorMonomial x (fun l => e l / p) else 0, ?_⟩
  rw [sum_eq_single r]
  · simp only [↓reduceIte]
    rw [taylorMonomial_pow_mul]
    congr 1
    funext l
    exact (Nat.div_add_mod' (e l) p).symm
  · intro c _ hc
    simp only [ite_eq_right hc, zero_pow hp.ne_zero, zero_mul]
  · intro h
    exact absurd (mem_univ r) h

/-- The subring `R^p[x]` of the sums `∑_c g_c ^ p x^c`, `c ∈ {0, …, p - 1}^ι`. -/
def frobeniusAdjoin (x : ι → R) : Subring R where
  carrier := {f | ∃ g : (ι → Fin p) → R, f = ∑ c, g c ^ p * taylorMonomial x fun l => (c l : ℕ)}
  zero_mem' := ⟨0, by simp [zero_pow (Fact.out : p.Prime).ne_zero]⟩
  one_mem' := by
    simpa [taylorMonomial] using exists_sum_pow_mul_taylorMonomial p x 0
  add_mem' := by
    rintro f f' ⟨g, rfl⟩ ⟨g', rfl⟩
    refine ⟨g + g', ?_⟩
    rw [← sum_add_distrib]
    exact sum_congr rfl fun c _ => by rw [Pi.add_apply, add_pow_char, add_mul]
  neg_mem' := by
    intro f hf
    simpa [neg_one_pow_char R p] using exists_sum_pow_mul_of_pow_mul p (-1) hf
  mul_mem' := by
    rintro f f' ⟨g, rfl⟩ ⟨g', rfl⟩
    rw [sum_mul_sum, ← sum_product']
    refine exists_sum_pow_mul_of_sum p _ _ fun cd _ => ?_
    have h : g cd.1 ^ p * taylorMonomial x (fun l => (cd.1 l : ℕ)) *
        (g' cd.2 ^ p * taylorMonomial x fun l => (cd.2 l : ℕ)) =
        (g cd.1 * g' cd.2) ^ p *
          taylorMonomial x ((fun l => (cd.1 l : ℕ)) + fun l => (cd.2 l : ℕ)) := by
      rw [mul_pow, taylorMonomial_add]
      ring
    rw [h]
    exact exists_sum_pow_mul_of_pow_mul p _ (exists_sum_pow_mul_taylorMonomial p x _)

variable {p}

/-- The elements of `frobeniusAdjoin p x` are the sums `∑_c g_c ^ p x^c`. -/
theorem mem_frobeniusAdjoin {x : ι → R} {f : R} :
    f ∈ frobeniusAdjoin p x ↔
      ∃ g : (ι → Fin p) → R, f = ∑ c, g c ^ p * taylorMonomial x fun l => (c l : ℕ) :=
  Iff.rfl

variable (p)

/-- Each monomial `x^e` is in `frobeniusAdjoin p x`. -/
theorem taylorMonomial_mem_frobeniusAdjoin (x : ι → R) (e : ι → ℕ) :
    taylorMonomial x e ∈ frobeniusAdjoin p x :=
  exists_sum_pow_mul_taylorMonomial p x e

/-- Each `x_i` is in `frobeniusAdjoin p x`. -/
theorem coord_mem_frobeniusAdjoin (x : ι → R) (i : ι) : x i ∈ frobeniusAdjoin p x := by
  rw [← taylorMonomial_single x i]
  exact taylorMonomial_mem_frobeniusAdjoin p x _

/-- An element of `frobeniusAdjoin p x` times a `p`-th power is in `frobeniusAdjoin p x`. -/
theorem pow_mul_mem_frobeniusAdjoin {x : ι → R} (a : R) {f : R} (hf : f ∈ frobeniusAdjoin p x) :
    a ^ p * f ∈ frobeniusAdjoin p x :=
  exists_sum_pow_mul_of_pow_mul p a hf

/-- Each `p`-th power is in `frobeniusAdjoin p x`. -/
theorem pow_mem_frobeniusAdjoin (x : ι → R) (a : R) : a ^ p ∈ frobeniusAdjoin p x := by
  simpa using pow_mul_mem_frobeniusAdjoin p a (Subring.one_mem (frobeniusAdjoin p x))

/-- A ring map `φ` sends `frobeniusAdjoin p x` into `frobeniusAdjoin p (φ ∘ x)`. -/
theorem map_mem_frobeniusAdjoin {S : Type*} [CommRing S] [CharP S p] (φ : R →+* S) {x : ι → R}
    {f : R} (hf : f ∈ frobeniusAdjoin p x) : φ f ∈ frobeniusAdjoin p fun i => φ (x i) := by
  obtain ⟨g, rfl⟩ := hf
  refine ⟨fun c => φ (g c), ?_⟩
  rw [map_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [map_mul, map_pow, taylorMonomial, taylorMonomial, map_prod]
  simp only [map_pow]

omit [Fact p.Prime] [CharP R p] in
/-- A derivation that kills all the `x_i` kills each monomial `x^e`. -/
theorem derivation_taylorMonomial_eq_zero_of_forall {k M : Type*} [CommRing k] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] (E : Derivation k R M)
    {x : ι → R} (hE : ∀ j, E (x j) = 0) (e : ι → ℕ) : E (taylorMonomial x e) = 0 := by
  suffices h : ∀ s : Finset ι, E (∏ l ∈ s, x l ^ e l) = 0 from h univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert l s hl ih =>
    rw [prod_insert hl, Derivation.leibniz, ih, Derivation.leibniz_pow, hE l]
    simp

/-- A derivation that kills all the `x_i` kills `frobeniusAdjoin p x`. -/
theorem derivation_eq_zero_of_mem_frobeniusAdjoin {k : Type*} [CommRing k] [Algebra k R]
    (E : Derivation k R R) {x : ι → R} (hE : ∀ j, E (x j) = 0) {f : R}
    (hf : f ∈ frobeniusAdjoin p x) : E f = 0 := by
  obtain ⟨g, rfl⟩ := hf
  rw [map_sum]
  refine sum_eq_zero fun c _ => ?_
  rw [Derivation.leibniz, derivation_taylorMonomial_eq_zero_of_forall E hE, Derivation.leibniz_pow,
    nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, smul_zero, smul_zero, add_zero]

end FrobeniusAdjoin

section PBasis

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] [CharP R p]

/-- The family `x` is a `p`-basis of the ring `R` (Volume 1, Definition 6.2.1 of the handbook, for a ring). Each element of `R` is a sum `∑_c g_c ^ p x^c` over `c ∈ {0, …, p - 1}^ι`, and the coefficients `g_c ^ p` are unique. So the monomials `x^c` are a basis of `R` over the subring of the `p`-th powers. -/
structure IsRingPBasis (x : ι → R) : Prop where
  /-- Each element is a sum `∑_c g_c ^ p x^c`. -/
  mem : ∀ f, f ∈ frobeniusAdjoin p x
  /-- The coefficients `g_c ^ p` are unique. -/
  unique : ∀ g g' : (ι → Fin p) → R,
    ∑ c, g c ^ p * taylorMonomial x (fun l => (c l : ℕ)) =
      ∑ c, g' c ^ p * taylorMonomial x (fun l => (c l : ℕ)) → ∀ c, g c ^ p = g' c ^ p

omit [Fact p.Prime] in
/-- `(x^q)^p ∂_i x^r = ∂_i x^{p q + r}`: the formula for the monomial `x^{p q + r}` in characteristic `p`. -/
theorem pow_mul_monomialDeriv (x : ι → R) (i : ι) (q r : ι → ℕ) :
    taylorMonomial x q ^ p * monomialDeriv x i r = monomialDeriv x i (fun l => q l * p + r l) := by
  rcases Nat.eq_zero_or_pos (r i) with hr | hr
  · simp [monomialDeriv, hr]
  · have hcast : ((q i * p + r i : ℕ) : R) = (r i : R) := by
      push_cast
      rw [CharP.cast_eq_zero R p, mul_zero, zero_add]
    simp only [monomialDeriv]
    rw [hcast, mul_left_comm, taylorMonomial_pow_mul]
    congr 2
    funext l
    rcases eq_or_ne l i with rfl | hl
    · simp only [Function.update_self]
      omega
    · simp only [Function.update_of_ne hl]

namespace IsRingPBasis

variable {p} {x : ι → R} (hB : IsRingPBasis p x)
include hB

/-- The derivation `∂_i` of a `p`-basis as a function: `∑_c g_c ^ p x^c ↦ ∑_c g_c ^ p c_i x^{c - e_i}`. -/
noncomputable def derivFun (i : ι) (f : R) : R :=
  ∑ c, (mem_frobeniusAdjoin.mp (hB.mem f)).choose c ^ p * monomialDeriv x i fun l => (c l : ℕ)

/-- The value of `∂_i` does not depend on the choice of the coefficients. -/
theorem derivFun_eq (i : ι) {f : R} {g : (ι → Fin p) → R}
    (hf : f = ∑ c, g c ^ p * taylorMonomial x fun l => (c l : ℕ)) :
    hB.derivFun i f = ∑ c, g c ^ p * monomialDeriv x i fun l => (c l : ℕ) := by
  have h := hB.unique _ g ((mem_frobeniusAdjoin.mp (hB.mem f)).choose_spec.symm.trans hf)
  exact sum_congr rfl fun c _ => by rw [h c]

/-- `∂_i` is additive. -/
theorem derivFun_add (i : ι) (f f' : R) :
    hB.derivFun i (f + f') = hB.derivFun i f + hB.derivFun i f' := by
  obtain ⟨g, hg⟩ := hB.mem f
  obtain ⟨g', hg'⟩ := hB.mem f'
  have hs : f + f' = ∑ c, (g + g') c ^ p * taylorMonomial x fun l => (c l : ℕ) := by
    rw [hg, hg', ← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [Pi.add_apply, add_pow_char, add_mul]
  rw [hB.derivFun_eq i hs, hB.derivFun_eq i hg, hB.derivFun_eq i hg', ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [Pi.add_apply, add_pow_char, add_mul]

/-- `∂_i` is linear over the `p`-th powers. -/
theorem derivFun_pow_mul (i : ι) (a f : R) :
    hB.derivFun i (a ^ p * f) = a ^ p * hB.derivFun i f := by
  obtain ⟨g, hg⟩ := hB.mem f
  have hs : a ^ p * f = ∑ c, (fun c => a * g c) c ^ p * taylorMonomial x fun l => (c l : ℕ) := by
    rw [hg, mul_sum]
    exact sum_congr rfl fun c _ => by rw [mul_pow, mul_assoc]
  rw [hB.derivFun_eq i hs, hB.derivFun_eq i hg, mul_sum]
  exact sum_congr rfl fun c _ => by rw [mul_pow, mul_assoc]

/-- **The formula for one term**: `∂_i (b^p x^e) = b^p e_i x^{e - e_i}` for each exponent `e`, also when some `e_l ≥ p`. -/
theorem derivFun_pow_mul_taylorMonomial (i : ι) (b : R) (e : ι → ℕ) :
    hB.derivFun i (b ^ p * taylorMonomial x e) = b ^ p * monomialDeriv x i e := by
  have hp := (Fact.out : p.Prime)
  let r : ι → Fin p := fun l => ⟨e l % p, Nat.mod_lt _ hp.pos⟩
  let g : (ι → Fin p) → R := fun c => if c = r then b * taylorMonomial x (fun l => e l / p) else 0
  have hgr : g r = b * taylorMonomial x (fun l => e l / p) := ite_eq_left rfl
  have hsum : ∀ F : (ι → Fin p) → R, ∑ c, g c ^ p * F c = g r ^ p * F r := by
    intro F
    refine sum_eq_single r (fun c _ hc => ?_) (fun h => absurd (mem_univ r) h)
    simp only [g, ite_eq_right hc, zero_pow hp.ne_zero, zero_mul]
  have hexp : (fun l => e l / p * p + (r l : ℕ)) = e := funext fun l => Nat.div_add_mod' (e l) p
  have he : b ^ p * taylorMonomial x e = ∑ c, g c ^ p * taylorMonomial x fun l => (c l : ℕ) := by
    rw [hsum, hgr, mul_pow, mul_assoc, taylorMonomial_pow_mul, hexp]
  rw [hB.derivFun_eq i he, hsum, hgr, mul_pow, mul_assoc, pow_mul_monomialDeriv, hexp]

/-- The Leibniz rule for `∂_i`. -/
theorem derivFun_mul (i : ι) (f f' : R) :
    hB.derivFun i (f * f') = f * hB.derivFun i f' + f' * hB.derivFun i f := by
  have hp := (Fact.out : p.Prime)
  have h0 : hB.derivFun i 0 = 0 := by
    simpa [zero_pow hp.ne_zero] using hB.derivFun_pow_mul i 0 0
  let A : R →+ R := ⟨⟨hB.derivFun i, h0⟩, hB.derivFun_add i⟩
  have hA : ∀ y, A y = hB.derivFun i y := fun _ => rfl
  obtain ⟨g, rfl⟩ := hB.mem f
  obtain ⟨g', rfl⟩ := hB.mem f'
  rw [hB.derivFun_eq i (g := g) rfl, hB.derivFun_eq i (g := g') rfl,
    mul_comm (∑ c, g' c ^ p * taylorMonomial x fun l => (c l : ℕ)), sum_mul_sum, sum_mul_sum,
    sum_mul_sum, ← sum_add_distrib, ← hA, map_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [map_sum, ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  have h : g c ^ p * taylorMonomial x (fun l => (c l : ℕ)) *
      (g' d ^ p * taylorMonomial x fun l => (d l : ℕ)) =
      (g c * g' d) ^ p * taylorMonomial x ((fun l => (c l : ℕ)) + fun l => (d l : ℕ)) := by
    rw [taylorMonomial_add, mul_pow]
    ring
  rw [hA, h, hB.derivFun_pow_mul_taylorMonomial, monomialDeriv_add, mul_pow]
  ring

/-- `∂_i x_j = δ_{ij}`. -/
theorem derivFun_coord (i j : ι) : hB.derivFun i (x j) = if i = j then 1 else 0 := by
  have h := hB.derivFun_pow_mul_taylorMonomial i 1 (Pi.single j 1)
  rw [one_pow, one_mul, one_mul, taylorMonomial_single] at h
  rw [h, monomialDeriv]
  rcases eq_or_ne i j with rfl | hij
  · have hu : Function.update (Pi.single i 1 : ι → ℕ) i ((Pi.single i 1 : ι → ℕ) i - 1) = 0 := by
      ext l
      rcases eq_or_ne l i with rfl | hl
      · simp
      · simp [hl]
    rw [hu, ite_eq_left rfl, Pi.single_eq_same]
    simp [taylorMonomial]
  · rw [ite_eq_right hij, Pi.single_eq_of_ne hij, Nat.cast_zero, zero_mul]

/-- **The derivation of a `p`-basis** (Volume 1, Theorem 6.2.3 of the handbook, the existence half, for a ring). Let `x` be a `p`-basis of `R` and let each element of `k` map to a `p`-th power in `R`. Then `∂_i` is a `k`-derivation of `R`. -/
noncomputable def derivation {k : Type*} [CommRing k] [Algebra k R]
    (hk : ∀ a : k, ∃ b : R, b ^ p = algebraMap k R a) (i : ι) : Derivation k R R :=
  Derivation.mk'
    { toFun := hB.derivFun i
      map_add' := hB.derivFun_add i
      map_smul' := fun a f => by
        obtain ⟨b, hb⟩ := hk a
        simp only [Algebra.smul_def, RingHom.id_apply, ← hb, hB.derivFun_pow_mul] }
    fun f f' => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
      exact hB.derivFun_mul i f f'

/-- The value of the derivation `∂_i` is `derivFun`. -/
theorem derivation_apply {k : Type*} [CommRing k] [Algebra k R]
    (hk : ∀ a : k, ∃ b : R, b ^ p = algebraMap k R a) (i : ι) (f : R) :
    hB.derivation hk i f = hB.derivFun i f :=
  rfl

/-- `∂_i x_j = δ_{ij}` for the derivations of a `p`-basis. -/
theorem derivation_coord {k : Type*} [CommRing k] [Algebra k R]
    (hk : ∀ a : k, ∃ b : R, b ^ p = algebraMap k R a) (i j : ι) :
    hB.derivation hk i (x j) = if i = j then 1 else 0 :=
  hB.derivFun_coord i j

/-- `∂_i (b^p x^e) = b^p e_i x^{e - e_i}` for the derivations of a `p`-basis. -/
theorem derivation_pow_mul_taylorMonomial {k : Type*} [CommRing k] [Algebra k R]
    (hk : ∀ a : k, ∃ b : R, b ^ p = algebraMap k R a) (i : ι) (b : R) (e : ι → ℕ) :
    hB.derivation hk i (b ^ p * taylorMonomial x e) = b ^ p * monomialDeriv x i e :=
  hB.derivFun_pow_mul_taylorMonomial i b e

end IsRingPBasis

omit [Fintype ι] [DecidableEq ι] [CharP R p] in
/-- If `k` is a perfect ring of characteristic `p`, then each element of `k` maps to a `p`-th power in a `k`-algebra. -/
theorem exists_pow_eq_algebraMap {k : Type*} [CommRing k] [Algebra k R] [CharP k p]
    [PerfectRing k p] (a : k) : ∃ b : R, b ^ p = algebraMap k R a := by
  obtain ⟨c, rfl⟩ := surjective_frobenius k p a
  exact ⟨algebraMap k R c, by rw [frobenius_def, map_pow]⟩

end PBasis

end Singularity
