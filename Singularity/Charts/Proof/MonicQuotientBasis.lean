/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Quotients by monic systems are free

Let `A` be a commutative ring and let `f₁, …, f_e ∈ A[X₁, …, X_e]` with `f_i - X_i^q` of total degree `< q`. Then `A[X] / (f₁, …, f_e)` is a free `A`-module with basis the classes of the standard monomials `X^α`, `α_i < q`.

## Main statements

* `Charts.monicQuotientBasis`: the basis of standard monomials of `A[X] / (f)`.
* `Charts.monicQuotientBasis_apply`: the basis vector at `α` is the class of `X^α`.
* `Charts.free_of_monic`, `Charts.finite_of_monic`: the quotient is free and finite over `A`.

## The proof

Write `h_i = f_i - X_i^q`. A reduction step sends a monomial `X^m` with some `m_i ≥ q` to `-X^(m - q e_i) h_i`, which has smaller total degree, and fixes the standard monomials. Its iterates stabilise, to an `A`-linear normal form `N` onto the span of the standard monomials with `p - N p ∈ (f)`. The normal form kills `(f)`: by induction on the degree of `u`, `N(X^u f_j) = 0`, since if the step at `X^u X_j^q` reduces at some `i ≠ j` then `u = X_i^q w` and both `N(X^w X_j^q h_i)` and `N(X^w X_i^q h_j)` are `-N(X^w h_i h_j)` by the induction hypothesis.
-/

namespace Singularity.Charts

open MvPolynomial

universe u

variable {A : Type u} [CommRing A]

namespace MonicQuotient

variable {e : ℕ} (q : ℕ) (f : Fin e → MvPolynomial (Fin e) A)

/-- A monomial is standard if all its exponents are below `q`. -/
private def IsStd (m : Fin e →₀ ℕ) : Prop := ∀ i, m i < q

open Classical in
/-- One reduction step on the monomial `X^m`. -/
private noncomputable def red (m : Fin e →₀ ℕ) : MvPolynomial (Fin e) A :=
  if hm : ∃ i, q ≤ m i then
    -(monomial (m - Finsupp.single hm.choose q) 1 * (f hm.choose - X hm.choose ^ q))
  else monomial m 1

/-- The reduction step as an `A`-linear map. -/
private noncomputable def ρ : MvPolynomial (Fin e) A →ₗ[A] MvPolynomial (Fin e) A :=
  (basisMonomials (Fin e) A).constr A (red q f)

/-- The exponent `α` as a monomial. -/
private noncomputable abbrev toF {q : ℕ} (α : Fin e → Fin q) : Fin e →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ)

/-- The class of the standard monomial `X^α`. -/
private noncomputable abbrev vec (α : Fin e → Fin q) : MvPolynomial (Fin e) A ⧸ Ideal.span (Set.range f) :=
  Ideal.Quotient.mk _ (monomial (toF α) 1)

/-- Every nonstandard monomial of `p` has degree `< k`. -/
private def Good (k : ℕ) (p : MvPolynomial (Fin e) A) : Prop :=
  ∀ m ∈ p.support, ¬IsStd q m → m.degree < k

variable {q f}

private lemma deg_eq (m : Fin e →₀ ℕ) : (m.sum fun _ e => e) = m.degree := rfl

private lemma red_std {m : Fin e →₀ ℕ} (hm : IsStd q m) : red q f m = monomial m 1 := by
  rw [red, dite_eq_right (not_exists.mpr fun i hi => absurd (hm i) (not_lt.mpr hi))]

private lemma red_eq {m : Fin e →₀ ℕ} (hm : ∃ i, q ≤ m i) : ∃ i, q ≤ m i ∧
    red q f m = -(monomial (m - Finsupp.single i q) 1 * (f i - X i ^ q)) :=
  ⟨hm.choose, hm.choose_spec, by rw [red, dite_eq_left hm]⟩

private lemma ρ_mono (m : Fin e →₀ ℕ) : ρ q f (monomial m 1) = red q f m := by
  rw [ρ]
  simpa only [coe_basisMonomials] using (basisMonomials (Fin e) A).constr_basis A (red q f) m

private lemma smul_mono (m : Fin e →₀ ℕ) (c : A) : monomial m c = c • monomial m (1 : A) :=
  by rw [smul_monomial, smul_eq_mul, mul_one]

private lemma ρ_apply (p : MvPolynomial (Fin e) A) :
    ρ q f p = ∑ m ∈ p.support, p.coeff m • red q f m := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [smul_mono, map_smul, ρ_mono]

private lemma good_of_lt {p : MvPolynomial (Fin e) A} {k : ℕ} (hp : p.totalDegree < k) :
    Good q k p := fun m hm _ => by have := le_totalDegree hm; rw [deg_eq] at this; omega

private lemma good_zero {p : MvPolynomial (Fin e) A} (hp : Good q 0 p) : ρ q f p = p := by
  rw [ρ_apply]
  conv_rhs => rw [p.as_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hs : IsStd q m := Classical.byContradiction fun h => absurd (hp m hm h) (Nat.not_lt_zero _)
  rw [red_std hs, ← smul_mono]

private lemma mono_sub_red_mem (m : Fin e →₀ ℕ) :
    monomial m 1 - red q f m ∈ Ideal.span (Set.range f) := by
  by_cases hm : ∃ i, q ≤ m i
  · obtain ⟨i, hi, hr⟩ := red_eq (f := f) hm
    have h1 : monomial m (1 : A) = monomial (m - Finsupp.single i q) 1 * X i ^ q := by
      rw [← monomial_add_single, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)]
    rw [hr, h1, show ∀ a b c : MvPolynomial (Fin e) A, a * b - -(a * (c - b)) = a * c by intros; ring]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rw [red, dite_eq_right hm, sub_self]
    exact zero_mem _

private lemma iter_sub_mem (k : ℕ) (p : MvPolynomial (Fin e) A) :
    p - (⇑(ρ q f))^[k] p ∈ Ideal.span (Set.range f) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    have h : p - ρ q f p = ∑ m ∈ p.support, p.coeff m • (monomial m 1 - red q f m) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ρ_apply, ← smul_mono, ← p.as_sum]
    have h' : p - ρ q f p ∈ Ideal.span (Set.range f) := h ▸ Submodule.sum_mem _ fun m _ => by
      rw [smul_eq_C_mul]; exact Ideal.mul_mem_left _ _ (mono_sub_red_mem m)
    have := Ideal.add_mem _ h' (ih (ρ q f p))
    rwa [sub_add_sub_cancel, ← Function.iterate_succ_apply] at this

variable (hf : ∀ i, (f i - X i ^ q).totalDegree < q)
include hf

private lemma red_deg {m : Fin e →₀ ℕ} (hm : ¬IsStd q m) : (red q f m).totalDegree < m.degree := by
  obtain ⟨i, hi, hr⟩ := red_eq (f := f) (by simpa [IsStd] using hm)
  have h1 := totalDegree_mul (monomial (m - Finsupp.single i q) (1 : A)) (f i - X i ^ q)
  have h2 : _ ≤ (m - Finsupp.single i q).degree := totalDegree_monomial_le _ (1 : A)
  have h3 := congrArg Finsupp.degree (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi))
  rw [map_add, Finsupp.degree_single] at h3
  have := hf i
  rw [hr, totalDegree_neg]
  omega

private lemma good_succ {k : ℕ} {p : MvPolynomial (Fin e) A} (hp : Good q (k + 1) p) :
    Good q k (ρ q f p) := by
  intro n hn hns
  rw [ρ_apply] at hn
  obtain ⟨m, hm, hnm⟩ := Finset.mem_biUnion.mp (support_sum hn)
  have hnm' := support_smul hnm
  by_cases hs : IsStd q m
  · rw [red_std hs] at hnm'
    obtain rfl := Finset.mem_singleton.mp (support_monomial_subset hnm')
    exact absurd hs hns
  · have h1 := le_totalDegree hnm'
    rw [deg_eq] at h1
    have := red_deg hf hs; have := hp m hm hs
    omega

private lemma good_iter {k : ℕ} {p : MvPolynomial (Fin e) A} (hp : Good q k p) :
    Good q 0 ((⇑(ρ q f))^[k] p) := by
  induction k generalizing p with
  | zero => exact hp
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (good_succ hf hp)

private lemma stab {k k' : ℕ} {p : MvPolynomial (Fin e) A} (hp : Good q k p) (hk : k ≤ k') :
    (⇑(ρ q f))^[k'] p = (⇑(ρ q f))^[k] p := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm, Function.iterate_add_apply, Function.iterate_fixed (good_zero (good_iter hf hp))]

private lemma iter_eq {k : ℕ} {p : MvPolynomial (Fin e) A} (hk : p.totalDegree < k) :
    (⇑(ρ q f))^[k] p = (⇑(ρ q f))^[p.totalDegree + 1] p :=
  stab hf (good_of_lt (Nat.lt_succ_self _)) (by omega)

/-- The normal form: iterate the reduction step until it stabilises. -/
private noncomputable def nf : MvPolynomial (Fin e) A →ₗ[A] MvPolynomial (Fin e) A where
  toFun p := (⇑(ρ q f))^[p.totalDegree + 1] p
  map_add' p p' := by
    have := totalDegree_add p p'
    rw [← iter_eq hf (k := p.totalDegree + p'.totalDegree + 1) (p := p + p') (by omega),
      ← iter_eq hf (k := p.totalDegree + p'.totalDegree + 1) (p := p) (by omega),
      ← iter_eq hf (k := p.totalDegree + p'.totalDegree + 1) (p := p') (by omega),
      ← Module.End.coe_pow, map_add]
  map_smul' a p := by
    have := totalDegree_smul_le a p
    rw [RingHom.id_apply, ← iter_eq hf (k := p.totalDegree + 1) (p := a • p) (by omega),
      ← Module.End.coe_pow, map_smul]

private lemma nf_eq {k : ℕ} {p : MvPolynomial (Fin e) A} (hp : Good q k p) :
    nf hf p = (⇑(ρ q f))^[k] p := by
  show (⇑(ρ q f))^[p.totalDegree + 1] p = _
  rw [← stab hf hp (Nat.le_add_right k (p.totalDegree + 1)),
    stab hf (good_of_lt (Nat.lt_succ_self _)) (Nat.le_add_left _ k)]

private lemma nf_good (p : MvPolynomial (Fin e) A) : Good q 0 (nf hf p) :=
  good_iter hf (good_of_lt (Nat.lt_succ_self _))

private lemma nf_std {m : Fin e →₀ ℕ} (hs : IsStd q m) (c : A) :
    nf hf (monomial m c) = monomial m c := by
  refine nf_eq hf (k := 0) fun n hn hns => ?_
  obtain rfl := Finset.mem_singleton.mp (support_monomial_subset hn); exact absurd hs hns

private lemma nf_ρ (p : MvPolynomial (Fin e) A) : nf hf (ρ q f p) = nf hf p := by
  rw [nf_eq hf (good_succ hf (good_of_lt (Nat.lt_succ_self p.totalDegree))),
    nf_eq hf (good_of_lt (Nat.lt_succ_self _)), Function.iterate_succ_apply]

private lemma nf_mul (d : ℕ) :
    ∀ p : MvPolynomial (Fin e) A, p.totalDegree < d → ∀ j, nf hf (p * f j) = 0 := by
  induction d with
  | zero => intro p hp; omega
  | succ d ih =>
    intro p hp j
    rw [p.as_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun u hu => ?_
    have hu' := le_totalDegree hu
    rw [deg_eq] at hu'
    rw [smul_mono, smul_mul_assoc, map_smul]
    refine smul_eq_zero_of_right _ ?_
    obtain ⟨i, hi, hr⟩ := red_eq (q := q) (f := f) (m := u + .single j q) ⟨j, by simp⟩
    rw [show monomial u (1 : A) * f j = monomial u 1 * X j ^ q + monomial u 1 * (f j - X j ^ q)
      by ring, map_add, ← monomial_add_single, ← nf_ρ hf, ρ_mono, hr]
    by_cases hij : i = j
    · subst hij
      rw [add_tsub_cancel_right, map_neg, neg_add_cancel]
    · have hui : q ≤ u i := by simpa [Finsupp.single_apply, Ne.symm hij] using hi
      obtain ⟨w, rfl⟩ : ∃ w, u = w + Finsupp.single i q :=
        ⟨_, (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hui)).symm⟩
      have hw : w.degree + q ≤ d := by
        have := map_add Finsupp.degree w (Finsupp.single i q)
        rw [Finsupp.degree_single] at this
        omega
      have hW : _ ≤ w.degree := totalDegree_monomial_le w (1 : A)
      have := hf i; have := hf j
      have e1 := ih (monomial w 1 * (f i - X i ^ q)) ((totalDegree_mul _ _).trans_lt (by omega)) j
      have e2 := ih (monomial w 1 * (f j - X j ^ q)) ((totalDegree_mul _ _).trans_lt (by omega)) i
      rw [add_right_comm, add_tsub_cancel_right]
      simp only [monomial_add_single]
      rw [← map_add, show -(monomial w (1 : A) * X j ^ q * (f i - X i ^ q)) +
          monomial w 1 * X i ^ q * (f j - X j ^ q) = -(monomial w 1 * (f i - X i ^ q) * f j) +
          monomial w 1 * (f j - X j ^ q) * f i by ring, map_add, map_neg, e1, e2, neg_add_cancel]

private lemma nf_ker {x : MvPolynomial (Fin e) A} (hx : x ∈ Ideal.span (Set.range f)) :
    nf hf x = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hx
  rw [map_sum]
  exact Finset.sum_eq_zero fun j _ => nf_mul hf _ (c j) (Nat.lt_succ_self _) j

omit hf in
private lemma toF_std (α : Fin e → Fin q) : IsStd q (toF α) := fun i => by simp [toF]

omit hf in
private lemma toF_inj {α β : Fin e → Fin q} : ((fun i => (β i : ℕ)) = fun i => (α i : ℕ)) ↔ β = α :=
  ⟨fun h => funext fun i => Fin.ext (congrFun h i), fun h => h ▸ rfl⟩

private lemma linIndep : LinearIndependent A (vec q f) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg α
  have hmk : Ideal.Quotient.mk (Ideal.span (Set.range f)) (∑ β, monomial (toF β) (g β)) = 0 := by
    rw [← hg, map_sum]
    exact Finset.sum_congr rfl fun β _ => by rw [smul_mono, ← Ideal.Quotient.mkₐ_eq_mk A, map_smul]; rfl
  have h0 := nf_ker hf (Ideal.Quotient.eq_zero_iff_mem.mp hmk)
  simp only [map_sum, nf_std hf (toF_std _)] at h0
  simpa [coeff_sum, coeff_monomial, toF_inj] using congrArg (fun r => r.coeff (toF α)) h0

private lemma spans : ⊤ ≤ Submodule.span A (Set.range (vec q f)) := by
  rintro x -
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.eq.mpr (iter_sub_mem _ p)]
  change Ideal.Quotient.mk _ (nf hf p) ∈ _
  rw [(nf hf p).as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hs : IsStd q m :=
    Classical.byContradiction fun h => absurd (nf_good hf p m hm h) (Nat.not_lt_zero _)
  have hα : toF (fun i => (⟨m i, hs i⟩ : Fin q)) = m := by ext i; simp [toF]
  rw [smul_mono, ← Ideal.Quotient.mkₐ_eq_mk A, map_smul, Ideal.Quotient.mkₐ_eq_mk]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun i => ⟨m i, hs i⟩,
    congrArg (fun t => Ideal.Quotient.mk (Ideal.span (Set.range f)) (monomial t (1 : A))) hα⟩)

end MonicQuotient

open MonicQuotient

variable {e q : ℕ} (f : Fin e → MvPolynomial (Fin e) A)
  (hf : ∀ i, (f i - X i ^ q).totalDegree < q)
include hf

/-- The basis of standard monomials `X^α`, `α_i < q`, of `A[X] / (f)` when every `f_i - X_i^q` has total degree `< q`. -/
noncomputable def monicQuotientBasis :
    Module.Basis (Fin e → Fin q) A (MvPolynomial (Fin e) A ⧸ Ideal.span (Set.range f)) :=
  Module.Basis.mk (linIndep hf) (spans hf)

theorem monicQuotientBasis_apply (α : Fin e → Fin q) : monicQuotientBasis f hf α =
    Ideal.Quotient.mk _ (monomial (Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ)) (1 : A)) :=
  Module.Basis.mk_apply _ _ _

/-- `A[X] / (f)` is a free `A`-module when every `f_i - X_i^q` has total degree `< q`. -/
theorem free_of_monic : Module.Free A (MvPolynomial (Fin e) A ⧸ Ideal.span (Set.range f)) :=
  Module.Free.of_basis (monicQuotientBasis f hf)

/-- `A[X] / (f)` is a finite `A`-module when every `f_i - X_i^q` has total degree `< q`. -/
theorem finite_of_monic : Module.Finite A (MvPolynomial (Fin e) A ⧸ Ideal.span (Set.range f)) :=
  Module.Finite.of_basis (monicQuotientBasis f hf)

end Singularity.Charts
