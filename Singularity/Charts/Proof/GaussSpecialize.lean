/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.HahnModel
import Singularity.Charts.Proof.NearLiftBound

/-!
# Specialization at a Gauss variable

Item C-DC1a of Statement C (issue #1435). For `t` Gauss of radius `1` over `F` and `|c| ≤ 1`,
`p(t) / q(t) ↦ p(c) / q(c)` on the quotients with `|q(c)| = |q(t)|` is a ring hom that fixes `F`
and does not increase absolute values. Good points `c = P(ω)` exist by counting residue roots.

* `Charts.exists_good_aeval`: a point `P(ω)` that keeps `|q(t)|` for finitely many `q`.
* `Charts.gaussSpec`: the specialization on `Charts.gaussSpecRing F t c`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav
Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {F : IntermediateField k (HahnSeries ℝ κ)} {t c : HahnSeries ℝ κ}

local notation "Ω" => HahnSeries ℝ κ

/-- At a Gauss element `t` of radius `1` over `F`, `|p(t)| = max_i |p_i|` for `p` over `F`. -/
theorem IsGaussTuple.absVal_eval_unit (ht : IsGaussTuple F (fun _ : Unit => t) fun _ => 1)
    {p : Polynomial Ω} (hp : ∀ i, p.coeff i ∈ F) :
    absVal (p.eval t) = p.support.sup fun i => absVal (p.coeff i) := by
  classical
  set P : MvPolynomial Unit F :=
    ∑ i ∈ p.support, MvPolynomial.monomial (Finsupp.single () i) ⟨p.coeff i, hp i⟩ with hP
  have hval : MvPolynomial.aeval (fun _ => t) P = p.eval t := by
    rw [hP, map_sum, eval_eq_sum, Polynomial.sum_def]
    exact Finset.sum_congr rfl fun i _ => by
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_single_index (h := fun _ k => t ^ k)
        (pow_zero t)]; rfl
  have hcoeff (d : Unit →₀ ℕ) : (P.coeff d : Ω) = p.coeff (d ()) := by
    have key (i : ℕ) : Finsupp.single () i = d ↔ i = d () :=
      ⟨fun h => by rw [← h, Finsupp.single_eq_same],
        fun h => by rw [h]; exact (Finsupp.unique_single d).symm⟩
    rw [hP, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, key, Finset.sum_ite_eq']
    split_ifs with h
    exacts [rfl, (notMem_support_iff.1 h).symm]
  rw [← hval, ht P]
  simp only [one_pow, Finsupp.prod, Finset.prod_const_one, mul_one]
  refine le_antisymm (Finset.sup_le fun d hd => ?_) (Finset.sup_le fun i hi => ?_)
  · rw [hcoeff]
    refine Finset.le_sup (f := fun i => absVal (p.coeff i)) (mem_support_iff.2 fun h => ?_)
    exact MvPolynomial.mem_support_iff.1 hd
      (Subtype.ext (by rw [hcoeff, h, ZeroMemClass.coe_zero]))
  · have hi' : (P.coeff (Finsupp.single () i) : Ω) = p.coeff i := by
      rw [hcoeff, Finsupp.single_eq_same]
    rw [← hi']
    refine Finset.le_sup (f := fun d => absVal (P.coeff d : Ω))
      (MvPolynomial.mem_support_iff.2 fun h => mem_support_iff.1 hi ?_)
    rw [← hi', h, ZeroMemClass.coe_zero]

/-- At a Gauss element `t` of radius `1` over `F`, `|p_i| ≤ |p(t)|` for `p` over `F`. -/
theorem IsGaussTuple.absVal_coeff_le_unit (ht : IsGaussTuple F (fun _ : Unit => t) fun _ => 1)
    {p : Polynomial Ω} (hp : ∀ i, p.coeff i ∈ F) (i : ℕ) :
    absVal (p.coeff i) ≤ absVal (p.eval t) := by
  rw [ht.absVal_eval_unit hp]
  exact (em _).elim (Finset.le_sup (f := fun i => absVal (p.coeff i)))
    fun hi => by simp [notMem_support_iff.1 hi]

/-- A polynomial over `F` that vanishes at a Gauss element of radius `1` over `F` is zero. -/
theorem IsGaussTuple.eq_zero_of_eval_unit (ht : IsGaussTuple F (fun _ : Unit => t) fun _ => 1)
    {p : Polynomial Ω} (hp : ∀ i, p.coeff i ∈ F) (h0 : p.eval t = 0) : p = 0 :=
  Polynomial.ext fun i => by simpa [h0] using ht.absVal_coeff_le_unit hp i

/-- A Gauss element `t` of radius `1` over `F` maximizes `|p(x)|` on `|x| ≤ 1`, for `p` over `F`. -/
theorem IsGaussTuple.absVal_eval_le_unit (ht : IsGaussTuple F (fun _ : Unit => t) fun _ => 1)
    {p : Polynomial Ω} (hp : ∀ i, p.coeff i ∈ F) (hc : absVal c ≤ 1) :
    absVal (p.eval c) ≤ absVal (p.eval t) :=
  absVal_eval_le (ht.absVal_coeff_le_unit hp) hc

/-- If `|r_i| ≤ 1 = |r_j|`, then `|r(x)| < 1` at only finitely many `x` of a set `S` in the closed
unit ball with pairwise distances `1`: their residues are roots of the reduction of `r`. -/
theorem finite_absVal_eval_lt_one {r : Polynomial Ω} {j : ℕ} (hr : ∀ i, absVal (r.coeff i) ≤ 1)
    (hj : absVal (r.coeff j) = 1) {S : Set Ω} (hS : ∀ x ∈ S, absVal x ≤ 1)
    (hS' : S.Pairwise fun x y => absVal (x - y) = 1) :
    {x ∈ S | absVal (r.eval x) < 1}.Finite := by
  classical
  obtain ⟨r', rfl⟩ := (mem_lifts r).1 ((lifts_iff_coeff_lifts
    (f := (absVal (κ := κ)).integer.subtype) r).2 fun i => ⟨⟨_, hr i⟩, rfl⟩)
  have hres (x : Ω) (hx : absVal x ≤ 1) :
      residue ((r'.map (absVal (κ := κ)).integer.subtype).eval x) =
        (r'.map residueRingHom).eval (residue x) :=
    (congrArg residue (eval_map_apply (p := r') (f := (absVal (κ := κ)).integer.subtype)
      ⟨x, hx⟩)).trans (eval_map_apply (p := r') (f := residueRingHom) ⟨x, hx⟩).symm
  have hne : r'.map residueRingHom ≠ 0 := fun h0 => by
    rw [coeff_map] at hj
    have h := Polynomial.ext_iff.1 h0 j
    rw [coeff_map, coeff_zero] at h
    exact Monomialization.residue_ne_zero_of_absVal_eq_one hj h
  refine Set.Finite.of_injOn (f := residue) (t := ((r'.map residueRingHom).roots.toFinset : Set κ))
    (fun x hx => ?_) (fun x hx y hy hxy => ?_) (Finset.finite_toSet _)
  · rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot.def, ← hres x (hS x hx.1)]
    exact Monomialization.residue_eq_zero_of_absVal_lt_one hx.2
  · refine not_not.1 fun hne' => Monomialization.residue_ne_zero_of_absVal_eq_one
      (hS' hx.1 hy.1 hne') ?_
    change (x - y).coeff 0 = 0
    rw [HahnSeries.coeff_sub]; exact sub_eq_zero.2 hxy

/-- **Good points.** If `|P(ω)| = 1` for all `P ≠ 0` over `k`, some `P(ω)` keeps each `|q(t)|`. -/
theorem exists_good_aeval {ω : Ω}
    (hω : ∀ P : Polynomial k, P ≠ 0 → absVal (Polynomial.aeval ω P) = 1)
    (ht : IsGaussTuple F (fun _ : Unit => t) fun _ => 1) (s : Finset (Polynomial Ω))
    (hs : ∀ q ∈ s, (∀ i, q.coeff i ∈ F) ∧ q ≠ 0) :
    ∃ P : Polynomial k, ∀ q ∈ s, absVal (q.eval (Polynomial.aeval ω P)) = absVal (q.eval t) := by
  have hω1 (P : Polynomial k) : absVal (aeval ω P) ≤ 1 :=
    (eq_or_ne P 0).elim (fun h => by simp [h]) fun hP => (hω P hP).le
  have hinj : Function.Injective fun P : Polynomial k => aeval ω P := fun P Q h => not_not.1
    fun hPQ => by simpa [show aeval ω P = aeval ω Q from h] using hω _ (sub_ne_zero.2 hPQ)
  have hfin (q : Polynomial Ω) (hq : q ∈ s) :
      {P : Polynomial k | absVal (q.eval (aeval ω P)) ≠ absVal (q.eval t)}.Finite := by
    obtain ⟨hqF, hq0⟩ := hs q hq
    obtain ⟨j, hj, hjm⟩ := Finset.exists_mem_eq_sup q.support (support_nonempty.2 hq0)
      fun i => absVal (q.coeff i)
    have hjt : absVal (q.eval t) = absVal (q.coeff j) := (ht.absVal_eval_unit hqF).trans hjm
    have hqj : 0 < absVal (q.coeff j) := (Valuation.pos_iff _).2 (mem_support_iff.1 hj)
    have hr (i : ℕ) : absVal ((C (q.coeff j)⁻¹ * q).coeff i) ≤ 1 := by
      rw [coeff_C_mul, map_mul, map_inv₀, inv_mul_le_one₀ hqj, ← hjt]
      exact ht.absVal_coeff_le_unit hqF i
    have hrj : absVal ((C (q.coeff j)⁻¹ * q).coeff j) = 1 := by
      rw [coeff_C_mul, inv_mul_cancel₀ (mem_support_iff.1 hj), map_one]
    have hS := finite_absVal_eval_lt_one hr hrj
      (S := Set.range fun P : Polynomial k => aeval ω P) (by rintro _ ⟨P, rfl⟩; exact hω1 P)
      (by
        rintro _ ⟨P, rfl⟩ _ ⟨Q, rfl⟩ hne
        simpa only [map_sub] using hω (P - Q) (sub_ne_zero.2 fun h => hne (congrArg _ h)))
    refine (hS.preimage (f := fun P : Polynomial k => aeval ω P) fun P _ Q _ h => hinj h).subset
      fun P hP => ⟨⟨P, rfl⟩, ?_⟩
    change absVal ((C (q.coeff j)⁻¹ * q).eval (aeval ω P)) < 1
    rw [eval_mul, eval_C, map_mul, map_inv₀, inv_mul_lt_one₀ hqj, ← hjt]
    exact lt_of_le_of_ne (ht.absVal_eval_le_unit hqF (hω1 P)) hP
  obtain ⟨P, hP⟩ := (s.finite_toSet.biUnion fun q hq => hfin q hq).infinite_compl.nonempty
  exact ⟨P, fun q hq => not_not.1 fun h => hP (Set.mem_biUnion hq h)⟩

/-- The polynomials over `F` are the lifts of polynomials over `F`. -/
theorem coeff_mem_iff_mem_liftsRing {p : Polynomial Ω} :
    (∀ i, p.coeff i ∈ F) ↔ p ∈ liftsRing (algebraMap F Ω) := by
  rw [← lifts_iff_liftsRing, lifts_iff_coeff_lifts]
  exact forall_congr' fun i => ⟨fun h => ⟨⟨_, h⟩, rfl⟩, fun ⟨y, hy⟩ => by rw [← hy]; exact y.2⟩

/-- `x = p(t) / q(t)` with `p, q` over `F`, `q(t) ≠ 0` and `|q(c)| = |q(t)|`. -/
def IsGaussQuot (F : IntermediateField k Ω) (t c x : Ω) (p q : Polynomial Ω) : Prop :=
  p ∈ liftsRing (algebraMap F Ω) ∧ q ∈ liftsRing (algebraMap F Ω) ∧ q.eval t ≠ 0 ∧
    absVal (q.eval c) = absVal (q.eval t) ∧ x = p.eval t / q.eval t

theorem IsGaussQuot.eval_ne_zero {x : Ω} {p q : Polynomial Ω} (h : IsGaussQuot F t c x p q) :
    q.eval c ≠ 0 :=
  fun h0 => h.2.2.1 ((Valuation.zero_iff _).1 (by rw [← h.2.2.2.1, h0, map_zero]))

theorem IsGaussQuot.mul {x y : Ω} {p q p' q' : Polynomial Ω} (h : IsGaussQuot F t c x p q)
    (h' : IsGaussQuot F t c y p' q') : IsGaussQuot F t c (x * y) (p * p') (q * q') := by
  obtain ⟨hp, hq, hqt, hqc, rfl⟩ := h
  obtain ⟨hp', hq', hqt', hqc', rfl⟩ := h'
  exact ⟨mul_mem hp hp', mul_mem hq hq', by simpa using mul_ne_zero hqt hqt',
    by simp only [eval_mul, map_mul, hqc, hqc'], by rw [eval_mul, eval_mul, div_mul_div_comm]⟩

theorem IsGaussQuot.add {x y : Ω} {p q p' q' : Polynomial Ω} (h : IsGaussQuot F t c x p q)
    (h' : IsGaussQuot F t c y p' q') : IsGaussQuot F t c (x + y) (p * q' + q * p') (q * q') := by
  obtain ⟨hp, hq, hqt, hqc, rfl⟩ := h
  obtain ⟨hp', hq', hqt', hqc', rfl⟩ := h'
  exact ⟨add_mem (mul_mem hp hq') (mul_mem hq hp'), mul_mem hq hq',
    by simpa using mul_ne_zero hqt hqt', by simp only [eval_mul, map_mul, hqc, hqc'],
    by rw [div_add_div _ _ hqt hqt', eval_add, eval_mul, eval_mul, eval_mul]⟩

/-- The value `p(c) / q(c)` depends only on `x = p(t) / q(t)`. -/
theorem IsGaussQuot.eval_div_eq (ht : IsGaussTuple F (fun _ : Unit => t) fun _ => 1) {x : Ω}
    {p q p' q' : Polynomial Ω} (h : IsGaussQuot F t c x p q) (h' : IsGaussQuot F t c x p' q') :
    p.eval c / q.eval c = p'.eval c / q'.eval c := by
  rw [div_eq_div_iff h.eval_ne_zero h'.eval_ne_zero]
  obtain ⟨hp, hq, hqt, -, rfl⟩ := h
  obtain ⟨hp', hq', hqt', -, hx⟩ := h'
  rw [div_eq_div_iff hqt hqt'] at hx
  have h0 := ht.eq_zero_of_eval_unit (p := p * q' - p' * q)
    (coeff_mem_iff_mem_liftsRing.2 (sub_mem (mul_mem hp hq') (mul_mem hp' hq)))
    (by rw [eval_sub, eval_mul, eval_mul, hx, sub_self])
  rw [← sub_eq_zero, ← eval_mul, ← eval_mul, ← eval_sub, h0, eval_zero]

/-- The ring of the quotients `p(t) / q(t)` over `F` with `q(t) ≠ 0` and `|q(c)| = |q(t)|`. -/
def gaussSpecRing (F : IntermediateField k Ω) (t c : Ω) : Subring Ω where
  carrier := {x | ∃ p q, IsGaussQuot F t c x p q}
  mul_mem' := fun ⟨_, _, h⟩ ⟨_, _, h'⟩ => ⟨_, _, h.mul h'⟩
  one_mem' := ⟨1, 1, one_mem _, one_mem _, by simp⟩
  add_mem' := fun ⟨_, _, h⟩ ⟨_, _, h'⟩ => ⟨_, _, h.add h'⟩
  zero_mem' := ⟨0, 1, zero_mem _, one_mem _, by simp⟩
  neg_mem' := fun ⟨p, q, hp, hq, hqt, hqc, hx⟩ =>
    ⟨-p, q, neg_mem hp, hq, hqt, hqc, by rw [hx, eval_neg]; ring⟩

theorem mem_gaussSpecRing {x : Ω} : x ∈ gaussSpecRing F t c ↔ ∃ p q, IsGaussQuot F t c x p q :=
  Iff.rfl

/-- The value at `c` of an element of `gaussSpecRing F t c`, through a chosen quotient. -/
noncomputable def gaussSpecFun (x : gaussSpecRing F t c) : Ω :=
  (mem_gaussSpecRing.1 x.2).choose.eval c / (mem_gaussSpecRing.1 x.2).choose_spec.choose.eval c

theorem gaussSpecFun_eq (ht : IsGaussTuple F (fun _ : Unit => t) fun _ => 1)
    (x : gaussSpecRing F t c) {p q : Polynomial Ω} (h : IsGaussQuot F t c x p q) :
    gaussSpecFun x = p.eval c / q.eval c :=
  (mem_gaussSpecRing.1 x.2).choose_spec.choose_spec.eval_div_eq ht h

/-- **Specialization.** The ring hom `p(t) / q(t) ↦ p(c) / q(c)` on `gaussSpecRing F t c`. -/
noncomputable def gaussSpec (ht : IsGaussTuple F (fun _ : Unit => t) fun _ => 1) :
    gaussSpecRing F t c →+* Ω where
  toFun := gaussSpecFun
  map_one' := (gaussSpecFun_eq ht 1 ⟨one_mem _, one_mem _, by simp⟩).trans (by simp)
  map_mul' x y := by
    obtain ⟨p, q, h⟩ := mem_gaussSpecRing.1 x.2
    obtain ⟨p', q', h'⟩ := mem_gaussSpecRing.1 y.2
    change gaussSpecFun (x * y) = gaussSpecFun x * gaussSpecFun y
    rw [gaussSpecFun_eq ht x h, gaussSpecFun_eq ht y h', gaussSpecFun_eq ht (x * y) (h.mul h'),
      eval_mul, eval_mul, div_mul_div_comm]
  map_zero' := (gaussSpecFun_eq ht 0 ⟨zero_mem _, one_mem _, by simp⟩).trans (by simp)
  map_add' x y := by
    obtain ⟨p, q, h⟩ := mem_gaussSpecRing.1 x.2
    obtain ⟨p', q', h'⟩ := mem_gaussSpecRing.1 y.2
    change gaussSpecFun (x + y) = gaussSpecFun x + gaussSpecFun y
    rw [gaussSpecFun_eq ht x h, gaussSpecFun_eq ht y h', gaussSpecFun_eq ht (x + y) (h.add h'),
      div_add_div _ _ h.eval_ne_zero h'.eval_ne_zero, eval_add, eval_mul, eval_mul, eval_mul]

/-- The specialization sends `p(t) / q(t)` to `p(c) / q(c)` when `|q(c)| = |q(t)|`. -/
theorem gaussSpec_eval_div (ht : IsGaussTuple F (fun _ : Unit => t) fun _ => 1) {p q : Polynomial Ω}
    (hp : ∀ i, p.coeff i ∈ F) (hq : ∀ i, q.coeff i ∈ F) (hq0 : q ≠ 0)
    (hqc : absVal (q.eval c) = absVal (q.eval t)) :
    ∃ h : p.eval t / q.eval t ∈ gaussSpecRing F t c, gaussSpec ht ⟨_, h⟩ = p.eval c / q.eval c := by
  have h : IsGaussQuot F t c _ p q := ⟨coeff_mem_iff_mem_liftsRing.1 hp,
    coeff_mem_iff_mem_liftsRing.1 hq, fun h0 => hq0 (ht.eq_zero_of_eval_unit hq h0), hqc, rfl⟩
  exact ⟨⟨p, q, h⟩, gaussSpecFun_eq ht _ h⟩

/-- The specialization fixes `F`. -/
theorem gaussSpec_of_mem (ht : IsGaussTuple F (fun _ : Unit => t) fun _ => 1)
    (x : gaussSpecRing F t c) (hx : (x : Ω) ∈ F) : gaussSpec ht x = x := by
  exact (gaussSpecFun_eq ht x ⟨(lifts_iff_liftsRing _ _).1 (C_mem_lifts _ ⟨_, hx⟩), one_mem _,
    by simp⟩).trans (by simp)

/-- For `|c| ≤ 1` the specialization does not increase absolute values. -/
theorem absVal_gaussSpec_le (ht : IsGaussTuple F (fun _ : Unit => t) fun _ => 1)
    (hc : absVal c ≤ 1) (x : gaussSpecRing F t c) :
    absVal (gaussSpec ht x) ≤ absVal (x : Ω) := by
  obtain ⟨p, q, h⟩ := mem_gaussSpecRing.1 x.2
  rw [show gaussSpec ht x = _ from gaussSpecFun_eq ht x h, h.2.2.2.2, map_div₀, map_div₀,
    h.2.2.2.1]
  gcongr
  exact ht.absVal_eval_le_unit (coeff_mem_iff_mem_liftsRing.2 h.1) hc

/-- For `|c| ≤ 1` the specialization keeps the absolute value of `x` when `x⁻¹` is in its ring. -/
theorem absVal_gaussSpec_of_inv_mem (ht : IsGaussTuple F (fun _ : Unit => t) fun _ => 1)
    (hc : absVal c ≤ 1) (x : gaussSpecRing F t c) (hx : (x : Ω)⁻¹ ∈ gaussSpecRing F t c) :
    absVal (gaussSpec ht x) = absVal (x : Ω) := by
  rcases eq_or_ne (x : Ω) 0 with h0 | h0
  · simp [show x = 0 from Subtype.ext h0]
  refine le_antisymm (absVal_gaussSpec_le ht hc x) ?_
  have h1 : absVal (gaussSpec ht x) * absVal (gaussSpec ht ⟨_, hx⟩) = 1 := by
    rw [← map_mul, ← map_mul, show x * ⟨_, hx⟩ = 1 from Subtype.ext (mul_inv_cancel₀ h0),
      map_one, map_one]
  have h2 : absVal (gaussSpec ht ⟨_, hx⟩) ≤ (absVal (x : Ω))⁻¹ := by
    simpa only [map_inv₀] using absVal_gaussSpec_le ht hc ⟨_, hx⟩
  rwa [eq_inv_of_mul_eq_one_right h1, inv_le_inv₀ (pos_iff_ne_zero.2
    (left_ne_zero_of_mul_eq_one h1)) ((Valuation.pos_iff _).2 h0)] at h2

/-- The elements of `F(t)` are the quotients `p(t) / q(t)` of polynomials over `F`. -/
theorem exists_eval_div_of_mem_adjoin_singleton {x : Ω}
    (hx : x ∈ IntermediateField.adjoin k ((F : Set Ω) ∪ {t})) :
    ∃ p q : Polynomial Ω, (∀ i, p.coeff i ∈ F) ∧ (∀ i, q.coeff i ∈ F) ∧ q ≠ 0 ∧
      x = p.eval t / q.eval t := by
  have hle : Algebra.adjoin k ((F : Set Ω) ∪ {t}) ≤
      ((aeval t : F[X] →ₐ[F] Ω).range).restrictScalars k := by
    refine Algebra.adjoin_le (Set.union_subset (fun f hf => ?_) (Set.singleton_subset_iff.2 ?_))
    · exact (Subalgebra.mem_restrictScalars k).2 ((AlgHom.mem_range _).2 ⟨C ⟨f, hf⟩, by simp⟩)
    · exact (Subalgebra.mem_restrictScalars k).2 ((AlgHom.mem_range _).2 ⟨X, aeval_X _⟩)
  have hev {a : Ω} (ha : a ∈ Algebra.adjoin k ((F : Set Ω) ∪ {t})) :
      ∃ p : Polynomial Ω, (∀ i, p.coeff i ∈ F) ∧ a = p.eval t := by
    obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 ((Subalgebra.mem_restrictScalars k).1 (hle ha))
    exact ⟨p.map (algebraMap F Ω), fun i => by rw [coeff_map]; exact (p.coeff i).2,
      (eval_map_algebraMap p t).symm⟩
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := Monomialization.exists_div_of_mem_adjoin hx
  obtain ⟨p, hp, rfl⟩ := hev ha
  obtain ⟨q, hq, rfl⟩ := hev hb
  exact ⟨p, q, hp, hq, fun h => hb0 (by rw [h, eval_zero]), rfl⟩

end Singularity.Charts
