/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# The ultrapower of a valued field

Let `w` be a valuation on a field `P` with values in `ℝ≥0` and let `U` be an ultrafilter on `ℕ`. The sequences in `P` whose values are bounded along `U` form a `P`-algebra, and those whose values tend to zero along `U` form a maximal ideal of it. The quotient `Q w U` is a field with a valuation `mu w U`, the limit along `U` of the values. It contains `P` with the same valuation, it is algebraically closed when `P` is, and a sequence of isometries of `P` gives an isometric ring map `P → Q w U`.

## Main results

- `Singularity.LargeField.Ultra.mu`: the valuation of the ultrapower, with `tendsto_mu` and `mu_algebraMap`.
- `Singularity.LargeField.Ultra.valuation_le_of_monic`: a root of a monic polynomial with coefficients of value at most `C ≥ 1` has value at most `C`.
- `Singularity.LargeField.Ultra.instIsAlgClosedQ`: the ultrapower of an algebraically closed valued field is algebraically closed.
- `Singularity.LargeField.Ultra.seqHom`: the ring map given by a sequence of isometries, with `mu_seqHom` and `tendsto_seqHom_sub`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Filter Topology Polynomial
open scoped NNReal

namespace Singularity.LargeField.Ultra

universe u

variable {P : Type u} [Field P] (w : Valuation P ℝ≥0) (U : Ultrafilter ℕ)

/-- The sequences in `P` whose values are bounded along `U`. -/
def bdd : Subalgebra P (ℕ → P) where
  carrier := {f | ∃ C : ℝ≥0, ∀ᶠ n in (U : Filter ℕ), w (f n) ≤ C}
  mul_mem' := by
    rintro f g ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨C * D, (hC.and hD).mono fun n h => ?_⟩
    show w (f n * g n) ≤ C * D
    rw [map_mul]
    exact mul_le_mul' h.1 h.2
  add_mem' := by
    rintro f g ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨max C D, (hC.and hD).mono fun n h => (w.map_add (f n) (g n)).trans (max_le_max h.1 h.2)⟩
  algebraMap_mem' r := ⟨w r, Eventually.of_forall fun n => le_of_eq rfl⟩

theorem mem_bdd {f : ℕ → P} : f ∈ bdd w U ↔ ∃ C : ℝ≥0, ∀ᶠ n in (U : Filter ℕ), w (f n) ≤ C :=
  Iff.rfl

/-- The limit along `U` of the values of a sequence. -/
noncomputable def nu (f : ℕ → P) : ℝ≥0 :=
  limUnder (U : Filter ℕ) fun n => w (f n)

theorem exists_tendsto {f : ℕ → P} (hf : f ∈ bdd w U) :
    ∃ r, Tendsto (fun n => w (f n)) U (𝓝 r) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨r, -, hr⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := C)).ultrafilter_le_nhds
    (U.map fun n => w (f n)) (by
      rw [Ultrafilter.coe_map, le_principal_iff]
      exact Filter.mem_map.2
        (show ∀ᶠ n in (U : Filter ℕ), w (f n) ∈ Set.Icc 0 C from hC.mono fun n h => ⟨zero_le, h⟩))
  exact ⟨r, by rwa [Ultrafilter.coe_map] at hr⟩

theorem tendsto_nu {f : ℕ → P} (hf : f ∈ bdd w U) :
    Tendsto (fun n => w (f n)) U (𝓝 (nu w U f)) :=
  tendsto_nhds_limUnder (exists_tendsto w U hf)

theorem nu_eq {f : ℕ → P} {r : ℝ≥0} (h : Tendsto (fun n => w (f n)) U (𝓝 r)) : nu w U f = r :=
  tendsto_nhds_unique (tendsto_nhds_limUnder ⟨r, h⟩) h

/-- The bounded sequences whose values tend to zero along `U`. -/
def inf : Ideal (bdd w U) where
  carrier := {f | Tendsto (fun n => w ((f : ℕ → P) n)) U (𝓝 0)}
  zero_mem' := by
    show Tendsto (fun n => w ((0 : ℕ → P) n)) U (𝓝 0)
    simp
  add_mem' {a b} ha hb := by
    have ha : Tendsto (fun n => w ((a : ℕ → P) n)) U (𝓝 0) := ha
    have hb : Tendsto (fun n => w ((b : ℕ → P) n)) U (𝓝 0) := hb
    have h := ha.max hb
    rw [max_self] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n => zero_le)
      fun n => w.map_add ((a : ℕ → P) n) ((b : ℕ → P) n)
  smul_mem' c x hx := by
    have hx : Tendsto (fun n => w ((x : ℕ → P) n)) U (𝓝 0) := hx
    obtain ⟨C, hC⟩ := (mem_bdd w U).1 c.2
    have h := hx.const_mul C
    rw [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun n => zero_le) (hC.mono fun n hn => ?_)
    show w ((c : ℕ → P) n * (x : ℕ → P) n) ≤ C * w ((x : ℕ → P) n)
    rw [map_mul]
    exact mul_le_mul_of_nonneg_right hn zero_le

theorem mem_inf {f : bdd w U} : f ∈ inf w U ↔ Tendsto (fun n => w ((f : ℕ → P) n)) U (𝓝 0) :=
  Iff.rfl

instance : (inf w U).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun J x hle hx hxJ => ?_⟩
  · have h : Tendsto (fun n => w (((1 : bdd w U) : ℕ → P) n)) U (𝓝 0) := h
    simp [tendsto_const_nhds_iff] at h
  · set c := nu w U x with hc
    have ht := tendsto_nu w U x.2
    have hc0 : c ≠ 0 := fun h0 => hx ((mem_inf w U).2 (by rw [← h0]; exact ht))
    have hev : ∀ᶠ n in (U : Filter ℕ), c / 2 < w ((x : ℕ → P) n) :=
      ht.eventually (lt_mem_nhds (NNReal.half_lt_self hc0))
    have hy : (fun n => ((x : ℕ → P) n)⁻¹) ∈ bdd w U :=
      (mem_bdd w U).2 ⟨(c / 2)⁻¹, hev.mono fun n hn => by
        rw [map_inv₀]
        exact inv_anti₀ (half_pos (pos_iff_ne_zero.2 hc0)) hn.le⟩
    set y : bdd w U := ⟨_, hy⟩
    have h1 : 1 - x * y ∈ inf w U := by
      refine (mem_inf w U).2 (tendsto_const_nhds.congr' (hev.mono fun n hn => ?_))
      have hxn : (x : ℕ → P) n ≠ 0 := fun h0 => by simp [h0] at hn
      show (0 : ℝ≥0) = w (1 - (x : ℕ → P) n * ((x : ℕ → P) n)⁻¹)
      rw [mul_inv_cancel₀ hxn, sub_self, map_zero]
    have := J.add_mem (hle h1) (J.mul_mem_left y hxJ)
    rwa [mul_comm y x, sub_add_cancel] at this

/-- The ultrapower of `P` along `U`. -/
abbrev Q := bdd w U ⧸ inf w U

noncomputable instance : Field (Q w U) := Ideal.Quotient.field _

/-- A bounded sequence representing an element of the ultrapower. -/
noncomputable def rep (x : Q w U) : bdd w U :=
  (Ideal.Quotient.mk_surjective x).choose

theorem mk_rep (x : Q w U) : Ideal.Quotient.mk (inf w U) (rep w U x) = x :=
  (Ideal.Quotient.mk_surjective x).choose_spec

theorem nu_le_of_sub_mem {f g : bdd w U} (h : f - g ∈ inf w U) : nu w U f ≤ nu w U g := by
  have h : Tendsto (fun n => w ((f : ℕ → P) n - (g : ℕ → P) n)) U (𝓝 0) := h
  have := le_of_tendsto_of_tendsto' (tendsto_nu w U f.2) ((tendsto_nu w U g.2).max h) fun n => by
    calc w ((f : ℕ → P) n) = w ((g : ℕ → P) n + ((f : ℕ → P) n - (g : ℕ → P) n)) := by ring_nf
      _ ≤ _ := w.map_add _ _
  rwa [max_eq_left zero_le] at this

theorem nu_eq_of_sub_mem {f g : bdd w U} (h : f - g ∈ inf w U) : nu w U f = nu w U g :=
  le_antisymm (nu_le_of_sub_mem w U h) (nu_le_of_sub_mem w U (by rw [← neg_sub]; exact neg_mem h))

/-- The valuation of the ultrapower as a function. -/
noncomputable def muFun (x : Q w U) : ℝ≥0 :=
  nu w U (rep w U x)

theorem muFun_mk (f : bdd w U) : muFun w U (Ideal.Quotient.mk _ f) = nu w U f :=
  nu_eq_of_sub_mem w U (Ideal.Quotient.eq.1 (mk_rep w U _))

/-- The valuation of the ultrapower: the limit along `U` of the values. -/
noncomputable def mu : Valuation (Q w U) ℝ≥0 where
  toFun := muFun w U
  map_zero' := by
    rw [← map_zero (Ideal.Quotient.mk (inf w U)), muFun_mk]
    exact nu_eq w U (by simp)
  map_one' := by
    rw [← map_one (Ideal.Quotient.mk (inf w U)), muFun_mk]
    exact nu_eq w U (by simp)
  map_mul' x y := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, muFun_mk, muFun_mk, muFun_mk]
    exact nu_eq w U (((tendsto_nu w U f.2).mul (tendsto_nu w U g.2)).congr fun n =>
      (map_mul w ((f : ℕ → P) n) ((g : ℕ → P) n)).symm)
  map_add_le_max' x y := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_add, muFun_mk, muFun_mk, muFun_mk]
    exact le_of_tendsto_of_tendsto' (tendsto_nu w U (f + g).2)
      ((tendsto_nu w U f.2).max (tendsto_nu w U g.2)) fun n =>
        w.map_add ((f : ℕ → P) n) ((g : ℕ → P) n)

theorem mu_mk (f : bdd w U) : mu w U (Ideal.Quotient.mk _ f) = nu w U f :=
  muFun_mk w U f

theorem tendsto_mu (f : bdd w U) :
    Tendsto (fun n => w ((f : ℕ → P) n)) U (𝓝 (mu w U (Ideal.Quotient.mk _ f))) := by
  rw [mu_mk]
  exact tendsto_nu w U f.2

theorem mu_algebraMap (x : P) : mu w U (algebraMap P (Q w U) x) = w x := by
  have := tendsto_mu w U (algebraMap P (bdd w U) x)
  exact tendsto_nhds_unique this
    ((tendsto_const_nhds : Tendsto (fun _ : ℕ => w x) U (𝓝 (w x))).congr fun n => rfl)

/-- A root of a monic polynomial whose coefficients have value at most `C ≥ 1` has value at most `C`. -/
theorem valuation_le_of_monic {f : P[X]} (hf : f.Monic) {C : ℝ≥0} (hC : 1 ≤ C)
    (hcoeff : ∀ i < f.natDegree, w (f.coeff i) ≤ C) {x : P} (hx : f.eval x = 0) : w x ≤ C := by
  by_contra hlt
  rw [not_le] at hlt
  have h1 : 1 < w x := hC.trans_lt hlt
  have hx0 : w x ≠ 0 := (zero_lt_one.trans h1).ne'
  have hsum : w (∑ i ∈ Finset.range f.natDegree, f.coeff i * x ^ i) < w (x ^ f.natDegree) := by
    rw [map_pow]
    refine w.map_sum_lt (pow_ne_zero _ hx0) fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [map_mul, map_pow]
    calc w (f.coeff i) * w x ^ i ≤ C * w x ^ i := mul_le_mul_of_nonneg_right (hcoeff i hi) zero_le
      _ < w x * w x ^ i := mul_lt_mul_of_pos_right hlt (pow_pos (zero_lt_one.trans h1) i)
      _ = w x ^ (i + 1) := by ring
      _ ≤ w x ^ f.natDegree := pow_le_pow_right₀ h1.le hi
  rw [eval_eq_sum_range, Finset.sum_range_succ, coeff_natDegree, hf.leadingCoeff, one_mul,
    add_comm] at hx
  have := congrArg w hx
  rw [w.map_add_eq_of_lt_left hsum, map_zero, map_pow] at this
  exact pow_ne_zero _ hx0 this

/-- Evaluation of a bounded sequence at an index. -/
def ev (n : ℕ) : bdd w U →+* P :=
  (Pi.evalRingHom (fun _ : ℕ => P) n).comp ((bdd w U).val : bdd w U →+* (ℕ → P))

instance instIsAlgClosedQ [IsAlgClosed P] : IsAlgClosed (Q w U) := by
  refine IsAlgClosed.of_exists_root _ fun p hp hirr => ?_
  obtain ⟨q, hqp, hqdeg, hqm⟩ := lifts_and_natDegree_eq_and_monic
    ((mem_lifts p).2 (map_surjective _ Ideal.Quotient.mk_surjective p)) hp
  have hd : 0 < q.natDegree := hqdeg ▸ natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hirr)
  have hdeg (n : ℕ) : (q.map (ev w U n)).degree ≠ 0 := by
    rw [degree_eq_natDegree (hqm.map _).ne_zero, hqm.natDegree_map]
    exact_mod_cast hd.ne'
  choose r hr using fun n => IsAlgClosed.exists_root (q.map (ev w U n)) (hdeg n)
  choose C hC using fun i => (mem_bdd w U).1 (q.coeff i).2
  have hev : ∀ᶠ n in (U : Filter ℕ), ∀ i ∈ Finset.range q.natDegree, w (((q.coeff i) : ℕ → P) n) ≤ C i :=
    (Filter.eventually_all_finset _).2 fun i _ => hC i
  have hrb : r ∈ bdd w U := (mem_bdd w U).2 ⟨1 + ∑ i ∈ Finset.range q.natDegree, C i,
    hev.mono fun n hn => valuation_le_of_monic w (hqm.map (ev w U n)) le_self_add (fun i hi => by
      rw [hqm.natDegree_map] at hi
      rw [coeff_map]
      exact (hn i (Finset.mem_range.2 hi)).trans ((Finset.single_le_sum (fun j _ => zero_le)
        (Finset.mem_range.2 hi)).trans le_add_self)) (hr n)⟩
  set rr : bdd w U := ⟨r, hrb⟩
  have hq0 : q.eval rr = 0 := Subtype.ext (funext fun n => by
    have := hr n
    change (q.map (ev w U n)).eval (ev w U n rr) = 0 at this
    rw [eval_map, eval₂_at_apply] at this
    exact this)
  refine ⟨Ideal.Quotient.mk _ rr, ?_⟩
  rw [← hqp, eval_map, eval₂_at_apply, hq0, map_zero]

variable {w}

/-- The lift to bounded sequences of a sequence of isometries. -/
def seqLift (H : ℕ → P →+* P) (hH : ∀ n x, w (H n x) = w x) : P →+* bdd w U :=
  (RingHom.pi H).codRestrict (bdd w U) fun x =>
    (mem_bdd w U).2 ⟨w x, Eventually.of_forall fun n => (hH n x).le⟩

/-- The ring map to the ultrapower given by a sequence of isometries. -/
def seqHom (H : ℕ → P →+* P) (hH : ∀ n x, w (H n x) = w x) : P →+* Q w U :=
  (Ideal.Quotient.mk _).comp (seqLift U H hH)

theorem tendsto_seqHom_sub (H : ℕ → P →+* P) (hH : ∀ n x, w (H n x) = w x) (x y : P) :
    Tendsto (fun n => w (H n x - y)) U
      (𝓝 (mu w U (seqHom U H hH x - algebraMap P (Q w U) y))) := by
  have h := tendsto_mu w U (seqLift U H hH x - algebraMap P (bdd w U) y)
  rw [map_sub] at h
  exact h

theorem mu_seqHom (H : ℕ → P →+* P) (hH : ∀ n x, w (H n x) = w x) (x : P) :
    mu w U (seqHom U H hH x) = w x := by
  have := tendsto_seqHom_sub U H hH x 0
  rw [map_zero, sub_zero] at this
  exact tendsto_nhds_unique this (tendsto_const_nhds.congr fun n => by rw [sub_zero, hH])

end Singularity.LargeField.Ultra
