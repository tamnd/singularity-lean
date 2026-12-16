/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Taylor
import Singularity.Flows.Proof.Polydisc.Reduction
import Singularity.Flows.Proof.Polydisc.Subst

/-!
# Moving an arc along a `p`-basis

This file is part 1 of item F38 of the plan for Statement F (issue #1434). Let `K` and `P` be
fields of characteristic `p`, let `x` be a finite `p`-basis of `K` with Taylor map `T`, and let
`φ, ψ : K → P[[X]]` be ring maps with the same constant terms. Write `d_i = ψ(x_i) - φ(x_i)`.
Then `ψ` is the Taylor shift of `φ` by `d`:

  `ψ(g) = ∑_I φ(D^(I) g) d^I`,

where `D^(I) g` is the coefficient of `X^I` in `T(g)`. The right side is the substitution of
`d` and `X` into the series `∑_I φ(D^(I) g) Y^I` in the variables `Y_i` and `X`. Both sides are
ring maps with the same constant terms that agree on `x`, and two such maps are equal: if they
agree modulo `X^n` with `n ≥ 1`, then on `g = ∑_c g_c^p x^c` they agree modulo `X^(p n)`,
since `α(g_c)^p - β(g_c)^p = (α(g_c) - β(g_c))^p`.

This gives a bound for `ψ - φ` at a radius `Λ`. Suppose the terms of `φ(g)` are at most `|g|`,
`|φ_m(g)| Λ^m ≤ |g|`, the Taylor coefficients satisfy
`|D^(I) g| ∏_i |x_i|^(I_i) ≤ C^|I| |g|`, and the terms of `d_i` are at most `ε |x_i|`. Then the
term of index `(I, m)` of `∑_{I ≠ 0} φ(D^(I) g) Y^I` at the radii `ε |x_i|` and `Λ` is at most
`(C ε)^|I| |g|`, and the substitution bound for the sup norm on polydiscs gives

  `|ψ_m(g) - φ_m(g)| Λ^m ≤ C ε |g|`

when `C ε ≤ 1`. When moreover `C ε < 1` and the terms of `φ(g)` and `d_i` tend to `0`, the
terms of `ψ(g) - φ(g)` tend to `0`.

## Main definitions

* `Singularity.Arc.taylorShift`: the Taylor shift `g ↦ ∑_I φ(D^(I) g) d^I`.

## Main results

* `Singularity.IsRingPBasis.ringHom_powerSeries_ext`: ring maps `K → P[[X]]` with the same
  constant terms that agree on a `p`-basis are equal.
* `Singularity.Arc.eq_taylorShift`: `ψ` is the Taylor shift of `φ` by `d`.
* `Singularity.Arc.valuation_coeff_sub_le`: the bound `|ψ_m(g) - φ_m(g)| Λ^m ≤ C ε |g|`.
* `Singularity.Arc.tendsto_coeff_sub`: the terms of `ψ(g) - φ(g)` tend to `0`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal Filter Topology

noncomputable section

namespace Singularity

section Unique

variable {K P : Type*} [Field K] [CommRing P] {p : ℕ} [hp : Fact p.Prime] [CharP K p] [CharP P p]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → K}

/-- Two ring maps `K → P[[X]]` with the same constant terms that agree on a `p`-basis of `K` are
equal. -/
theorem IsRingPBasis.ringHom_powerSeries_ext (hx : IsRingPBasis p x)
    {α β : K →+* PowerSeries P}
    (h0 : ∀ g, PowerSeries.constantCoeff (α g) = PowerSeries.constantCoeff (β g))
    (h1 : ∀ i, α (x i) = β (x i)) : α = β := by
  have : CharP (PowerSeries P) p := charP_of_injective_ringHom (PowerSeries.C_injective (R := P)) p
  have hmon : ∀ e, α (taylorMonomial x e) = β (taylorMonomial x e) := fun e => by
    simp only [taylorMonomial, map_prod, map_pow, h1]
  have key : ∀ n g, (PowerSeries.X : PowerSeries P) ^ (n + 1) ∣ α g - β g := by
    intro n
    induction n with
    | zero =>
      intro g
      rw [zero_add, pow_one, PowerSeries.X_dvd_iff, map_sub, sub_eq_zero]
      exact h0 g
    | succ n ih =>
      intro g
      obtain ⟨c, hc⟩ := mem_frobeniusAdjoin.mp (hx.mem g)
      rw [hc, map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun e _ => ?_
      rw [map_mul, map_mul, map_pow, map_pow, hmon, ← sub_mul, ← sub_pow_char]
      have hle : n + 1 + 1 ≤ (n + 1) * p := by nlinarith [hp.out.two_le]
      refine Dvd.dvd.mul_right ((pow_dvd_pow _ hle).trans ?_) _
      rw [pow_mul]
      exact pow_dvd_pow_of_dvd (ih _) p
  refine RingHom.ext fun g => PowerSeries.ext fun m => ?_
  have h := PowerSeries.X_pow_dvd_iff.mp (key m g) m (Nat.lt_succ_self m)
  rwa [map_sub, sub_eq_zero] at h

end Unique

namespace Arc

open Polydisc

section Flatten

variable {ι R : Type*} [CommSemiring R]

theorem constantCoeff_sumFlatten {τ : Type*} (F : MvPowerSeries ι (MvPowerSeries τ R)) :
    constantCoeff (sumFlatten F) = constantCoeff (constantCoeff F) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_sumFlatten, map_zero, Prod.fst_zero,
    Prod.snd_zero, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply]

/-- A product of powers over `ι ⊕ Unit` splits into the part over `ι` and the part at `()`. -/
theorem prod_pow_sum_unit [Fintype ι] {M : Type*} [CommMonoid M] (a : ι ⊕ Unit → M)
    (n : ι ⊕ Unit →₀ ℕ) :
    (n.prod fun s e => a s ^ e) =
      (∏ i, a (Sum.inl i) ^ n (Sum.inl i)) * a (Sum.inr ()) ^ n (Sum.inr ()) := by
  rw [Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_sum_type,
    Fintype.prod_unique (fun u : Unit => a (Sum.inr u) ^ n (Sum.inr u))]

theorem sumSplit_fst_apply (n : ι ⊕ Unit →₀ ℕ) (i : ι) :
    (sumSplit ι Unit n).1 i = n (Sum.inl i) :=
  rfl

theorem sumSplit_snd_apply (n : ι ⊕ Unit →₀ ℕ) :
    (sumSplit ι Unit n).2 () = n (Sum.inr ()) :=
  rfl

/-- An exponent over `ι ⊕ Unit` is determined by its part over `ι` and its value at `()`. -/
theorem sumSplit_symm_single (n : ι ⊕ Unit →₀ ℕ) :
    (sumSplit ι Unit).symm ((sumSplit ι Unit n).1, Finsupp.single () (n (Sum.inr ()))) = n := by
  rw [AddEquiv.symm_apply_eq]
  refine Prod.ext rfl ?_
  ext
  rw [Finsupp.single_eq_same]
  rfl

end Flatten

section Shift

variable {K P : Type*} [Field K] [Field P] {p : ℕ} [Fact p.Prime] [CharP K p]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → K}

/-- The series `d_i` and `X` substituted in the Taylor shift. -/
def shiftVars (d : ι → PowerSeries P) : ι ⊕ Unit → MvPowerSeries Unit P :=
  Sum.elim d fun _ => X ()

omit [DecidableEq ι] in
theorem hasSubst_shiftVars {d : ι → PowerSeries P}
    (hd : ∀ i, PowerSeries.constantCoeff (d i) = 0) : HasSubst (shiftVars d) :=
  hasSubst_of_constantCoeff_zero fun s => by
    rcases s with i | u
    · exact hd i
    · simp [shiftVars]

/-- The Taylor shift of `φ : K → P[[X]]` by `d`: `g ↦ ∑_I φ(D^(I) g) d^I`, where `D^(I) g` is
the coefficient of `X^I` in the Taylor map of the `p`-basis `x`. -/
def taylorShift (hx : IsRingPBasis p x) (φ : K →+* PowerSeries P) {d : ι → PowerSeries P}
    (hd : ∀ i, PowerSeries.constantCoeff (d i) = 0) : K →+* PowerSeries P :=
  (substAlgHom (hasSubst_shiftVars hd)).toRingHom.comp
    (sumFlatten.comp ((MvPowerSeries.map φ).comp hx.taylor))

variable (hx : IsRingPBasis p x) (φ : K →+* PowerSeries P) {d : ι → PowerSeries P}
  (hd : ∀ i, PowerSeries.constantCoeff (d i) = 0)

theorem taylorShift_apply (g : K) :
    taylorShift hx φ hd g =
      subst (shiftVars d) (sumFlatten (MvPowerSeries.map φ (hx.taylor g))) := by
  rw [taylorShift, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    coe_substAlgHom]
  rfl

include hd in
/-- Substituting `d` and `X` into a series in `X` alone gives the series back. -/
theorem subst_shiftVars_sumFlatten_C (f : MvPowerSeries Unit P) :
    subst (shiftVars d) (sumFlatten (C f : MvPowerSeries ι (MvPowerSeries Unit P))) = f := by
  classical
  have ha := hasSubst_shiftVars hd
  refine MvPowerSeries.ext fun u => ?_
  rw [coeff_subst ha, finsum_eq_single _ ((sumSplit ι Unit).symm (0, u))]
  · rw [coeff_sumFlatten, AddEquiv.apply_symm_apply, coeff_zero_C, prod_pow_sum_unit]
    have hl : ∀ i, (sumSplit ι Unit).symm (0, u) (Sum.inl i) = 0 := fun i => by
      rw [← sumSplit_fst_apply, AddEquiv.apply_symm_apply]
      rfl
    have hr : (sumSplit ι Unit).symm (0, u) (Sum.inr ()) = u () := by
      rw [← sumSplit_snd_apply, AddEquiv.apply_symm_apply]
    have hu : u = Finsupp.single () (u ()) := Finsupp.unique_single u
    simp only [shiftVars, Sum.elim_inl, Sum.elim_inr, hl, hr, pow_zero, Finset.prod_const_one,
      one_mul]
    rw [coeff_X_pow, ite_eq_left hu, smul_eq_mul, mul_one]
  · intro n hn
    rw [coeff_sumFlatten, coeff_C]
    split_ifs with h0
    · rw [prod_pow_sum_unit]
      have hl : ∀ i, n (Sum.inl i) = 0 := fun i => by
        rw [← sumSplit_fst_apply, h0, Finsupp.coe_zero, Pi.zero_apply]
      simp only [shiftVars, Sum.elim_inl, Sum.elim_inr, hl, pow_zero, Finset.prod_const_one,
        one_mul, coeff_X_pow]
      rw [ite_eq_right, smul_zero]
      intro hu
      apply hn
      rw [← sumSplit_symm_single n, h0, hu]
    · rw [map_zero, zero_smul]

theorem constantCoeff_taylorShift (g : K) :
    PowerSeries.constantCoeff (taylorShift hx φ hd g) = PowerSeries.constantCoeff (φ g) := by
  change constantCoeff (taylorShift hx φ hd g) = constantCoeff (φ g)
  rw [taylorShift_apply, constantCoeff_subst_of_constantCoeff_zero (hasSubst_shiftVars hd),
    constantCoeff_sumFlatten, constantCoeff_map, hx.taylor_constantCoeff]
  · rintro (i | u)
    · exact hd i
    · simp [shiftVars]

theorem taylorShift_coord (i : ι) : taylorShift hx φ hd (x i) = φ (x i) + d i := by
  rw [taylorShift_apply, hx.taylor_coord, map_add, map_C, map_X, map_add, sumFlatten_X,
    subst_add (hasSubst_shiftVars hd), subst_X (hasSubst_shiftVars hd),
    subst_shiftVars_sumFlatten_C hd]
  rfl

variable [CharP P p]

/-- A ring map `ψ : K → P[[X]]` with the constant terms of `φ` is the Taylor shift of `φ` by
`d_i = ψ(x_i) - φ(x_i)`. -/
theorem eq_taylorShift {ψ : K →+* PowerSeries P}
    (h0 : ∀ g, PowerSeries.constantCoeff (ψ g) = PowerSeries.constantCoeff (φ g)) :
    ψ = taylorShift hx φ (d := fun i => ψ (x i) - φ (x i))
      (fun i => by rw [map_sub, h0, sub_self]) :=
  hx.ringHom_powerSeries_ext (fun g => by rw [constantCoeff_taylorShift, h0])
    fun i => by rw [taylorShift_coord, add_sub_cancel]

end Shift

section Bound

variable {K P : Type*} [Field K] [Field P] {p : ℕ} [Fact p.Prime] [CharP K p]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → K} (w : Valuation P ℝ≥0)

/-- The term of index `u` of a series in one variable at the radius `Λ`. -/
theorem gaussTerm_unit (Λ : ℝ≥0) (f : MvPowerSeries Unit P) (u : Unit →₀ ℕ) :
    gaussTerm (seminormOfValuation w (RingHom.id P)) (fun _ => (Λ : ℝ)) f u =
      ((w (PowerSeries.coeff (u ()) f) * Λ ^ u () : ℝ≥0) : ℝ) := by
  rw [gaussTerm, seminormOfValuation_apply, RingHom.id_apply,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_unique,
    PowerSeries.coeff_def (s := u) rfl]
  push_cast
  rfl

/-- A series in one variable whose terms at the radius `Λ` are at most `B` is bounded there, with
sup norm at most `B`. -/
theorem isGaussBounded_unit {Λ B : ℝ≥0} {f : MvPowerSeries Unit P}
    (h : ∀ m, w (PowerSeries.coeff m f) * Λ ^ m ≤ B) :
    IsGaussBounded (seminormOfValuation w (RingHom.id P)) (fun _ => (Λ : ℝ)) f ∧
      gaussNorm (seminormOfValuation w (RingHom.id P)) (fun _ => (Λ : ℝ)) f ≤ B := by
  have h' : ∀ u, gaussTerm (seminormOfValuation w (RingHom.id P)) (fun _ => (Λ : ℝ)) f u ≤ B :=
    fun u => by
      rw [gaussTerm_unit]
      exact_mod_cast h (u ())
  exact ⟨⟨B, h'⟩, gaussNorm_le_of_forall_le B.coe_nonneg h'⟩

/-- A series in one variable is restricted at the radius `Λ` if and only if its terms tend
to `0`. -/
theorem isGaussRestricted_unit_iff {Λ : ℝ≥0} {f : MvPowerSeries Unit P} :
    IsGaussRestricted (seminormOfValuation w (RingHom.id P)) (fun _ => (Λ : ℝ)) f ↔
      Tendsto (fun m => w (PowerSeries.coeff m f) * Λ ^ m) atTop (𝓝 0) := by
  have hset : ∀ e : ℝ, {u | e ≤ gaussTerm (seminormOfValuation w (RingHom.id P))
      (fun _ => (Λ : ℝ)) f u} =
      (Finsupp.single ()) '' {m | e ≤ ((w (PowerSeries.coeff m f) * Λ ^ m : ℝ≥0) : ℝ)} := by
    intro e
    ext u
    refine ⟨fun hu => ⟨u (), ?_, (Finsupp.unique_single u).symm⟩, ?_⟩
    · rwa [Set.mem_ofPred_eq, gaussTerm_unit] at hu
    · rintro ⟨m, hm, rfl⟩
      rwa [Set.mem_ofPred_eq, gaussTerm_unit, Finsupp.single_eq_same]
  have hinj : Function.Injective (Finsupp.single () : ℕ → Unit →₀ ℕ) :=
    Finsupp.single_injective ()
  rw [IsGaussRestricted, tendsto_order]
  simp only [hset, Set.finite_image_iff hinj.injOn]
  constructor
  · intro h
    refine ⟨fun a ha => absurd ha (not_lt.2 zero_le), fun e he => ?_⟩
    rw [← Nat.cofinite_eq_atTop, eventually_cofinite]
    refine (h e (NNReal.coe_pos.2 he)).subset fun m hm => ?_
    exact_mod_cast not_lt.1 hm
  · rintro ⟨-, h⟩ e he
    have h' := h e.toNNReal (Real.toNNReal_pos.2 he)
    rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at h'
    refine h'.subset fun m hm => ?_
    exact not_lt.2 (Real.toNNReal_le_iff_le_coe.2 hm)

variable (v : Valuation K ℝ≥0) (hx : IsRingPBasis p x) (φ : K →+* PowerSeries P)

/-- The radii `ε |x_i|` for the variables `Y_i` and `Λ` for `X`. -/
def shiftRadii (ε Λ : ℝ≥0) : ι ⊕ Unit → ℝ :=
  fun s => ((Sum.elim (fun i => ε * v (x i)) (fun _ => Λ) s : ℝ≥0) : ℝ)

/-- The series `∑_{I ≠ 0} φ(D^(I) g) Y^I` in the variables `Y_i` and `X`. -/
def taylorDiff (g : K) : MvPowerSeries (ι ⊕ Unit) P :=
  sumFlatten (MvPowerSeries.map φ (hx.taylor g - C g))

/-- The term of index `(I, m)` of `∑_{I ≠ 0} φ(D^(I) g) Y^I` at the radii `ε |x_i|` and `Λ`. -/
theorem gaussTerm_taylorDiff (ε Λ : ℝ≥0) (g : K) (n : ι ⊕ Unit →₀ ℕ) :
    gaussTerm (seminormOfValuation w (RingHom.id P)) (shiftRadii v (x := x) ε Λ)
        (taylorDiff hx φ g) n =
      ((w (PowerSeries.coeff (n (Sum.inr ()))
          (φ (coeff (sumSplit ι Unit n).1 (hx.taylor g - C g)))) * Λ ^ n (Sum.inr ()) *
        (ε ^ (sumSplit ι Unit n).1.degree * ∏ i, v (x i) ^ (sumSplit ι Unit n).1 i) : ℝ≥0) :
        ℝ) := by
  rw [gaussTerm, taylorDiff, coeff_sumFlatten, coeff_map, seminormOfValuation_apply,
    RingHom.id_apply, prod_pow_sum_unit, ← PowerSeries.coeff_def (sumSplit_snd_apply n)]
  simp only [shiftRadii, Sum.elim_inl, Sum.elim_inr, ← sumSplit_fst_apply]
  rw [Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  simp_rw [← mul_pow]
  push_cast
  ring

variable {v w}

theorem coeff_zero_taylor_sub_C (g : K) : coeff 0 (hx.taylor g - C g) = 0 := by
  rw [map_sub, coeff_zero_eq_constantCoeff_apply, hx.taylor_constantCoeff, coeff_zero_C, sub_self]

/-- The terms of index `(0, m)` of `∑_{I ≠ 0} φ(D^(I) g) Y^I` vanish. -/
theorem gaussTerm_taylorDiff_eq_zero (ε Λ : ℝ≥0) (g : K) {n : ι ⊕ Unit →₀ ℕ}
    (hn : (sumSplit ι Unit n).1 = 0) :
    gaussTerm (seminormOfValuation w (RingHom.id P)) (shiftRadii v (x := x) ε Λ)
      (taylorDiff hx φ g) n = 0 := by
  rw [gaussTerm_taylorDiff, hn, coeff_zero_taylor_sub_C, map_zero, map_zero, map_zero, zero_mul,
    zero_mul, NNReal.coe_zero]

/-- The terms of `∑_{I ≠ 0} φ(D^(I) g) Y^I` are at most `(C ε)^|I| |g|`. -/
theorem gaussTerm_taylorDiff_le {Λ C ε : ℝ≥0}
    (hT : ∀ g (I : ι →₀ ℕ), v (coeff I (hx.taylor g)) * ∏ i, v (x i) ^ I i ≤ C ^ I.degree * v g)
    (hφ : ∀ g m, w (PowerSeries.coeff m (φ g)) * Λ ^ m ≤ v g) (g : K) (n : ι ⊕ Unit →₀ ℕ) :
    gaussTerm (seminormOfValuation w (RingHom.id P)) (shiftRadii v (x := x) ε Λ)
        (taylorDiff hx φ g) n ≤
      (((C * ε) ^ (sumSplit ι Unit n).1.degree * v g : ℝ≥0) : ℝ) := by
  by_cases hI : (sumSplit ι Unit n).1 = 0
  · rw [gaussTerm_taylorDiff_eq_zero hx φ ε Λ g hI]
    exact NNReal.coe_nonneg _
  rw [gaussTerm_taylorDiff, NNReal.coe_le_coe]
  set I := (sumSplit ι Unit n).1
  have hD : coeff I (hx.taylor g - MvPowerSeries.C g) = coeff I (hx.taylor g) := by
    rw [map_sub, coeff_C, ite_eq_right hI, sub_zero]
  rw [hD]
  calc w (PowerSeries.coeff (n (Sum.inr ())) (φ (coeff I (hx.taylor g)))) *
        Λ ^ n (Sum.inr ()) * (ε ^ I.degree * ∏ i, v (x i) ^ I i)
      ≤ v (coeff I (hx.taylor g)) * (ε ^ I.degree * ∏ i, v (x i) ^ I i) :=
        mul_le_mul_of_nonneg_right (hφ _ _) zero_le
    _ = ε ^ I.degree * (v (coeff I (hx.taylor g)) * ∏ i, v (x i) ^ I i) := by ring
    _ ≤ ε ^ I.degree * (C ^ I.degree * v g) := mul_le_mul_of_nonneg_left (hT g I) zero_le
    _ = (C * ε) ^ I.degree * v g := by ring

/-- The series `∑_{I ≠ 0} φ(D^(I) g) Y^I` is restricted at the radii `ε |x_i|` and `Λ` when
`C ε < 1` and the terms of every `φ(g)` tend to `0`: a term at least `e` has `|I|` bounded, since
`(C ε)^|I| |g| ≥ e`, and for each `I` finitely many `m`. -/
theorem isGaussRestricted_taylorDiff {Λ C ε : ℝ≥0} (hCε : C * ε < 1)
    (hT : ∀ g (I : ι →₀ ℕ), v (coeff I (hx.taylor g)) * ∏ i, v (x i) ^ I i ≤ C ^ I.degree * v g)
    (hφ : ∀ g m, w (PowerSeries.coeff m (φ g)) * Λ ^ m ≤ v g)
    (hφt : ∀ g, Tendsto (fun m => w (PowerSeries.coeff m (φ g)) * Λ ^ m) atTop (𝓝 0)) (g : K) :
    IsGaussRestricted (seminormOfValuation w (RingHom.id P)) (shiftRadii v (x := x) ε Λ)
      (taylorDiff hx φ g) := by
  intro e he
  have he' : 0 < e.toNNReal := Real.toNNReal_pos.2 he
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (C * ε) ^ N * v g < e.toNNReal := by
    rcases eq_or_ne (v g) 0 with h | h
    · exact ⟨0, by rwa [h, mul_zero]⟩
    · obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one (div_pos he' (pos_iff_ne_zero.2 h)) hCε
      exact ⟨N, (lt_div_iff₀ (pos_iff_ne_zero.2 h)).1 hN⟩
  have hfin : ∀ I : ι →₀ ℕ, {m : ℕ | e ≤ ((w (PowerSeries.coeff m (φ (coeff I
      (hx.taylor g - MvPowerSeries.C g)))) * Λ ^ m * (ε ^ I.degree * ∏ i, v (x i) ^ I i) : ℝ≥0) : ℝ)}.Finite := by
    intro I
    have ht := (hφt (coeff I (hx.taylor g - MvPowerSeries.C g))).mul_const (ε ^ I.degree * ∏ i, v (x i) ^ I i)
    rw [zero_mul] at ht
    have h := ht.eventually (gt_mem_nhds he')
    rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at h
    refine h.subset fun m hm => ?_
    exact not_lt.2 (Real.toNNReal_le_iff_le_coe.2 hm)
  refine ((Finsupp.finite_of_degree_le N).biUnion fun I _ => (hfin I).image
    fun m => (sumSplit ι Unit).symm (I, Finsupp.single () m)).subset fun n hn => ?_
  refine Set.mem_biUnion (x := (sumSplit ι Unit n).1) ?_
    ⟨n (Sum.inr ()), ?_, sumSplit_symm_single n⟩
  · by_contra hlt
    rw [Set.mem_ofPred_eq, not_le] at hlt
    have h1 := le_trans (show e ≤ _ from hn) (gaussTerm_taylorDiff_le hx φ (ε := ε) hT hφ g n)
    have h2 : (C * ε) ^ (sumSplit ι Unit n).1.degree * v g ≤ (C * ε) ^ N * v g :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one zero_le hCε.le hlt.le) zero_le
    have h3 := Real.toNNReal_le_iff_le_coe.2 h1
    exact absurd (h3.trans h2) (not_le.2 hN)
  · have h := hn
    rwa [Set.mem_ofPred_eq, gaussTerm_taylorDiff] at h

variable {d : ι → PowerSeries P} (hd : ∀ i, PowerSeries.constantCoeff (d i) = 0)

include hd in
theorem subst_taylorDiff (g : K) :
    subst (shiftVars d) (taylorDiff hx φ g) = taylorShift hx φ hd g - φ g := by
  rw [taylorDiff, map_sub, map_sub, subst_sub (hasSubst_shiftVars hd),
    ← taylorShift_apply hx φ hd, map_C, subst_shiftVars_sumFlatten_C hd]

omit [Fintype ι] [DecidableEq ι] in
/-- The series `d_i` and `X` are bounded at the radius `Λ` by `ε |x_i|` and `Λ`. -/
theorem gaussNorm_shiftVars_le {Λ ε : ℝ≥0}
    (hd' : ∀ i m, w (PowerSeries.coeff m (d i)) * Λ ^ m ≤ ε * v (x i)) (s : ι ⊕ Unit) :
    IsGaussBounded (seminormOfValuation w (RingHom.id P)) (fun _ => (Λ : ℝ)) (shiftVars d s) ∧
      gaussNorm (seminormOfValuation w (RingHom.id P)) (fun _ => (Λ : ℝ)) (shiftVars d s) ≤
        shiftRadii v (x := x) ε Λ s := by
  rcases s with i | u
  · exact isGaussBounded_unit w (hd' i)
  · refine isGaussBounded_unit w fun m => ?_
    change w (PowerSeries.coeff m PowerSeries.X) * Λ ^ m ≤ Λ
    rw [PowerSeries.coeff_X]
    split_ifs with hm
    · rw [hm, map_one, one_mul, pow_one]
    · rw [map_zero, zero_mul]
      exact zero_le

variable [CharP P p]

/-- **The Taylor perturbation bound.** Let `φ, ψ : K → P[[X]]` be ring maps with the same constant
terms, with `|φ_m(g)| Λ^m ≤ |g|`, and let the Taylor coefficients of the `p`-basis `x` satisfy
`|D^(I) g| ∏_i |x_i|^(I_i) ≤ C^|I| |g|`. If `|ψ_m(x_i) - φ_m(x_i)| Λ^m ≤ ε |x_i|` and
`C ε ≤ 1`, then `|ψ_m(g) - φ_m(g)| Λ^m ≤ C ε |g|` for all `g` and `m`. -/
theorem valuation_coeff_sub_le {ψ : K →+* PowerSeries P} {Λ C ε : ℝ≥0} (hΛ : 0 < Λ)
    (hCε : C * ε ≤ 1)
    (hT : ∀ g (I : ι →₀ ℕ), v (coeff I (hx.taylor g)) * ∏ i, v (x i) ^ I i ≤ C ^ I.degree * v g)
    (hφ : ∀ g m, w (PowerSeries.coeff m (φ g)) * Λ ^ m ≤ v g)
    (h0 : ∀ g, PowerSeries.constantCoeff (ψ g) = PowerSeries.constantCoeff (φ g))
    (hψ : ∀ i m, w (PowerSeries.coeff m (ψ (x i) - φ (x i))) * Λ ^ m ≤ ε * v (x i))
    (g : K) (m : ℕ) : w (PowerSeries.coeff m (ψ g - φ g)) * Λ ^ m ≤ C * ε * v g := by
  have hd : ∀ i, PowerSeries.constantCoeff (ψ (x i) - φ (x i)) = 0 := fun i => by
    rw [map_sub, h0, sub_self]
  have hv := isNonarchimedean_seminormOfValuation w
  have hρ : ∀ _ : Unit, (0 : ℝ) < Λ := fun _ => NNReal.coe_pos.2 hΛ
  have hb := gaussNorm_shiftVars_le (v := v) (w := w) (d := fun i => ψ (x i) - φ (x i)) hψ
  have hG : ∀ n, gaussTerm (seminormOfValuation w (RingHom.id P)) (shiftRadii v (x := x) ε Λ)
      (taylorDiff hx φ g) n ≤ ((C * ε * v g : ℝ≥0) : ℝ) := fun n => by
    by_cases hI : (sumSplit ι Unit n).1 = 0
    · rw [gaussTerm_taylorDiff_eq_zero hx φ ε Λ g hI]
      exact NNReal.coe_nonneg _
    refine (gaussTerm_taylorDiff_le hx φ hT hφ g n).trans (NNReal.coe_le_coe.2 ?_)
    exact mul_le_mul_of_nonneg_right (pow_le_of_le_one zero_le hCε
      (mt (Finsupp.degree_eq_zero_iff _).1 hI)) zero_le
  have hGb : IsGaussBounded (seminormOfValuation w (RingHom.id P)) (shiftRadii v (x := x) ε Λ)
      (taylorDiff hx φ g) := ⟨_, hG⟩
  have hs := hasSubst_shiftVars hd
  have h := ((hGb.subst hv hρ hs (fun s => (hb s).1) fun s => (hb s).2).gaussTerm_le
    (Finsupp.single () m)).trans ((gaussNorm_subst_le hv hρ hs (fun s => (hb s).1)
      (fun s => (hb s).2) hGb).trans (gaussNorm_le_of_forall_le (NNReal.coe_nonneg _) hG))
  rw [subst_taylorDiff hx φ hd, ← eq_taylorShift hx φ h0, gaussTerm_unit,
    Finsupp.single_eq_same, NNReal.coe_le_coe] at h
  exact h

/-- **The Taylor perturbation bound, for convergence.** Under the hypotheses of
`Singularity.Arc.valuation_coeff_sub_le` with `C ε < 1`, if the terms `|φ_m(g)| Λ^m` and
`|ψ_m(x_i) - φ_m(x_i)| Λ^m` tend to `0`, then so do the terms `|ψ_m(g) - φ_m(g)| Λ^m`. -/
theorem tendsto_coeff_sub {ψ : K →+* PowerSeries P} {Λ C ε : ℝ≥0} (hΛ : 0 < Λ)
    (hCε : C * ε < 1)
    (hT : ∀ g (I : ι →₀ ℕ), v (coeff I (hx.taylor g)) * ∏ i, v (x i) ^ I i ≤ C ^ I.degree * v g)
    (hφ : ∀ g m, w (PowerSeries.coeff m (φ g)) * Λ ^ m ≤ v g)
    (hφt : ∀ g, Tendsto (fun m => w (PowerSeries.coeff m (φ g)) * Λ ^ m) atTop (𝓝 0))
    (h0 : ∀ g, PowerSeries.constantCoeff (ψ g) = PowerSeries.constantCoeff (φ g))
    (hψ : ∀ i m, w (PowerSeries.coeff m (ψ (x i) - φ (x i))) * Λ ^ m ≤ ε * v (x i))
    (hψt : ∀ i, Tendsto (fun m => w (PowerSeries.coeff m (ψ (x i) - φ (x i))) * Λ ^ m) atTop
      (𝓝 0)) (g : K) :
    Tendsto (fun m => w (PowerSeries.coeff m (ψ g - φ g)) * Λ ^ m) atTop (𝓝 0) := by
  have hd : ∀ i, PowerSeries.constantCoeff (ψ (x i) - φ (x i)) = 0 := fun i => by
    rw [map_sub, h0, sub_self]
  have hv := isNonarchimedean_seminormOfValuation w
  have hρ : ∀ _ : Unit, (0 : ℝ) < Λ := fun _ => NNReal.coe_pos.2 hΛ
  have hb := gaussNorm_shiftVars_le (v := v) (w := w) (d := fun i => ψ (x i) - φ (x i)) hψ
  have hr : ∀ s, IsGaussRestricted (seminormOfValuation w (RingHom.id P)) (fun _ => (Λ : ℝ))
      (shiftVars (fun i => ψ (x i) - φ (x i)) s) := by
    rintro (i | u)
    · exact (isGaussRestricted_unit_iff w).2 (hψt i)
    · have h := isGaussRestricted_coe (v := seminormOfValuation w (RingHom.id P))
        (r := fun _ : Unit => (Λ : ℝ)) (MvPolynomial.X () : MvPolynomial Unit P)
      rwa [MvPolynomial.coe_X] at h
  have h := IsGaussRestricted.subst hv hρ (hasSubst_shiftVars hd) hr (fun s => (hb s).2)
    (isGaussRestricted_taylorDiff hx φ hCε hT hφ hφt g)
  rw [subst_taylorDiff hx φ hd, ← eq_taylorShift hx φ h0] at h
  exact (isGaussRestricted_unit_iff w).1 h

end Bound

end Arc

end Singularity
