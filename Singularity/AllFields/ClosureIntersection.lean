/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.PowerSeries.Inverse
import Singularity.AllFields.LaurentClosure
import Singularity.AllFields.PClosure

/-!
# The closure `K_{B₀}` of `B₀ = {s, t₁, …, t_N}` in `K = L((s))`

Worked example 23.2.8(i) and (iii) of Volume 10 of the handbook. For `L = 𝔽_p(t₁, t₂, …)`, `K = L((s))`, `N ≥ 0` and `B₀ = {s, t₁, …, t_N}`, the set `B₀` is `p`-independent in `K`, and the closure `K_{B₀}` is `𝔽_p(t₁, …, t_N)((s))`.

## Main results

* `InfRatFun.iInf_closure_pow_eq`: `⋂_{e ≥ 1} L^{p^e}(t₁, …, t_N) = 𝔽_p(t₁, …, t_N)`.
* `InfLaurent.pClosure_closureBasis`: Worked example 23.2.8(iii), `K_{B₀} = 𝔽_p(t₁, …, t_N)((s))`.
* `InfLaurent.isPIndependent_closureBasis`: Worked example 23.2.8(i), `B₀` is `p`-independent in `K`.

## The proof

For part (i), each `b ∈ B₀` lies outside a subfield of `K` that contains `K^p` and `B₀ \ {b}`, so `b ∉ K^p(B₀ \ {b})`. For `b = s` this is the subfield of the series supported on `pℤ`. For `b = t_j` it is `F((s))`, where `F` is the subfield of the `c ∈ L` whose Taylor series in `t_j`, described below, has no term `X^k` with `0 < k < p`. It contains `L^p` and the `t_i` with `i ≠ j`, but not `t_j`, whose series is `t_j + X`. The book instead compares coefficients of `s^{pm+j}` and uses that `t₁, …, t_N` are `p`-independent in `L`.

For part (iii), by Worked example 23.2.8(ii) the closure is `(⋂_e L_e)((s))` with `L_e = L^{p^e}(t₁, …, t_N)`, so it remains to show `⋂_e L_e = G` for `G = 𝔽_p(t₁, …, t_N)`. The book does this with two facts on rational functions: `⋂_e R(x^{p^e}) = R` by a degree count, and `A(U₁) ∩ A(U₂) = A` by comparing coefficients.

The proof here removes one variable `t_j`, `j > N`, at a time by a Taylor expansion. The substitution `t_j ↦ t_j + X` is a ring map `L → L[[X]]`, and it sends `L^{p^e}` into the series whose coefficients of `X^k` vanish for `0 < k < p^e`, and fixes the `t_i` with `i ≠ j`. These series form a subfield, so an element `c` of `⋂_e L_e` is sent to the constant series `c`. Write `c = f / g` with polynomials `f` and `g`, and let `ρ` set `t_j` to zero. Since the series of `c` is constant, `f(t_j + X) g = c g(t_j + X) g = f g(t_j + X)`, and substituting `t_j ↦ 0` and `X ↦ t_j` gives `ρ(f) g = ρ(g) f`. If `ρ(g) ≠ 0`, then `c = ρ(f) / ρ(g)` does not involve `t_j`. If `ρ(g) = 0`, then `ρ(f) = 0`, so `t_j` divides `f` and `g`, and the argument repeats with `f / t_j` and `g / t_j`, which have smaller degree. Removing the finitely many variables `t_j`, `j > N`, of `f` and `g` one at a time puts `c` in `G`.
-/

namespace Singularity

open MvPolynomial

namespace InfRatFun

variable {p : ℕ} [Fact p.Prime]

local notation "𝔸" => MvPolynomial ℕ+ (ZMod p)

/-- The substitution setting the variables outside `W` to zero. -/
private noncomputable def proj (W : Set ℕ+) : 𝔸 →ₐ[ZMod p] 𝔸 :=
  open Classical in aeval fun i => if i ∈ W then X i else 0

private theorem proj_eq_self {W : Set ℕ+} {q : 𝔸} (hq : q ∈ supported (ZMod p) W) :
    proj W q = q := by
  have : supported (ZMod p) W ≤ AlgHom.equalizer (proj W) (AlgHom.id _ _) :=
    Algebra.adjoin_le <| by
      rintro _ ⟨i, hi, rfl⟩
      simp [proj, hi]
  exact this hq

private theorem proj_mem {V W : Set ℕ+} {q : 𝔸} (hq : q ∈ supported (ZMod p) V) :
    proj W q ∈ supported (ZMod p) (V ∩ W) := by
  have : (supported (ZMod p) V).map (proj W) ≤ supported (ZMod p) (V ∩ W) := by
    rw [supported_eq_adjoin_X, AlgHom.map_adjoin]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    by_cases hiW : i ∈ W
    · simpa [proj, hiW] using (X_mem_supported (R := ZMod p) (s := V ∩ W)).2 ⟨hi, hiW⟩
    · simp [proj, hiW]
  exact this ⟨q, hq, rfl⟩

/-- If `t_j q` has no variable outside `V` and `j ∈ V`, then neither has `q`. -/
private theorem mem_supported_of_X_mul {V : Set ℕ+} {j : ℕ+} (hj : j ∈ V) {q : 𝔸}
    (h : X j * q ∈ supported (ZMod p) V) : q ∈ supported (ZMod p) V := by
  have h1 := proj_eq_self h
  rw [map_mul, show proj V (X j : 𝔸) = X j by simp [proj, hj]] at h1
  rw [← mul_left_cancel₀ (X_ne_zero j) h1]
  simpa using proj_mem (W := V) (show q ∈ supported (ZMod p) Set.univ by simp)

/-- `t_j` divides `q - ρ(q)`, where `ρ` sets `t_j` to zero. -/
private theorem X_dvd_sub_proj (j : ℕ+) (q : 𝔸) : X j ∣ q - proj {j}ᶜ q := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  have : (Ideal.Quotient.mkₐ (ZMod p) (Ideal.span {(X j : 𝔸)})).comp (proj {j}ᶜ) =
      Ideal.Quotient.mkₐ _ _ := by
    ext i
    by_cases h : i = j
    · subst h
      simp [proj]
    · simp [proj, h]
  simpa using (AlgHom.congr_fun this q).symm

/-- The Taylor substitution `t_j ↦ t_j + X`. -/
private noncomputable def shift (j : ℕ+) : 𝔸 →ₐ[ZMod p] Polynomial 𝔸 :=
  aeval fun i => if i = j then Polynomial.C (X i) + Polynomial.X else Polynomial.C (X i)

/-- Substituting `t_j ↦ 0` and `X ↦ t_j` undoes the Taylor substitution. -/
private theorem eval₂_shift (j : ℕ+) (q : 𝔸) :
    (shift j q).eval₂ ((proj {j}ᶜ : 𝔸 →ₐ[ZMod p] 𝔸) : 𝔸 →+* 𝔸) (X j) = q := by
  have : (Polynomial.eval₂RingHom ((proj {j}ᶜ : 𝔸 →ₐ[ZMod p] 𝔸) : 𝔸 →+* 𝔸) (X j)).comp
      (shift j).toRingHom = RingHom.id _ := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
    · simp [shift, proj]
    · by_cases h : i = j
      · subst h
        simp [shift, proj]
      · simp [shift, proj, h]
  exact RingHom.congr_fun this q

private theorem eval_zero_shift (j : ℕ+) (q : 𝔸) : (shift j q).eval 0 = q := by
  have : (Polynomial.evalRingHom (0 : 𝔸)).comp (shift j).toRingHom = RingHom.id _ := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
    · simp [shift]
    · by_cases h : i = j
      · subst h
        simp [shift]
      · simp [shift, h]
  exact RingHom.congr_fun this q

/-- The map `𝔸[X] → L[[X]]`. -/
private noncomputable def toSeries : Polynomial 𝔸 →+* PowerSeries (InfRatFun p) :=
  Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.mapRingHom (algebraMap 𝔸 _))

private theorem toSeries_injective : Function.Injective (toSeries (p := p)) :=
  fun _ _ h => Polynomial.map_injective _ (IsFractionRing.injective 𝔸 (InfRatFun p))
    (Polynomial.coe_injective _ h)

private theorem toSeries_C (a : 𝔸) :
    toSeries (Polynomial.C a) = PowerSeries.C (algebraMap 𝔸 (InfRatFun p) a) := by
  simp [toSeries, Polynomial.coe_C]

private theorem constantCoeff_toSeries_shift (j : ℕ+) (q : 𝔸) :
    PowerSeries.constantCoeff (toSeries (shift j q)) = algebraMap 𝔸 (InfRatFun p) q := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [toSeries, Polynomial.coeff_zero_eq_eval_zero, eval_zero_shift]

/-- The Taylor substitution `t_j ↦ t_j + X` as a ring map `L → L[[X]]`. -/
private noncomputable def taylor (j : ℕ+) : InfRatFun p →+* PowerSeries (InfRatFun p) :=
  IsLocalization.lift (M := nonZeroDivisors 𝔸) (g := toSeries.comp (shift j).toRingHom)
    fun y => by
      show IsUnit (toSeries (shift j (y : 𝔸)))
      rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_toSeries_shift]
      exact ((map_ne_zero_iff _ (IsFractionRing.injective 𝔸 (InfRatFun p))).2
        (nonZeroDivisors.ne_zero y.2)).isUnit

private theorem taylor_algebraMap (j : ℕ+) (q : 𝔸) :
    taylor j (algebraMap 𝔸 _ q) = toSeries (shift j q) :=
  IsLocalization.lift_eq _ _

private theorem constantCoeff_taylor (j : ℕ+) (c : InfRatFun p) :
    PowerSeries.constantCoeff (taylor j c) = c := by
  have : PowerSeries.constantCoeff.comp (taylor (p := p) j) = RingHom.id _ :=
    IsLocalization.ringHom_ext (nonZeroDivisors 𝔸) <| RingHom.ext fun q => by
      simp [taylor_algebraMap, constantCoeff_toSeries_shift]
  exact RingHom.congr_fun this c

private theorem taylor_t {i j : ℕ+} (h : i ≠ j) : taylor j (t p i) = PowerSeries.C (t p i) := by
  rw [t, taylor_algebraMap, ← toSeries_C]
  simp [shift, h]

/-- A coefficient of `F G` below the first nonzero positive degree of `F`. -/
private theorem coeff_mul_of_lt {R : Type*} [CommRing R] {q k : ℕ} {F G : PowerSeries R}
    (hF : ∀ k, 0 < k → k < q → PowerSeries.coeff k F = 0) (hk : k < q) :
    PowerSeries.coeff k (F * G) = PowerSeries.constantCoeff F * PowerSeries.coeff k G := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, k)]
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · rintro ⟨i, l⟩ hil hne
    replace hil : i + l = k := by simpa using hil
    have hi : 0 < i := Nat.pos_of_ne_zero fun h => hne (by subst h; simp at hil; simp [hil])
    rw [hF i hi (by omega), zero_mul]
  · exact fun h => (h (by simp)).elim

/-- The elements `c` of `L` whose Taylor series in `t_j` has no term `X^k` with `0 < k < q`. -/
private noncomputable def taylorSubfield (j : ℕ+) (q : ℕ) : Subfield (InfRatFun p) where
  carrier := {c | ∀ k, 0 < k → k < q → PowerSeries.coeff k (taylor j c) = 0}
  mul_mem' {a b} ha hb k hk hkq := by
    rw [map_mul, coeff_mul_of_lt ha hkq, hb k hk hkq, mul_zero]
  one_mem' k hk _ := by simp [hk.ne']
  add_mem' {a b} ha hb k hk hkq := by rw [map_add, map_add, ha k hk hkq, hb k hk hkq, add_zero]
  zero_mem' k _ _ := by rw [map_zero, map_zero]
  neg_mem' {a} ha k hk hkq := by rw [map_neg, map_neg, ha k hk hkq, neg_zero]
  inv_mem' a ha k hk hkq := by
    rcases eq_or_ne a 0 with rfl | h0
    · rw [inv_zero, map_zero, map_zero]
    have h := congrArg (PowerSeries.coeff k) (map_mul (taylor j) a a⁻¹)
    rw [mul_inv_cancel₀ h0, map_one, PowerSeries.coeff_one, coeff_mul_of_lt ha hkq,
      constantCoeff_taylor] at h
    simp only [hk.ne', ↓reduceIte] at h
    exact (mul_eq_zero.1 h.symm).resolve_left h0

private theorem pow_mem_taylorSubfield (j : ℕ+) (e : ℕ) (x : InfRatFun p) :
    x ^ p ^ e ∈ taylorSubfield j (p ^ e) := by
  intro k hk hkq
  rw [map_pow, ← PowerSeries.map_iterateFrobenius_expand p (Fact.out : p.Prime).ne_zero,
    PowerSeries.coeff_map,
    PowerSeries.coeff_expand_of_not_dvd _ _ _ (Nat.not_dvd_of_pos_of_lt hk hkq), map_zero]

private theorem t_mem_taylorSubfield {i j : ℕ+} (h : i ≠ j) (q : ℕ) :
    t p i ∈ taylorSubfield j q :=
  fun k hk _ => by simp [taylor_t h, PowerSeries.coeff_C, hk.ne']

/-- The Taylor series of `t_j` in `t_j` is `t_j + X`, so `t_j` is not in the Taylor subfield. -/
private theorem t_notMem_taylorSubfield (j : ℕ+) : t p j ∉ taylorSubfield j p := fun h => by
  have h1 := h 1 one_pos (Fact.out : p.Prime).one_lt
  rw [t, taylor_algebraMap] at h1
  simp [shift, toSeries] at h1

/-- For `j > N`, the field `L^{p^e}(t₁, …, t_N)` lies in the Taylor subfield of `t_j`. -/
private theorem closure_le_taylorSubfield {N : ℕ} {j : ℕ+} (hj : N < (j : ℕ)) (e : ℕ) :
    Subfield.closure (Set.range (fun x : InfRatFun p => x ^ p ^ e) ∪ tSet p N) ≤
      taylorSubfield j (p ^ e) := by
  classical
  refine Subfield.closure_le.2 (Set.union_subset ?_ fun x hx => ?_)
  · rintro _ ⟨x, rfl⟩
    exact pow_mem_taylorSubfield j e x
  · simp only [tSet, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    have hij : i.succPNat ≠ j := fun h => by
      rw [← h, Nat.succPNat_coe] at hj
      omega
    intro k hk _
    simp [taylor_t hij, PowerSeries.coeff_C, hk.ne']

/-- An element of `⋂_e L_e` has a constant Taylor series in each `t_j`, `j > N`. -/
private theorem taylor_eq_C {N : ℕ} {c : InfRatFun p}
    (hc : ∀ e, c ∈ Subfield.closure (Set.range (fun x : InfRatFun p => x ^ p ^ (e + 1)) ∪
      tSet p N)) {j : ℕ+} (hj : N < (j : ℕ)) : taylor j c = PowerSeries.C c := by
  ext k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_taylor,
      PowerSeries.coeff_zero_C]
  · simp only [PowerSeries.coeff_C, hk.ne', ↓reduceIte]
    have hp := (Fact.out : p.Prime).one_lt
    exact closure_le_taylorSubfield hj (k + 1) (hc k) k hk
      ((Nat.lt_pow_self hp).trans (Nat.pow_lt_pow_right hp k.lt_succ_self))

/-- `c = f / g` for polynomials `f` and `g` in the variables `t_i`, `i ∈ V`. -/
private def IsQuot (V : Set ℕ+) (c : InfRatFun p) : Prop :=
  ∃ f g : 𝔸, f ∈ supported (ZMod p) V ∧ g ∈ supported (ZMod p) V ∧ g ≠ 0 ∧
    c * algebraMap 𝔸 _ g = algebraMap 𝔸 _ f

private theorem IsQuot.mono {V W : Set ℕ+} (h : V ⊆ W) {c : InfRatFun p} (hc : IsQuot V c) :
    IsQuot W c := by
  obtain ⟨f, g, hf, hg, hg0, hfg⟩ := hc
  exact ⟨f, g, supported_mono h hf, supported_mono h hg, hg0, hfg⟩

/-- If the Taylor series of `c` in `t_j` is constant, then `ρ(f) g = ρ(g) f` for `c = f / g`. -/
private theorem proj_mul_eq {j : ℕ+} {c : InfRatFun p} (hc : taylor j c = PowerSeries.C c)
    {f g : 𝔸} (hfg : c * algebraMap 𝔸 _ g = algebraMap 𝔸 _ f) :
    proj {j}ᶜ f * g = proj {j}ᶜ g * f := by
  have key : Polynomial.C f * shift j g = Polynomial.C g * shift j f := by
    apply toSeries_injective
    have h1 := congrArg (taylor j) hfg
    rw [map_mul, hc, taylor_algebraMap, taylor_algebraMap] at h1
    rw [map_mul, map_mul, toSeries_C, toSeries_C, ← h1, ← hfg, map_mul]
    ring
  simpa [eval₂_shift] using
    congrArg (Polynomial.eval₂ ((proj {j}ᶜ : 𝔸 →ₐ[ZMod p] 𝔸) : 𝔸 →+* 𝔸) (X j)) key

/-- One step of the descent: if the Taylor series of `c` in `t_j` is constant, then `t_j` can be removed from a presentation `c = f / g`. -/
private theorem IsQuot.diff {j : ℕ+} {c : InfRatFun p} (hc : taylor j c = PowerSeries.C c)
    {V : Set ℕ+} (h : IsQuot V c) : IsQuot (V \ {j}) c := by
  obtain ⟨f, g, hf, hg, hg0, hfg⟩ := h
  suffices ∀ n, ∀ f g : 𝔸, g.totalDegree < n → f ∈ supported (ZMod p) V →
      g ∈ supported (ZMod p) V → g ≠ 0 → c * algebraMap 𝔸 _ g = algebraMap 𝔸 _ f →
      IsQuot (V \ {j}) c from this _ f g (Nat.lt_succ_self _) hf hg hg0 hfg
  intro n
  induction n with
  | zero => exact fun _ _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
  intro f g hn hf hg hg0 hfg
  have key := proj_mul_eq hc hfg
  by_cases hρ : proj {j}ᶜ g = 0
  · rw [hρ, zero_mul, mul_eq_zero, or_iff_left hg0] at key
    obtain ⟨f₁, rfl⟩ : X j ∣ f := by simpa [key] using X_dvd_sub_proj j f
    obtain ⟨g₁, rfl⟩ : X j ∣ g := by simpa [hρ] using X_dvd_sub_proj j g
    have hjV : j ∈ V := by
      by_contra hjV
      refine hg0 ?_
      rw [← proj_eq_self (supported_mono (Set.subset_compl_singleton_iff.2 hjV) hg), hρ]
    have hg₁ : g₁ ≠ 0 := right_ne_zero_of_mul hg0
    have hX : algebraMap 𝔸 (InfRatFun p) (X j) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective 𝔸 _)).2 (X_ne_zero j)
    refine ih f₁ g₁ ?_ (mem_supported_of_X_mul hjV hf) (mem_supported_of_X_mul hjV hg) hg₁ ?_
    · rw [totalDegree_mul_of_isDomain (X_ne_zero j) hg₁, totalDegree_X] at hn
      omega
    · rw [map_mul, map_mul] at hfg
      exact mul_left_cancel₀ hX (by linear_combination hfg)
  · refine ⟨proj {j}ᶜ f, proj {j}ᶜ g, proj_mem hf, proj_mem hg, hρ, ?_⟩
    have hg' : algebraMap 𝔸 (InfRatFun p) g ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective 𝔸 _)).2 hg0
    have h := congrArg (algebraMap 𝔸 (InfRatFun p)) key
    rw [map_mul, map_mul, ← hfg] at h
    exact mul_right_cancel₀ hg' (by linear_combination -h)

private theorem t_mem_tSet {N : ℕ} {i : ℕ+} (hi : (i : ℕ) ≤ N) : t p i ∈ tSet p N := by
  classical
  simp only [tSet, Finset.mem_image, Finset.mem_range]
  have := i.pos
  exact ⟨i.natPred, by rw [PNat.natPred]; omega, congrArg (t p) i.succPNat_natPred⟩

/-- A quotient of polynomials in `t₁, …, t_N` lies in `𝔽_p(t₁, …, t_N)`. -/
private theorem IsQuot.mem_closure {N : ℕ} {c : InfRatFun p}
    (h : IsQuot {i | (i : ℕ) ≤ N} c) : c ∈ Subfield.closure (tSet p N : Set (InfRatFun p)) := by
  obtain ⟨f, g, hf, hg, hg0, hfg⟩ := h
  have hmem : ∀ q ∈ supported (ZMod p) {i : ℕ+ | (i : ℕ) ≤ N},
      algebraMap 𝔸 (InfRatFun p) q ∈ Subfield.closure (tSet p N : Set (InfRatFun p)) := by
    intro q hq
    induction hq using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      exact Subfield.subset_closure (t_mem_tSet hi)
    | algebraMap r =>
      obtain ⟨z, rfl⟩ := ZMod.intCast_surjective r
      rw [map_intCast, map_intCast]
      exact intCast_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  rw [eq_div_of_mul_eq ((map_ne_zero_iff _ (IsFractionRing.injective 𝔸 _)).2 hg0) hfg]
  exact div_mem (hmem f hf) (hmem g hg)

/-- `⋂_{e ≥ 1} L^{p^e}(t₁, …, t_N) = 𝔽_p(t₁, …, t_N)` (Worked example 23.2.8(iii)). -/
theorem iInf_closure_pow_eq (N : ℕ) :
    ⨅ e : ℕ, Subfield.closure (Set.range (fun x : InfRatFun p => x ^ p ^ (e + 1)) ∪
      tSet p N) = Subfield.closure (tSet p N : Set (InfRatFun p)) := by
  refine le_antisymm (fun c hc => ?_) (le_iInf fun e => Subfield.closure_mono
    Set.subset_union_right)
  rw [Subfield.mem_iInf] at hc
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := 𝔸) c
  have hg0 : g ≠ 0 := nonZeroDivisors.ne_zero hg
  have hq : IsQuot ({i | (i : ℕ) ≤ N} ∪ ↑(f.vars ∪ g.vars)) (algebraMap 𝔸 _ f / algebraMap 𝔸 _ g) :=
    ⟨f, g, supported_mono (fun i hi => Set.mem_union_right _
        (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hi)))) (mem_supported_vars f),
      supported_mono (fun i hi => Set.mem_union_right _
        (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_coe.1 hi)))) (mem_supported_vars g),
      hg0,
      div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective 𝔸 _)).2 hg0)⟩
  refine IsQuot.mem_closure ?_
  generalize f.vars ∪ g.vars = W at hq
  induction W using Finset.induction_on with
  | empty => simpa using hq
  | insert j W _ ih =>
    refine ih ?_
    by_cases hj : (j : ℕ) ≤ N
    · refine hq.mono fun i hi => ?_
      simp only [Finset.coe_insert, Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq,
        Finset.mem_coe] at hi ⊢
      rcases hi with hi | rfl | hi
      exacts [Or.inl hi, Or.inl hj, Or.inr hi]
    · refine (hq.diff (taylor_eq_C hc (not_le.1 hj))).mono fun i hi => ?_
      simp only [Finset.coe_insert, Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hi
      tauto

end InfRatFun

section PIndependent

open Singularity.Algebra

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- If a subfield `F` contains `K^p` and `S` but not `b`, then `b ∉ K^p(S)`. -/
private theorem not_mem_adjoin_of_subfield {F : Subfield K} (hF : ∀ x : K, x ^ p ∈ F)
    {S : Set K} (hS : S ⊆ F) {b : K} (hb : b ∉ F) :
    b ∉ IntermediateField.adjoin (pSubring (K := K) (⊥ : Subfield K) p) S := by
  refine fun h => hb (Subfield.closure_le.2 (Set.union_subset ?_ hS)
    (IntermediateField.mem_toSubfield _ _ |>.2 h))
  rintro _ ⟨y, rfl⟩
  obtain ⟨x, hx⟩ : (y : K) ∈ (frobenius K p).range := by
    rw [← pSubring_bot (K := K) p]
    exact y.2
  show (y : K) ∈ F
  rw [← hx, frobenius_def]
  exact hF x

variable (p) in
/-- The Laurent series supported on `pℤ`. -/
private noncomputable def pSupport : Subring (LaurentSeries K) where
  carrier := {x | ∀ n : ℤ, ¬ (p : ℤ) ∣ n → x.coeff n = 0}
  mul_mem' {x y} hx hy n hn := by
    rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij => ?_
    obtain ⟨-, -, hij⟩ := Finset.mem_antidiagonal.1 hij
    by_cases h : (p : ℤ) ∣ ij.1
    · rw [hy _ fun h' => hn (hij ▸ dvd_add h h'), mul_zero]
    · rw [hx _ h, zero_mul]
  one_mem' n hn := by
    rw [HahnSeries.coeff_one, ite_eq_right]
    rintro rfl
    exact hn (dvd_zero _)
  add_mem' hx hy n hn := by rw [HahnSeries.coeff_add, hx n hn, hy n hn, add_zero]
  zero_mem' _ _ := HahnSeries.coeff_zero
  neg_mem' hx n hn := by rw [HahnSeries.coeff_neg, hx n hn, neg_zero]

/-- A `p`-th power of a Laurent series is supported on `pℤ`. -/
private theorem pow_mem_pSupport (x : LaurentSeries K) : x ^ p ∈ pSupport p := by
  rw [← LaurentSeries.single_order_mul_powerSeriesPart x, mul_pow, HahnSeries.single_pow,
    ← map_pow, ← PowerSeries.map_frobenius_expand p hp.out.ne_zero]
  refine mul_mem (fun n hn => ?_) fun n hn => ?_
  · rw [HahnSeries.coeff_single, ite_eq_right]
    rintro rfl
    exact hn (by simp)
  · rw [PowerSeries.coeff_coe]
    split_ifs with h
    · rfl
    rw [PowerSeries.coeff_map, PowerSeries.coeff_expand_of_not_dvd, map_zero]
    rwa [← Int.natCast_dvd_natCast, Int.natAbs_of_nonneg (not_lt.1 h)]

variable (p) in
/-- The subfield of the Laurent series supported on `pℤ`. It contains all `p`-th powers. -/
private noncomputable def pSupportSubfield : Subfield (LaurentSeries K) where
  __ := pSupport p
  inv_mem' x hx := by
    rcases eq_or_ne x 0 with rfl | h0
    · rw [inv_zero]
      exact zero_mem (pSupport p)
    have e : x ^ (p - 1) * x⁻¹ ^ p = x⁻¹ := by
      rw [inv_pow, ← pow_sub_one_mul hp.out.ne_zero x, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ h0), one_mul]
    exact e ▸ mul_mem (pow_mem hx _) (pow_mem_pSupport x⁻¹)

private theorem mem_pSupportSubfield {x : LaurentSeries K} :
    x ∈ pSupportSubfield p ↔ ∀ n : ℤ, ¬ (p : ℤ) ∣ n → x.coeff n = 0 :=
  Iff.rfl

end PIndependent

variable (p : ℕ) [Fact p.Prime]

/-- **Worked example 23.2.8(iii).** For `B₀ = {s, t₁, …, t_N}`, the closure `K_{B₀}` is `𝔽_p(t₁, …, t_N)((s))`. -/
theorem InfLaurent.pClosure_closureBasis (N : ℕ) :
    pClosure p (InfLaurent.closureBasis p N) =
      laurentSubfield (Subfield.closure (InfRatFun.tSet p N : Set (InfRatFun p))) := by
  ext x
  simp only [pClosure, Subfield.mem_iInf, InfLaurent.closure_pow_eq, mem_laurentSubfield,
    ← InfRatFun.iInf_closure_pow_eq N]
  exact forall_comm

private theorem InfLaurent.mem_closureBasis {N : ℕ} {x : InfLaurent p}
    (hx : x ∈ InfLaurent.closureBasis p N) :
    x = InfLaurent.s p ∨ ∃ k < N, x = HahnSeries.C (InfRatFun.t p k.succPNat) := by
  classical
  simp only [InfLaurent.closureBasis, InfRatFun.tSet, Finset.mem_insert, Finset.mem_image,
    Finset.mem_range] at hx
  rcases hx with rfl | ⟨_, ⟨k, hk, rfl⟩, rfl⟩
  exacts [Or.inl rfl, Or.inr ⟨k, hk, rfl⟩]

/-- **Worked example 23.2.8(i).** The set `B₀ = {s, t₁, …, t_N}` is `p`-independent in `K = L((s))`. -/
theorem InfLaurent.isPIndependent_closureBasis (N : ℕ) :
    Algebra.IsPIndependent (⊥ : Subfield (InfLaurent p)) p (InfLaurent.closureBasis p N) := by
  classical
  refine (Algebra.isPIndependent_iff _).2 fun b hb => ?_
  suffices ∃ F : Subfield (InfLaurent p), (∀ x : InfLaurent p, x ^ p ∈ F) ∧
      (∀ x ∈ InfLaurent.closureBasis p N, x ≠ b → x ∈ F) ∧ b ∉ F by
    obtain ⟨F, hF, hB, hbF⟩ := this
    exact not_mem_adjoin_of_subfield hF
      (fun x hx => hB x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)) hbF
  rcases InfLaurent.mem_closureBasis p hb with rfl | ⟨i, -, rfl⟩
  · refine ⟨pSupportSubfield p, pow_mem_pSupport, fun x hx hne => ?_, fun h => ?_⟩
    · obtain ⟨k, -, rfl⟩ := (InfLaurent.mem_closureBasis p hx).resolve_left hne
      refine mem_pSupportSubfield.2 fun n hn => ?_
      rw [HahnSeries.C_apply, HahnSeries.coeff_single, ite_eq_right]
      rintro rfl
      exact hn (dvd_zero _)
    · have h1 := mem_pSupportSubfield.1 h 1 (by exact_mod_cast (Fact.out : p.Prime).not_dvd_one)
      simp [InfLaurent.s] at h1
  · refine ⟨laurentSubfield (InfRatFun.taylorSubfield i.succPNat p), fun x => ?_,
      fun x hx hne => ?_, fun h => ?_⟩
    · simpa using pow_mem_laurentSubfield (F := InfRatFun.taylorSubfield i.succPNat p) (e := 1)
        (fun y => by simpa using InfRatFun.pow_mem_taylorSubfield i.succPNat 1 y) x
    · rcases InfLaurent.mem_closureBasis p hx with rfl | ⟨k, -, rfl⟩
      · exact single_mem_laurentSubfield _ 1
      · refine mem_laurentSubfield.2 fun n => ?_
        rw [HahnSeries.C_apply, HahnSeries.coeff_single]
        split_ifs
        · exact InfRatFun.t_mem_taylorSubfield (fun h => hne (by rw [h])) p
        · exact zero_mem _
    · exact InfRatFun.t_notMem_taylorSubfield i.succPNat
        (by simpa using mem_laurentSubfield.1 h 0)

end Singularity
