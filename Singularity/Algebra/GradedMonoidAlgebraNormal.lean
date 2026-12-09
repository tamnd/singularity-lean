/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Singularity.Algebra.GradedMonoidAlgebra

/-!
# The completion of a normal positively graded monoid algebra is normal

Let `M` be a finitely generated commutative monoid and `deg : M → ℕ` an additive map that vanishes only at `0`. If `k[M]` is a Noetherian integrally closed domain, then so is its completion `k[M]^` at `𝔫 = S_1`. This is the step of the normality part of Theorem 6.3.5(1) of Volume 10 of the handbook (Kato [Kat94, Theorem 4.1]) in characteristic `p` that passes from `κ[Q ⊕ ℕ^c]` to its completion.

## The proof

A nonzero element `y` of the completion has a lowest degree `d` and an initial form `in(y)`, the nonzero homogeneous part of degree `d` of `y` modulo `S_{d+1}` (`IsInitialForm`). Initial forms are unique and multiplicative.

Let `x = a / b` be integral over the completion. Then so is `x - q` for every `q ∈ k[M]`, so `c (a - b q)^n ∈ b^n k[M]^` for all `n` and some `c ≠ 0`. Taking initial forms, `in(c) in(a - b q)^n ∈ in(b)^n k[M]`, so `in(a - b q) / in(b)` is almost integral over `k[M]`, hence integral since `k[M]` is Noetherian, hence in `k[M]` (`exists_eq_mul_of_forall_mul_pow_eq`). Subtracting `b` times it raises the lowest degree of `a - b q` (`exists_sub_mul_degProj_eq_zero`). The corrections converge in the completion to `q` with `a = b q`.

## Main results

* `IsInitialForm.mul`, `IsInitialForm.eq`: initial forms are multiplicative and unique.
* `exists_eq_mul_of_forall_mul_pow_eq`: in a Noetherian integrally closed domain, `γ ρ^n ∈ β^n R` for all `n` with `γ ≠ 0` implies `ρ ∈ β R`.
* `isIntegrallyClosed_adicCompletion`: the completion of `k[M]` at `𝔫` is integrally closed.
-/

namespace Singularity.Algebra

open AddMonoidAlgebra

/-- In a Noetherian integrally closed domain, if `γ ρ^n ∈ β^n R` for all `n`, with `β, γ ≠ 0`, then `ρ ∈ β R`: the fraction `ρ / β` is almost integral, hence integral. -/
theorem exists_eq_mul_of_forall_mul_pow_eq {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] {β γ ρ : R} (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (h : ∀ n : ℕ, ∃ t, γ * ρ ^ n = β ^ n * t) : ∃ t, ρ = β * t := by
  set K := FractionRing R
  have hβ' : algebraMap R K β ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hβ)
  have hγ' : algebraMap R K γ ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hγ)
  have hpow : ∀ n : ℕ, (algebraMap R K ρ / algebraMap R K β) ^ n ∈ Submodule.span R {(algebraMap R K γ)⁻¹} := fun n => by
    obtain ⟨t, ht⟩ := h n
    have hK : algebraMap R K γ * algebraMap R K ρ ^ n =
        algebraMap R K β ^ n * algebraMap R K t := by
      simpa only [map_mul, map_pow] using congrArg (algebraMap R K) ht
    rw [Submodule.mem_span_singleton]
    refine ⟨t, ?_⟩
    rw [Algebra.smul_def, div_pow, eq_div_iff (pow_ne_zero n hβ')]
    calc algebraMap R K t * (algebraMap R K γ)⁻¹ * algebraMap R K β ^ n
        = algebraMap R K β ^ n * algebraMap R K t * (algebraMap R K γ)⁻¹ := by ring
      _ = algebraMap R K ρ ^ n := by
        rw [← hK, mul_comm (algebraMap R K γ), mul_assoc, mul_inv_cancel₀ hγ', mul_one]
  have hle : Subalgebra.toSubmodule (Algebra.adjoin R {(algebraMap R K ρ / algebraMap R K β)}) ≤
      Submodule.span R {(algebraMap R K γ)⁻¹} := by
    rw [Algebra.adjoin_eq_span, Submodule.span_le]
    intro y hy
    obtain ⟨n, rfl⟩ := Submonoid.mem_closure_singleton.mp hy
    exact hpow n
  have hint : IsIntegral R (algebraMap R K ρ / algebraMap R K β) :=
    IsIntegral.of_mem_of_fg _ ((Submodule.fg_span_singleton _).of_le hle) _
      (Algebra.subset_adjoin rfl)
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨t, IsFractionRing.injective R K ?_⟩
  rw [map_mul, ht, mul_div_assoc', mul_div_cancel_left₀ _ hβ']

/-- An element `x` of the fraction field of a domain `R` that is integral over `R` is almost integral: `c x^n ∈ R` for all `n`, for some `c ≠ 0`. -/
theorem exists_isInteger_smul_pow_of_isIntegral {R K : Type*} [CommRing R] [Nontrivial R] [Field K]
    [Algebra R K] [IsFractionRing R K] {x : K} (hx : IsIntegral R x) :
    ∃ c : R, c ≠ 0 ∧ ∀ n : ℕ, IsLocalization.IsInteger R (c • x ^ n) := by
  classical
  obtain ⟨s, hs⟩ := hx.fg_adjoin_singleton
  obtain ⟨⟨c, hc⟩, hcs⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R) s
  refine ⟨c, nonZeroDivisors.ne_zero hc, fun n => ?_⟩
  have hmem : x ^ n ∈ Submodule.span R (s : Set K) := by
    rw [hs, Subalgebra.mem_toSubmodule]
    exact Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton R x) n
  suffices ∀ y ∈ Submodule.span R (s : Set K), IsLocalization.IsInteger R (c • y) from this _ hmem
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy => exact hcs y hy
  | zero => rw [smul_zero]; exact IsLocalization.isInteger_zero
  | add y z _ _ hy hz => rw [smul_add]; exact IsLocalization.isInteger_add hy hz
  | smul a y _ hy => rw [smul_comm]; exact IsLocalization.isInteger_smul hy

variable {k M : Type*} [CommRing k] [AddCommMonoid M] (deg : M →+ ℕ)

local notation "𝓒" => AdicCompletion (degIdeal (k := k) deg 1) (AddMonoidAlgebra k M)

/-! ### Homogeneous elements -/

theorem IsDegHomog.mem_degIdeal {d : ℕ} {x : AddMonoidAlgebra k M} (hx : IsDegHomog deg d x) :
    x ∈ degIdeal deg d := fun m hm => (hx m hm).ge

theorem IsDegHomog.sub {d : ℕ} {x y : AddMonoidAlgebra k M} (hx : IsDegHomog deg d x)
    (hy : IsDegHomog deg d y) : IsDegHomog deg d (x - y) := fun m hm => by
  have h : (x - y).coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm
  change x.coeff m - y.coeff m ≠ 0 at h
  by_cases hxm : x.coeff m = 0
  · rw [hxm, zero_sub, neg_ne_zero] at h
    exact hy m (Finsupp.mem_support_iff.mpr h)
  · exact hx m (Finsupp.mem_support_iff.mpr hxm)

/-- If `β` is a nonzero homogeneous element of degree `e` of the domain `k[M]` and `β h ∈ S_D`, then `h ∈ S_{D - e}`: otherwise the lowest part `h_j` of `h`, with `j < D - e`, gives the nonzero part `β h_j` of degree `e + j < D` of `β h`. -/
theorem mem_degIdeal_of_mul_mem [IsDomain (AddMonoidAlgebra k M)] {e D : ℕ}
    {β h : AddMonoidAlgebra k M} (hβ : IsDegHomog deg e β) (hβ0 : β ≠ 0)
    (hD : β * h ∈ degIdeal deg D) : h ∈ degIdeal deg (D - e) := by
  suffices ∀ j, j ≤ D - e → h ∈ degIdeal deg j from this _ le_rfl
  intro j
  induction j with
  | zero => intro _; rw [degIdeal_zero]; exact Submodule.mem_top
  | succ j ih =>
    intro hj
    have hhj := ih (by omega)
    by_contra hne
    have h1 : β * h - β * degPart deg j h ∈ degIdeal deg (e + j + 1) := by
      rw [← mul_sub]
      have := mul_mem_degIdeal deg hβ.mem_degIdeal (sub_degPart_mem deg hhj)
      rwa [show e + (j + 1) = e + j + 1 by omega] at this
    have h2 : β * h ∈ degIdeal deg (e + j + 1) := degIdeal_antitone deg (by omega) hD
    have h3 := sub_mem h2 h1
    rw [sub_sub_cancel] at h3
    exact (hβ.mul deg (isDegHomog_degPart deg j h)).not_mem_degIdeal deg
      (mul_ne_zero hβ0 (degPart_ne_zero deg hhj hne)) h3

/-! ### Initial forms -/

theorem degProj_of (n : ℕ) (x : AddMonoidAlgebra k M) :
    degProj k deg n (AdicCompletion.of (degIdeal (k := k) deg 1) _ x) =
      Ideal.Quotient.mk _ x := by
  simp [degProj]

/-- `α` is an initial form of `y` of degree `d`: a nonzero element of `k[M]`, homogeneous of degree `d`, with `y ≡ α` modulo `S_{d+1}`. -/
def IsInitialForm (y : 𝓒) (d : ℕ) (α : AddMonoidAlgebra k M) : Prop :=
  IsDegHomog deg d α ∧ α ≠ 0 ∧ degProj k deg (d + 1) y = Ideal.Quotient.mk _ α

variable {deg}

/-- A lift `a` of an element `y` with initial form `α` of degree `d` to `k[M] / S_N`, `N > d`, satisfies `a ≡ α` modulo `S_{d+1}`. -/
theorem IsInitialForm.sub_mem {y : 𝓒} {d : ℕ} {α : AddMonoidAlgebra k M}
    (h : IsInitialForm deg y d α) {N : ℕ} (hN : d + 1 ≤ N) {a : AddMonoidAlgebra k M}
    (ha : degProj k deg N y = Ideal.Quotient.mk _ a) : a - α ∈ degIdeal deg (d + 1) := by
  have := degProj_eq_of_le deg hN y a ha
  rw [h.2.2, Ideal.Quotient.eq] at this
  have := neg_mem this
  rwa [neg_sub] at this

theorem isInitialForm_one [Nontrivial (AddMonoidAlgebra k M)] :
    IsInitialForm deg (1 : 𝓒) 0 1 := by
  refine ⟨fun m hm => ?_, one_ne_zero, by rw [map_one, map_one]⟩
  rw [one_def, coeff_single] at hm
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hm), map_zero]

/-- **Initial forms are multiplicative**: `in(y z) = in(y) in(z)` in the domain `k[M]`. -/
theorem IsInitialForm.mul [IsDomain (AddMonoidAlgebra k M)] {y z : 𝓒} {d e : ℕ}
    {α β : AddMonoidAlgebra k M} (hy : IsInitialForm deg y d α) (hz : IsInitialForm deg z e β) :
    IsInitialForm deg (y * z) (d + e) (α * β) := by
  refine ⟨hy.1.mul deg hz.1, mul_ne_zero hy.2.1 hz.2.1, ?_⟩
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (degProj k deg (d + e + 1) y)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (degProj k deg (d + e + 1) z)
  have ha' := hy.sub_mem (by omega) ha.symm
  have hb' := hz.sub_mem (by omega) hb.symm
  have hbe : b ∈ degIdeal deg e := by
    have := add_mem (degIdeal_antitone deg (Nat.le_succ e) hb') hz.1.mem_degIdeal
    rwa [sub_add_cancel] at this
  rw [map_mul, ← ha, ← hb, ← map_mul, Ideal.Quotient.eq]
  have e1 : a * b - α * β = (a - α) * b + α * (b - β) := by ring
  rw [e1]
  refine add_mem ?_ ?_
  · have := mul_mem_degIdeal deg ha' hbe
    rwa [show d + 1 + e = d + e + 1 by omega] at this
  · have := mul_mem_degIdeal deg hy.1.mem_degIdeal hb'
    rwa [show d + (e + 1) = d + e + 1 by omega] at this

theorem IsInitialForm.pow [IsDomain (AddMonoidAlgebra k M)] {y : 𝓒} {d : ℕ}
    {α : AddMonoidAlgebra k M} (h : IsInitialForm deg y d α) (n : ℕ) :
    IsInitialForm deg (y ^ n) (n * d) (α ^ n) := by
  induction n with
  | zero => simpa using isInitialForm_one
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact ih.mul h

/-- **Initial forms are unique.** -/
theorem IsInitialForm.eq {y : 𝓒} {d d' : ℕ} {α α' : AddMonoidAlgebra k M}
    (h : IsInitialForm deg y d α) (h' : IsInitialForm deg y d' α') : α = α' := by
  have key : ∀ {d d' : ℕ} {α α' : AddMonoidAlgebra k M}, IsInitialForm deg y d α →
      IsInitialForm deg y d' α' → d ≤ d' → α - α' ∈ degIdeal deg (d + 1) := by
    intro d d' α α' h h' hle
    have := degProj_eq_of_le deg (by omega : d + 1 ≤ d' + 1) y α' h'.2.2
    rwa [h.2.2, Ideal.Quotient.eq] at this
  have hlt : ∀ {d d' : ℕ} {α α' : AddMonoidAlgebra k M}, IsInitialForm deg y d α →
      IsInitialForm deg y d' α' → ¬ d < d' := by
    intro d d' α α' h h' hlt
    have h2 : α' ∈ degIdeal deg (d + 1) := degIdeal_antitone deg hlt h'.1.mem_degIdeal
    have := add_mem (key h h' hlt.le) h2
    rw [sub_add_cancel] at this
    exact h.1.not_mem_degIdeal deg h.2.1 this
  obtain rfl : d = d' := by
    have := hlt h h'
    have := hlt h' h
    omega
  by_contra hne
  exact (h.1.sub deg h'.1).not_mem_degIdeal deg (sub_ne_zero.mpr hne) (key h h' le_rfl)

variable (deg)

/-- An element of lowest degree `d` has an initial form of degree `d`. -/
theorem exists_isInitialForm_of_degProj {y : 𝓒} {d : ℕ} (h0 : degProj k deg d y = 0)
    (h1 : degProj k deg (d + 1) y ≠ 0) : ∃ α, IsInitialForm deg y d α := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (degProj k deg (d + 1) y)
  have had : a ∈ degIdeal deg d := by
    have := degProj_eq_of_le deg (Nat.le_succ d) y a ha.symm
    rwa [h0, eq_comm, Ideal.Quotient.eq_zero_iff_mem] at this
  have had1 : a ∉ degIdeal deg (d + 1) := by
    rwa [← ha, Ne, Ideal.Quotient.eq_zero_iff_mem] at h1
  refine ⟨degPart deg d a, isDegHomog_degPart deg d a, degPart_ne_zero deg had had1, ?_⟩
  rw [← ha, Ideal.Quotient.eq]
  exact sub_degPart_mem deg had

/-- A nonzero element of the completion has an initial form. -/
theorem exists_isInitialForm {s : Finset M} (hs : AddSubmonoid.closure (s : Set M) = ⊤)
    (hdeg : ∀ m, deg m = 0 → m = 0) {y : 𝓒} (hy : y ≠ 0) :
    ∃ d α, IsInitialForm deg y d α := by
  obtain ⟨d, h0, h1⟩ := exists_degProj_eq_zero_ne_zero deg hs hdeg hy
  exact ⟨d, exists_isInitialForm_of_degProj deg h0 h1⟩

/-! ### The completion is integrally closed -/

/-- **One correction step.** Let `b` have initial form `β` of degree `e`, let `r` have lowest degree at least `d`, and let `c r^n ∈ b^n k[M]^` for all `n`, with `c ≠ 0`. Then there is `h ∈ S_{d-e}` with `r - b h` of lowest degree at least `d + 1`. The initial forms satisfy `in(c) in(r)^n ∈ β^n k[M]`, so `in(r) = β h` for some `h ∈ k[M]` (`exists_eq_mul_of_forall_mul_pow_eq`). -/
theorem exists_sub_mul_degProj_eq_zero [IsDomain (AddMonoidAlgebra k M)]
    [IsNoetherianRing (AddMonoidAlgebra k M)] [IsIntegrallyClosed (AddMonoidAlgebra k M)]
    {s : Finset M} (hs : AddSubmonoid.closure (s : Set M) = ⊤) (hdeg : ∀ m, deg m = 0 → m = 0)
    {b r c : 𝓒} {e d : ℕ} {β : AddMonoidAlgebra k M} (hb : IsInitialForm deg b e β) (hc : c ≠ 0)
    (hr : degProj k deg d r = 0) (h : ∀ n : ℕ, ∃ t, c * r ^ n = b ^ n * t) :
    ∃ q ∈ degIdeal deg (d - e),
      degProj k deg (d + 1) (r - b * AdicCompletion.of (degIdeal (k := k) deg 1) _ q) = 0 := by
  have := isDomain_adicCompletion (k := k) deg hs hdeg
  by_cases hr1 : degProj k deg (d + 1) r = 0
  · exact ⟨0, zero_mem _, by simpa using hr1⟩
  have hr0 : r ≠ 0 := by rintro rfl; exact hr1 (map_zero _)
  obtain ⟨ρ, hρ⟩ := exists_isInitialForm_of_degProj deg hr hr1
  obtain ⟨f, γ, hγ⟩ := exists_isInitialForm deg hs hdeg hc
  have hdiv : ∀ n : ℕ, ∃ σ, γ * ρ ^ n = β ^ n * σ := fun n => by
    obtain ⟨t, ht⟩ := h n
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [mul_zero] at ht
      exact mul_ne_zero hc (pow_ne_zero n hr0) ht
    obtain ⟨g, σ, hσ⟩ := exists_isInitialForm deg hs hdeg ht0
    have h1 := hγ.mul (hρ.pow n)
    rw [ht] at h1
    exact ⟨σ, h1.eq ((hb.pow n).mul hσ)⟩
  obtain ⟨q, hq⟩ := exists_eq_mul_of_forall_mul_pow_eq hb.2.1 hγ.2.1 hdiv
  have hρd : β * q ∈ degIdeal deg d := by rw [← hq]; exact hρ.1.mem_degIdeal
  have hed : e ≤ d := by
    by_contra hlt
    have : β * q ∈ degIdeal deg (d + 1) := by
      have := mul_mem_degIdeal deg hb.1.mem_degIdeal (show q ∈ degIdeal deg 0 by
        rw [degIdeal_zero]; exact Submodule.mem_top)
      exact degIdeal_antitone deg (by omega) this
    exact hρ.1.not_mem_degIdeal deg hρ.2.1 (by rw [hq]; exact this)
  have hqd := mem_degIdeal_of_mul_mem deg hb.1 hb.2.1 hρd
  refine ⟨q, hqd, ?_⟩
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (degProj k deg (d + 1) b)
  rw [map_sub, map_mul, hρ.2.2, ← ha, degProj_of, ← map_mul, ← map_sub,
    Ideal.Quotient.eq_zero_iff_mem, hq]
  have e1 : β * q - a * q = -((a - β) * q) := by ring
  rw [e1]
  refine neg_mem ?_
  have := mul_mem_degIdeal deg (hb.sub_mem (by omega) ha.symm) hqd
  rwa [show e + 1 + (d - e) = d + 1 by omega] at this

/-- **The completion of a normal positively graded monoid algebra is normal.** If `k[M]` is a Noetherian integrally closed domain, `M` is finitely generated and `deg` vanishes only at `0`, then the completion of `k[M]` at `𝔫` is integrally closed. -/
theorem isIntegrallyClosed_adicCompletion [IsDomain (AddMonoidAlgebra k M)]
    [IsNoetherianRing (AddMonoidAlgebra k M)] [IsIntegrallyClosed (AddMonoidAlgebra k M)]
    {s : Finset M} (hs : AddSubmonoid.closure (s : Set M) = ⊤) (hdeg : ∀ m, deg m = 0 → m = 0) :
    IsIntegrallyClosed 𝓒 := by
  have := isDomain_adicCompletion (k := k) deg hs hdeg
  set ι := AdicCompletion.of (degIdeal (k := k) deg 1) (AddMonoidAlgebra k M)
  set K := FractionRing 𝓒
  rw [isIntegrallyClosed_iff K]
  intro x hx
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective 𝓒 x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hb' : algebraMap 𝓒 K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  obtain ⟨e, β, hβ⟩ := exists_isInitialForm deg hs hdeg hb0
  -- one correction step for every approximation `q`
  have step : ∀ (N : ℕ) (q : AddMonoidAlgebra k M), ∃ h ∈ degIdeal deg (N - e),
      degProj k deg N (a - b * ι q) = 0 → degProj k deg (N + 1) (a - b * ι (q + h)) = 0 := by
    intro N q
    have hint : IsIntegral 𝓒 (algebraMap 𝓒 K a / algebraMap 𝓒 K b - algebraMap 𝓒 K (ι q)) :=
      hx.sub isIntegral_algebraMap
    obtain ⟨c, hc, hcn⟩ := exists_isInteger_smul_pow_of_isIntegral hint
    by_cases hN : degProj k deg N (a - b * ι q) = 0
    · obtain ⟨h, hh, hstep⟩ := exists_sub_mul_degProj_eq_zero deg hs hdeg hβ hc hN fun n => by
        obtain ⟨t, ht⟩ := hcn n
        refine ⟨t, IsFractionRing.injective 𝓒 K ?_⟩
        have e1 : algebraMap 𝓒 K a / algebraMap 𝓒 K b - algebraMap 𝓒 K (ι q) =
            algebraMap 𝓒 K (a - b * ι q) / algebraMap 𝓒 K b := by
          rw [map_sub, map_mul, sub_div, mul_div_cancel_left₀ _ hb']
        rw [e1, div_pow, Algebra.smul_def, mul_div_assoc', eq_div_iff (pow_ne_zero n hb')] at ht
        rw [map_mul, map_pow, map_mul, map_pow, ← ht, mul_comm]
      refine ⟨h, hh, fun _ => ?_⟩
      rwa [map_add, mul_add, ← sub_sub]
    · exact ⟨0, zero_mem _, fun h => absurd h hN⟩
  choose H hHmem hHstep using step
  let q : ℕ → AddMonoidAlgebra k M := fun N =>
    Nat.rec (motive := fun _ => AddMonoidAlgebra k M) 0 (fun N qN => qN + H N qN) N
  have hq_succ : ∀ N, q (N + 1) = q N + H N (q N) := fun _ => rfl
  have hq : ∀ N, degProj k deg N (a - b * ι (q N)) = 0 := by
    intro N
    induction N with
    | zero =>
      obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (degProj k deg 0 (a - b * ι (q 0)))
      rw [← hz, Ideal.Quotient.eq_zero_iff_mem, degIdeal_zero]
      exact Submodule.mem_top
    | succ N ih => rw [hq_succ]; exact hHstep N (q N) ih
  have hdiff : ∀ N N', N ≤ N' → q N' - q N ∈ degIdeal deg (N - e) := by
    intro N N' hle
    induction N', hle using Nat.le_induction with
    | base => rw [sub_self]; exact zero_mem _
    | succ N' hle ih =>
      rw [hq_succ, add_sub_right_comm]
      exact add_mem ih (degIdeal_antitone deg (by omega) (hHmem N' (q N')))
  -- the limit of the approximations
  set L := s.sup deg + 1
  set f : ℕ → AddMonoidAlgebra k M := fun n => q (n * L + e)
  have hcauchy : ∀ n, f n ≡ f (n + 1)
      [SMOD (degIdeal (k := k) deg 1 ^ n • ⊤ : Submodule (AddMonoidAlgebra k M) _)] := by
    intro n
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, ← neg_mem_iff, neg_sub]
    refine degIdeal_le_pow deg hs hdeg n ?_
    have := hdiff (n * L + e) ((n + 1) * L + e) (by
      rw [add_mul, one_mul, add_right_comm]
      exact Nat.le_add_right _ _)
    rwa [Nat.add_sub_cancel] at this
  set y : 𝓒 := AdicCompletion.mk _ _ (AdicCompletion.AdicCauchySequence.mk _ _ f hcauchy)
  have hy : ∀ N, degProj k deg N y = Ideal.Quotient.mk _ (f N) := fun N => by
    simp [y, degProj]
  have hab : a = b * y := by
    rw [← sub_eq_zero]
    refine eq_zero_of_degProj deg hs hdeg fun N => ?_
    have hNle : N ≤ N * L + e := (Nat.le_mul_of_pos_right N (Nat.succ_pos _)).trans le_self_add
    have h1 : degProj k deg N (a - b * ι (f N)) = 0 := by
      have := degProj_eq_of_le deg hNle (a - b * ι (f N)) 0 (by rw [map_zero]; exact hq _)
      rwa [map_zero] at this
    have h2 : degProj k deg N (ι (f N) - y) = 0 := by
      rw [map_sub, degProj_of, hy, sub_self]
    have e1 : a - b * y = (a - b * ι (f N)) + b * (ι (f N) - y) := by ring
    rw [e1, map_add, map_mul, h1, h2, mul_zero, add_zero]
  exact ⟨y, by rw [hab, map_mul, mul_div_cancel_left₀ _ hb']⟩

end Singularity.Algebra
