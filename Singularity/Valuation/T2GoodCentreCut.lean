/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1CutKernels
import Singularity.Valuation.T1ComponentDistance

/-!
# The good centre and the component bound with cut weights

This file is part of the work on Target T2 (issue #580) and Target T1 (issue #509). It gives the three inputs `ha`, `hdist` and `hCw` of the cut kernels of `Singularity.Valuation.T1CutKernels` in exactly the form of the kernels. Kernel 10 (`Singularity.exists_frobeniusReduction_isCutLinearlyDominant`) needs a good centre: the hypotheses `ha` and `hdist`. Kernel 11 (`Singularity.isCutLinearlyDominant_of_negativeDescent`) needs the component bound `hCw` of Corollary 4.3.11 (5) in cut form.

## The setting

The valuations are multiplicative, so a smaller value means a nearer element. Let `w` be a valuation on `L`, let `t ∈ L`, and let `S ⊆ L` be the set of the approximation points. In Target T1 and Target T2, `S` is the image of a base field (the radical base `K_E`, or the base `B`). In the irrational case, the distance `λ = sup_{b ∈ S} ν(t - b)` is not in `QΓ`, and the values `w (t - b)` have no smallest element and no greatest lower bound.

## The good centre (Definition 4.3.10)

Let `f ∈ K[X]`, let `s a` be a family of iterated `p`-th roots of the Taylor coefficients of `f` at the centre `a`, and let `b_q(a)` be the reduced coefficients (`Singularity.frobeniusReducedCoeff`). Then `b_q(a) ^ (p ^ E) = G_q(a)` for a polynomial `G_q` that does not depend on `a` (Lemma 4.3.9 (2), `Singularity.frobeniusReducedCoeff_pow_eq`). Near `t`, the value of a nonzero polynomial is constant and nonzero (Corollary 4.2.24 in cut form, the hypothesis `hval`). So the values `w (b_q(a))` are constant near `t`, and the two lines `w (b_q) γ ^ q` and `w (b_q') γ ^ q'` with `q ≠ q'` meet at one value of `γ` at most. The values `w (t - a)` decrease strictly near `t`, so a centre near `t` is good. This is the argument of the research notes after Definition 4.3.10, with the cut in place of the pseudo Cauchy sequence.

## The component bound (Corollary 4.3.11 (5))

Let `M(F) = {1}` in the cut form, and let `1 < w (F'(t)) * w (t - b)` for each `b ∈ S` (the case `μ' < 0`). Assume the cut form of Lemmas A3.15 and A3.16 for a component `g` (`hcomp`): for each `r > 1`, if some `w (F(t) - c)` with `c ∈ E` is less than `r ^ n`, then some `w (g(t) - e)` with `e ∈ E` is less than `r`. Assume the lower half of Lemma 4.2.26 for `g` (`hadm`): for each `e ∈ E` some point `a₃ ∈ S` has all the weights of `g` at `w (t - a₃)` smaller than `w (g(t) - e)`. Then for each `b ∈ S` some `b₁ ∈ S` has `(β_i w (t - b₁) ^ i) ^ n ≤ w (F'(t)) w (t - b)`. In additive notation, `n (β_i + i λ) ≥ μ'`.

The proof: assume the contrary for `b`. Take `b'` nearer to `t` than `b`, and a root `ρ` of `δ = w (t - b') / w (t - b)` of the order `i n`. The approximation lemma gives `b₁` such that `ℓ' = ρ w (t - b₁)` is a lower bound of the values. A point `a` near `t` has `w (F(t) - F(a)) ≤ w (F'(t)) w (t - a) < (β_i ℓ' ^ i) ^ n`. So `hcomp` with `r = β_i ℓ' ^ i` gives `e`, and `hadm` gives `a₃` with `β_i w (t - a₃) ^ i < r`. Then `w (t - a₃) < ℓ'`, and this is false.

## Main definitions

* `Singularity.CutEventually`: a property holds near `t`, that is, for each point of `A` at least as near to `t` as some point `a₀ ∈ A`.

## Main results

* `Singularity.CutEventually.and`, `Singularity.CutEventually.forall_finset`: finitely many properties that hold near `t` hold together near `t`.
* `Singularity.CutEventually.mul_pow_ne`: two lines `u γ ^ q` and `u' γ ^ q'` with `q ≠ q'` and constant coefficients near `t` do not meet near `t`.
* `Singularity.exists_goodCentre_of_cut`: a good centre `a`. It gives `ha`, the hypothesis `hne` and `hdist` of kernel 10 at the centre `a`, in exactly the form of kernel 10.
* `Singularity.exists_frobeniusReduction_isCutLinearlyDominant_of_cut`: kernel 10 with the good centre, so without `ha`, `hne` at the centre and `hdist`.
* `Singularity.IsTranscendentalPseudoLimit.exists_goodCentre_cut`: the good centre for a limit of a pseudo Cauchy sequence of transcendental type, with `S` the image of `K`. It uses `Singularity.IsTranscendentalPseudoLimit.eventually_frobeniusReducedCoeff_ne`.
* `Singularity.endpointWeight_pow_le_of_componentDistance`: the component bound for one component in cut form.
* `Singularity.forall_endpointWeight_pow_le_of_componentDistance`: the hypothesis `hCw` of kernel 11, in exactly the form of kernel 11.
* `Singularity.forall_endpointWeight_pow_le_of_componentDistance_range`: `hCw` for polynomials over a base field `K` and `S` the image of `K`. The hypothesis `hcomp` has the form of the conclusion of `Singularity.exists_valuation_aeval_sub_lt_of_artinSchreier`.
* `Singularity.IsTranscendentalPseudoLimit.exists_valuation_hasseDeriv_mul_pow_lt_cut`: the hypothesis `hadm` for a limit of a pseudo Cauchy sequence of transcendental type.
* `Singularity.isCutLinearlyDominant_of_negativeDescent_of_componentDistance`: kernel 11 with `hCw` from the component distance.
* `Singularity.exists_pow_eq_of_isAlgClosed`: the value group of an algebraically closed field has roots (the hypothesis `hroot`).

## What is not proved

* The hypothesis `hval` (Corollary 4.2.24 in cut form: near `t`, the value of a nonzero polynomial over the base is constant and nonzero) is not proved here for a general cut. For a limit of a pseudo Cauchy sequence of transcendental type, `Singularity.IsTranscendentalPseudoLimit.exists_goodCentre_cut` does not need it.
* The hypothesis `hne` at some centre (Corollary 4.3.11 (2)) is not proved here. It needs that the defect step is immediate and Theorem 4.2.5 for the radical base.
* The hypothesis `hcomp` (Lemmas A3.15 and A3.16, with Corollary 4.3.11 (1) and (5)) is proved on main over the radical base with a graded `p`-basis and a value grading (`Singularity.exists_valuation_aeval_sub_lt_of_artinSchreier`). This file takes it as a hypothesis, and the setting of `K_E`, its graded `p`-basis and the value grading of `L K_E` is not built here.
* The hypothesis `hadm` (the lower half of Lemma 4.2.26) is proved here only for a limit of a pseudo Cauchy sequence of transcendental type.
* The bound `1 < w (F'(t)) * w (t - b)` (the case `μ' < 0` of Corollary 4.3.11 (4)) stays a hypothesis.
* `OddDominantRepresentative`, `CaseOneIrrational`, `CaseOneRational` and `CaseOneDichotomy` are not proved here.
* Target T1 and Target T2 are not proved. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Chapter 4, Lemma 4.2.26, Corollary 4.2.24, Lemma 4.3.9, Definition 4.3.10, Corollary 4.3.11 and Theorem 4.4.4.
-/

open Finset Polynomial

namespace Singularity

section Eventually

variable {L Γ₀ ι : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀]

/-- **A property near `t`.** The property `P` holds for each point `a ∈ A` that is at least as near to `t` as some point `a₀ ∈ A`: `w (t - x a) ≤ w (t - x a₀)`. The map `x` sends the index of a point to the point in `L`. In additive notation, `P` holds for each `a` with `ν(t - x a) ≥ ν(t - x a₀)`. -/
def CutEventually (w : Valuation L Γ₀) (t : L) (x : ι → L) (A : Set ι) (P : ι → Prop) : Prop :=
  ∃ a₀ ∈ A, ∀ a ∈ A, w (t - x a) ≤ w (t - x a₀) → P a

variable {w : Valuation L Γ₀} {t : L} {x : ι → L} {A : Set ι}

/-- A property that holds near `t` holds at some point of `A`. -/
theorem CutEventually.exists {P : ι → Prop} (h : CutEventually w t x A P) : ∃ a ∈ A, P a := by
  obtain ⟨a₀, ha₀, h⟩ := h
  exact ⟨a₀, ha₀, h a₀ ha₀ le_rfl⟩

/-- A property that holds on all of `A` holds near `t`. -/
theorem CutEventually.of_forall (hA : A.Nonempty) {P : ι → Prop} (h : ∀ a ∈ A, P a) :
    CutEventually w t x A P := by
  obtain ⟨a₀, ha₀⟩ := hA
  exact ⟨a₀, ha₀, fun a ha _ => h a ha⟩

/-- A weaker property holds near `t`. -/
theorem CutEventually.mono {P Q : ι → Prop} (h : CutEventually w t x A P)
    (hPQ : ∀ a ∈ A, P a → Q a) : CutEventually w t x A Q := by
  obtain ⟨a₀, ha₀, h⟩ := h
  exact ⟨a₀, ha₀, fun a ha hle => hPQ a ha (h a ha hle)⟩

/-- Two properties that hold near `t` hold together near `t`. -/
theorem CutEventually.and {P Q : ι → Prop} (hP : CutEventually w t x A P)
    (hQ : CutEventually w t x A Q) : CutEventually w t x A fun a => P a ∧ Q a := by
  obtain ⟨a₁, ha₁, h₁⟩ := hP
  obtain ⟨a₂, ha₂, h₂⟩ := hQ
  rcases le_total (w (t - x a₁)) (w (t - x a₂)) with h | h
  · exact ⟨a₁, ha₁, fun a ha hle => ⟨h₁ a ha hle, h₂ a ha (hle.trans h)⟩⟩
  · exact ⟨a₂, ha₂, fun a ha hle => ⟨h₁ a ha (hle.trans h), h₂ a ha hle⟩⟩

/-- Finitely many properties that hold near `t` hold together near `t`. -/
theorem CutEventually.forall_finset {κ : Type*} (hA : A.Nonempty) (s : Finset κ)
    {P : κ → ι → Prop} (h : ∀ k ∈ s, CutEventually w t x A (P k)) :
    CutEventually w t x A fun a => ∀ k ∈ s, P k a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact CutEventually.of_forall hA fun a _ k hk => by simp at hk
  | @insert k s _ ih =>
    refine ((h k (mem_insert_self k s)).and
      (ih fun k' hk' => h k' (mem_insert_of_mem hk'))).mono fun a _ hPQ k' hk' => ?_
    rcases mem_insert.1 hk' with rfl | hk'
    · exact hPQ.1
    · exact hPQ.2 k' hk'

/-- **Two lines do not meet near `t`.** Let no value `w (t - x a)` with `a ∈ A` be the smallest, and let these values be nonzero. Let `u` and `u'` be constant near `t`, and let `q ≠ q'`. Then near `t`, if `u a ≠ 0` and `u' a ≠ 0`, the values `u a * w (t - x a) ^ q` and `u' a * w (t - x a) ^ q'` are different. The two lines meet at one value of `w (t - x a)` at most (`Singularity.mul_pow_ne_mul_pow_of_eq`), and a point nearer to `t` than this value avoids it. -/
theorem CutEventually.mul_pow_ne (hmin : ∀ a₀ ∈ A, ∃ a ∈ A, w (t - x a) < w (t - x a₀))
    (hx0 : ∀ a ∈ A, w (t - x a) ≠ 0) {u u' : ι → Γ₀} {U U' : Γ₀}
    (hu : CutEventually w t x A fun a => u a = U)
    (hu' : CutEventually w t x A fun a => u' a = U') {q q' : ℕ} (hqq : q ≠ q') :
    CutEventually w t x A fun a => u a ≠ 0 → u' a ≠ 0 →
      u a * w (t - x a) ^ q ≠ u' a * w (t - x a) ^ q' := by
  obtain ⟨a₃, ha₃, h₃⟩ := hu.and hu'
  by_cases hbad : ∃ a₀ ∈ A, w (t - x a₀) ≤ w (t - x a₃) ∧ U ≠ 0 ∧ U' ≠ 0 ∧
      U * w (t - x a₀) ^ q = U' * w (t - x a₀) ^ q'
  · obtain ⟨a₀, ha₀, h₀₃, hU, hU', heq⟩ := hbad
    obtain ⟨a₄, ha₄, hlt⟩ := hmin a₀ ha₀
    refine ⟨a₄, ha₄, fun a ha hle _ _ => ?_⟩
    obtain ⟨e, e'⟩ := h₃ a ha (hle.trans (hlt.le.trans h₀₃))
    rw [e, e']
    exact mul_pow_ne_mul_pow_of_eq hqq hU hU' (hx0 a ha) (hle.trans_lt hlt) heq
  · push Not at hbad
    refine ⟨a₃, ha₃, fun a ha hle hu0 hu0' => ?_⟩
    obtain ⟨e, e'⟩ := h₃ a ha hle
    rw [e] at hu0
    rw [e'] at hu0'
    rw [e, e']
    exact hbad a ha hle hu0 hu0'

end Eventually

section GoodCentre

variable {K L Γ₀ : Type*} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ₀]
  {w : Valuation L Γ₀} {t : L} {A : Set K} {p : ℕ} [Fact p.Prime] [CharP K p]

/-- **The values of a reduced coefficient are constant near `t`.** Let the value of each nonzero polynomial over `K` be constant and nonzero near `t` (`hval`, Corollary 4.2.24 in cut form). Let `s a` be a family of iterated `p`-th roots of the Taylor coefficients of `f` at `a` for each `a ∈ K`. Then for each exponent `q` the values `w (b_q(a))` are constant near `t`. The proof uses `b_q(a) ^ (p ^ E) = G_q(a)` (Lemma 4.3.9 (2)). -/
theorem cutEventually_valuation_frobeniusReducedCoeff (hA : A.Nonempty)
    (hval : ∀ G : K[X], G ≠ 0 → ∃ U ≠ 0,
      CutEventually w t (algebraMap K L) A fun a => w (algebraMap K L (G.eval a)) = U)
    (f : K[X]) (s : K → ℕ → ℕ → K)
    (hs0 : ∀ a, ∀ k ∈ Icc 1 f.natDegree, s a k 0 = (hasseDeriv k f).eval a)
    (hs : ∀ a, ∀ k ∈ Icc 1 f.natDegree, ∀ i < k.factorization p, s a k (i + 1) ^ p = s a k i)
    (q : ℕ) : ∃ U : Γ₀, CutEventually w t (algebraMap K L) A fun a =>
      w (algebraMap K L (frobeniusReducedCoeff p f (s a) q)) = U := by
  have hpE : p ^ f.natDegree ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hb : ∀ a, frobeniusReducedCoeff p f (s a) q ^ p ^ f.natDegree =
      (frobeniusInvariant p f f.natDegree q).eval a := fun a =>
    frobeniusReducedCoeff_pow_eq f (s a) a (hs0 a) (hs a) (factorization_le_natDegree f) q
  by_cases hG : frobeniusInvariant p f f.natDegree q = 0
  · refine ⟨0, CutEventually.of_forall hA fun a _ => ?_⟩
    have h := hb a
    rw [hG, eval_zero] at h
    rw [(pow_eq_zero_iff hpE).1 h, map_zero, map_zero]
  · obtain ⟨U₀, -, a₀, ha₀, h⟩ := hval _ hG
    refine ⟨w (algebraMap K L (frobeniusReducedCoeff p f (s a₀) q)), a₀, ha₀,
      fun a ha hle => eq_of_pow_eq_pow_of_ne_zero hpE ?_⟩
    rw [← map_pow w, ← map_pow w, ← map_pow (algebraMap K L), ← map_pow (algebraMap K L), hb, hb,
      h a ha hle, h a₀ ha₀ le_rfl]

/-- **A nonzero reduced coefficient near `t`.** With `hval`, if some reduced coefficient is nonzero at some centre `a'`, then near `t` some reduced coefficient is nonzero. The polynomial `G_q` is nonzero, so its value is nonzero near `t`. -/
theorem cutEventually_exists_frobeniusReducedCoeff_ne_zero
    (hval : ∀ G : K[X], G ≠ 0 → ∃ U ≠ 0,
      CutEventually w t (algebraMap K L) A fun a => w (algebraMap K L (G.eval a)) = U)
    (f : K[X]) (s : K → ℕ → ℕ → K)
    (hs0 : ∀ a, ∀ k ∈ Icc 1 f.natDegree, s a k 0 = (hasseDeriv k f).eval a)
    (hs : ∀ a, ∀ k ∈ Icc 1 f.natDegree, ∀ i < k.factorization p, s a k (i + 1) ^ p = s a k i)
    (hne : ∃ a', ∃ q ∈ (Icc 1 f.natDegree).image (fun k => ordCompl[p] k),
      frobeniusReducedCoeff p f (s a') q ≠ 0) :
    CutEventually w t (algebraMap K L) A fun a =>
      ∃ q ∈ (Icc 1 f.natDegree).image (fun k => ordCompl[p] k),
        frobeniusReducedCoeff p f (s a) q ≠ 0 := by
  obtain ⟨a', q, hq, hb'⟩ := hne
  have hpE : p ^ f.natDegree ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hb : ∀ a, frobeniusReducedCoeff p f (s a) q ^ p ^ f.natDegree =
      (frobeniusInvariant p f f.natDegree q).eval a := fun a =>
    frobeniusReducedCoeff_pow_eq f (s a) a (hs0 a) (hs a) (factorization_le_natDegree f) q
  have hG : frobeniusInvariant p f f.natDegree q ≠ 0 := by
    intro h
    apply hb'
    have h' := hb a'
    rw [h, eval_zero] at h'
    exact (pow_eq_zero_iff hpE).1 h'
  obtain ⟨U, hU, a₀, ha₀, h⟩ := hval _ hG
  refine ⟨a₀, ha₀, fun a ha hle => ⟨q, hq, fun h0 => hU ?_⟩⟩
  rw [← h a ha hle, ← hb a, h0, zero_pow hpE, map_zero, map_zero]

/-- **The good centre with cut weights (Definition 4.3.10).** Let the cut of the image of `A ⊆ K` be of distance type, and let `hval` hold (Corollary 4.2.24 in cut form). Let `s a` be a family of iterated `p`-th roots of the Taylor coefficients of `f` at `a` for each `a ∈ K`, and let some reduced coefficient be nonzero at some centre. Then there is a centre `a ∈ A` such that:

* `ha`: some point of the image of `A` is nearer to `t` than `a`;
* `hne`: some reduced coefficient at `a` is nonzero;
* `hdist`: the nonzero values `w (b_n) * w (t - a) ^ n` are pairwise different.

These are the hypotheses `ha`, `hne` and `hdist` of `Singularity.exists_frobeniusReduction_isCutLinearlyDominant` (kernel 10) for `S = algebraMap K L '' A` and the family `s a`, in exactly the form of kernel 10. -/
theorem exists_goodCentre_of_cut (hcut : IsDistanceCut w t (algebraMap K L '' A))
    (hval : ∀ G : K[X], G ≠ 0 → ∃ U ≠ 0,
      CutEventually w t (algebraMap K L) A fun a => w (algebraMap K L (G.eval a)) = U)
    (f : K[X]) (s : K → ℕ → ℕ → K)
    (hs0 : ∀ a, ∀ k ∈ Icc 1 f.natDegree, s a k 0 = (hasseDeriv k f).eval a)
    (hs : ∀ a, ∀ k ∈ Icc 1 f.natDegree, ∀ i < k.factorization p, s a k (i + 1) ^ p = s a k i)
    (hne : ∃ a', ∃ q ∈ (Icc 1 f.natDegree).image (fun k => ordCompl[p] k),
      frobeniusReducedCoeff p f (s a') q ≠ 0) :
    ∃ a ∈ A, (∃ c ∈ algebraMap K L '' A, w (t - c) < w (t - algebraMap K L a)) ∧
      (∃ n ∈ (Icc 1 f.natDegree).image (fun k => ordCompl[p] k),
        frobeniusReducedCoeff p f (s a) n ≠ 0) ∧
      ∀ n ∈ (Icc 1 f.natDegree).image (fun k => ordCompl[p] k),
        ∀ n' ∈ (Icc 1 f.natDegree).image (fun k => ordCompl[p] k), n ≠ n' →
        frobeniusReducedCoeff p f (s a) n ≠ 0 → frobeniusReducedCoeff p f (s a) n' ≠ 0 →
        w (algebraMap K L (frobeniusReducedCoeff p f (s a) n)) * w (t - algebraMap K L a) ^ n ≠
          w (algebraMap K L (frobeniusReducedCoeff p f (s a) n')) *
            w (t - algebraMap K L a) ^ n' := by
  have hA : A.Nonempty := by
    obtain ⟨_, a, ha, -⟩ := hcut.nonempty
    exact ⟨a, ha⟩
  have hmin : ∀ a₀ ∈ A, ∃ a ∈ A, w (t - algebraMap K L a) < w (t - algebraMap K L a₀) := by
    intro a₀ ha₀
    obtain ⟨_, ⟨a, ha, rfl⟩, hlt⟩ := hcut.exists_lt _ (Set.mem_image_of_mem _ ha₀)
    exact ⟨a, ha, hlt⟩
  have hx0 : ∀ a ∈ A, w (t - algebraMap K L a) ≠ 0 := fun a ha =>
    hcut.ne_zero (Set.mem_image_of_mem _ ha)
  have hinj : ∀ y : K, y ≠ 0 → w (algebraMap K L y) ≠ 0 := fun y hy =>
    (Valuation.ne_zero_iff w).2 ((map_ne_zero (algebraMap K L)).2 hy)
  set Q := (Icc 1 f.natDegree).image (fun k => ordCompl[p] k) with hQ
  have hdist : CutEventually w t (algebraMap K L) A fun a => ∀ n ∈ Q, ∀ n' ∈ Q, n ≠ n' →
      frobeniusReducedCoeff p f (s a) n ≠ 0 → frobeniusReducedCoeff p f (s a) n' ≠ 0 →
      w (algebraMap K L (frobeniusReducedCoeff p f (s a) n)) * w (t - algebraMap K L a) ^ n ≠
        w (algebraMap K L (frobeniusReducedCoeff p f (s a) n')) *
          w (t - algebraMap K L a) ^ n' := by
    refine CutEventually.forall_finset hA Q fun n _ =>
      CutEventually.forall_finset hA Q fun n' _ => ?_
    by_cases hnn : n = n'
    · exact CutEventually.of_forall hA fun a _ h => absurd hnn h
    obtain ⟨U, hU⟩ := cutEventually_valuation_frobeniusReducedCoeff hA hval f s hs0 hs n
    obtain ⟨U', hU'⟩ := cutEventually_valuation_frobeniusReducedCoeff hA hval f s hs0 hs n'
    exact (CutEventually.mul_pow_ne hmin hx0 hU hU' hnn).mono
      fun a _ h _ hb hb' => h (hinj _ hb) (hinj _ hb')
  obtain ⟨a, ha, h1, h2⟩ :=
    (hdist.and (cutEventually_exists_frobeniusReducedCoeff_ne_zero hval f s hs0 hs hne)).exists
  obtain ⟨c, hc, hlt⟩ := hcut.exists_lt _ (Set.mem_image_of_mem _ ha)
  exact ⟨a, ha, ⟨c, hc, hlt⟩, h2, h1⟩

/-- **The Frobenius reduction at a good centre with cut weights (kernel 10).** With the hypotheses of `Singularity.exists_goodCentre_of_cut`, there are a centre `a ∈ A` and `r ∈ K[X]` such that `f - (r ^ p - r)` has `M = {1}` in the cut form. This is `Singularity.exists_frobeniusReduction_isCutLinearlyDominant` at the good centre. -/
theorem exists_frobeniusReduction_isCutLinearlyDominant_of_cut
    (hcut : IsDistanceCut w t (algebraMap K L '' A))
    (hval : ∀ G : K[X], G ≠ 0 → ∃ U ≠ 0,
      CutEventually w t (algebraMap K L) A fun a => w (algebraMap K L (G.eval a)) = U)
    (f : K[X]) (s : K → ℕ → ℕ → K)
    (hs0 : ∀ a, ∀ k ∈ Icc 1 f.natDegree, s a k 0 = (hasseDeriv k f).eval a)
    (hs : ∀ a, ∀ k ∈ Icc 1 f.natDegree, ∀ i < k.factorization p, s a k (i + 1) ^ p = s a k i)
    (hne : ∃ a', ∃ q ∈ (Icc 1 f.natDegree).image (fun k => ordCompl[p] k),
      frobeniusReducedCoeff p f (s a') q ≠ 0) :
    ∃ a ∈ A, ∃ r : K[X],
      IsCutLinearlyDominant w t (algebraMap K L '' A) ((f - (r ^ p - r)).map (algebraMap K L)) := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  obtain ⟨a, ha, hc, hne', hdist⟩ := exists_goodCentre_of_cut hcut hval f s hs0 hs hne
  exact ⟨a, ha,
    exists_frobeniusReduction_isCutLinearlyDominant hcut f a (s a) (hs0 a) (hs a) hc hne' hdist⟩

end GoodCentre

section Transcendental

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {W : ValuationSubring F} {t : F}
  {c : ℕ → K}

namespace IsTranscendentalPseudoLimit

/-- **The good centre for a limit of a pseudo Cauchy sequence.** Let `t` be a limit of a pseudo Cauchy sequence `c` in `K` of transcendental type, and let `S` be the image of `K`. Let `s a` be a family of iterated `p`-th roots of the Taylor coefficients of `f` at `a`, and let some reduced coefficient be nonzero at some centre. Then for some `n` the centre `c n` gives the hypotheses `ha`, `hne` and `hdist` of `Singularity.exists_frobeniusReduction_isCutLinearlyDominant` (kernel 10), in exactly the form of kernel 10. -/
theorem exists_goodCentre_cut {p : ℕ} [Fact p.Prime] [CharP K p]
    (hT : IsTranscendentalPseudoLimit W c t) (f : K[X]) (s : K → ℕ → ℕ → K)
    (hs0 : ∀ a, ∀ k ∈ Icc 1 f.natDegree, s a k 0 = (hasseDeriv k f).eval a)
    (hs : ∀ a, ∀ k ∈ Icc 1 f.natDegree, ∀ i < k.factorization p, s a k (i + 1) ^ p = s a k i)
    (hne : ∃ a, ∃ q ∈ (Icc 1 f.natDegree).image (fun k => ordCompl[p] k),
      frobeniusReducedCoeff p f (s a) q ≠ 0) :
    ∃ n : ℕ, (∃ c' ∈ Set.range (algebraMap K F),
        W.valuation (t - c') < W.valuation (t - algebraMap K F (c n))) ∧
      (∃ q ∈ (Icc 1 f.natDegree).image (fun k => ordCompl[p] k),
        frobeniusReducedCoeff p f (s (c n)) q ≠ 0) ∧
      ∀ q ∈ (Icc 1 f.natDegree).image (fun k => ordCompl[p] k),
        ∀ q' ∈ (Icc 1 f.natDegree).image (fun k => ordCompl[p] k), q ≠ q' →
        frobeniusReducedCoeff p f (s (c n)) q ≠ 0 → frobeniusReducedCoeff p f (s (c n)) q' ≠ 0 →
        W.valuation (algebraMap K F (frobeniusReducedCoeff p f (s (c n)) q)) *
            W.valuation (t - algebraMap K F (c n)) ^ q ≠
          W.valuation (algebraMap K F (frobeniusReducedCoeff p f (s (c n)) q')) *
            W.valuation (t - algebraMap K F (c n)) ^ q' := by
  obtain ⟨n, hn1, hn2⟩ := ((hT.eventually_frobeniusReducedCoeff_ne f s hs0 hs).and
    (hT.eventually_exists_frobeniusReducedCoeff_ne_zero f s hs0 hs hne)).exists
  exact ⟨n, ⟨_, ⟨c (n + 1), rfl⟩, hT.strictAnti (Nat.lt_succ_self n)⟩, hn2, hn1⟩

/-- **The hypothesis `hadm` for a limit of a pseudo Cauchy sequence** (the lower half of Lemma 4.2.26). Let `t` be a limit of a pseudo Cauchy sequence in `K` of transcendental type. Then for each `g ∈ K[X]` and `e ∈ K` some `a₃ ∈ K` has `w (g^[i](t)) * w (t - a₃) ^ i < w (g(t) - e)` for each `1 ≤ i ≤ deg g`. This is `Singularity.IsTranscendentalPseudoLimit.exists_taylorMax_lt`. -/
theorem exists_valuation_hasseDeriv_mul_pow_lt_cut (hT : IsTranscendentalPseudoLimit W c t)
    (g : K[X]) (e : K) : ∃ a₃ : K, ∀ i ∈ Icc 1 g.natDegree,
      W.valuation (aeval t (hasseDeriv i g)) * W.valuation (t - algebraMap K F a₃) ^ i <
        W.valuation (aeval t g - algebraMap K F e) := by
  rcases Nat.eq_zero_or_pos g.natDegree with h0 | hpos
  · exact ⟨0, fun i hi => by have := mem_Icc.1 hi; omega⟩
  · obtain ⟨a₃, h⟩ := hT.exists_taylorMax_lt g hpos e
    exact ⟨a₃, fun i hi => (le_taylorMax g _ hi).trans_lt h⟩

end IsTranscendentalPseudoLimit

end Transcendental

section Roots

/-- **Roots in the value group.** The value group of an algebraically closed field has `n`-th roots for each `n ≠ 0`. This is the hypothesis `hroot` of `Singularity.IsDistanceCut.isTieFreeCut` and of `Singularity.endpointWeight_pow_le_of_componentDistance`. -/
theorem exists_pow_eq_of_isAlgClosed {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    (W : ValuationSubring Ω) : ∀ (x : W.ValueGroup) (n : ℕ), n ≠ 0 → ∃ y, y ^ n = x := by
  intro x n hn
  obtain ⟨u, rfl⟩ := W.valuation_surjective x
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq u (Nat.pos_of_ne_zero hn)
  exact ⟨W.valuation y, by rw [← map_pow, hy]⟩

end Roots

section ComponentBound

variable {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀] {w : Valuation L Γ₀}
  {t : L} {S E : Set L}

/-- **The component bound with cut weights (Corollary 4.3.11 (5)).** Let the cut of `S` be of distance type, and let the value group have roots. Let `M(F) = {1}` in the cut form, with `1 < w (F'(t)) * w (t - b)` for each `b ∈ S`, and let `F` send `S` into `E`. Let `g` satisfy the cut form of Lemmas A3.15 and A3.16 (`hcomp`) and the lower half of Lemma 4.2.26 (`hadm`). Then for each `i ≥ 1` and each `b ∈ S` some `b₁ ∈ S` has `(w (g^[i](t)) w (t - b₁) ^ i) ^ n ≤ w (F'(t)) w (t - b)`. In additive notation, `n (β_i + i λ) ≥ μ'`. -/
theorem endpointWeight_pow_le_of_componentDistance (hcut : IsDistanceCut w t S)
    (hroot : ∀ (x : Γ₀) (n : ℕ), n ≠ 0 → ∃ y : Γ₀, y ^ n = x) {F g : L[X]}
    (hF : IsCutLinearlyDominant w t S F)
    (hN : ∀ b ∈ S, 1 < endpointWeight w t (w (t - b)) F 1) (hFE : ∀ b ∈ S, F.eval b ∈ E)
    {n : ℕ} (hn : n ≠ 0)
    (hcomp : ∀ r : Γ₀, 1 < r → (∃ c ∈ E, w (F.eval t - c) < r ^ n) →
      ∃ e ∈ E, w (g.eval t - e) < r)
    (hadm : ∀ e ∈ E, ∃ a₃ ∈ S, ∀ i ∈ Icc 1 g.natDegree,
      w ((hasseDeriv i g).eval t) * w (t - a₃) ^ i < w (g.eval t - e))
    {i : ℕ} (hi : 1 ≤ i) {b : L} (hb : b ∈ S) :
    ∃ b₁ ∈ S, endpointWeight w t (w (t - b₁)) g i ^ n ≤ endpointWeight w t (w (t - b)) F 1 := by
  simp only [endpointWeight] at hN ⊢
  set β := w ((hasseDeriv i g).eval t) with hβ
  set φ := w ((hasseDeriv 1 F).eval t) with hφ
  by_contra hneg
  push Not at hneg
  have hβ0 : β ≠ 0 := by
    intro h0
    have h := hneg b hb
    rw [h0, zero_mul, zero_pow hn] at h
    exact not_lt.2 zero_le h
  have hid : i ≤ g.natDegree := by
    by_contra h
    apply hβ0
    rw [hβ, hasseDeriv_eq_zero_of_lt_natDegree g i (by omega), eval_zero, map_zero]
  -- A point `b'` nearer to `t` than `b`, and the ratio `δ`.
  obtain ⟨b', hb', hb'b⟩ := hcut.exists_lt b hb
  have hb0 : w (t - b) ≠ 0 := hcut.ne_zero hb
  have hb'0 : w (t - b') ≠ 0 := hcut.ne_zero hb'
  set δ := w (t - b') * (w (t - b))⁻¹ with hδ
  have hδb : δ * w (t - b) = w (t - b') := by rw [hδ, inv_mul_cancel_right₀ hb0]
  have hin : i * n ≠ 0 := Nat.mul_ne_zero (by omega) hn
  obtain ⟨ρ, hρ⟩ := hroot δ (i * n) hin
  have hρ0 : ρ ≠ 0 := by
    rintro rfl
    rw [zero_pow hin] at hρ
    rw [← hρ, zero_mul] at hδb
    exact hb'0 hδb.symm
  have hρ1 : ρ < 1 := by
    by_contra h
    push Not at h
    have h1 : 1 ≤ δ := hρ ▸ one_le_pow₀ h
    have hle : w (t - b) ≤ w (t - b') :=
      calc w (t - b) = 1 * w (t - b) := (one_mul _).symm
        _ ≤ δ * w (t - b) := mul_le_mul' h1 le_rfl
        _ = w (t - b') := hδb
    exact absurd hb'b (not_lt.2 hle)
  -- The lower bound `ρ * w (t - b₁)` of the values.
  obtain ⟨b₁, hb₁, hlow⟩ := hcut.exists_mul_le ρ hρ1
  -- A point `a` near `t`, where the index `1` bounds the distance of `F(t)`.
  have hnear : CutEventually w t id S fun a => ∀ k ∈ Icc 2 F.natDegree,
      w ((hasseDeriv k F).eval t) * w (t - a) ^ k < φ * w (t - a) ^ 1 := by
    refine CutEventually.forall_finset hcut.nonempty _ fun k hk => ?_
    have hk2 := (mem_Icc.1 hk).1
    obtain ⟨a₀, ha₀, h⟩ := hF k (by omega) (by omega)
    exact ⟨a₀, ha₀, fun a ha hle => h a ha hle a ha⟩
  have hnear' : CutEventually w t id S fun a => w (t - a) ≤ w (t - b') :=
    ⟨b', hb', fun _ _ hle => hle⟩
  obtain ⟨a, ha, haF, hab'⟩ := (hnear.and hnear').exists
  have hFa : w (F.eval t - F.eval a) ≤ φ * w (t - a) := by
    rw [Valuation.map_sub_swap]
    refine valuation_eval_sub_eval_le w F t a fun k hk => ?_
    rw [Valuation.map_sub_swap]
    rcases eq_or_ne k 1 with rfl | hk1
    · rw [pow_one]
    · have h := haF k (mem_Icc.2 ⟨by have := (mem_Icc.1 hk).1; omega, (mem_Icc.1 hk).2⟩)
      rw [pow_one] at h
      exact h.le
  set r := β * (ρ * w (t - b₁)) ^ i with hr
  have hkey : φ * w (t - a) < r ^ n :=
    calc φ * w (t - a) ≤ φ * w (t - b') := mul_le_mul' le_rfl hab'
      _ = ρ ^ (i * n) * (φ * w (t - b) ^ 1) := by
          rw [hρ, pow_one, ← hδb, mul_left_comm]
      _ < ρ ^ (i * n) * (β * w (t - b₁) ^ i) ^ n :=
          mul_lt_mul_of_pos_left (hneg b₁ hb₁) (zero_lt_iff.2 (pow_ne_zero _ hρ0))
      _ = r ^ n := by
          rw [hr]
          simp only [mul_pow, pow_mul]
          exact mul_left_comm _ _ _
  have hr1 : 1 < r := by
    by_contra h
    push Not at h
    have h1 := hN a ha
    rw [pow_one] at h1
    exact absurd (h1.trans hkey) (not_lt.2 (pow_le_one₀ zero_le h))
  obtain ⟨e, he, hge⟩ := hcomp r hr1 ⟨F.eval a, hFE a ha, hFa.trans_lt hkey⟩
  obtain ⟨a₃, ha₃, h₃⟩ := hadm e he
  have hlt : β * w (t - a₃) ^ i < r := (h₃ i (mem_Icc.2 ⟨hi, hid⟩)).trans hge
  have hle : r ≤ β * w (t - a₃) ^ i :=
    mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (hlow a₃ ha₃) i)
  exact absurd hlt (not_lt.2 hle)

/-- **The hypothesis `hCw` of kernel 11 from the component distance.** With the hypotheses of `Singularity.endpointWeight_pow_le_of_componentDistance` for each component `C a` with `a ∈ D`, the bound `hCw` of `Singularity.isCutLinearlyDominant_of_negativeDescent` holds, in exactly the form of kernel 11. -/
theorem forall_endpointWeight_pow_le_of_componentDistance {G : Type*} {p : ℕ}
    (hcut : IsDistanceCut w t S) (hroot : ∀ (x : Γ₀) (n : ℕ), n ≠ 0 → ∃ y : Γ₀, y ^ n = x)
    {F : L[X]} (hF : IsCutLinearlyDominant w t S F)
    (hN : ∀ b ∈ S, 1 < endpointWeight w t (w (t - b)) F 1) (hFE : ∀ b ∈ S, F.eval b ∈ E)
    {D : Finset G} {C : G → L[X]} (hp : p ≠ 0)
    (hcomp : ∀ a ∈ D, ∀ r : Γ₀, 1 < r → (∃ c ∈ E, w (F.eval t - c) < r ^ p) →
      ∃ e ∈ E, w ((C a).eval t - e) < r)
    (hadm : ∀ a ∈ D, ∀ e ∈ E, ∃ a₃ ∈ S, ∀ i ∈ Icc 1 (C a).natDegree,
      w ((hasseDeriv i (C a)).eval t) * w (t - a₃) ^ i < w ((C a).eval t - e)) :
    ∀ a ∈ D, ∀ i, 1 ≤ i → ∀ b ∈ S, ∃ b₁ ∈ S,
      endpointWeight w t (w (t - b₁)) (C a) i ^ p ≤ endpointWeight w t (w (t - b)) F 1 :=
  fun a ha _ hi _ hb =>
    endpointWeight_pow_le_of_componentDistance hcut hroot hF hN hFE hp (hcomp a ha) (hadm a ha)
      hi hb

/-- **The hypothesis `hCw` over a base field.** Let `S` be the image of `K`, let `F = FK` and `C a = DK a` come from `K[X]`, and let `hcomp` and `hadm` hold in the form over `K`. The hypothesis `hcomp` has the form of the conclusion of `Singularity.exists_valuation_aeval_sub_lt_of_artinSchreier`, and `hadm` has the form of `Singularity.IsTranscendentalPseudoLimit.exists_valuation_hasseDeriv_mul_pow_lt_cut`. Then the bound `hCw` of kernel 11 holds for `F.map` and the components `(DK a).map`. -/
theorem forall_endpointWeight_pow_le_of_componentDistance_range {K G : Type*} [Field K]
    [Algebra K L] {p : ℕ} (hcut : IsDistanceCut w t (Set.range (algebraMap K L)))
    (hroot : ∀ (x : Γ₀) (n : ℕ), n ≠ 0 → ∃ y : Γ₀, y ^ n = x) {FK : K[X]}
    (hF : IsCutLinearlyDominant w t (Set.range (algebraMap K L)) (FK.map (algebraMap K L)))
    (hN : ∀ b ∈ Set.range (algebraMap K L),
      1 < endpointWeight w t (w (t - b)) (FK.map (algebraMap K L)) 1)
    {D : Finset G} {DK : G → K[X]} (hp : p ≠ 0)
    (hcomp : ∀ a ∈ D, ∀ r : Γ₀, 1 < r → (∃ c : K, w (aeval t FK - algebraMap K L c) < r ^ p) →
      ∃ e : K, w (aeval t (DK a) - algebraMap K L e) < r)
    (hadm : ∀ a ∈ D, ∀ e : K, ∃ a₃ : K, ∀ i ∈ Icc 1 (DK a).natDegree,
      w (aeval t (hasseDeriv i (DK a))) * w (t - algebraMap K L a₃) ^ i <
        w (aeval t (DK a) - algebraMap K L e)) :
    ∀ a ∈ D, ∀ i, 1 ≤ i → ∀ b ∈ Set.range (algebraMap K L), ∃ b₁ ∈ Set.range (algebraMap K L),
      endpointWeight w t (w (t - b₁)) ((DK a).map (algebraMap K L)) i ^ p ≤
        endpointWeight w t (w (t - b)) (FK.map (algebraMap K L)) 1 := by
  refine forall_endpointWeight_pow_le_of_componentDistance (E := Set.range (algebraMap K L)) hcut
    hroot hF hN ?_ hp ?_ ?_
  · rintro _ ⟨y, rfl⟩
    exact ⟨FK.eval y, by rw [eval_map_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval]⟩
  · rintro a ha r hr ⟨_, ⟨y, rfl⟩, hy⟩
    rw [eval_map_algebraMap] at hy
    obtain ⟨e, he⟩ := hcomp a ha r hr ⟨y, hy⟩
    exact ⟨_, ⟨e, rfl⟩, by rwa [eval_map_algebraMap]⟩
  · rintro a ha _ ⟨y, rfl⟩
    obtain ⟨a₃, h⟩ := hadm a ha y
    refine ⟨_, ⟨a₃, rfl⟩, fun i hi => ?_⟩
    rw [natDegree_map] at hi
    rw [hasseDeriv_map, eval_map_algebraMap, eval_map_algebraMap]
    exact h i hi

/-- **Kernel 11 with the component distance.** Let the cut of `S` be of distance type and tie free, and let the value group have roots. Let `f₀ = F + ∑_{a ∈ D} (C_a ^ p - C_a)`, let `M(F) = {1}` in the cut form, and let `1 < w (F'(t)) * w (t - b)` for each `b ∈ S`. Let `F` send `S` into `E`, and let each component satisfy `hcomp` and `hadm`. Then `M(f₀) = {1}` in the cut form, and `w (f₀'(t)) = w (F'(t))`. This is `Singularity.isCutLinearlyDominant_of_negativeDescent` with `hCw` from `Singularity.forall_endpointWeight_pow_le_of_componentDistance`. -/
theorem isCutLinearlyDominant_of_negativeDescent_of_componentDistance {G : Type*} {p : ℕ}
    [Fact p.Prime] [CharP L p] (hcut : IsDistanceCut w t S) (htf : IsTieFreeCut w t S)
    (hroot : ∀ (x : Γ₀) (n : ℕ), n ≠ 0 → ∃ y : Γ₀, y ^ n = x) {F f₀ : L[X]} {D : Finset G}
    {C : G → L[X]} (hf₀ : f₀ = F + ∑ a ∈ D, (C a ^ p - C a))
    (hF : IsCutLinearlyDominant w t S F)
    (hN : ∀ b ∈ S, 1 < endpointWeight w t (w (t - b)) F 1) (hFE : ∀ b ∈ S, F.eval b ∈ E)
    (hcomp : ∀ a ∈ D, ∀ r : Γ₀, 1 < r → (∃ c ∈ E, w (F.eval t - c) < r ^ p) →
      ∃ e ∈ E, w ((C a).eval t - e) < r)
    (hadm : ∀ a ∈ D, ∀ e ∈ E, ∃ a₃ ∈ S, ∀ i ∈ Icc 1 (C a).natDegree,
      w ((hasseDeriv i (C a)).eval t) * w (t - a₃) ^ i < w ((C a).eval t - e)) :
    IsCutLinearlyDominant w t S f₀ ∧
      w ((hasseDeriv 1 f₀).eval t) = w ((hasseDeriv 1 F).eval t) :=
  isCutLinearlyDominant_of_negativeDescent hcut.nonempty htf hf₀ hF hN
    (forall_endpointWeight_pow_le_of_componentDistance hcut hroot hF hN hFE
      (Fact.out : p.Prime).ne_zero hcomp hadm)

end ComponentBound

end Singularity
