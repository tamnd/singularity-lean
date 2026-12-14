/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.KaplanskyAlgebraic
import Singularity.Valuation.T1HenselizationDense
import Singularity.Valuation.T1MonomialAlgMax
import Singularity.Valuation.TaylorDominantIndex
import Singularity.Valuation.TranscendenceDefectTwo

/-!
# The Taylor bound at the first level

This file is a step to Target T4 of the milestone S12 (issue #676). It proves the bound of the Taylor coefficients at an element `t₁` that has a finite distance to the monomial field `K₀ = k(x)` (Volume 9, Lemma 3.57.3, parts 2 and 3 of the handbook). The file `Singularity.Valuation.T4Perturbation` uses the bound for the perturbation inside the completion (Lemma 3.57.4).

## The setting

Let `k` be an algebraically closed field of characteristic `p > 0`, let `F` be a field over `k`, and let `V` be a valuation ring of `F` of dimension 1 that contains `k`. We use multiplicative notation: a smaller value means that two elements are nearer. Let `x₁, ..., xₘ ∈ F` have values that are linearly independent over `ℚ`, let `K₀ = k(x)`, and let `K₀(t₁)/K₀` be immediate. Let the distance `λ` of `t₁` from `K₀` be finite: some `e ≠ 0` has `v(e) ≤ v(t₁ - c)` for each `c ∈ K₀`.

## Main results

* `Singularity.T4TaylorBound.exists_valuation_sub_lt_of_isImmediateOver`: no element of `K₀` is a best approximation of `t₁` (Lemma 3.57.3, part 2).
* `Singularity.T4TaylorBound.exists_valuation_hasseDeriv_lt`: an abstract form of the Taylor bound. Let `α ∈ Ω` have no best approximation in `K`, and let the value of each polynomial over `K` be constant near `α`. Then for each `f` with `f(α) ≠ 0` some `a ∈ K` has `v(f^{[j]}(α)) v(α - a)^j < v(f(α))` for each `j ≥ 1`.
* `Singularity.T4TaylorBound.taylor_of_isAlgebraicallyMaximalIn`: let `K` be dense in an algebraically maximal field `H`, and let `α` have no best approximation in `K` and a finite distance to `K`. Then `α` is transcendental over `K`, and the Taylor bound holds.
* `Singularity.T4TaylorBound.taylorBound`: the Taylor bound in `F` (Lemma 3.57.3, part 3). The element `t₁` is transcendental over `K₀`, and `v(f^{[i]}(t₁)) v(e)^i < v(f(t₁))` for each nonzero `f` over `K₀` and each `i ≥ 1`. In additive notation, `ν(f^{[i]}(t₁)) + iλ > ν(f(t₁))`.

## The proof

Take an algebraic closure `Ω` of `F` and an extension `W` of `V` to `Ω`. The value group of `W` is archimedean, because `V` has dimension 1. The images of the `xᵢ` in `Ω` are algebraically independent over `k` and have free values. So the henselization `H` of `k(x)` in `Ω` is algebraically maximal (fact (M1) of Section 3.55, `Singularity.isAlgebraicallyMaximalIn_henselization_of_hasFreeValues`), and `K₀` is dense in `H` (`Singularity.exists_valuation_sub_lt_of_mem_henselization`).

1. **No root is a limit.** Let `γ ∈ Ω` be algebraic over `K₀`, and let `ν(γ - t₁) > ν(t₁ - a)` for each `a ∈ K₀`. Then `γ` has a best approximation `b ∈ H` (Kaplansky, `Singularity.exists_bestApprox_of_isAlgebraicallyMaximalIn`), and `ν(γ - b) > ν(t₁ - a)` for each `a`, because no `a` is a best approximation of `t₁`. Take `a ∈ K₀` with `ν(b - a) > λ`. Then `ν(γ - a) > ν(t₁ - a) = ν(γ - a)`. This is false. With `γ = t₁` this shows that `t₁` is transcendental over `K₀`.
2. **Constant values.** By step 1 and Lemma 5 of Kaplansky (`Singularity.exists_eventually_valuation_eval_eq`), the value `ν(P(a))` is constant for `a ∈ K₀` near `t₁`, for each polynomial `P` over `K₀`.
3. **Dominance.** Let `f(t₁) ≠ 0`. By Lemma 8 of Kaplansky (`Singularity.eventually_valuation_eval₂_eq_of_hasseDeriv`), `ν(f(a) - f(t₁)) > ν(f(t₁))` for `a` near `t₁`. For `a` near `t₁` the nonzero terms `f^{[j]}(t₁)(a - t₁)^j` of the Taylor expansion have different values. So the value of `f(a) - f(t₁)` is the smallest value of a term, and each term has a value larger than `ν(f(t₁))`. Since `ν(a - t₁) ≤ λ`, this gives the bound.

## Comparison with the handbook

The handbook proves part 3 of Lemma 3.57.3 with the pseudo Cauchy sequences of Lemma 3.52.12. The proof here uses the filter of the approximations (`Singularity.approxFilter`) in place of a sequence. It does not need the sequence `(a_r)` or the claim `m ≥ 2`. It also does not need that the value group is finitely generated.

## What is not proved

* The file does not prove the analytic bound of Definition 3.52.3 for the coordinates `xᵢ`. The perturbation of `T4Perturbation` changes only `t₁`, so it needs only the bound for `t₁`.
* Target T4 is not proved here. `Singularity/Valuation/T4Final.lean` proves it.

## References

* The handbook, Volume 9, Section 3.57 (Lemma 3.57.3), Section 3.55 (fact (M1)) and Section 3.52 (Lemma 3.52.12).
* I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942), Lemmas 5 and 8 and Theorem 3.
-/

open Finset Polynomial IntermediateField

namespace Singularity

namespace T4TaylorBound

/-! ### The abstract Taylor bound -/

section Abstract

variable {K Ω Γ₁ : Type*} [Field K] [Field Ω] [Algebra K Ω] [LinearOrderedCommGroupWithZero Γ₁]
  (u : Valuation Ω Γ₁) {α : Ω}

/-- **The Taylor bound from constant values.** Let `α` have no best approximation in `K`, and let the value of each polynomial over `K` be constant for `a ∈ K` near `α`. Let `f(α) ≠ 0`. Then some `a ∈ K` has `u(f^{[j]}(α)) u(α - a)^j < u(f(α))` for each `1 ≤ j ≤ deg f`.

For `a` near `α`, Lemma 8 of Kaplansky gives `u(f(a) - f(α)) < u(f(α))`, and the nonzero terms of the Taylor expansion of `f` at `α` have different values. So the largest term has the value of `f(a) - f(α)`. -/
theorem exists_valuation_hasseDeriv_lt
    (hnb : ∀ b : K, ∃ a : K, u (α - algebraMap K Ω a) < u (α - algebraMap K Ω b))
    (hconst : ∀ P : K[X], ∃ c : Γ₁, ∀ᶠ a in approxFilter (fun a : K => u (α - algebraMap K Ω a)),
      u (algebraMap K Ω (P.eval a)) = c)
    {f : K[X]} (hf : aeval α f ≠ 0) :
    ∃ a : K, ∀ j ∈ Icc 1 f.natDegree,
      u (aeval α (hasseDeriv j f)) * u (α - algebraMap K Ω a) ^ j < u (aeval α f) := by
  classical
  set d : K → Γ₁ := fun a => u (α - algebraMap K Ω a) with hd
  have := approxFilter_neBot hnb
  have hd0 : ∀ a, d a ≠ 0 := fun a h => by
    obtain ⟨a', ha'⟩ := hnb a
    have h' : d a' < d a := ha'
    rw [h] at h'
    exact lt_irrefl _ (h'.trans_le zero_le)
  set n := f.natDegree
  set c : ℕ → Γ₁ := fun j => u (aeval α (hasseDeriv j f)) with hc
  have hK := eventually_valuation_eval₂_eq_of_hasseDeriv (v := u.comap (algebraMap K Ω)) u
    (algebraMap K Ω) (fun _ => rfl) (d := d) (fun _ => rfl) hnb f fun j => by
      simpa only [Valuation.comap_apply] using hconst (hasseDeriv j f)
  have hdist : ∀ᶠ a in approxFilter d, ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n, i < j → c i ≠ 0 →
      c i * d a ^ i ≠ c j * d a ^ j := by
    refine (Filter.eventually_all_finset _).2 fun i _ =>
      (Filter.eventually_all_finset _).2 fun j _ => ?_
    by_cases hij : i < j
    · by_cases hb : c i = 0
      · exact Filter.Eventually.of_forall fun _ _ h => absurd hb h
      · exact (eventually_mul_pow_ne hd0 hb hij).mono fun _ h _ _ => h
    · exact Filter.Eventually.of_forall fun _ h => absurd h hij
  obtain ⟨a, ⟨h1, h2⟩, h3⟩ := (hK.and hdist).exists
  refine ⟨a, ?_⟩
  simp only [Valuation.comap_apply] at h1 h2
  rw [← aeval_def] at h1 h2
  have hf0 : u (aeval α f) ≠ 0 := (Valuation.ne_zero_iff u).2 hf
  have hlt0 : u (aeval α f - algebraMap K Ω (f.eval a)) < u (aeval α f) := by
    rw [h1]
    exact h2 (h1 ▸ hf0)
  -- the Taylor expansion of `f` at `α`
  set g := f.map (algebraMap K Ω) with hg
  have hgdeg : g.natDegree = n := natDegree_map _
  have hterm : ∀ j, u ((hasseDeriv j g).eval α) * u (algebraMap K Ω a - α) ^ j = c j * d a ^ j :=
    fun j => by rw [hg, hasseDeriv_map, eval_map_algebraMap, Valuation.map_sub_swap]
  have hdiff : u (g.eval (algebraMap K Ω a) - g.eval α) = u (aeval α f - algebraMap K Ω (f.eval a)) := by
    rw [Valuation.map_sub_swap, hg, eval_map_algebraMap, eval_map, eval₂_at_apply]
  intro j hj
  obtain ⟨kstar, hks, hmax⟩ := (Icc 1 n).exists_max_image (fun k => c k * d a ^ k) ⟨j, hj⟩
  refine (hmax j hj).trans_lt ?_
  rcases eq_or_ne (c kstar * d a ^ kstar) 0 with h0 | h0
  · rw [h0]
    exact zero_lt_iff.2 hf0
  have hks' : kstar ∈ Icc 1 g.natDegree := hgdeg ▸ hks
  have hdom := valuation_eval_sub_eval_eq_of_dominant u g α (algebraMap K Ω a) hks'
    fun k hk hne => by
      rw [hgdeg] at hk
      rw [hterm k, hterm kstar]
      refine lt_of_le_of_ne (hmax k hk) fun heq => ?_
      have hbk : c k ≠ 0 := fun h => h0 (by rw [← heq, h, zero_mul])
      have hbks : c kstar ≠ 0 := fun h => h0 (by rw [h, zero_mul])
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact h3 k hk kstar hks hlt hbk heq
      · exact h3 kstar hks k hk hlt hbks heq.symm
  rw [hterm kstar, hdiff] at hdom
  rw [← hdom]
  exact hlt0

/-- **No root is a limit** (Volume 9, Lemma 3.57.3, part 2 of the handbook). Let `K` be dense in a field `H` that is algebraically maximal in `Ω`. Let `α` have no best approximation in `K`, and let `e` have `u(e) ≤ u(α - a)` for each `a ∈ K`. Then for each root `γ ∈ Ω` of a nonzero polynomial over `K` some `a ∈ K` has `u(α - a) ≤ u(γ - α)`.

Otherwise `γ` has a best approximation `b ∈ H`, and `u(γ - b) < u(α - a)` for each `a`. An element `a ∈ K` with `u(b - a) < u(e)` gives `u(γ - a) < u(α - a) = u(γ - a)`. -/
theorem exists_valuation_le_of_aeval_eq_zero [IsAlgClosed Ω] {H : Type*} [Field H] [Algebra H Ω]
    (ψ : K →+* H) (hψ : ∀ a, algebraMap H Ω (ψ a) = algebraMap K Ω a)
    (hmax : IsAlgebraicallyMaximalIn H u)
    {e : Ω}
    (hdense : ∀ b : H, ∃ a : K, u (algebraMap H Ω b - algebraMap K Ω a) < u e)
    (hnb : ∀ b : K, ∃ a : K, u (α - algebraMap K Ω a) < u (α - algebraMap K Ω b))
    (hfin : ∀ a : K, u e ≤ u (α - algebraMap K Ω a))
    {P : K[X]} (hP : P ≠ 0) {γ : Ω} (hγ : aeval γ P = 0) :
    ∃ a : K, u (α - algebraMap K Ω a) ≤ u (γ - α) := by
  by_contra hcon
  push Not at hcon
  have hcomp : (algebraMap H Ω).comp ψ = algebraMap K Ω := RingHom.ext hψ
  have halg : IsAlgebraic H γ := by
    refine ⟨P.map ψ, (Polynomial.map_ne_zero_iff ψ.injective).2 hP, ?_⟩
    rw [aeval_def, eval₂_map, hcomp, ← aeval_def, hγ]
  obtain ⟨b, hb⟩ := exists_bestApprox_of_isAlgebraicallyMaximalIn u hmax halg
  obtain ⟨a, ha⟩ := hdense b
  obtain ⟨a', ha'⟩ := hnb a
  have hγa : ∀ a : K, u (γ - algebraMap K Ω a) = u (α - algebraMap K Ω a) := fun a =>
    valuation_sub_eq_of_lt u (hcon a)
  have hb' : u (γ - algebraMap H Ω b) < u (α - algebraMap K Ω a) := by
    refine lt_of_le_of_lt (hb (ψ a')) ?_
    rw [hψ, hγa]
    exact ha'
  have hlt : u (γ - algebraMap K Ω a) < u (α - algebraMap K Ω a) := by
    rw [show γ - algebraMap K Ω a = (γ - algebraMap H Ω b) + (algebraMap H Ω b - algebraMap K Ω a)
      by ring]
    exact u.map_add_lt hb' (ha.trans_le (hfin a))
  rw [hγa] at hlt
  exact lt_irrefl _ hlt

/-- **The Taylor bound over an algebraically maximal field.** Let `K` be dense in a field `H` that is algebraically maximal in `Ω`. Let `α` have no best approximation in `K`, and let `e` have `u(e) ≤ u(α - a)` for each `a ∈ K`. Then `α` is transcendental over `K`, and for each nonzero `f` over `K` and each `1 ≤ j ≤ deg f` we have `u(f^{[j]}(α)) u(e)^j < u(f(α))`. -/
theorem taylor_of_isAlgebraicallyMaximalIn [IsAlgClosed Ω] {H : Type*} [Field H] [Algebra H Ω]
    (ψ : K →+* H) (hψ : ∀ a, algebraMap H Ω (ψ a) = algebraMap K Ω a)
    (hmax : IsAlgebraicallyMaximalIn H u)
    {e : Ω}
    (hdense : ∀ b : H, ∃ a : K, u (algebraMap H Ω b - algebraMap K Ω a) < u e)
    (hnb : ∀ b : K, ∃ a : K, u (α - algebraMap K Ω a) < u (α - algebraMap K Ω b))
    (hfin : ∀ a : K, u e ≤ u (α - algebraMap K Ω a)) :
    (∀ f : K[X], f ≠ 0 → aeval α f ≠ 0) ∧
      ∀ f : K[X], f ≠ 0 → ∀ j ∈ Icc 1 f.natDegree,
        u (aeval α (hasseDeriv j f)) * u e ^ j < u (aeval α f) := by
  have hroot := fun (P : K[X]) (hP : P ≠ 0) (γ : Ω) (hγ : aeval γ P = 0) =>
    exists_valuation_le_of_aeval_eq_zero u ψ hψ hmax hdense hnb hfin hP hγ
  have htr : ∀ f : K[X], f ≠ 0 → aeval α f ≠ 0 := fun f hf h => by
    obtain ⟨a, ha⟩ := hroot f hf α h
    obtain ⟨a', ha'⟩ := hnb a
    rw [sub_self, map_zero] at ha
    exact not_lt.2 zero_le (ha'.trans_le ha)
  refine ⟨htr, fun f hf => ?_⟩
  have hconst : ∀ P : K[X], ∃ c : Γ₁,
      ∀ᶠ a in approxFilter (fun a : K => u (α - algebraMap K Ω a)),
        u (algebraMap K Ω (P.eval a)) = c := fun P =>
    exists_eventually_valuation_eval_eq u P fun hP γ hγ => hroot P hP γ hγ
  obtain ⟨a, ha⟩ := exists_valuation_hasseDeriv_lt u hnb hconst (htr f hf)
  intro j hj
  refine lt_of_le_of_lt ?_ (ha j hj)
  exact mul_le_mul_right (pow_le_pow_left' (hfin a) j) _

end Abstract

/-! ### The archimedean value group -/

section Archimedean

variable {Ω : Type*} [Field Ω]

/-- **An archimedean value group.** If for each `w(e) < 1` and `y ≠ 0` some power `w(e)^n` is smaller than `w(y)`, then the value group of `W` is archimedean. -/
theorem mulArchimedean_of_forall_pow_lt (W : ValuationSubring Ω)
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y) :
    MulArchimedean W.ValueGroupˣ := by
  have : MulArchimedean W.ValueGroup := by
    refine ⟨fun g h hh => ?_⟩
    rcases eq_or_ne g 0 with rfl | hg
    · exact ⟨0, zero_le⟩
    have hh0 : h ≠ 0 := ne_of_gt (zero_lt_one.trans hh)
    obtain ⟨a, ha⟩ := W.valuation_surjective h⁻¹
    obtain ⟨b, hb⟩ := W.valuation_surjective g⁻¹
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [map_zero, eq_comm, inv_eq_zero] at hb
      exact hg hb
    have ha1 : W.valuation a < 1 := by
      rw [ha]
      exact inv_lt_one_of_one_lt₀ hh
    obtain ⟨n, hn⟩ := harch a b ha1 hb0
    refine ⟨n, ?_⟩
    rw [ha, hb, inv_pow] at hn
    exact (inv_lt_inv₀ (zero_lt_iff.2 (pow_ne_zero n hh0)) (zero_lt_iff.2 hg)).1 hn |>.le
  infer_instance

end Archimedean

/-! ### The Taylor bound in `F` -/

section Field

variable {k F : Type*} [Field k] [Field F] [Algebra k F] (V : ValuationSubring F) {m : ℕ}
  {x : Fin m → F} {t₁ : F}

/-- **No best approximation** (Volume 9, Lemma 3.57.3, part 2 of the handbook). Let `K₀(t₁)/K₀` be immediate, and let `a ∈ K₀` with `a ≠ t₁`. Then some `a' ∈ K₀` has `v(t₁ - a') < v(t₁ - a)`. The value of `t₁ - a` is the value of some `c ∈ K₀`, and the residue of `(t₁ - a) / c` is the residue of some `c' ∈ K₀`. Take `a' = a + c c'`. -/
theorem exists_valuation_sub_lt_of_isImmediateOver
    (himm : IsImmediateOver V (adjoin k (Set.range x)) (adjoin k (insert t₁ (Set.range x))))
    {a : F} (ha : a ∈ adjoin k (Set.range x)) (hne : t₁ - a ≠ 0) :
    ∃ a' ∈ adjoin k (Set.range x), V.valuation (t₁ - a') < V.valuation (t₁ - a) := by
  have hle : adjoin k (Set.range x) ≤ adjoin k (insert t₁ (Set.range x)) :=
    adjoin.mono k _ _ (Set.subset_insert _ _)
  have ht : t₁ ∈ adjoin k (insert t₁ (Set.range x)) := subset_adjoin k _ (Set.mem_insert _ _)
  have hz : t₁ - a ∈ adjoin k (insert t₁ (Set.range x)) := sub_mem ht (hle ha)
  obtain ⟨c, hc, hvc⟩ := himm.1 _ hz
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, Valuation.zero_iff] at hvc
    exact hne hvc
  have hvc0 : V.valuation c ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
  obtain ⟨c', hc', hlt⟩ := himm.2 ((t₁ - a) / c) (div_mem hz (hle hc))
    (by rw [map_div₀, hvc, div_self hvc0])
  refine ⟨a + c * c', add_mem ha (mul_mem hc hc'), ?_⟩
  have h : t₁ - (a + c * c') = c * ((t₁ - a) / c - c') := by
    field_simp
    ring
  rw [h, map_mul, hvc]
  calc V.valuation c * V.valuation ((t₁ - a) / c - c') < V.valuation c * 1 :=
        mul_lt_mul_of_pos_left hlt (zero_lt_iff.2 hvc0)
    _ = V.valuation c := mul_one _

/-- The nonzero elements of `k` have value `1`, if `k` lies in `V`. -/
theorem valuation_algebraMap_eq_one (hk : ∀ a : k, algebraMap k F a ∈ V) {c : k} (hc : c ≠ 0) :
    V.valuation (algebraMap k F c) = 1 := by
  have h1 := (V.valuation_le_one_iff _).2 (hk c)
  have h2 := (V.valuation_le_one_iff _).2 (hk c⁻¹)
  have hmul : V.valuation (algebraMap k F c) * V.valuation (algebraMap k F c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  refine le_antisymm h1 ?_
  calc (1 : V.ValueGroup) = V.valuation (algebraMap k F c) * V.valuation (algebraMap k F c⁻¹) :=
        hmul.symm
    _ ≤ V.valuation (algebraMap k F c) * 1 := mul_le_mul_right h2 _
    _ = V.valuation (algebraMap k F c) := mul_one _

open T1DescentAssembly in
/-- **The Taylor bound at the first level** (Volume 9, Lemma 3.57.3, part 3 of the handbook). Let `k` be algebraically closed of characteristic `p > 0`, let `V` have dimension 1 and contain `k`, and let the values of `x` be linearly independent over `ℚ`. Let no element of `K₀ = k(x)` be a best approximation of `t₁`, and let `e ≠ 0` have `v(e) ≤ v(t₁ - c)` for each `c ∈ K₀`. Then `t₁` is transcendental over `K₀`, and each nonzero `f` over `K₀` has `v(f^{[i]}(t₁)) v(e)^i < v(f(t₁))` for each `i ≥ 1`. In additive notation, `ν(f^{[i]}(t₁)) + iλ > ν(f(t₁))`, where `λ` is the distance of `t₁` from `K₀`. -/
theorem taylorBound (p : ℕ) [Fact p.Prime] [IsAlgClosed k] [CharP k p]
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) (hx : IsValueIndependent V x)
    (hnb : ∀ a ∈ adjoin k (Set.range x), ∃ a' ∈ adjoin k (Set.range x),
      V.valuation (t₁ - a') < V.valuation (t₁ - a))
    {e : F} (he : e ≠ 0) (hfin : ∀ c ∈ adjoin k (Set.range x), V.valuation e ≤ V.valuation (t₁ - c)) :
    (∀ f : (adjoin k (Set.range x))[X], f ≠ 0 → aeval t₁ f ≠ 0) ∧
      ∀ f : (adjoin k (Set.range x))[X], f ≠ 0 → ∀ i, 1 ≤ i →
        V.valuation (aeval t₁ (hasseDeriv i f)) * V.valuation e ^ i < V.valuation (aeval t₁ f) := by
  classical
  set K₀ := adjoin k (Set.range x) with hK₀
  set Ω := AlgebraicClosure F
  obtain ⟨W, hW⟩ := Singularity.ValuationSubring.exists_comap_eq (L := Ω) V
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y :=
    fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy
  have := mulArchimedean_of_forall_pow_lt W harch
  have hkW : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1 := fun c hc => by
    rw [IsScalarTower.algebraMap_apply k F Ω, ← valuation_eq_one_iff_of_comap_eq hW]
    exact valuation_algebraMap_eq_one V hk hc
  -- the images of `x` in `Ω`
  set y : Fin m → Ω := fun i => algebraMap F Ω (x i) with hy
  have hy0 : ∀ i, y i ≠ 0 := fun i => (_root_.map_ne_zero _).2 (hx.1 i)
  have hind : HasFreeValues W y := by
    intro a ha
    refine hx.2 a ?_
    rw [show laurentMonomial y a = algebraMap F Ω (laurentMonomial x a) from
      (map_laurentMonomial (algebraMap F Ω) x a).symm,
      ← valuation_eq_one_iff_of_comap_eq hW] at ha
    exact ha
  have hinj : Function.Injective (MvPolynomial.aeval (R := k) y) := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    by_contra hf0
    obtain ⟨d, -, -, hd⟩ := exists_valuation_aeval_eq_dominant W hy0 hkW hind hf0
    rw [hf, map_zero, eq_comm, Valuation.zero_iff] at hd
    exact laurentMonomial_ne_zero hy0 _ hd
  have hindy : AlgebraicIndependent k y := algebraicIndependent_iff_injective_aeval.2 hinj
  have hmax := isAlgebraicallyMaximalIn_henselization_of_hasFreeValues p hkW hindy hind
  set B := adjoin k (Set.range y) with hB
  set H := henselization W.valuation B with hH
  have hBmap : K₀.map (IsScalarTower.toAlgHom k F Ω) = B := by
    rw [hK₀, adjoin_map, ← Set.range_comp]
    rfl
  have hmemB : ∀ a : K₀, algebraMap F Ω a ∈ B := fun a => by
    rw [← hBmap]
    exact (IntermediateField.mem_map _).2 ⟨a, a.2, rfl⟩
  have hmemH : ∀ a : K₀, algebraMap F Ω a ∈ H := fun a =>
    (isHenselizationIn_henselization W.valuation B).le (hmemB a)
  have hK₀Ω : ∀ a : K₀, algebraMap K₀ Ω a = algebraMap F Ω a := fun a =>
    IsScalarTower.algebraMap_apply K₀ F Ω a
  set ψ : K₀ →+* H := ((algebraMap F Ω).comp (algebraMap K₀ F)).codRestrict H hmemH with hψ
  have hψΩ : ∀ a, algebraMap H Ω (ψ a) = algebraMap K₀ Ω a := fun a => by
    rw [hK₀Ω]
    rfl
  set eΩ := algebraMap F Ω e
  have heΩ : eΩ ≠ 0 := (_root_.map_ne_zero _).2 he
  have hdense : ∀ b : H, ∃ a : K₀, W.valuation (algebraMap H Ω b - algebraMap K₀ Ω a) <
      W.valuation eΩ := fun b => by
    obtain ⟨c, hc, hlt⟩ := exists_valuation_sub_lt_of_mem_henselization W harch B b.2 heΩ
    rw [← hBmap] at hc
    obtain ⟨a, ha, rfl⟩ := (IntermediateField.mem_map _).1 hc
    exact ⟨⟨a, ha⟩, by rw [hK₀Ω]; exact hlt⟩
  set α := algebraMap F Ω t₁
  have hsub : ∀ a : K₀, α - algebraMap K₀ Ω a = algebraMap F Ω (t₁ - a) := fun a => by
    rw [hK₀Ω, map_sub]
  have hnbΩ : ∀ b : K₀, ∃ a : K₀, W.valuation (α - algebraMap K₀ Ω a) <
      W.valuation (α - algebraMap K₀ Ω b) := fun b => by
    obtain ⟨a, ha, hlt⟩ := hnb b b.2
    refine ⟨⟨a, ha⟩, ?_⟩
    rw [hsub, hsub, ← valuation_lt_iff_of_comap_eq hW]
    exact hlt
  have hfinΩ : ∀ a : K₀, W.valuation eΩ ≤ W.valuation (α - algebraMap K₀ Ω a) := fun a => by
    rw [hsub, ← valuation_le_iff_of_comap_eq hW]
    exact hfin a a.2
  obtain ⟨htr, hbound⟩ := taylor_of_isAlgebraicallyMaximalIn W.valuation ψ hψΩ hmax hdense
    hnbΩ hfinΩ
  have haeval : ∀ f : K₀[X], aeval α f = algebraMap F Ω (aeval t₁ f) := fun f =>
    aeval_algebraMap_apply Ω t₁ f
  have htrF : ∀ f : K₀[X], f ≠ 0 → aeval t₁ f ≠ 0 := fun f hf h => by
    refine htr f hf ?_
    rw [haeval, h, map_zero]
  refine ⟨htrF, fun f hf i hi => ?_⟩
  by_cases hin : i ≤ f.natDegree
  · have h := hbound f hf i (mem_Icc.2 ⟨hi, hin⟩)
    rw [haeval, haeval, show eΩ = algebraMap F Ω e from rfl, ← map_pow, ← map_mul, ← map_pow,
      ← map_mul, ← valuation_lt_iff_of_comap_eq hW] at h
    rw [← map_pow, ← map_mul]
    exact h
  · rw [hasseDeriv_eq_zero_of_lt_natDegree f i (not_le.1 hin), map_zero, map_zero, zero_mul]
    exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (htrF f hf))

end Field

end T4TaylorBound

end Singularity
