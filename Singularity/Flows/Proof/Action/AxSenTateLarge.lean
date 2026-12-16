/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.StabiliseDefs
import Singularity.Flows.Proof.Large.Extension
import Singularity.Monomialization.Chart.GaussInvariants
import Singularity.Valuation.T3ClosurePDegree
import Singularity.Valuation.T3CompletionDegree

/-!
# The theorem of Ax, Sen and Tate in a large field

Let `(P, w)` be a large valued field over `k` of characteristic `p`
(`Singularity.IsLargeValuedField`), `F` an intermediate field of countable transcendence degree
over `k`, and `τ ∈ P`. Assume that every isometric `k`-automorphism of `P` fixing `F` moves `τ` by
at most `r`. This file shows that `τ` is within any `r' > r` of the perfect closure of `F`
(`Singularity.Arc.axSenTateInLargeField`). This is Theorem 5.3.7 in `P`, item F38A of the plan for
Statement F (issue #1434), stated as `Singularity.Arc.AxSenTateInLargeField k p`.

## The argument

Choose `r < s` and a factor `c > 1` with `c s < r'`.

1. Some `α` algebraic over `F` has `|τ - α| < s` (`Singularity.Arc.exists_isAlgebraic_lt`).
   Otherwise take `z` with `r < |z| < s`, which exists since `w` is onto. Then `τ` is
   transcendental over `F`, and `|Q(τ + z)| = |Q(τ)|` for every polynomial `Q` over `F`: split `Q`
   over the algebraically closed field `P`; each root `ρ` is algebraic over `F`, so
   `|τ - ρ| ≥ s > |z|` (`Singularity.Arc.valuation_aeval_add_eq_of_lt`). So `τ ↦ τ + z` is an
   isometric embedding of `F(τ)` over `F` (`Singularity.LargeField.exists_extend_adjoin`), and
   `F(τ)` has countable transcendence degree. It extends to an isometric automorphism fixing `F`
   (`Singularity.LargeField.exists_algEquiv_extends`), which moves `τ` by `|z| > r`.
2. Let `C` be the perfect closure of `F` in `P`, `H` its closure for `w`, and `F₀ = F̃ ∩ H`, where
   `F̃` is the algebraic closure of `F` in `P`. The field `H` is closed under `p`-th roots, so `F₀`
   is perfect. The field `H` is henselian (`Singularity.Arc.isHenselianIn_topologicalClosure`): if
   its valuation is not trivial, since `P` is complete
   (`Singularity.Arc.isSequentiallyComplete_of_isSphericallyComplete`) and `H` is closed
   (`Singularity.T3ClosurePDegree.isHenselianIn_of_isClosed`); if it is trivial, since then every
   nonzero element integral over `H` has absolute value `1`.
3. A conjugate `β` of `α` over `F₀` is a conjugate over `H`
   (`Singularity.T3AxSenTate.isConjRoot_of_isConjRoot`). The embedding of `H(α)` over `H` with
   `α ↦ β` is isometric, since `H` is henselian. Its restriction to `F(α)` extends to an isometric
   automorphism `g` fixing `F` (`Singularity.Arc.exists_algEquiv_of_isConjRoot`), so
   `|β - α| ≤ max (|g(α - τ)|, |g τ - τ|, |τ - α|) < s`. Conjugate elements of `F₀(α)` over `F₀`
   have the same absolute value, again since `H` is henselian.
4. The almost trace (`Singularity.Arc.exists_valuation_sub_le_mul_of_isConjRoot`) gives
   `a ∈ F₀` with `|α - a| ≤ c s < r'`. Since `a ∈ H`, some `d ∈ C` has `|a - d| < r'`, so
   `|τ - d| < r'`, and `d ^ p ^ e ∈ F` for some `e`.

## Main results

* `Singularity.Arc.exists_algEquiv_of_ringHom`: an isometric embedding over `F` of an intermediate
  field of countable transcendence degree extends to an isometric automorphism fixing `F`.
* `Singularity.Arc.exists_isAlgebraic_lt`: step 1.
* `Singularity.Arc.isHenselianIn_topologicalClosure`: the closure of a subfield of a spherically
  complete field is henselian.
* `Singularity.Arc.exists_algEquiv_of_isConjRoot`: step 3.
* `Singularity.Arc.axSenTateInLargeField`: the theorem.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Cardinal Polynomial

universe u

namespace Singularity

namespace Arc

open Hull T3AxSenTate

section Values

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0}

/-- **Shifting by a small element.** Let `P` be algebraically closed, `M` a subfield, and `τ, z ∈ P`
with `|z| < |τ - ρ|` for every `ρ` algebraic over `M`. Then `|Q(τ + z)| = |Q(τ)|` for every
polynomial `Q` over `M`: split `Q` over `P`, and compare the factors `τ + z - ρ` and `τ - ρ`. -/
theorem valuation_aeval_add_eq_of_lt [IsAlgClosed P] {M : Subfield P} {τ z : P}
    (hz : ∀ ρ : P, IsAlgebraic M ρ → w z < w (τ - ρ)) (Q : M[X]) :
    w (aeval (τ + z) Q) = w (aeval τ Q) := by
  classical
  by_cases hQ : Q = 0
  · simp [hQ]
  set Q' : P[X] := Q.map (algebraMap M P) with hQ'
  have hQ'0 : Q' ≠ 0 := Polynomial.map_ne_zero hQ
  have key : ∀ x : P, aeval x Q = Q'.leadingCoeff * (Q'.roots.map fun ρ => x - ρ).prod := by
    intro x
    have hcard : Multiset.card Q'.roots = Q'.natDegree := IsAlgClosed.card_roots_eq_natDegree
    rw [aeval_def, eval₂_eq_eval_map, ← hQ']
    conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C hcard]
    simp [eval_multiset_prod, Multiset.map_map]
  rw [key, key, map_mul, map_mul, map_multiset_prod, map_multiset_prod, Multiset.map_map,
    Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun ρ hρ => ?_
  have hρ' : IsAlgebraic M ρ := ⟨Q, hQ, by
    rw [aeval_def, eval₂_eq_eval_map]
    exact (mem_roots hQ'0).mp hρ⟩
  simp only [Function.comp_apply]
  rw [show τ + z - ρ = (τ - ρ) + z by ring]
  exact w.map_add_eq_of_lt_left (hz ρ hρ')

/-- **Spherical completeness gives sequential completeness.** The balls of radius `1 / (n + 1)`
around the terms of a Cauchy sequence from the index on which its terms are that close have a common
point, and it is a limit of the sequence. -/
theorem isSequentiallyComplete_of_isSphericallyComplete (hw : IsSphericallyComplete w) :
    IsSequentiallyComplete w := by
  intro a ha
  choose N hN using fun n : ℕ => ha ((n : ℝ≥0) + 1)⁻¹ (by positivity)
  obtain ⟨x, hx⟩ := hw.exists_forall (fun n => a (N n)) (fun n => ((n : ℝ≥0) + 1)⁻¹)
    fun i j => by
      rcases le_total (N i) (N j) with h | h
      · exact (hN i (N i) (N j) le_rfl h).le.trans (le_max_left _ _)
      · exact (hN j (N i) (N j) h le_rfl).le.trans (le_max_right _ _)
  refine ⟨x, fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
  have hnε : ((n : ℝ≥0) + 1)⁻¹ < ε := inv_lt_of_inv_lt₀ hε (hn.trans (lt_add_one _))
  refine ⟨N n, fun i hi => ?_⟩
  calc w (a i - x) = w ((a i - a (N n)) + (a (N n) - x)) := by rw [sub_add_sub_cancel]
    _ ≤ max (w (a i - a (N n))) (w (a (N n) - x)) := w.map_add _ _
    _ < ε := max_lt ((hN n i (N n) hi le_rfl).trans hnε) (by
        rw [Valuation.map_sub_swap]
        exact (hx n).trans_lt hnε)

/-- **The almost trace with a factor `c > 1`.** The form of
`Singularity.T3AxSenTate.exists_valuation_sub_le_two_mul` with any factor `c > 1` in place of `2`.
Let `P` be algebraically closed of characteristic `p`, `F` a perfect field with `P` an algebra over
`F`, and `α ∈ P` integral over `F`. Assume that each conjugate `β` of `α` over `F` has
`|β - α| ≤ δ`, and that conjugate elements of `F(α)` over `F` have the same absolute value. Then
some `a ∈ F` has `|α - a| ≤ c δ`. Take `c₁ ∈ F(α)` of trace `1` with `|c₁| ≤ c ^ n`, and its
`p ^ n`-th root `c₀`, so `|c₀| ≤ c`; then `a = Tr (c₀ α)` has `a - α = ∑ σ c₀ (σ α - α)`. -/
theorem exists_valuation_sub_le_mul_of_isConjRoot [IsAlgClosed P] (p : ℕ) [hp : Fact p.Prime]
    [CharP P p] {F : Type*} [Field F] [Algebra F P] [PerfectField F] {α : P}
    (hα : IsIntegral F α) {δ c : ℝ≥0} (hc : 1 < c)
    (hconj : ∀ β : P, IsConjRoot F α β → w (β - α) ≤ δ)
    (hval : ∀ γ ∈ IntermediateField.adjoin F {α}, ∀ β : P, IsConjRoot F γ β → w β = w γ) :
    ∃ a : F, w (α - algebraMap F P a) ≤ c * δ := by
  classical
  set L := IntermediateField.adjoin F {α} with hL
  have : FiniteDimensional F L := IntermediateField.adjoin.finiteDimensional hα
  have : Algebra.IsAlgebraic F L := Algebra.IsAlgebraic.of_finite F L
  have : PerfectField L := Algebra.IsAlgebraic.perfectField F
  have : CharP L p := (algebraMap L P).charP (algebraMap L P).injective p
  have : PerfectRing L p := PerfectField.toPerfectRing p
  obtain ⟨c₁, hc₁⟩ := Algebra.trace_surjective F L 1
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (w (c₁ : P)) hc
  set c₀ : L := (iterateFrobeniusEquiv L p n).symm c₁ with hc₀def
  have hcp : c₀ ^ p ^ n = c₁ := (iterateFrobeniusEquiv_def L p n c₀).symm.trans
    ((iterateFrobeniusEquiv L p n).apply_symm_apply c₁)
  have hc₀ : w (c₀ : P) ≤ c := by
    have hpn : p ^ n ≠ 0 := pow_ne_zero _ hp.out.ne_zero
    refine le_of_pow_le_pow_left₀ hpn zero_le ?_
    rw [← map_pow, ← IntermediateField.coe_pow, hcp]
    exact hn.le.trans (pow_le_pow_right₀ hc.le (Nat.lt_pow_self hp.out.one_lt).le)
  have hsum : ∑ σ : L →ₐ[F] P, σ c₀ = 1 := sum_embeddings_eq_one (p := p) (hcp ▸ hc₁)
  set α' : L := IntermediateField.AdjoinSimple.gen F α with hα'
  have hroot : ∀ (σ : L →ₐ[F] P) (x : L), IsConjRoot F (x : P) (σ x) := by
    intro σ x
    rw [isConjRoot_def, minpoly.algHom_eq σ σ.toRingHom.injective,
      ← minpoly.algHom_eq L.val L.val.toRingHom.injective]
    rfl
  refine ⟨Algebra.trace F L (c₀ * α'), ?_⟩
  have heq : algebraMap F P (Algebra.trace F L (c₀ * α')) - α =
      ∑ σ : L →ₐ[F] P, σ c₀ * (σ α' - α) := by
    rw [trace_eq_sum_embeddings (E := P)]
    simp_rw [mul_sub, Finset.sum_sub_distrib, map_mul, ← Finset.sum_mul, hsum, one_mul]
  rw [Valuation.map_sub_swap, heq]
  refine Valuation.map_sum_le _ fun σ _ => ?_
  have e1 : w (σ c₀) ≤ c := by
    rw [hval (c₀ : P) c₀.2 (σ c₀) (hroot σ c₀)]
    exact hc₀
  have e2 : w (σ α' - α) ≤ δ := hconj (σ α') (hroot σ α')
  rw [map_mul]
  gcongr

/-- **Integral elements over a subfield of small values.** Let `|a| ≤ 1` for each `a` in a subfield
`A` of `P`. Then `|x| ≤ 1` for each `x ∈ P` integral over `A`. If `|x| > 1`, then in a monic equation
`x ^ n + a_{n-1} x ^ {n-1} + ... + a_0 = 0` the term `x ^ n` is larger than each other term, so the
sum is not `0`. -/
theorem valuation_le_one_of_isIntegral_of_forall {A : Subfield P} (hA : ∀ a ∈ A, w a ≤ 1) {x : P}
    (hx : IsIntegral A x) : w x ≤ 1 := by
  obtain ⟨f, hm, hf⟩ := hx
  by_contra! h
  have hn : f.natDegree ≠ 0 := by
    intro hn
    rw [Polynomial.natDegree_eq_zero] at hn
    obtain ⟨c, rfl⟩ := hn
    rw [Monic, leadingCoeff_C] at hm
    simp [hm] at hf
  rw [eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, map_one, one_mul,
    add_eq_zero_iff_eq_neg] at hf
  have hlt : w (∑ i ∈ Finset.range f.natDegree, algebraMap A P (f.coeff i) * x ^ i) <
      w (x ^ f.natDegree) := by
    refine w.map_sum_lt (by simp [hn, (zero_lt_one.trans h).ne']) fun i hi => ?_
    rw [map_mul, map_pow, map_pow]
    exact mul_lt_of_le_one_of_lt (hA _ (f.coeff i).2) (pow_lt_pow_right₀ h (Finset.mem_range.1 hi))
  rw [hf, Valuation.map_neg] at hlt
  exact lt_irrefl _ hlt

end Values

section Henselian

variable {P : Type*} [Field P] [Valued P ℝ≥0]

/-- **A spherically complete field is complete.** With the norm `|x|` of a nontrivial absolute value
(`Singularity.T3CompletionDegree.norm_eq`), a Cauchy sequence for the metric is a Cauchy sequence
for `|·|`, and its limit from `Singularity.Arc.isSequentiallyComplete_of_isSphericallyComplete` is a
limit for the metric. -/
theorem completeSpace_of_isSphericallyComplete [(Valued.v : Valuation P ℝ≥0).IsNontrivial]
    (hsc : IsSphericallyComplete (Valued.v : Valuation P ℝ≥0)) : CompleteSpace P := by
  let := T3CompletionDegree.rankOne (Valued.v : Valuation P ℝ≥0)
  let := Valued.toNormedField P ℝ≥0
  refine Metric.complete_of_cauchySeq_tendsto fun a ha => ?_
  have hc : ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ i j, N ≤ i → N ≤ j → Valued.v (a i - a j) < ε :=
    fun ε hε => by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 ha ε (by exact_mod_cast hε)
      refine ⟨N, fun i j hi hj => ?_⟩
      have h := hN i hi j hj
      rw [dist_eq_norm, T3CompletionDegree.norm_eq] at h
      exact_mod_cast h
  obtain ⟨x, hx⟩ := isSequentiallyComplete_of_isSphericallyComplete hsc a hc
  refine ⟨x, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hx ⟨ε, hε.le⟩ hε
  refine ⟨N, fun i hi => ?_⟩
  rw [dist_eq_norm, T3CompletionDegree.norm_eq]
  exact_mod_cast hN i hi

/-- **A trivially valued subfield is henselian.** If every nonzero element of `H` has absolute value
`1`, so does every nonzero element integral over `H`: it and its inverse have absolute value at most
`1` (`Singularity.Arc.valuation_le_one_of_isIntegral_of_forall`). A conjugate of `0` is `0`. -/
theorem isHenselianIn_of_forall {H : Subfield P}
    (hH : ∀ x ∈ H, Valued.v x ≠ 0 → Valued.v x = 1) : T3AxSenTate.IsHenselianIn H := by
  have hle : ∀ a ∈ H, Valued.v a ≤ 1 := fun a ha => by
    by_cases h0 : Valued.v a = 0
    · rw [h0]
      exact zero_le_one
    · exact (hH a ha h0).le
  have key : ∀ z : P, IsIntegral H z → z ≠ 0 → Valued.v z = 1 := fun z hz h0 => by
    have h1 := valuation_le_one_of_isIntegral_of_forall hle hz
    have h2 := valuation_le_one_of_isIntegral_of_forall hle hz.inv
    rw [map_inv₀] at h2
    exact le_antisymm h1 ((inv_le_one₀ ((Valued.v).pos_iff.2 h0)).1 h2)
  intro x y hx hxy
  by_cases hx0 : x = 0
  · subst hx0
    rw [isConjRoot_zero_iff_eq_zero.mp hxy]
  · have hy0 : y ≠ 0 := fun h => hx0 (isConjRoot_zero_iff_eq_zero'.mp (h ▸ hxy))
    rw [key y (IsConjRoot.isIntegral hx hxy) hy0, key x hx hx0]

/-- **The closure of a subfield is henselian.** Let `P` be spherically complete with a valuation
that is not trivial. If the valuation of the closure `H` of a subfield is not trivial, then `H` is
henselian since `P` is complete
(`Singularity.Arc.completeSpace_of_isSphericallyComplete`) and `H` is closed
(`Singularity.T3ClosurePDegree.isHenselianIn_of_isClosed`). Otherwise
`Singularity.Arc.isHenselianIn_of_forall` applies. -/
theorem isHenselianIn_topologicalClosure [(Valued.v : Valuation P ℝ≥0).IsNontrivial]
    (hsc : IsSphericallyComplete (Valued.v : Valuation P ℝ≥0)) (C : Subfield P) :
    T3AxSenTate.IsHenselianIn C.topologicalClosure := by
  by_cases hv : ∃ x ∈ C.topologicalClosure, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1
  · have : CompleteSpace P := completeSpace_of_isSphericallyComplete hsc
    exact T3ClosurePDegree.isHenselianIn_of_isClosed C.isClosed_topologicalClosure hv
  · push Not at hv
    exact isHenselianIn_of_forall hv

variable [(Valued.v : Valuation P ℝ≥0).IsNontrivial] {p : ℕ} [hp : Fact p.Prime] [CharP P p]

/-- **The closure of a perfect subfield is closed under `p`-th roots.** Let `C` contain a `p`-th
root of each of its elements. If `x` is in the closure of `C` and `y ^ p = x`, then `y` is in the
closure of `C`: if `|x - c| < ε ^ p` and `d ^ p = c` with `d ∈ C`, then `|y - d| ^ p = |x - c|`. -/
theorem mem_topologicalClosure_of_pow_eq {C : Subfield P} (hC : ∀ c ∈ C, ∃ d ∈ C, d ^ p = c)
    {x y : P} (hx : x ∈ C.topologicalClosure) (hy : y ^ p = x) : y ∈ C.topologicalClosure := by
  show y ∈ closure (C : Set P)
  rw [T3PDegreeAtMostM.mem_closure_iff_valuation]
  intro ε hε
  obtain ⟨c, hc, hxc⟩ := T3PDegreeAtMostM.mem_closure_iff_valuation.mp hx (ε ^ p) (pow_pos hε p)
  obtain ⟨d, hd, rfl⟩ := hC c hc
  refine ⟨d, hd, ?_⟩
  have h1 : Valued.v (y - d) ^ p < ε ^ p := by
    rw [← map_pow, sub_pow_char, hy]
    exact hxc
  exact lt_of_pow_lt_pow_left₀ p zero_le h1

end Henselian

section Large

variable {k : Type u} [Field k] {P : Type u} [Field P] [Algebra k P] {w : Valuation P ℝ≥0}

/-- **Isometric embeddings over `F` extend.** Let `F ≤ G` be intermediate fields of `P` over `k`,
where `G` has countable transcendence degree, and `σ : G → P` an isometric embedding fixing `F`.
Then `σ` extends to an isometric `k`-automorphism of `P` fixing `F`
(`Singularity.LargeField.exists_algEquiv_extends`). -/
theorem exists_algEquiv_of_ringHom (hL : IsLargeValuedField k w) (p : ℕ) [Fact p.Prime] [CharP P p] {F G : IntermediateField k P}
    (hFG : F ≤ G) (hG : Algebra.trdeg k G ≤ ℵ₀) (σ : G →+* P) (hσ : ∀ x, w (σ x) = w x)
    (hσF : ∀ x : F, σ (IntermediateField.inclusion hFG x) = x) :
    ∃ g : P ≃ₐ[k] P, IsIsometryFixing w (F : Set P) g ∧ ∀ x : G, g x = σ x := by
  let σ' : G →ₐ[k] P := { σ with commutes' := fun c => hσF (algebraMap k F c) }
  obtain ⟨g, hg, hgσ⟩ := LargeField.exists_algEquiv_extends hL p hG σ' hσ
  exact ⟨g, ⟨hg, fun x hx => (hgσ ⟨x, hFG hx⟩).trans (hσF ⟨x, hx⟩)⟩, hgσ⟩

/-- **Step 1: an algebraic element near `τ`.** Let every isometric `k`-automorphism of `P` fixing
`F` move `τ` by at most `r`, and let `r < s`. Then some `α` algebraic over `F` has `|τ - α| < s`.
Otherwise `τ` is transcendental over `F`, and for `z` with `r < |z| < s` the map `τ ↦ τ + z` is an
isometric embedding of `F(τ)` over `F`; it extends to an automorphism that moves `τ` by `|z|`. -/
theorem exists_isAlgebraic_lt (hL : IsLargeValuedField k w) (p : ℕ) [Fact p.Prime] [CharP P p] {F : IntermediateField k P}
    (hF : Algebra.trdeg k F ≤ ℵ₀) {τ : P} {r : ℝ≥0}
    (hτ : ∀ h : P ≃ₐ[k] P, IsIsometryFixing w (F : Set P) h → w (h τ - τ) ≤ r) {s : ℝ≥0}
    (hrs : r < s) : ∃ α : P, IsAlgebraic F α ∧ w (τ - α) < s := by
  classical
  have := hL.isAlgClosed
  by_contra hne
  push Not at hne
  obtain ⟨d, hrd, hds⟩ := exists_between hrs
  obtain ⟨z, hz⟩ := hL.surjective d
  set M : Subfield P := F.toSubfield with hM
  have hτM : Transcendental M τ := fun h => by
    have h1 := hne τ h
    rw [sub_self, map_zero] at h1
    exact absurd h1 (not_le.mpr (lt_of_le_of_lt zero_le hrs))
  have hzlt : ∀ ρ : P, IsAlgebraic M ρ → w z < w (τ - ρ) := fun ρ hρ => by
    rw [hz]
    exact hds.trans_le (hne ρ hρ)
  have hind : AlgebraicIndependent M fun _ : Unit => τ :=
    algebraicIndependent_unique_type_iff.mpr hτM
  have ha' : ∀ Q : MvPolynomial Unit M, w (Q.eval₂ (algebraMap M P) fun _ => τ + z) =
      w (MvPolynomial.aeval (fun _ : Unit => τ) Q) := by
    intro Q
    have e : ∀ x : P, MvPolynomial.aeval (fun _ : Unit => x) Q =
        Polynomial.aeval x (MvPolynomial.uniqueAlgEquiv M Unit Q) := fun x =>
      DFunLike.congr_fun (MvPolynomial.algHom_ext (f := MvPolynomial.aeval fun _ : Unit => x)
        (g := (Polynomial.aeval x).comp (MvPolynomial.uniqueAlgEquiv M Unit).toAlgHom)
        fun i => by simp) Q
    rw [show Q.eval₂ (algebraMap M P) (fun _ => τ + z) =
      MvPolynomial.aeval (fun _ : Unit => τ + z) Q from rfl, e, e]
    exact valuation_aeval_add_eq_of_lt hzlt _
  obtain ⟨τ', hτ', hτM', hτa⟩ := LargeField.exists_extend_adjoin (algebraMap M P) hind ha'
  have hkA : ∀ c : k, algebraMap k P c ∈
      (IntermediateField.adjoin M (Set.range fun _ : Unit => τ)).toSubfield := fun c =>
    (IntermediateField.adjoin M _).algebraMap_mem ⟨_, F.algebraMap_mem c⟩
  let G : IntermediateField k P :=
    (IntermediateField.adjoin M (Set.range fun _ : Unit => τ)).toSubfield.toIntermediateField hkA
  have hFG : F ≤ G := fun x hx => (IntermediateField.adjoin M _).algebraMap_mem ⟨x, hx⟩
  have hτG : τ ∈ G := IntermediateField.subset_adjoin M _ ⟨(), rfl⟩
  have hGF : ∀ y ∈ G, y ∈ IntermediateField.adjoin F {τ} := by
    intro y hy
    have hle : (IntermediateField.adjoin M (Set.range fun _ : Unit => τ)).toSubfield ≤
        (IntermediateField.adjoin F {τ}).toSubfield := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro x (⟨m, rfl⟩ | ⟨u, rfl⟩)
      · exact (IntermediateField.adjoin F {τ}).algebraMap_mem ⟨m, m.2⟩
      · exact IntermediateField.mem_adjoin_simple_self F τ
    exact hle hy
  have hτF : Transcendental F τ := hτM
  have hGtr : Algebra.trdeg k G ≤ ℵ₀ := by
    rw [Monomialization.trdeg_eq_add_one_of_transcendental hFG hτG hτF hGF]
    exact add_le_aleph0.mpr ⟨hF, one_le_aleph0⟩
  obtain ⟨g, hg, hgG⟩ := exists_algEquiv_of_ringHom (p := p) hL hFG hGtr τ' hτ'
    fun x => hτM' ⟨x, x.2⟩
  have h1 := hτ g hg
  have h2 : g τ = τ + z := (hgG ⟨τ, hτG⟩).trans (hτa ())
  rw [h2, add_sub_cancel_left, hz] at h1
  exact absurd h1 (not_le.mpr hrd)

/-- **Step 3: conjugates over a henselian field come from automorphisms.** Let `H ⊇ F` be a
subfield of `P` such that conjugate elements over `H` have the same absolute value, and let `α` be
algebraic over `F` with a conjugate `β` over `H`. The embedding of `H(α)` over `H` with `α ↦ β`
is isometric, and its restriction to `F(α)` extends to an isometric automorphism fixing `F`. -/
theorem exists_algEquiv_of_isConjRoot (hL : IsLargeValuedField k w) (p : ℕ) [Fact p.Prime]
    [CharP P p] {F : IntermediateField k P}
    (hF : Algebra.trdeg k F ≤ ℵ₀) {H : Subfield P} (hFH : F.toSubfield ≤ H)
    (hH : ∀ x y : P, IsIntegral H x → IsConjRoot H x y → w y = w x) {α β : P}
    (hα : IsAlgebraic F α) (hαβ : IsConjRoot H α β) :
    ∃ g : P ≃ₐ[k] P, IsIsometryFixing w (F : Set P) g ∧ g α = β := by
  classical
  have hαK : IsIntegral F.toSubfield α := hα.isIntegral
  have hαH : IsIntegral H α := isIntegral_of_le hFH hαK
  set L := IntermediateField.adjoin H {α} with hL'
  have : FiniteDimensional H L := IntermediateField.adjoin.finiteDimensional hαH
  have hβr : β ∈ (minpoly H α).aroots P := mem_aroots.mpr ⟨minpoly.ne_zero hαH, hαβ.aeval_eq_zero⟩
  set φ := (IntermediateField.algHomAdjoinIntegralEquiv H hαH).symm ⟨β, hβr⟩ with hφdef
  have hφα : φ (IntermediateField.AdjoinSimple.gen H α) = β :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen H hαH _
  have hφ : ∀ x : L, w (φ x) = w x := fun x => by
    have hxi : IsIntegral H (x : P) := (IsIntegral.of_finite H x).map L.val
    refine hH _ _ hxi ?_
    rw [isConjRoot_def, minpoly.algHom_eq φ φ.toRingHom.injective,
      ← minpoly.algHom_eq L.val L.val.toRingHom.injective]
    rfl
  set G := IntermediateField.adjoin k ((F : Set P) ∪ {α}) with hG
  have hFG : F ≤ G := fun x hx => IntermediateField.subset_adjoin k _ (Or.inl hx)
  have hαG : α ∈ G := IntermediateField.subset_adjoin k _ (Or.inr rfl)
  have hGalg : ∀ y ∈ G, IsAlgebraic F y := fun y hy =>
    Monomialization.isAlgebraic_of_mem_adjoin (fun t ht => by
      rcases ht with ht | ht
      · exact isAlgebraic_algebraMap (R := F) (⟨t, ht⟩ : F)
      · rw [Set.mem_singleton_iff.mp ht]
        exact hα) hy
  have hGtr : Algebra.trdeg k G ≤ ℵ₀ := by
    rw [Monomialization.trdeg_eq_of_isAlgebraic hFG hGalg]
    exact hF
  have hGL : G.toSubfield ≤ L.toSubfield := by
    rw [hG, IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro x (⟨c, rfl⟩ | hx | hx)
    · exact L.algebraMap_mem ⟨_, hFH (F.algebraMap_mem c)⟩
    · exact L.algebraMap_mem ⟨x, hFH hx⟩
    · rw [Set.mem_singleton_iff.mp hx]
      exact IntermediateField.mem_adjoin_simple_self H α
  let σ : G →+* P := (φ : L →+* P).comp (Subfield.inclusion hGL)
  obtain ⟨g, hg, hgσ⟩ := exists_algEquiv_of_ringHom (p := p) hL hFG hGtr σ (fun x => hφ _)
    fun x => φ.commutes ⟨(x : P), hFH x.2⟩
  exact ⟨g, hg, (hgσ ⟨α, hαG⟩).trans hφα⟩

end Large

variable (k : Type u) [Field k] (p : ℕ) [hp : Fact p.Prime]

/-- **Theorem 5.3.7 in a large field** (item F38A of the plan for Statement F). Let `(P, w)` be a
large valued field over `k` of characteristic `p`, `F` an intermediate field of countable
transcendence degree, and `τ ∈ P` such that every isometric `k`-automorphism of `P` fixing `F`
moves `τ` by at most `r`. Then for every `r' > r` some `α` with `α ^ p ^ e ∈ F` has
`|τ - α| < r'`. -/
theorem axSenTateInLargeField : AxSenTateInLargeField k p := by
  intro P _ _ _ w hL F hF τ r hτ r' hrr'
  classical
  have := hL.isAlgClosed
  obtain ⟨s, hrs, hsr'⟩ := exists_between hrr'
  obtain ⟨t, hst, htr'⟩ := exists_between hsr'
  have hs0 : 0 < s := lt_of_le_of_lt zero_le hrs
  -- Step 1.
  obtain ⟨α, hαF, hτα⟩ := exists_isAlgebraic_lt (p := p) hL hF hτ hrs
  let : Valued P ℝ≥0 := Valued.mk' w
  have : (Valued.v : Valuation P ℝ≥0).IsNontrivial := hL.isNontrivial
  -- Step 2.
  set K : Subfield P := F.toSubfield with hK
  set C : Subfield P := (perfectClosure K P).toSubfield with hC
  set H : Subfield P := C.topologicalClosure with hHdef
  set F₀ : Subfield P := algClosure K ⊓ H with hF₀
  have hH : T3AxSenTate.IsHenselianIn H := isHenselianIn_topologicalClosure hL.isSphericallyComplete C
  have hKC : K ≤ C := fun x hx => (perfectClosure K P).algebraMap_mem ⟨x, hx⟩
  have hKH : K ≤ H := hKC.trans C.le_topologicalClosure
  have hCroot : ∀ c ∈ C, ∃ d ∈ C, d ^ p = c := by
    intro c hc
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c hp.out.pos
    refine ⟨d, ?_, hd⟩
    obtain ⟨n, hn⟩ := (mem_perfectClosure_iff_pow_mem p).mp hc
    refine (mem_perfectClosure_iff_pow_mem p).mpr ⟨n + 1, ?_⟩
    rw [pow_succ', pow_mul, hd]
    exact hn
  have hαK : α ∈ algClosure K := hαF.isIntegral
  have : CharP F₀ p := (algebraMap F₀ P).charP (algebraMap F₀ P).injective p
  have : PerfectRing F₀ p := PerfectRing.ofSurjective _ _ fun x => by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : P) hp.out.pos
    have hyH : y ∈ H := mem_topologicalClosure_of_pow_eq hCroot (Subfield.mem_inf.mp x.2).2 hy
    have hyK : y ∈ algClosure K := by
      have h0 : IsIntegral K (y ^ p) := hy ▸ (Subfield.mem_inf.mp x.2).1
      exact isAlgebraic_iff_isIntegral.mp
        (IsAlgebraic.of_pow hp.out.pos (isAlgebraic_iff_isIntegral.mpr h0))
    exact ⟨⟨y, Subfield.mem_inf.mpr ⟨hyK, hyH⟩⟩, Subtype.ext (by simp [frobenius_def, hy])⟩
  have : PerfectField F₀ := PerfectRing.toPerfectField F₀ p
  have hMF : ∀ x ∈ algClosure K ⊓ H, x ∈ (algebraMap F₀ P).range := fun x hx => ⟨⟨x, hx⟩, rfl⟩
  have hαF₀ : IsIntegral F₀ α :=
    IsIntegral.map_of_comp_eq (Subfield.inclusion (le_inf (fun x hx =>
      (isIntegral_algebraMap : IsIntegral K (algebraMap K P ⟨x, hx⟩))) hKH : K ≤ F₀))
      (RingHom.id P) (RingHom.ext fun _ => rfl) hαK
  -- Step 3.
  have hconj : ∀ β : P, IsConjRoot F₀ α β → w (β - α) ≤ s := by
    intro β hβ
    have h1 : IsConjRoot H α β := isConjRoot_of_isConjRoot hKH hMF hαK hβ
    obtain ⟨g, hg, hgα⟩ := exists_algEquiv_of_isConjRoot (p := p) hL hF hKH (fun x y => hH x y)
      hαF h1
    have h2 := hτ g hg
    have h3 : w (g α - g τ) = w (τ - α) := by
      rw [← map_sub, hg.1, Valuation.map_sub_swap]
    calc w (β - α) = w ((g α - g τ) + (g τ - τ) + (τ - α)) := by rw [hgα]; ring_nf
      _ ≤ max (max (w (g α - g τ)) (w (g τ - τ))) (w (τ - α)) :=
          (w.map_add _ _).trans (max_le_max (w.map_add _ _) le_rfl)
      _ ≤ s := max_le (max_le (h3.trans_lt hτα).le (h2.trans hrs.le)) hτα.le
  have hval : ∀ γ ∈ IntermediateField.adjoin F₀ {α}, ∀ β : P, IsConjRoot F₀ γ β → w β = w γ := by
    intro γ hγ β hβ
    have hγK : γ ∈ algClosure K := by
      have hle : (IntermediateField.adjoin F₀ {α}).toSubfield ≤ algClosure K := by
        rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
        rintro x (⟨a, rfl⟩ | hx)
        · exact (Subfield.mem_inf.mp a.2).1
        · rw [Set.mem_singleton_iff.mp hx]
          exact hαK
      exact hle hγ
    exact hH _ _ (isIntegral_of_le hKH hγK) (isConjRoot_of_isConjRoot hKH hMF hγK hβ)
  -- Step 4.
  have hc : 1 < t / s := (one_lt_div hs0).mpr hst
  obtain ⟨a, ha⟩ := exists_valuation_sub_le_mul_of_isConjRoot p hαF₀ hc hconj hval
  rw [div_mul_cancel₀ t hs0.ne'] at ha
  obtain ⟨d, hdC, had⟩ := T3PDegreeAtMostM.mem_closure_iff_valuation.mp
    (Subfield.mem_inf.mp a.2).2 r' (lt_of_le_of_lt zero_le hrr')
  obtain ⟨e, y, hy⟩ := (mem_perfectClosure_iff_pow_mem p).mp hdC
  refine ⟨d, e, ?_, ?_⟩
  · rw [← hy]
    exact y.2
  · have had' : w ((a : P) - d) < r' := had
    calc w (τ - d) = w ((τ - α) + ((α - a) + ((a : P) - d))) := by ring_nf
      _ ≤ max (w (τ - α)) (max (w (α - a)) (w ((a : P) - d))) :=
          (w.map_add _ _).trans (max_le_max le_rfl (w.map_add _ _))
      _ < r' := max_lt (hτα.trans hsr') (max_lt (ha.trans_lt htr') had')

end Arc

end Singularity
