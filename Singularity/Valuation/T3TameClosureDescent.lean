/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3OrthogonalPerturb
import Singularity.Valuation.T3CompletedFiniteDescent
import Singularity.Valuation.T3MoveCoordinate
import Singularity.Valuation.T3TameBaseChange
import Singularity.Valuation.T3ClosurePDegree

/-!
# The descent from the tame closure

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box K3 of the proof tree, chain B, module 8 of the route C plan. It proves the parts of Theorem B of the route C report (Section 4 of the report, Lemmas 4.1 to 4.4) that do not need the tame descent of box K2. The handbook text is Volume 9, Section 7.13, Definition 7.13.30, Lemmas 7.13.31 to 7.13.34 and Theorem 7.13.35.

The fields are subfields of one algebraically closed complete valued field `Ω` of characteristic `p` with values in `ℝ≥0`. A base `k` is a closed subfield with a valuation that is not trivial on `k` and with an algebraically closed residue field (`ResidueAlgClosed`). For subfields `H ≤ H'` of `Ω`, the degree `[H' : H]` is `Module.finrank H (Subfield.extendScalars h)`.

## Main definitions

* `Singularity.T3TameClosureDescent.IsKummerField`: Definition 7.13.30, part 1. A Kummer field over `k` is `k(α₁, ..., αᵣ)` with `αᵢ ^ N ∈ k`, `αᵢ ≠ 0` and `N` prime to `p`.
* `Singularity.T3TameClosureDescent.tameClosure`: Definition 7.13.30, part 2. The tame closure `k_t` is the union of the Kummer fields. Its closure is `k_m`, and the closure of `K k_t` is `K_m`.
* `Singularity.T3TameClosureDescent.proj`: Lemma 7.13.34, part 2. The projection `π(x) = [H' : H]⁻¹ Tr(x)` from `H'` to `H`. In place of the average over the Galois group of the handbook, this file uses the trace. The two maps are equal when `H' | H` is Galois, and the proofs below use only the trace.

## Main results

* `Singularity.T3TameClosureDescent.IsKummerField.sup`: Lemma 7.13.31, part 3. If `M` and `M'` are Kummer fields, then `M ⊔ M'` is a Kummer field.
* `Singularity.T3TameClosureDescent.natDegree_minpoly_dvd` and `relfinrank_closure_dvd`: Lemma 7.13.31, parts 2 and 4, the degrees. If `H` contains the `N`-th roots of unity, then the degree of `α` with `α ^ N ∈ H` divides `N`, and `[H(S) : H]` divides `N ^ |S|`.
* `Singularity.T3TameClosureDescent.finiteDimensional_of_isKummerField`: Lemma 7.13.31, part 4, and Lemma 7.13.34, part 1, the degree. For a Kummer field `M` over a base `k ≤ H`, the field `H ⊔ M` has a finite degree over `H`, and this degree is prime to `p`. The roots of unity come from Lemma 7.13.31, part 1, which is `T3TameBaseChange.roots_mem_of_isClosed`.
* `Singularity.T3TameClosureDescent.isClosed_sup`: Lemma 7.13.33, part 1, the first claim. `K_M = K ⊔ M` is closed.
* `Singularity.T3TameClosureDescent.exists_pow_eq_tameClosure` and `exists_pow_eq_closure`: Lemma 7.13.32, part 1, the perfectness. If `k` is perfect, then `k_t` and `k_m` are perfect.
* `Singularity.T3TameClosureDescent.isLimit_of_isAlgebraic_closure`: Lemma 7.13.32, part 2. An element that is algebraic over `k_m` is a limit of elements that are algebraic over `k`.
* `Singularity.T3TameClosureDescent.isSplitOver_closure`: Lemma 7.13.33, part 4. `K_m` is `k_m`-split.
* `Singularity.T3TameClosureDescent.proj_eq_self`, `valuation_proj_le`, `proj_mem_of_isAlgebraic` and `proj_mem_closure_insert`: Lemma 7.13.34, parts 2 and 3. The projection keeps `H`, it does not decrease the values (`v (π x) ≤ v x` in the multiplicative form), and it maps `N M'` into `N`.
* `Singularity.T3TameClosureDescent.exists_kummer_generator_of_generator`: Theorem 7.13.35, Steps 2 and 3. A generator `T` of `K_m` over `k_m` gives a Kummer field `M` and `Y ∈ K ⊔ M` such that `K ⊔ M` is the closure of `M(Y)`.
* `Singularity.T3TameClosureDescent.exists_kummer_generator`: Theorem 7.13.35, Steps 1 to 3 (Theorem B of the route C report, without the last descent). Theorem A over `k_m` is a hypothesis.
* `Singularity.T3TameClosureDescent.exists_generator`: Theorem 7.13.35, with Step 4 (Theorem 7.4.41, box K2) as a hypothesis.

## The proof

The Kummer fields form a directed family (`IsKummerField.sup`), so `k_t` is a subfield, and each element of `K ⊔ k_t` lies in some `K ⊔ M` (`exists_mem_sup`). The degree of `α` with `α ^ N ∈ H` divides `N`: the conjugates of `α` are `ζ α` with `ζ ^ N = 1`, so `α ^ d ∈ H` for the degree `d`, and the Bezout relation for `d` and `N` gives `α ^ gcd(d, N) ∈ H`.

For Lemma 7.13.34, the trace of `x ∈ H'` over `H` is a multiple of the sum of the conjugates of `x` over `H`. The field `H` is closed, so it is henselian (`T3ClosurePDegree.isHenselianIn_of_isClosed`), and each conjugate has the value of `x`. The degrees are prime to `p`, so they have the value `1`. If `x` is algebraic over `k`, then so are its conjugates and its trace, and the hypothesis that `M` is algebraically closed in `K ⊔ M` puts the trace in `M`. The field `N M'` is spanned over `N` by `M'`, and the projection is `H`-linear, so it maps `N M'` into `N`.

For Theorem B, let `T` be a generator of `K_m` over `k_m` with `ρ ≤ v (T - c)` for each `c` algebraic over `k`. By Lemma 7.13.32, part 2, the same bound holds for each `c` algebraic over `k_m`. An element `Y ∈ K ⊔ M` with `v (Y - T) < ρ` is again a generator of `K_m` (Lemma 7.4.16, `T3MoveCoordinate.closure_adjoin_eq`). So each `θ ∈ K ⊔ M` is a limit of elements `y ∈ M'(Y)` for Kummer fields `M' ⊇ M`. Then `π(y) ∈ M(Y)` and `v (θ - π y) ≤ v (θ - y)`, so `θ` lies in the closure of `M(Y)`.

## The scope

* The file does not prove Lemma 7.13.31, part 2, that `M | k` is Galois with an abelian group, and it does not use the Galois group. The trace takes the place of the average over the group in Lemma 7.13.34.
* `M` is algebraically closed in `K ⊔ M` (Lemma 7.13.33, part 1, which uses Lemma 7.4.39 of box K2) is the hypothesis `hreg`.
* The tame-closed property of `k_m` (Lemma 7.13.32, part 1, the first claim) and the type 4 property of `K_m` over `k_m` (Lemma 7.13.33, part 3) are the hypotheses `htame` and `htype` of `exists_kummer_generator`.
* Theorem A (Theorem 7.13.29) over `k_m` is the hypothesis `hA` of `exists_kummer_generator`. It has the shape of `exists_generator_of_isSplitOver` of the route C plan (module 6, box K3, chain A), with the perfectness of `k'` in the form `∀ a ∈ k', ∃ b ∈ k', b ^ p = a`.
* Step 4 of Theorem 7.13.35, the tame descent from `M` to `k` (Theorem 7.4.41, box K2), is the hypothesis `hdesc` of `exists_generator`.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The route C report, Part 3, Section 4: Lemmas 4.1 to 4.4 and Theorem B.
* [Tem13] M. Temkin, Inseparable local uniformization, J. Algebra 373 (2013), arXiv:0804.1554, Section 3.2, Step 1 of the proof of Theorem 3.2.3.
* The handbook, Volume 9, Section 7.13: Definition 7.13.30, Lemmas 7.13.31 to 7.13.34 and Theorem 7.13.35. Section 7.4: Lemma 7.4.16, Lemma 7.4.39 and Theorem 7.4.41.
-/

open scoped NNReal Polynomial Topology

open Polynomial IntermediateField Module

namespace Singularity

namespace T3TameClosureDescent

open T3QuotedInputs T3PDegreeAtMostM T3OrthogonalPerturb

/-! ### Kummer fields and the tame closure -/

section Kummer

variable {Ω : Type*} [Field Ω]

/-- **A Kummer field** (Definition 7.13.30, part 1). The field `M` is `k(S)` for a finite set `S` of nonzero elements with `α ^ N ∈ k` for each `α ∈ S`, where `N ≥ 1` is prime to `p`. -/
def IsKummerField (p : ℕ) (k M : Subfield Ω) : Prop :=
  ∃ (N : ℕ) (S : Finset Ω), 0 < N ∧ Nat.Coprime p N ∧ (∀ α ∈ S, α ≠ 0 ∧ α ^ N ∈ k) ∧
    M = Subfield.closure ((k : Set Ω) ∪ (S : Set Ω))

/-- The field `k` is a Kummer field over `k`. -/
theorem isKummerField_self (p : ℕ) (k : Subfield Ω) : IsKummerField p k k :=
  ⟨1, ∅, one_pos, Nat.coprime_one_right p, by simp, by simp⟩

/-- A Kummer field over `k` contains `k`. -/
theorem IsKummerField.le {p : ℕ} {k M : Subfield Ω} (h : IsKummerField p k M) : k ≤ M := by
  obtain ⟨N, S, -, -, -, rfl⟩ := h
  exact fun x hx => Subfield.subset_closure (Or.inl hx)

/-- **Two Kummer fields lie in a third one** (Lemma 7.13.31, part 3). If `M` and `M'` are Kummer fields over `k`, then `M ⊔ M'` is a Kummer field over `k`, with the exponent `N N'`. -/
theorem IsKummerField.sup {p : ℕ} {k M M' : Subfield Ω} (h : IsKummerField p k M)
    (h' : IsKummerField p k M') : IsKummerField p k (M ⊔ M') := by
  classical
  obtain ⟨N, S, hN, hpN, hS, rfl⟩ := h
  obtain ⟨N', S', hN', hpN', hS', rfl⟩ := h'
  refine ⟨N * N', S ∪ S', Nat.mul_pos hN hN', Nat.Coprime.mul_right hpN hpN', ?_, ?_⟩
  · intro α hα
    rcases Finset.mem_union.1 hα with hα | hα
    · refine ⟨(hS α hα).1, ?_⟩
      rw [pow_mul]
      exact pow_mem (hS α hα).2 _
    · refine ⟨(hS' α hα).1, ?_⟩
      rw [mul_comm, pow_mul]
      exact pow_mem (hS' α hα).2 _
  · rw [← Subfield.closure_union, Finset.coe_union]
    congr 1
    ext x
    simp only [Set.mem_union]
    tauto

/-- The element `α` is a root of `X ^ N - α ^ N`. -/
theorem aeval_X_pow_sub_C_self {F : Subfield Ω} {α : Ω} {N : ℕ} (h : α ^ N ∈ F) :
    aeval α (X ^ N - C (⟨α ^ N, h⟩ : F)) = 0 := by
  rw [map_sub, map_pow, aeval_X, aeval_C]
  exact sub_self _

/-- An element with a power in `F` is integral over `F`. -/
theorem isIntegral_of_pow_mem {F : Subfield Ω} {α : Ω} {N : ℕ} (hN : 0 < N) (h : α ^ N ∈ F) :
    IsIntegral F α :=
  IsIntegral.of_pow hN (isIntegral_algebraMap (R := F) (A := Ω) (x := ⟨α ^ N, h⟩))

/-- Each element of a Kummer field over `k` is algebraic over `k`. -/
theorem IsKummerField.isAlgebraic {p : ℕ} {k M : Subfield Ω} (h : IsKummerField p k M) {x : Ω}
    (hx : x ∈ M) : IsAlgebraic k x := by
  obtain ⟨N, S, hN, -, hS, rfl⟩ := h
  have hle : Subfield.closure ((k : Set Ω) ∪ (S : Set Ω)) ≤ (algebraicClosure k Ω).toSubfield := by
    rw [Subfield.closure_le]
    rintro y (hy | hy)
    · exact (algebraicClosure k Ω).algebraMap_mem ⟨y, hy⟩
    · exact mem_algebraicClosure_iff.2 (isIntegral_of_pow_mem hN (hS y hy).2).isAlgebraic
  exact mem_algebraicClosure_iff.1 (hle hx)

/-- **The tame closure** (Definition 7.13.30, part 2). The union `k_t` of the Kummer fields over `k`. -/
noncomputable def tameClosure (p : ℕ) (k : Subfield Ω) : Subfield Ω :=
  ⨆ M : {M : Subfield Ω // IsKummerField p k M}, M.1

/-- An element of `k_t` lies in a Kummer field (Lemma 7.13.31, part 3: `k_t` is the union of the Kummer fields). -/
theorem mem_tameClosure_iff {p : ℕ} {k : Subfield Ω} {x : Ω} :
    x ∈ tameClosure p k ↔ ∃ M, IsKummerField p k M ∧ x ∈ M := by
  have : Nonempty {M : Subfield Ω // IsKummerField p k M} := ⟨⟨k, isKummerField_self p k⟩⟩
  have hdir : Directed (· ≤ ·) (fun M : {M : Subfield Ω // IsKummerField p k M} => M.1) :=
    fun M M' => ⟨⟨M.1 ⊔ M'.1, M.2.sup M'.2⟩, le_sup_left, le_sup_right⟩
  rw [tameClosure, Subfield.mem_iSup_of_directed hdir]
  exact ⟨fun ⟨M, hM⟩ => ⟨M.1, M.2, hM⟩, fun ⟨M, hM, hx⟩ => ⟨⟨M, hM⟩, hx⟩⟩

/-- A Kummer field lies in the tame closure. -/
theorem le_tameClosure_of_isKummerField {p : ℕ} {k M : Subfield Ω} (h : IsKummerField p k M) :
    M ≤ tameClosure p k := fun _ hx => mem_tameClosure_iff.2 ⟨M, h, hx⟩

/-- **The field `K k_t` is the union of the fields `K_M`** (Lemma 7.13.33, part 2). Each element of `K ⊔ k_t` lies in `K ⊔ M` for a Kummer field `M`. -/
theorem exists_mem_sup {p : ℕ} {k K : Subfield Ω} {x : Ω} (hx : x ∈ K ⊔ tameClosure p k) :
    ∃ M, IsKummerField p k M ∧ x ∈ K ⊔ M := by
  have : Nonempty {M : Subfield Ω // IsKummerField p k M} := ⟨⟨k, isKummerField_self p k⟩⟩
  have hdir : Directed (· ≤ ·)
      (fun M : {M : Subfield Ω // IsKummerField p k M} => K ⊔ M.1) := fun M M' =>
    ⟨⟨M.1 ⊔ M'.1, M.2.sup M'.2⟩, sup_le_sup_left le_sup_left _, sup_le_sup_left le_sup_right _⟩
  have hle : K ⊔ tameClosure p k ≤
      ⨆ M : {M : Subfield Ω // IsKummerField p k M}, K ⊔ M.1 := by
    refine sup_le (le_iSup_of_le ⟨k, isKummerField_self p k⟩ le_sup_left) ?_
    rw [tameClosure]
    exact iSup_le fun M => le_iSup_of_le M le_sup_right
  obtain ⟨M, hM⟩ := (Subfield.mem_iSup_of_directed hdir).1 (hle hx)
  exact ⟨M.1, M.2, hM⟩

/-- Each element of `k_t(Y)` lies in `M(Y)` for a Kummer field `M` (Step 3 of the proof of Theorem 7.13.35). -/
theorem exists_mem_closure_insert {p : ℕ} {k : Subfield Ω} {Y x : Ω}
    (hx : x ∈ Subfield.closure (insert Y (tameClosure p k : Set Ω))) :
    ∃ M, IsKummerField p k M ∧ x ∈ Subfield.closure (insert Y (M : Set Ω)) := by
  have : Nonempty {M : Subfield Ω // IsKummerField p k M} := ⟨⟨k, isKummerField_self p k⟩⟩
  have hdir : Directed (· ≤ ·) (fun M : {M : Subfield Ω // IsKummerField p k M} =>
      Subfield.closure (insert Y (M.1 : Set Ω))) := fun M M' =>
    ⟨⟨M.1 ⊔ M'.1, M.2.sup M'.2⟩,
      Subfield.closure_mono (Set.insert_subset_insert (SetLike.coe_subset_coe.2 le_sup_left)),
      Subfield.closure_mono (Set.insert_subset_insert (SetLike.coe_subset_coe.2 le_sup_right))⟩
  have hle : Subfield.closure (insert Y (tameClosure p k : Set Ω)) ≤
      ⨆ M : {M : Subfield Ω // IsKummerField p k M}, Subfield.closure (insert Y (M.1 : Set Ω)) := by
    rw [Subfield.closure_le]
    intro z hz
    rcases hz with hz | hz
    · rw [hz]
      exact (le_iSup (fun M : {M : Subfield Ω // IsKummerField p k M} =>
        Subfield.closure (insert Y (M.1 : Set Ω))) ⟨k, isKummerField_self p k⟩)
          (Subfield.subset_closure (Set.mem_insert _ _))
    · obtain ⟨M, hM, hzM⟩ := mem_tameClosure_iff.1 hz
      exact (le_iSup (fun M : {M : Subfield Ω // IsKummerField p k M} =>
        Subfield.closure (insert Y (M.1 : Set Ω))) ⟨M, hM⟩)
          (Subfield.subset_closure (Set.mem_insert_of_mem _ hzM))
  obtain ⟨M, hM⟩ := (Subfield.mem_iSup_of_directed hdir).1 (hle hx)
  exact ⟨M.1, M.2, hM⟩

/-- `K ⊔ k(S) = K(S)` when `k ≤ K`. -/
theorem sup_closure_eq {k K : Subfield Ω} (hkK : k ≤ K) (S : Set Ω) :
    K ⊔ Subfield.closure ((k : Set Ω) ∪ S) = Subfield.closure ((K : Set Ω) ∪ S) := by
  rw [Subfield.closure_union, Subfield.closure_union, Subfield.closure_eq, Subfield.closure_eq,
    ← sup_assoc, sup_eq_left.2 hkK]

end Kummer

/-! ### The degrees of Kummer extensions -/

section Degree

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω]

omit [Valued Ω ℝ≥0] in
/-- **The degree of a radical divides the exponent** (Lemma 7.13.31, part 2). If `F` contains the `N`-th roots of unity, `α ≠ 0` and `α ^ N ∈ F`, then the degree of `α` over `F` divides `N`. -/
theorem natDegree_minpoly_dvd {F : Subfield Ω} {N : ℕ} (hN : 0 < N)
    (hμ : ∀ η : Ω, η ^ N = 1 → η ∈ F) {α : Ω} (hα : α ≠ 0) (hαN : α ^ N ∈ F) :
    (minpoly F α).natDegree ∣ N := by
  have hint : IsIntegral F α := isIntegral_of_pow_mem hN hαN
  have hPm : (minpoly F α).Monic := minpoly.monic hint
  have hsplit : ((minpoly F α).map (algebraMap F Ω)).Splits := IsAlgClosed.splits _
  obtain ⟨R, hR⟩ : ∃ R, R = (minpoly F α).aroots Ω := ⟨_, rfl⟩
  have hcard : R.card = (minpoly F α).natDegree := by
    rw [hR, aroots_def, ← hsplit.natDegree_eq_card_roots, natDegree_map]
  have hroot : ∀ r ∈ R, r ^ N = α ^ N := by
    intro r hr
    rw [hR, mem_aroots'] at hr
    obtain ⟨Q, hQ⟩ := minpoly.dvd F α (aeval_X_pow_sub_C_self hαN)
    have h0 : aeval r (X ^ N - C (⟨α ^ N, hαN⟩ : F)) = 0 := by
      rw [hQ, map_mul, hr.2, zero_mul]
    rw [map_sub, map_pow, aeval_X, aeval_C] at h0
    exact sub_eq_zero.1 h0
  have hprod : R.prod ∈ F := by
    have h1 := hsplit.coeff_zero_eq_prod_roots_of_monic (hPm.map _)
    rw [coeff_map, natDegree_map, ← aroots_def, ← hR] at h1
    have e : R.prod = (-1) ^ (minpoly F α).natDegree * algebraMap F Ω ((minpoly F α).coeff 0) := by
      rw [h1, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    rw [e]
    exact mul_mem (pow_mem (neg_mem (one_mem F)) _) ((minpoly F α).coeff 0).2
  have hmapprod : (R.map (· * α⁻¹)).prod ∈ F := by
    refine Subfield.multiset_prod_mem _ _ fun a ha => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 ha
    refine hμ _ ?_
    rw [mul_pow, inv_pow, hroot r hr, mul_inv_cancel₀ (pow_ne_zero _ hα)]
  have hne : (R.map (· * α⁻¹)).prod ≠ 0 := by
    refine Multiset.prod_ne_zero fun h0 => ?_
    obtain ⟨r, hr, hr0⟩ := Multiset.mem_map.1 h0
    have h1 : (r * α⁻¹) ^ N = 1 := by
      rw [mul_pow, inv_pow, hroot r hr, mul_inv_cancel₀ (pow_ne_zero _ hα)]
    rw [hr0, zero_pow hN.ne'] at h1
    exact zero_ne_one h1
  have hident : (R.map (· * α⁻¹)).prod * α ^ R.card = R.prod := by
    rw [← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul]
    simp only [inv_mul_cancel_right₀ hα, Multiset.map_id']
  have hαd : α ^ (minpoly F α).natDegree ∈ F := by
    have e : α ^ (minpoly F α).natDegree = ((R.map (· * α⁻¹)).prod)⁻¹ * R.prod := by
      rw [← hident, hcard, inv_mul_cancel_left₀ hne]
    rw [e]
    exact mul_mem (inv_mem hmapprod) hprod
  set d := (minpoly F α).natDegree with hd
  have hd0 : 0 < d := minpoly.natDegree_pos hint
  have hg0 : 0 < Nat.gcd d N := Nat.gcd_pos_of_pos_right _ hN
  have hαg : α ^ Nat.gcd d N ∈ F := by
    have hz : (Nat.gcd d N : ℤ) = d * Nat.gcdA d N + N * Nat.gcdB d N := Nat.gcd_eq_gcd_ab d N
    have e : α ^ Nat.gcd d N = (α ^ d) ^ Nat.gcdA d N * (α ^ N) ^ Nat.gcdB d N := by
      rw [← zpow_natCast, hz, zpow_add₀ hα]
      simp only [zpow_mul, zpow_natCast]
    rw [e]
    exact mul_mem (Subfield.zpow_mem _ hαd _) (Subfield.zpow_mem _ hαN _)
  have hdeg : d ≤ Nat.gcd d N := by
    have h1 := minpoly.min F α (monic_X_pow_sub_C (⟨α ^ Nat.gcd d N, hαg⟩ : F) hg0.ne')
      (aeval_X_pow_sub_C_self hαg)
    rw [degree_X_pow_sub_C hg0] at h1
    exact natDegree_le_of_degree_le h1
  have hgd : Nat.gcd d N = d := Nat.le_antisymm (Nat.le_of_dvd hd0 (Nat.gcd_dvd_left d N)) hdeg
  rw [← hgd]
  exact Nat.gcd_dvd_right d N

/-- **The degree of a Kummer extension** (Lemma 7.13.31, part 4). If `H` contains the `N`-th roots of unity and `α ^ N ∈ H` with `α ≠ 0` for each `α ∈ S`, then `[H(S) : H]` divides `N ^ |S|`. -/
theorem relfinrank_closure_dvd {H : Subfield Ω} {N : ℕ} (hN : 0 < N)
    (hμ : ∀ η : Ω, η ^ N = 1 → η ∈ H) (S : Finset Ω) (hS : ∀ α ∈ S, α ≠ 0 ∧ α ^ N ∈ H) :
    H.relfinrank (Subfield.closure ((H : Set Ω) ∪ (S : Set Ω))) ∣ N ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Subfield.closure_eq, Subfield.relfinrank_self]
  | @insert a S ha ih =>
    have haN := hS a (Finset.mem_insert_self a S)
    set HS := Subfield.closure ((H : Set Ω) ∪ (S : Set Ω)) with hHS
    have hHHS : H ≤ HS := fun x hx => Subfield.subset_closure (Or.inl hx)
    have heq : Subfield.closure ((H : Set Ω) ∪ ((insert a S : Finset Ω) : Set Ω)) =
        Subfield.closure (insert a (HS : Set Ω)) := by
      refine le_antisymm (Subfield.closure_le.2 ?_) (Subfield.closure_le.2 ?_)
      · rintro x (hx | hx)
        · exact Subfield.subset_closure (Set.mem_insert_of_mem _ (hHHS hx))
        · rw [Finset.coe_insert] at hx
          rcases hx with hx | hx
          · rw [hx]
            exact Subfield.subset_closure (Set.mem_insert _ _)
          · exact Subfield.subset_closure
              (Set.mem_insert_of_mem _ (Subfield.subset_closure (Or.inr hx)))
      · rintro x (hx | hx)
        · rw [hx]
          exact Subfield.subset_closure (Or.inr (Finset.mem_coe.2 (Finset.mem_insert_self a S)))
        · refine Subfield.closure_mono (Set.union_subset_union_right _ ?_) hx
          rw [Finset.coe_insert]
          exact Set.subset_insert _ _
    have hle : HS ≤ Subfield.closure (insert a (HS : Set Ω)) := fun x hx =>
      Subfield.subset_closure (Set.mem_insert_of_mem _ hx)
    rw [heq, ← Subfield.relfinrank_mul_relfinrank hHHS hle, Finset.card_insert_of_notMem ha,
      pow_succ]
    refine mul_dvd_mul (ih fun α hα => hS α (Finset.mem_insert_of_mem hα)) ?_
    rw [Subfield.relfinrank_eq_finrank_of_le hle]
    have hE : Subfield.extendScalars hle = (HS⟮a⟯ : IntermediateField HS Ω) := by
      have hc := coe_adjoin_simple HS a
      ext x
      exact (Set.ext_iff.1 hc x).symm
    rw [hE, IntermediateField.adjoin.finrank (isIntegral_of_pow_mem hN (hHHS haN.2))]
    exact natDegree_minpoly_dvd hN (fun η hη => hHHS (hμ η hη)) haN.1 (hHHS haN.2)

end Degree

/-! ### Finiteness, closedness and perfectness -/

section Finite

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω] [CompleteSpace Ω]

/-- **A Kummer field gives a finite extension of degree prime to `p`** (Lemma 7.13.31, part 4, and Lemma 7.13.34, part 1, the degree). Let `k` be a base with an algebraically closed residue field, `k ≤ H`, and `M` a Kummer field over `k`. Then `H' = H ⊔ M` has a finite degree over `H`, and this degree is prime to `p`. -/
theorem finiteDimensional_of_isKummerField (p : ℕ) [Fact p.Prime] [CharP Ω p]
    {k H H' M : Subfield Ω} (hkc : IsClosed (k : Set Ω))
    (hkv : ∃ x ∈ k, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1)
    (hres : ResidueAlgClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k) (hkH : k ≤ H)
    (hM : IsKummerField p k M) (h : H ≤ H') (hH' : H' = H ⊔ M) :
    FiniteDimensional H (Subfield.extendScalars h) ∧
      Nat.Coprime p (finrank H (Subfield.extendScalars h)) := by
  obtain ⟨N, S, hN, hpN, hS, rfl⟩ := hM
  have hpN' : ¬ p ∣ N := (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).1 hpN
  have hμ : ∀ η : Ω, η ^ N = 1 → η ∈ H := fun η hη =>
    hkH (T3TameBaseChange.roots_mem_of_isClosed hkc hkv hres
      (T3TameBaseChange.valuation_natCast_eq_one p hpN') hη)
  have hdvd := relfinrank_closure_dvd hN hμ S fun α hα => ⟨(hS α hα).1, hkH (hS α hα).2⟩
  rw [← sup_closure_eq hkH, ← hH', Subfield.relfinrank_eq_finrank_of_le h] at hdvd
  have hpos : 0 < finrank H (Subfield.extendScalars h) :=
    Nat.pos_of_dvd_of_pos hdvd (pow_pos hN _)
  exact ⟨Module.finite_of_finrank_pos hpos,
    Nat.Coprime.coprime_dvd_right hdvd (Nat.Coprime.pow_right _ hpN)⟩

variable [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]

omit [IsAlgClosed Ω] in
/-- **A finite extension of a closed field is closed** ((F1) of the handbook, Section 7.13). If `A ≤ L`, `A` is closed and not trivially valued, and `[L : A]` is finite, then `L` is closed. -/
theorem isClosed_of_finiteDimensional {A L : Subfield Ω} (hAL : A ≤ L)
    (hA : IsClosed (A : Set Ω)) (hAv : ∃ a ∈ A, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1)
    [FiniteDimensional A (Subfield.extendScalars hAL)] : IsClosed (L : Set Ω) := by
  obtain ⟨x, hxL, hx⟩ := exists_span_of_finiteDimensional (Subfield.extendScalars hAL)
  have hV : (L : Set Ω) = (Submodule.span A (Set.range x) : Set Ω) := by
    ext ω
    refine ⟨fun hω => hx ω hω, fun hω => mem_of_mem_span hAL ?_ hω⟩
    rintro _ ⟨i, rfl⟩
    exact hxL i
  have : FiniteDimensional A (Submodule.span A (Set.range x)) :=
    FiniteDimensional.span_of_finite A (Set.finite_range x)
  rw [hV]
  exact isClosed_submodule hA hAv _

/-- **`K_M` is closed** (Lemma 7.13.33, part 1, the first claim). If `K ⊇ k` is closed and `M` is a Kummer field over `k`, then `K ⊔ M` is closed. -/
theorem isClosed_sup (p : ℕ) [Fact p.Prime] [CharP Ω p] {k K M : Subfield Ω}
    (hkc : IsClosed (k : Set Ω)) (hkv : ∃ x ∈ k, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1)
    (hres : ResidueAlgClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k) (hkK : k ≤ K)
    (hKc : IsClosed (K : Set Ω)) (hM : IsKummerField p k M) :
    IsClosed ((K ⊔ M : Subfield Ω) : Set Ω) := by
  obtain ⟨hfd, -⟩ := finiteDimensional_of_isKummerField p hkc hkv hres hkK hM
    (le_sup_left : K ≤ K ⊔ M) rfl
  exact isClosed_of_finiteDimensional le_sup_left hKc (hkv.imp fun _ hx => ⟨hkK hx.1, hx.2⟩)

/-- **A Kummer field is closed** (Lemma 7.13.31, part 2: `M` is a base). -/
theorem IsKummerField.isClosed (p : ℕ) [Fact p.Prime] [CharP Ω p] {k M : Subfield Ω}
    (hkc : IsClosed (k : Set Ω)) (hkv : ∃ x ∈ k, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1)
    (hres : ResidueAlgClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k)
    (hM : IsKummerField p k M) : IsClosed (M : Set Ω) := by
  have h := isClosed_sup p hkc hkv hres le_rfl hkc hM
  rwa [sup_eq_right.2 hM.le] at h

omit [Valued Ω ℝ≥0] [IsAlgClosed Ω] [CompleteSpace Ω] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] in
/-- **A Kummer field over a perfect field is perfect** (Lemma 7.13.31, part 2, and Lemma 7.13.32, part 1). If each element of `k` is a `p`-th power in `k`, then each element of `M` is a `p`-th power in `M`. For `α ∈ S` and `1 = p A + N B`, the element `α ^ A c` with `c ^ p = (α ^ N) ^ B` is a `p`-th root of `α`. -/
theorem IsKummerField.exists_pow_eq (p : ℕ) [Fact p.Prime] [CharP Ω p] {k M : Subfield Ω}
    (hM : IsKummerField p k M) (hk : ∀ a ∈ k, ∃ b ∈ k, b ^ p = a) :
    ∀ a ∈ M, ∃ b ∈ M, b ^ p = a := by
  obtain ⟨N, S, hN, hpN, hS, rfl⟩ := hM
  intro a ha
  suffices h : Subfield.closure ((k : Set Ω) ∪ (S : Set Ω)) ≤
      (Subfield.closure ((k : Set Ω) ∪ (S : Set Ω))).map (frobenius Ω p) by
    obtain ⟨b, hb, hba⟩ := Subfield.mem_map.1 (h ha)
    exact ⟨b, hb, by rw [← hba, frobenius_def]⟩
  rw [Subfield.closure_le]
  rintro x (hx | hx)
  · obtain ⟨b, hb, rfl⟩ := hk x hx
    exact Subfield.mem_map.2 ⟨b, Subfield.subset_closure (Or.inl hb), frobenius_def _ _⟩
  · obtain ⟨hx0, hxN⟩ := hS x hx
    have hz : (1 : ℤ) = p * Nat.gcdA p N + N * Nat.gcdB p N := by
      rw [← Nat.gcd_eq_gcd_ab, Nat.Coprime.gcd_eq_one hpN, Nat.cast_one]
    obtain ⟨c, hc, hcp⟩ := hk ((x ^ N) ^ Nat.gcdB p N) (Subfield.zpow_mem _ hxN _)
    have hxM : x ∈ Subfield.closure ((k : Set Ω) ∪ (S : Set Ω)) :=
      Subfield.subset_closure (Set.mem_union_right _ hx)
    have hcM : c ∈ Subfield.closure ((k : Set Ω) ∪ (S : Set Ω)) :=
      Subfield.subset_closure (Set.mem_union_left _ hc)
    refine Subfield.mem_map.2 ⟨x ^ Nat.gcdA p N * c,
      mul_mem (Subfield.zpow_mem _ hxM _) hcM, ?_⟩
    have e1 : (x ^ Nat.gcdA p N) ^ p = x ^ ((p : ℤ) * Nat.gcdA p N) := by
      rw [mul_comm (p : ℤ), zpow_mul, zpow_natCast]
    have e2 : (x ^ N) ^ Nat.gcdB p N = x ^ ((N : ℤ) * Nat.gcdB p N) := by
      rw [zpow_mul, zpow_natCast]
    rw [frobenius_def, mul_pow, hcp, e1, e2, ← zpow_add₀ hx0, ← hz, zpow_one]

omit [Valued Ω ℝ≥0] [IsAlgClosed Ω] [CompleteSpace Ω] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] in
/-- **The tame closure of a perfect field is perfect** (Lemma 7.13.32, part 1). -/
theorem exists_pow_eq_tameClosure (p : ℕ) [Fact p.Prime] [CharP Ω p] {k : Subfield Ω}
    (hk : ∀ a ∈ k, ∃ b ∈ k, b ^ p = a) :
    ∀ a ∈ tameClosure p k, ∃ b ∈ tameClosure p k, b ^ p = a := by
  intro a ha
  obtain ⟨M, hM, haM⟩ := mem_tameClosure_iff.1 ha
  obtain ⟨b, hb, hba⟩ := hM.exists_pow_eq p hk a haM
  exact ⟨b, le_tameClosure_of_isKummerField hM hb, hba⟩

omit [CompleteSpace Ω] in
/-- **The closure of a perfect subfield is perfect** (Lemma 7.13.32, part 1, with the argument of Corollary 7.13.11, part 1). If `a` is a limit of `c ^ p` with `c ∈ L`, then `a ^ (1 / p)` is the limit of the elements `c`, because `v (b - c) ^ p = v (b ^ p - c ^ p)`. -/
theorem exists_pow_eq_closure (p : ℕ) [Fact p.Prime] [CharP Ω p] {L : Subfield Ω}
    (hL : ∀ a ∈ L, ∃ b ∈ L, b ^ p = a) :
    ∀ a ∈ L.topologicalClosure, ∃ b ∈ L.topologicalClosure, b ^ p = a := by
  intro a ha
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a hp
  refine ⟨b, ?_, hb⟩
  have ha' : a ∈ closure (L : Set Ω) := ha
  change b ∈ closure (L : Set Ω)
  rw [mem_closure_iff_valuation] at ha' ⊢
  intro ε hε
  obtain ⟨y, hyL, hy⟩ := ha' (ε ^ p) (pow_pos hε p)
  obtain ⟨c, hc, rfl⟩ := hL y hyL
  refine ⟨c, hc, ?_⟩
  have h1 : Valued.v (b - c) ^ p < ε ^ p := by
    rw [← map_pow, sub_pow_char, hb]
    exact hy
  exact (pow_lt_pow_iff_left₀ (by positivity) (by positivity) hp.ne').1 h1

omit [Valued Ω ℝ≥0] [IsAlgClosed Ω] [CompleteSpace Ω] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] in
/-- A subfield in which each element is a `p`-th power is a perfect field. -/
theorem perfectField_of_exists_pow_eq (p : ℕ) [Fact p.Prime] [CharP Ω p] {L : Subfield Ω}
    (hL : ∀ a ∈ L, ∃ b ∈ L, b ^ p = a) : PerfectField L := by
  have : CharP L p := Subfield.charP L p
  have : PerfectRing L p := PerfectRing.ofSurjective L p fun a => by
    obtain ⟨b, hb, hba⟩ := hL a a.2
    refine ⟨⟨b, hb⟩, Subtype.ext ?_⟩
    rw [frobenius_def]
    exact hba
  exact PerfectRing.toPerfectField L p

end Finite

/-! ### The distance to the algebraic elements and the split property -/

section Split

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω] [CompleteSpace Ω]
  [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]

/-- An element that is algebraic over a Kummer field over `k` is algebraic over `k`. -/
theorem IsKummerField.isAlgebraic_of_isAlgebraic {p : ℕ} {k M : Subfield Ω}
    (h : IsKummerField p k M) {x : Ω} (hx : IsAlgebraic M x) : IsAlgebraic k x := by
  have hle : M ≤ (algebraicClosure k Ω).toSubfield := fun y hy =>
    mem_algebraicClosure_iff.2 (h.isAlgebraic hy)
  have h1 : IsAlgebraic (algebraicClosure k Ω).toSubfield x := isAlgebraic_of_le hle hx
  exact ((isAlgebraic_toSubfield_iff _).1 h1).restrictScalars k

omit [CompleteSpace Ω] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] in
/-- **The distance to `k_m^a` is the distance to `k^a`** (Lemma 7.13.32, part 2). If each element of `L` is a limit of elements that are algebraic over `k`, then so is each element that is algebraic over `L`. -/
theorem isLimit_of_isAlgebraic_closure {k L : Subfield Ω}
    (hL : ∀ a ∈ L, IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring {x | IsAlgebraic k x} a)
    {z : Ω} (hz : IsAlgebraic L z) :
    IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring {x | IsAlgebraic k x} z := by
  have : IsAlgClosed (algebraicClosure k Ω) := IsAlgClosure.isAlgClosed k
  have hset : Set.range (algebraMap (algebraicClosure k Ω) Ω) = {x | IsAlgebraic k x} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact mem_algebraicClosure_iff.1 y.2
    · intro hx
      exact ⟨⟨x, mem_algebraicClosure_iff.2 hx⟩, rfl⟩
  rw [← hset] at hL ⊢
  exact T3SplitDisc.isLimit_of_isIntegral _ hL hz.isIntegral

omit [IsAlgClosed Ω] [CompleteSpace Ω] in
/-- Each element of `k_m` is a limit of elements that are algebraic over `k`. -/
theorem isLimit_of_mem_closure_tameClosure {p : ℕ} {k : Subfield Ω} {a : Ω}
    (ha : a ∈ (tameClosure p k).topologicalClosure) :
    IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring {x | IsAlgebraic k x} a := by
  rw [T3BaseChangeHR.isLimit_iff_mem_closure]
  refine closure_mono (fun x hx => ?_) ha
  obtain ⟨M, hM, hxM⟩ := mem_tameClosure_iff.1 hx
  exact hM.isAlgebraic hxM

/-- **`K_M` is `M`-split** (Lemma 7.13.33, part 1, the last claim). If `M` is algebraically closed in `K ⊔ M` (the hypothesis `hreg`, which is Lemma 7.13.33, part 1, by Lemma 7.4.39), then `K ⊔ M` is `M`-split. The proof is the split criterion `T3SplitCriterion.isSplitOver_iff` (Corollary 7.13.9). -/
theorem isSplitOver_sup (p : ℕ) [Fact p.Prime] [CharP Ω p] {k K M : Subfield Ω}
    (hkc : IsClosed (k : Set Ω)) (hkv : ∃ x ∈ k, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1)
    (hres : ResidueAlgClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k)
    (hkp : ∀ a ∈ k, ∃ b ∈ k, b ^ p = a) (hkK : k ≤ K) (hKc : IsClosed (K : Set Ω))
    (hM : IsKummerField p k M) (hreg : ∀ x ∈ K ⊔ M, IsAlgebraic k x → x ∈ M) :
    IsSplitOver (Valued.v : Valuation Ω ℝ≥0).valuationSubring M (K ⊔ M) := by
  have : PerfectField M := perfectField_of_exists_pow_eq p (hM.exists_pow_eq p hkp)
  refine (T3SplitCriterion.isSplitOver_iff p le_sup_right
    (T3BaseChangeHR.isClosedField_iff.2 (hM.isClosed p hkc hkv hres))
    (T3BaseChangeHR.isClosedField_iff.2 (isClosed_sup p hkc hkv hres hkK hKc hM))
    (hkv.imp fun _ hx => ⟨hM.le hx.1, hx.2⟩)).2 ?_
  intro y hy hyM
  exact hreg y hy (hM.isAlgebraic_of_isAlgebraic hyM)

/-- **`K_m` is `k_m`-split** (Lemma 7.13.33, part 4). Let `k` be a perfect base with an algebraically closed residue field, `K ⊇ k` closed, and let `M` be algebraically closed in `K ⊔ M` for each Kummer field `M` (the hypothesis `hreg`). Then the closure of `K k_t` is split over the closure of `k_t`. The proof is the density argument of the handbook: an element `T` of `K_m` is near an element `x` of some `K_M`, an element `α` algebraic over `k_m` is near an element `α'` algebraic over `k`, and `K_M` is `M`-split. -/
theorem isSplitOver_closure (p : ℕ) [Fact p.Prime] [CharP Ω p] {k K : Subfield Ω}
    (hkc : IsClosed (k : Set Ω)) (hkv : ∃ x ∈ k, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1)
    (hres : ResidueAlgClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k)
    (hkp : ∀ a ∈ k, ∃ b ∈ k, b ^ p = a) (hkK : k ≤ K) (hKc : IsClosed (K : Set Ω))
    (hreg : ∀ M, IsKummerField p k M → ∀ x ∈ K ⊔ M, IsAlgebraic k x → x ∈ M) :
    IsSplitOver (Valued.v : Valuation Ω ℝ≥0).valuationSubring
      (tameClosure p k).topologicalClosure (K ⊔ tameClosure p k).topologicalClosure := by
  have he := Valuation.isEquiv_valuation_valuationSubring (Valued.v : Valuation Ω ℝ≥0)
  intro T hT α hα z hz
  have hz' : Valued.v (T - α) < Valued.v z := he.lt_iff_lt.2 hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [map_zero] at hz'
    exact absurd hz' (not_lt.2 zero_le)
  obtain ⟨α', hα', hαα'⟩ := isLimit_of_isAlgebraic_closure
    (fun b hb => isLimit_of_mem_closure_tameClosure hb) hα z hz0
  have hαα'' : Valued.v (α - α') < Valued.v z := he.lt_iff_lt.2 hαα'
  have hTα' : Valued.v (T - α') < Valued.v z := by
    have e : T - α' = (T - α) + (α - α') := by ring
    rw [e]
    exact Valuation.map_add_lt _ hz' hαα''
  have hT' : T ∈ closure ((K ⊔ tameClosure p k : Subfield Ω) : Set Ω) := hT
  obtain ⟨x, hx, hTx⟩ := mem_closure_iff_valuation.1 hT' (Valued.v z)
    (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hz0))
  have hxα' : Valued.v (x - α') < Valued.v z := by
    have e : x - α' = (x - T) + (T - α') := by ring
    rw [e]
    exact Valuation.map_add_lt _ (by rw [Valuation.map_sub_swap]; exact hTx) hTα'
  obtain ⟨M, hM, hxM⟩ := exists_mem_sup hx
  obtain ⟨c, hcM, hc⟩ := isSplitOver_sup p hkc hkv hres hkp hkK hKc hM (hreg M hM) x hxM α'
    (isAlgebraic_of_le hM.le hα') z (he.lt_iff_lt.1 hxα')
  refine ⟨c, Subfield.le_topologicalClosure _ (le_tameClosure_of_isKummerField hM hcM), ?_⟩
  apply he.lt_iff_lt.1
  have e : T - c = (T - x) + (x - c) := by ring
  rw [e]
  exact Valuation.map_add_lt _ hTx (he.lt_iff_lt.2 hc)

end Split

/-! ### The projection -/

section Projection

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω]

open Classical in
/-- **The projection** (Lemma 7.13.34, part 2). For `H ≤ H'` and `x ∈ H'`, `π(x) = [H' : H]⁻¹ Tr_{H'/H}(x)`, and `π(x) = 0` for `x ∉ H'`. When `H' | H` is Galois, this is the average `[H' : H]⁻¹ Σ_σ σ(x)` of the handbook. -/
noncomputable def proj {H H' : Subfield Ω} (h : H ≤ H') (x : Ω) : Ω :=
  if hx : x ∈ H' then (finrank H (Subfield.extendScalars h) : Ω)⁻¹ *
    algebraMap H Ω (Algebra.trace H (Subfield.extendScalars h) ⟨x, hx⟩) else 0

variable {H H' : Subfield Ω} (h : H ≤ H')

omit [Valued Ω ℝ≥0] [IsAlgClosed Ω] in
theorem proj_of_mem {x : Ω} (hx : x ∈ H') :
    proj h x = (finrank H (Subfield.extendScalars h) : Ω)⁻¹ *
      algebraMap H Ω (Algebra.trace H (Subfield.extendScalars h) ⟨x, hx⟩) := by
  rw [proj, dite_eq_left hx]

omit [Valued Ω ℝ≥0] [IsAlgClosed Ω] in
theorem proj_zero : proj h 0 = 0 := by
  rw [proj_of_mem h (zero_mem H')]
  have e : (⟨0, zero_mem H'⟩ : Subfield.extendScalars h) = 0 := rfl
  rw [e, map_zero, map_zero, mul_zero]

omit [Valued Ω ℝ≥0] [IsAlgClosed Ω] in
/-- The projection is additive (Lemma 7.13.34, part 2). -/
theorem proj_add {x y : Ω} (hx : x ∈ H') (hy : y ∈ H') :
    proj h (x + y) = proj h x + proj h y := by
  rw [proj_of_mem h (add_mem hx hy), proj_of_mem h hx, proj_of_mem h hy]
  have e : (⟨x + y, add_mem hx hy⟩ : Subfield.extendScalars h) =
      (⟨x, hx⟩ : Subfield.extendScalars h) + ⟨y, hy⟩ := rfl
  rw [e, map_add, map_add, mul_add]

omit [Valued Ω ℝ≥0] [IsAlgClosed Ω] in
theorem proj_sub {x y : Ω} (hx : x ∈ H') (hy : y ∈ H') :
    proj h (x - y) = proj h x - proj h y := by
  rw [proj_of_mem h (sub_mem hx hy), proj_of_mem h hx, proj_of_mem h hy]
  have e : (⟨x - y, sub_mem hx hy⟩ : Subfield.extendScalars h) =
      (⟨x, hx⟩ : Subfield.extendScalars h) - ⟨y, hy⟩ := rfl
  rw [e, map_sub, map_sub, mul_sub]

omit [Valued Ω ℝ≥0] [IsAlgClosed Ω] in
/-- The projection is `H`-linear (Lemma 7.13.34, part 2). -/
theorem proj_mul {c y : Ω} (hc : c ∈ H) (hy : y ∈ H') : proj h (c * y) = c * proj h y := by
  rw [proj_of_mem h (mul_mem (h hc) hy), proj_of_mem h hy]
  have e : (⟨c * y, mul_mem (h hc) hy⟩ : Subfield.extendScalars h) =
      (⟨c, hc⟩ : H) • (⟨y, hy⟩ : Subfield.extendScalars h) := rfl
  rw [e, map_smul, smul_eq_mul, map_mul]
  have e2 : algebraMap H Ω ⟨c, hc⟩ = c := rfl
  rw [e2]
  ring

omit [IsAlgClosed Ω] in
/-- **The projection keeps `H`** (Lemma 7.13.34, part 2: `π(θ) = θ` for `θ ∈ H`). -/
theorem proj_eq_self (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (hpn : Nat.Coprime p (finrank H (Subfield.extendScalars h))) {c : Ω} (hc : c ∈ H) :
    proj h c = c := by
  rw [proj_of_mem h (h hc)]
  have e : (⟨c, h hc⟩ : Subfield.extendScalars h) =
      algebraMap H (Subfield.extendScalars h) ⟨c, hc⟩ := rfl
  rw [e, Algebra.trace_algebraMap, map_nsmul, nsmul_eq_mul]
  have e2 : algebraMap H Ω ⟨c, hc⟩ = c := rfl
  rw [e2, inv_mul_cancel_left₀ (T3TameBaseChange.natCast_ne_zero p
    ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).1 hpn))]

omit [IsAlgClosed Ω] in
/-- The value of a natural number is at most `1`. -/
theorem valuation_natCast_le_one (n : ℕ) : Valued.v (n : Ω) ≤ 1 := by
  induction n with
  | zero => rw [Nat.cast_zero, map_zero]; exact zero_le
  | succ n ih =>
    rw [Nat.cast_succ]
    exact Valuation.map_add_le _ ih (by rw [map_one])

omit [IsAlgClosed Ω] in
/-- The value of a finite sum is at most the largest value of its terms. -/
theorem valuation_multiset_sum_le {s : Multiset Ω} {g : ℝ≥0}
    (hs : ∀ a ∈ s, Valued.v a ≤ g) : Valued.v s.sum ≤ g := by
  induction s using Multiset.induction_on with
  | empty => rw [Multiset.sum_zero, map_zero]; exact zero_le
  | cons a s ih =>
    rw [Multiset.sum_cons]
    exact Valuation.map_add_le _ (hs a (Multiset.mem_cons.2 (Or.inl rfl)))
      (ih fun b hb => hs b (Multiset.mem_cons.2 (Or.inr hb)))

/-- **The projection does not decrease the values** (Lemma 7.13.34, part 2: `ν(π(x)) ≥ ν(x)`, that is `v (π x) ≤ v x`). The field `H` is closed, so it is henselian, and the conjugates of `x` over `H` have the value of `x`. The trace is a multiple of the sum of the conjugates, and the degree is prime to `p`, so it has the value `1`. -/
theorem valuation_proj_le [CompleteSpace Ω] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (hHc : IsClosed (H : Set Ω)) (hHv : ∃ x ∈ H, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1)
    [FiniteDimensional H (Subfield.extendScalars h)]
    (hpn : Nat.Coprime p (finrank H (Subfield.extendScalars h))) (x : Ω) :
    Valued.v (proj h x) ≤ Valued.v x := by
  by_cases hx : x ∈ H'
  · rw [proj_of_mem h hx]
    have hint : IsIntegral H x :=
      (IsIntegral.of_finite H (⟨x, hx⟩ : Subfield.extendScalars h)).algebraMap
    have hmp : minpoly H (⟨x, hx⟩ : Subfield.extendScalars h) = minpoly H x :=
      (minpoly.algebraMap_eq (algebraMap (Subfield.extendScalars h) Ω).injective ⟨x, hx⟩).symm
    have hhens := T3ClosurePDegree.isHenselianIn_of_isClosed hHc hHv
    rw [trace_eq_sum_roots (IsAlgClosed.splits _), hmp, map_mul, map_inv₀,
      T3TameBaseChange.valuation_natCast_eq_one p
        ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).1 hpn),
      inv_one, one_mul, nsmul_eq_mul, map_mul]
    calc _ ≤ 1 * Valued.v x :=
          mul_le_mul' (valuation_natCast_le_one _) (valuation_multiset_sum_le fun r hr =>
            le_of_eq (hhens x r hint (isConjRoot_of_aeval_eq_zero hint (mem_aroots'.1 hr).2)))
      _ = Valued.v x := one_mul _
  · rw [proj, dite_eq_right hx, map_zero]
    exact zero_le

omit [Valued Ω ℝ≥0] [IsAlgClosed Ω] in
/-- A polynomial over `k` and its image over `H ⊇ k` have the same roots. -/
theorem aeval_map_inclusion {k H : Subfield Ω} (hkH : k ≤ H) (P : k[X]) (r : Ω) :
    aeval r (P.map (Subfield.inclusion hkH)) = aeval r P := by
  rw [aeval_def, eval₂_map, aeval_def]
  rfl

omit [Valued Ω ℝ≥0] in
/-- **The projection of an algebraic element** (Lemma 7.13.34, part 3, the key case). Let `k ≤ H`, and let each element of `H` that is algebraic over `k` lie in `F`. If `m ∈ H'` is algebraic over `k`, then `π(m) ∈ F`. The conjugates of `m` over `H` are roots of the minimal polynomial of `m` over `k`, so the trace of `m` is algebraic over `k`. -/
theorem proj_mem_of_isAlgebraic {k F : Subfield Ω} (hkH : k ≤ H)
    (hF : ∀ x ∈ H, IsAlgebraic k x → x ∈ F) [FiniteDimensional H (Subfield.extendScalars h)]
    {m : Ω} (hm : m ∈ H') (hmk : IsAlgebraic k m) : proj h m ∈ F := by
  rw [proj_of_mem h hm]
  have hmp : minpoly H (⟨m, hm⟩ : Subfield.extendScalars h) = minpoly H m :=
    (minpoly.algebraMap_eq (algebraMap (Subfield.extendScalars h) Ω).injective ⟨m, hm⟩).symm
  have hmint : IsIntegral k m := hmk.isIntegral
  have hdvd : minpoly H m ∣ (minpoly k m).map (Subfield.inclusion hkH) :=
    minpoly.dvd H m (by rw [aeval_map_inclusion, minpoly.aeval])
  have hroots : ∀ r ∈ (minpoly H m).aroots Ω, r ∈ algebraicClosure k Ω := by
    intro r hr
    obtain ⟨q, hq⟩ := hdvd
    have h0 : aeval r ((minpoly k m).map (Subfield.inclusion hkH)) = 0 := by
      rw [hq, map_mul, (mem_aroots'.1 hr).2, zero_mul]
    rw [aeval_map_inclusion] at h0
    exact mem_algebraicClosure_iff.2 ⟨minpoly k m, minpoly.ne_zero hmint, h0⟩
  have htH : algebraMap H Ω (Algebra.trace H (Subfield.extendScalars h) ⟨m, hm⟩) ∈ H :=
    (Algebra.trace H (Subfield.extendScalars h) ⟨m, hm⟩).2
  have htk : algebraMap H Ω (Algebra.trace H (Subfield.extendScalars h) ⟨m, hm⟩) ∈
      algebraicClosure k Ω := by
    rw [trace_eq_sum_roots (IsAlgClosed.splits _), hmp]
    exact nsmul_mem (multiset_sum_mem _ hroots) _
  exact mul_mem (inv_mem (natCast_mem F _)) (hF _ htH (mem_algebraicClosure_iff.1 htk))

omit [Valued Ω ℝ≥0] [IsAlgClosed Ω] in
/-- **The projection maps `N M'` into `N`** (Lemma 7.13.34, part 3). Let `F ≤ H`, let `M' ≤ H'` be algebraic over `F` with `π(M') ⊆ F`, and let `Y ∈ F`. Then `π(y) ∈ F` for each `y ∈ M'(Y)`. The field `M'(Y)` lies in `F(M')`, which is spanned over `F` by the products of elements of `M'`, and `π` is `H`-linear. -/
theorem proj_mem_closure_insert {F M' : Subfield Ω} (hFH : F ≤ H) (hM'H' : M' ≤ H')
    (hM' : ∀ x ∈ M', IsAlgebraic F x) (hproj : ∀ x ∈ M', proj h x ∈ F) {Y : Ω} (hY : Y ∈ F)
    {y : Ω} (hy : y ∈ Subfield.closure (insert Y (M' : Set Ω))) : proj h y ∈ F := by
  have hle : Subfield.closure (insert Y (M' : Set Ω)) ≤
      (IntermediateField.adjoin F (M' : Set Ω)).toSubfield := by
    rw [Subfield.closure_le]
    intro x hx
    rcases hx with hx | hx
    · rw [hx]
      exact (IntermediateField.adjoin F (M' : Set Ω)).algebraMap_mem ⟨Y, hY⟩
    · exact IntermediateField.subset_adjoin F _ hx
  have hy' : y ∈ Subalgebra.toSubmodule (Algebra.adjoin F (M' : Set Ω)) := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun x hx => hM' x hx]
    exact hle hy
  rw [Algebra.adjoin_eq_span] at hy'
  have key : ∀ z ∈ Submodule.span F (Submonoid.closure (M' : Set Ω) : Set Ω),
      z ∈ H' ∧ proj h z ∈ F := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      have hxM : x ∈ M' := (Submonoid.closure_le (S := M'.toSubmonoid)).2 (fun a ha => ha) hx
      exact ⟨hM'H' hxM, hproj x hxM⟩
    | zero => exact ⟨zero_mem _, by rw [proj_zero]; exact zero_mem _⟩
    | add x z _ _ hx hz =>
      exact ⟨add_mem hx.1 hz.1, by rw [proj_add h hx.1 hz.1]; exact add_mem hx.2 hz.2⟩
    | smul c x _ hx =>
      have e : c • x = (c : Ω) * x := rfl
      rw [e]
      exact ⟨mul_mem (h (hFH c.2)) hx.1, by rw [proj_mul h (hFH c.2) hx.1]; exact mul_mem c.2 hx.2⟩
  exact (key y hy').2

end Projection

/-! ### Theorem B -/

section TheoremB

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω] [CompleteSpace Ω]
  [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]

/-- **Theorem B, Steps 2 and 3** (Theorem 7.13.35, Steps 2 and 3, and Theorem B of the route C report). Let `k` be a base with an algebraically closed residue field, `K ⊇ k` closed, and let `M` be algebraically closed in `K ⊔ M` for each Kummer field `M` over `k` (the hypothesis `hreg`, Lemma 7.13.33, part 1). Let `T ∈ K_m` be a generator of `K_m` over `k_m` that is not a limit of elements algebraic over `k`. Then there are a Kummer field `M` and `Y ∈ K ⊔ M` such that `K ⊔ M` is the closure of `M(Y)`.

Step 2: `Y ∈ K ⊔ M` near `T` is a generator of `K_m` over `k_m` (Lemma 7.4.16). Step 3: an element `θ ∈ K ⊔ M` is a limit of elements `y ∈ M'(Y)`, and the projection `π` of Lemma 7.13.34 for `K ⊔ M ≤ K ⊔ M'` gives `π(y) ∈ M(Y)` near `θ`. -/
theorem exists_kummer_generator_of_generator (p : ℕ) [Fact p.Prime] [CharP Ω p]
    {k K : Subfield Ω} (hkc : IsClosed (k : Set Ω))
    (hkv : ∃ x ∈ k, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1)
    (hres : ResidueAlgClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k) (hkK : k ≤ K)
    (hKc : IsClosed (K : Set Ω))
    (hreg : ∀ M, IsKummerField p k M → ∀ x ∈ K ⊔ M, IsAlgebraic k x → x ∈ M) {T : Ω}
    (hT : T ∈ (K ⊔ tameClosure p k).topologicalClosure)
    (hTlim : ¬ IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring {x | IsAlgebraic k x} T)
    (hgen : ∀ y ∈ (K ⊔ tameClosure p k).topologicalClosure,
      IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
        (Subfield.closure (insert T ((tameClosure p k).topologicalClosure : Set Ω))) y) :
    ∃ M, IsKummerField p k M ∧ ∃ Y ∈ K ⊔ M, K ⊔ M = adjoinClosure M Y := by
  have he := Valuation.isEquiv_valuation_valuationSubring (Valued.v : Valuation Ω ℝ≥0)
  set kt := tameClosure p k with hkt
  set km := kt.topologicalClosure with hkm
  set Km := (K ⊔ kt).topologicalClosure with hKm
  -- Step 1: the distance `ρ` from `T` to the algebraic elements.
  unfold IsLimit at hTlim
  push Not at hTlim
  obtain ⟨z₀, hz₀, hρ⟩ := hTlim
  have hρ1 : ∀ a : Ω, IsAlgebraic k a → Valued.v z₀ ≤ Valued.v (T - a) := fun a ha =>
    he.le_iff_le.2 (hρ a ha)
  have hρ0 : 0 < Valued.v z₀ := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hz₀)
  have hρ' : ∀ c : Ω, IsAlgebraic km c → Valued.v z₀ ≤ Valued.v (T - c) := by
    intro c hc
    by_contra hlt
    push Not at hlt
    obtain ⟨a, ha, hca⟩ := isLimit_of_isAlgebraic_closure
      (fun b hb => isLimit_of_mem_closure_tameClosure hb) hc z₀ hz₀
    have hca' : Valued.v (c - a) < Valued.v z₀ := he.lt_iff_lt.2 hca
    have e : T - a = (T - c) + (c - a) := by ring
    have hlt' : Valued.v (T - a) < Valued.v z₀ := by
      rw [e]
      exact Valuation.map_add_lt _ hlt hca'
    exact absurd (hρ1 a ha) (not_le.2 hlt')
  -- Step 2: an element `Y` of some `K ⊔ M` near `T` is a generator.
  have hTcl : T ∈ closure ((K ⊔ kt : Subfield Ω) : Set Ω) := hT
  obtain ⟨Y, hYKt, hTY⟩ := mem_closure_iff_valuation.1 hTcl (Valued.v z₀) hρ0
  obtain ⟨M, hM, hYM⟩ := exists_mem_sup hYKt
  refine ⟨M, hM, Y, hYM, ?_⟩
  have hYT : Valued.v (Y - T) < Valued.v z₀ := by
    rw [Valuation.map_sub_swap]
    exact hTY
  have hKm_sub : ∀ y ∈ Km, y ∈ closure (Subfield.closure (insert T (km : Set Ω)) : Set Ω) :=
    fun y hy => T3BaseChangeHR.isLimit_iff_mem_closure.1 (hgen y hy)
  have hKtKm : K ⊔ kt ≤ Km := Subfield.le_topologicalClosure _
  have hY' : Y ∈ closure ((km⟮T⟯ : IntermediateField km Ω) : Set Ω) := by
    rw [coe_adjoin_simple]
    exact hKm_sub Y (hKtKm hYKt)
  have hcl := T3MoveCoordinate.closure_adjoin_eq hρ' hYT hY'
  rw [coe_adjoin_simple, coe_adjoin_simple] at hcl
  -- The closure of `k_t(Y)` contains `K_m`.
  set D := (Subfield.closure (insert Y (kt : Set Ω))).topologicalClosure with hD
  have hDc : IsClosed (D : Set Ω) := Subfield.isClosed_topologicalClosure _
  have hkmD : km ≤ D := Subfield.topologicalClosure_minimal _
    (fun x hx => Subfield.le_topologicalClosure _
      (Subfield.subset_closure (Set.mem_insert_of_mem _ hx))) hDc
  have hYD : Y ∈ D := Subfield.le_topologicalClosure _ (Subfield.subset_closure (Set.mem_insert _ _))
  have hKmD : ∀ y ∈ Km, y ∈ D := by
    intro y hy
    have h1 := hKm_sub y hy
    rw [← hcl] at h1
    have h2 : Subfield.closure (insert Y (km : Set Ω)) ≤ D :=
      Subfield.closure_le.2 (Set.insert_subset hYD hkmD)
    exact hDc.closure_subset (closure_mono (SetLike.coe_subset_coe.2 h2) h1)
  -- Step 3: `K ⊔ M` is the closure of `M(Y)`.
  have hMKM : M ≤ K ⊔ M := le_sup_right
  have hKMc : IsClosed ((K ⊔ M : Subfield Ω) : Set Ω) := isClosed_sup p hkc hkv hres hkK hKc hM
  refine le_antisymm ?_ (adjoinClosure_le hMKM hYM hKMc)
  intro θ hθ
  have hθKm : θ ∈ Km := hKtKm (sup_le_sup_left (le_tameClosure_of_isKummerField hM) K hθ)
  have hθD : θ ∈ closure (Subfield.closure (insert Y (kt : Set Ω)) : Set Ω) := hKmD θ hθKm
  apply (isClosed_adjoinClosure M Y).closure_subset
  rw [mem_closure_iff_valuation]
  intro ε hε
  obtain ⟨y, hy, hθy⟩ := mem_closure_iff_valuation.1 hθD ε hε
  obtain ⟨M'', hM'', hyM''⟩ := exists_mem_closure_insert hy
  have hM'k : IsKummerField p k (M ⊔ M'') := hM.sup hM''
  have h : K ⊔ M ≤ K ⊔ (M ⊔ M'') := sup_le_sup_left le_sup_left K
  have hH' : K ⊔ (M ⊔ M'') = K ⊔ M ⊔ M'' := (sup_assoc K M M'').symm
  obtain ⟨hfd, hcop⟩ := finiteDimensional_of_isKummerField p hkc hkv hres
    (hkK.trans le_sup_left) hM'' h hH'
  have := hfd
  have hHv : ∃ x ∈ K ⊔ M, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1 :=
    hkv.imp fun _ hx => ⟨(hkK.trans le_sup_left) hx.1, hx.2⟩
  have hFH : Subfield.closure (insert Y (M : Set Ω)) ≤ K ⊔ M :=
    Subfield.closure_le.2 (Set.insert_subset hYM hMKM)
  have hkF : k ≤ Subfield.closure (insert Y (M : Set Ω)) := fun x hx =>
    Subfield.subset_closure (Set.mem_insert_of_mem _ (hM.le hx))
  have hYF : Y ∈ Subfield.closure (insert Y (M : Set Ω)) :=
    Subfield.subset_closure (Set.mem_insert _ _)
  have hM'H' : M ⊔ M'' ≤ K ⊔ (M ⊔ M'') := le_sup_right
  have hyM' : y ∈ Subfield.closure (insert Y ((M ⊔ M'' : Subfield Ω) : Set Ω)) :=
    Subfield.closure_mono
      (Set.insert_subset_insert (SetLike.coe_subset_coe.2 (le_sup_right : M'' ≤ M ⊔ M''))) hyM''
  have hyH' : y ∈ K ⊔ (M ⊔ M'') :=
    Subfield.closure_le.2 (Set.insert_subset (h hYM) hM'H') hyM'
  have hpy : proj h y ∈ Subfield.closure (insert Y (M : Set Ω)) :=
    proj_mem_closure_insert h hFH hM'H'
      (fun x hx => isAlgebraic_of_le hkF (hM'k.isAlgebraic hx))
      (fun x hx => proj_mem_of_isAlgebraic h (hkK.trans le_sup_left)
        (fun z hz hzk => Subfield.subset_closure (Set.mem_insert_of_mem _ (hreg M hM z hz hzk)))
        (hM'H' hx) (hM'k.isAlgebraic hx)) hYF hyM'
  refine ⟨proj h y, Subfield.le_topologicalClosure _ hpy, ?_⟩
  rw [← proj_eq_self h p hcop hθ, ← proj_sub h (h hθ) hyH']
  exact (valuation_proj_le h p hKMc hHv hcop (θ - y)).trans_lt hθy

/-- **Theorem B, Steps 1 to 3** (Theorem 7.13.35, Steps 1 to 3). Let `k` be a perfect base with an algebraically closed residue field, and `K ⊇ k` closed. Assume:

* `hreg`: `M` is algebraically closed in `K ⊔ M` for each Kummer field `M` (Lemma 7.13.33, part 1, by Lemma 7.4.39 of box K2).
* `hA`: Theorem A (Theorem 7.13.29), in the shape of `exists_generator_of_isSplitOver` of the route C plan (module 6, box K3, chain A), with the perfectness in the form `∀ a ∈ k', ∃ b ∈ k', b ^ p = a`.
* `htame`: `k_m` is tame-closed (Lemma 7.13.32, part 1).
* `htype`: `K_m` is one-dimensional of type 4 over `k_m` (Lemma 7.13.33, part 3).

Then there are a Kummer field `M` and `Y ∈ K ⊔ M` such that `K ⊔ M` is the closure of `M(Y)`. The split property of `K_m` over `k_m` is `isSplitOver_closure` (Lemma 7.13.33, part 4), and the perfectness of `k_m` is `exists_pow_eq_closure` (Lemma 7.13.32, part 1). -/
theorem exists_kummer_generator (p : ℕ) [Fact p.Prime] [CharP Ω p] {k K : Subfield Ω}
    (hkc : IsClosed (k : Set Ω)) (hkv : ∃ x ∈ k, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1)
    (hres : ResidueAlgClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k)
    (hkp : ∀ a ∈ k, ∃ b ∈ k, b ^ p = a) (hkK : k ≤ K) (hKc : IsClosed (K : Set Ω))
    (hreg : ∀ M, IsKummerField p k M → ∀ x ∈ K ⊔ M, IsAlgebraic k x → x ∈ M)
    (hA : ∀ k' L : Subfield Ω, IsClosedField (Valued.v : Valuation Ω ℝ≥0).valuationSubring k' →
      (∀ a ∈ k', ∃ b ∈ k', b ^ p = a) →
      IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k' →
      IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring k' L →
      IsSplitOver (Valued.v : Valuation Ω ℝ≥0).valuationSubring k' L →
      ∃ t ∈ L, ∀ y ∈ L, IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
        (Subfield.closure (insert t (k' : Set Ω))) y)
    (htame : IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring
      (tameClosure p k).topologicalClosure)
    (htype : IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring
      (tameClosure p k).topologicalClosure (K ⊔ tameClosure p k).topologicalClosure) :
    ∃ M, IsKummerField p k M ∧ ∃ Y ∈ K ⊔ M, K ⊔ M = adjoinClosure M Y := by
  have hkkm : k ≤ (tameClosure p k).topologicalClosure := fun x hx =>
    Subfield.le_topologicalClosure _ (le_tameClosure_of_isKummerField (isKummerField_self p k) hx)
  obtain ⟨T, hT, hgen⟩ := hA _ _
    (T3BaseChangeHR.isClosedField_iff.2 (Subfield.isClosed_topologicalClosure _))
    (exists_pow_eq_closure p (exists_pow_eq_tameClosure p hkp)) htame htype
    (isSplitOver_closure p hkc hkv hres hkp hkK hKc hreg)
  refine exists_kummer_generator_of_generator p hkc hkv hres hkK hKc hreg hT ?_ hgen
  intro hlim
  obtain ⟨z, hz, hzlim, -⟩ := htype.coord
  apply hzlim
  have hTC : T ∈ closure (((algebraicClosure (tameClosure p k).topologicalClosure Ω).toSubfield :
      Subfield Ω) : Set Ω) := by
    rw [T3BaseChangeHR.isLimit_iff_mem_closure] at hlim
    refine closure_mono (fun x hx => ?_) hlim
    exact mem_algebraicClosure_iff.2 (isAlgebraic_of_le hkkm hx)
  have hkmC : (tameClosure p k).topologicalClosure ≤
      ((algebraicClosure (tameClosure p k).topologicalClosure Ω).toSubfield).topologicalClosure :=
    fun x hx => Subfield.le_topologicalClosure _
      ((algebraicClosure (tameClosure p k).topologicalClosure Ω).algebraMap_mem ⟨x, hx⟩)
  have hle : Subfield.closure (insert T ((tameClosure p k).topologicalClosure : Set Ω)) ≤
      ((algebraicClosure (tameClosure p k).topologicalClosure Ω).toSubfield).topologicalClosure :=
    Subfield.closure_le.2 (Set.insert_subset hTC hkmC)
  have hzC := T3BaseChangeHR.isLimit_iff_mem_closure.1 (hgen z hz)
  have hz' : z ∈ ((algebraicClosure (tameClosure p k).topologicalClosure Ω).toSubfield).topologicalClosure :=
    (Subfield.isClosed_topologicalClosure _).closure_subset
      (closure_mono (SetLike.coe_subset_coe.2 hle) hzC)
  rw [T3BaseChangeHR.isLimit_iff_mem_closure]
  exact closure_mono (fun x hx => mem_algebraicClosure_iff.1 hx) hz'

/-- **Theorem B** (Theorem 7.13.35). Under the hypotheses of `exists_kummer_generator`, and with Step 4 of the proof as the hypothesis `hdesc`, there is `T ∈ K` such that `K` is the closure of `k(T)`. The hypothesis `hdesc` is the tame descent, Theorem 7.4.41, part 1 (box K2), applied with `κ = k`, `𝕄 = K` and `l = M`: if `K ⊔ M` is the closure of `M(Y)` for a Kummer field `M`, then `K` is the closure of `k(T)` for some `T ∈ K`. -/
theorem exists_generator (p : ℕ) [Fact p.Prime] [CharP Ω p] {k K : Subfield Ω}
    (hkc : IsClosed (k : Set Ω)) (hkv : ∃ x ∈ k, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1)
    (hres : ResidueAlgClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k)
    (hkp : ∀ a ∈ k, ∃ b ∈ k, b ^ p = a) (hkK : k ≤ K) (hKc : IsClosed (K : Set Ω))
    (hreg : ∀ M, IsKummerField p k M → ∀ x ∈ K ⊔ M, IsAlgebraic k x → x ∈ M)
    (hA : ∀ k' L : Subfield Ω, IsClosedField (Valued.v : Valuation Ω ℝ≥0).valuationSubring k' →
      (∀ a ∈ k', ∃ b ∈ k', b ^ p = a) →
      IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k' →
      IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring k' L →
      IsSplitOver (Valued.v : Valuation Ω ℝ≥0).valuationSubring k' L →
      ∃ t ∈ L, ∀ y ∈ L, IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
        (Subfield.closure (insert t (k' : Set Ω))) y)
    (htame : IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring
      (tameClosure p k).topologicalClosure)
    (htype : IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring
      (tameClosure p k).topologicalClosure (K ⊔ tameClosure p k).topologicalClosure)
    (hdesc : ∀ M, IsKummerField p k M → ∀ Y ∈ K ⊔ M, K ⊔ M = adjoinClosure M Y →
      ∃ T ∈ K, K = adjoinClosure k T) :
    ∃ T ∈ K, K = adjoinClosure k T := by
  obtain ⟨M, hM, Y, hY, hKM⟩ :=
    exists_kummer_generator p hkc hkv hres hkp hkK hKc hreg hA htame htype
  exact hdesc M hM Y hY hKM

end TheoremB

end T3TameClosureDescent

end Singularity
