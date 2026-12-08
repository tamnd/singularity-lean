/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Bridge
import Singularity.Monomialization.PBasis.Degree
import Singularity.Valuation.T3CompletionDegree

/-!
# Forms of thickness

Theorem 16.4.2 of Volume 10 of the handbook. Let `k` be a perfect field of characteristic `p`, let `L` be a subfield of `Ω = HahnSeries ℝ κ` over `k` whose absolute value is nontrivial, let `x_1, ..., x_r` be a `p`-basis of `L` over `k`, and let `∂_1, ..., ∂_r` be the derivations dual to it. Write `L̂` for the completion of `L`. The following are equivalent.

1. The valuation of `L` is thick (Definition 16.4.1).
2. `[L̂ : L̂^p] = [L : L^p]`.
3. The `p`-monomials `x^α` are linearly independent over `L̂^p`.
4. The extension `L̂/L` is separable in the sense of Definition 3.2.2.
5. The derivations `∂_1, ..., ∂_r` are bounded.
6. Every derivation of `L` over `k` is bounded.

## Main definitions

* `valuedAbsVal L`: the valued field structure of `L` from the absolute value of `Ω`. It is a local instance here, and `UniformSpace.Completion L` is the completion `L̂`.

## Main results

* `span_pMonomial_completion`: the `p`-monomials of a `p`-basis of `L` span `L̂` over `L̂^p`.
* `IsThicknessConstant.linearIndependent_completion`: (i) implies (iii).
* `exists_isThicknessConstant_of_linearIndependent_completion`: (iii) implies (i).
* `finrank_completion_eq_iff`: (ii) is equivalent to (iii).
* `linearIndependent_completion_iff_preservesPIndep`: (iii) is equivalent to (iv).
* `isThickValuation_iff_bounded_derivation`: (i) is equivalent to (v).
* `isThickValuation_tfae`: Theorem 16.4.2.

The last claim of Theorem 16.4.2 is `IsThicknessConstant.absVal_mul_derivation_le`, and (i) is equivalent to (vi) by `isThick_iff_isThickValuation`, both in `Singularity/Flows/Bridge.lean`.

## Choices

The field `L^p` is `pthPowers L p` and `L̂^p` is `pthPowers L̂ p`, and the degrees are `Module.finrank`. Form (ii) is `[L̂ : L̂^p] = [L : L^p]`; the book adds `[L : L^p] = p^r`, which is `finrank_pSubring_eq` for the `p`-basis. Form (iv) is `PreservesPIndep p L L̂`, the separability of Definition 3.2.2 in the form of Mac Lane's criterion. As in `PPowerCriterion`, the derivations dual to the `p`-basis are a family `D b ∈ Der_k(L)`, `b ∈ B`, with `D b b' = 1` if `b = b'` and `0` otherwise. The constant of form (v) is the same for all `b ∈ B`.

## Proof

(i) implies (iii): a relation `∑_α e_α^p x^α = 0` over `L̂^p` with a nonzero term of largest value `M` is approximated by `∑_α c_α^p x^α` with `c_α ∈ L` close to `e_α`, whose value is below `C M` while its largest term has value `M`, against thickness. (iii) implies (i): the coordinates in a basis over the complete field `L̂^p` are bounded (`exists_valuation_coeff_le`). The monomials span `L̂` over `L̂^p`, because their span is closed and contains the dense subfield `L` (`span_image_eq_top`), so (ii) and (iii) both say that their number `p^r` is the dimension. Form (iv) is (iii) by Mac Lane's criterion for a `p`-basis (`preservesPIndep_of_isPBasis`). Forms (i), (v) and (vi) are equivalent by Proposition 18.4.4 (`isThick_tfae`), since the dual derivations are the partial derivatives `pBasisPartial`.
-/

universe u

namespace Singularity.Monomialization

open Charts Module Singularity.Algebra Singularity.Algebra.MacLaneCriterion
  Singularity.T3CompletionDegree
open scoped NNReal

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {p : ℕ}

/-- The valued field structure of a subfield `L` of `Ω` over `k`, from the absolute value of `Ω`. -/
@[instance_reducible]
noncomputable def valuedAbsVal (L : IntermediateField k (HahnSeries ℝ κ)) : Valued L ℝ≥0 :=
  Valued.mk' (absVal.comap (algebraMap L (HahnSeries ℝ κ)))

attribute [local instance] valuedAbsVal

variable {L : IntermediateField k (HahnSeries ℝ κ)} [(Valued.v : Valuation L ℝ≥0).IsNontrivial]

omit [(Valued.v : Valuation L ℝ≥0).IsNontrivial] in
/-- The value of `z ∈ L` in the completion is its absolute value in `Ω`. -/
theorem valued_coe_completion (z : L) :
    Valued.v (z : UniformSpace.Completion L) = absVal (z : HahnSeries ℝ κ) :=
  Valued.valuedCompletion_apply z

/-- Over a perfect field `k` of characteristic `p`, the ring `k K^p` is the field `K^p`. -/
theorem pSubring_eq_pthPowers {K : Type*} [Field K] [Algebra k K] [Fact p.Prime] [CharP k p]
    [PerfectField k] [CharP K p] : pSubring (K := K) k p = (pthPowers K p).toSubring := by
  rw [pSubring_eq_frobenius_range]
  ext x
  rw [Subfield.mem_toSubring, RingHom.mem_range, ← SetLike.mem_coe, coe_pthPowers_eq_range]
  rfl

/-- Theorem 16.4.2 of Volume 10, a step of the proof: the `p`-monomials of a finite `p`-basis `B` of `L` over a perfect field `k` span the completion `L̂` over `L̂^p`. -/
theorem span_pMonomial_completion [Fact p.Prime] [CharP k p] [PerfectField k] {B : Finset L}
    (hB : IsPBasis k p B) :
    Submodule.span (pthPowers (UniformSpace.Completion L) p)
      (Set.range fun α : B → Fin p => ((pMonomial B α : L) : UniformSpace.Completion L)) = ⊤ := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  have hspan : Submodule.span (pthPowers L p) (Set.range (pMonomial (p := p) B)) = ⊤ :=
    eq_top_iff.2 ((span_subring_eq_top_congr pSubring_eq_pthPowers _).1 hB.2)
  rw [show (fun α : B → Fin p => ((pMonomial B α : L) : UniformSpace.Completion L)) =
    UniformSpace.Completion.coeRingHom ∘ pMonomial (p := p) B from rfl, Set.range_comp]
  exact span_image_eq_top _ UniformSpace.Completion.denseRange_coe (Set.finite_range _) hspan

/-- Theorem 16.4.2 of Volume 10, (i) implies (iii): if the valuation of `L` has a thickness constant `C` for the finite `p`-basis `B`, then the `p`-monomials of `B` are linearly independent over `L̂^p`. -/
theorem IsThicknessConstant.linearIndependent_completion [hp : Fact p.Prime] [CharP k p]
    {B : Finset L} {C : ℝ≥0} (hB : IsPBasis k p B) (hC : IsThicknessConstant L p B C) :
    LinearIndependent (pthPowers (UniformSpace.Completion L) p)
      fun α : B → Fin p => ((pMonomial B α : L) : UniformSpace.Completion L) := by
  classical
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  have : Nontrivial (pSubring (K := L) k p) :=
    ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  let f : L →+* UniformSpace.Completion L := UniformSpace.Completion.coeRingHom
  have hv : ∀ z : L, Valued.v (f z) = absVal (z : HahnSeries ℝ κ) := valued_coe_completion
  set x : (B → Fin p) → UniformSpace.Completion L := fun α => f (pMonomial B α) with hx
  have hx0 : ∀ α, Valued.v (x α) ≠ 0 := fun α =>
    (Valuation.ne_zero_iff _).2 ((map_ne_zero f).2 (hB.1.ne_zero α))
  have hdense : ∀ (y : UniformSpace.Completion L) {γ : ℝ≥0}, 0 < γ →
      ∃ z : L, Valued.v (y - f z) < γ := fun y γ hγ => by
    let := rankOne (Valued.v : Valuation (UniformSpace.Completion L) ℝ≥0)
    let := Valued.toNormedField (UniformSpace.Completion L) ℝ≥0
    obtain ⟨z, hz⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt y
      (show (0 : ℝ) < γ by exact_mod_cast hγ)
    rw [dist_eq_norm, norm_eq] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hge : ∀ α, ∃ e, e ^ p = (g α : UniformSpace.Completion L) := fun α => by
    have h := (g α).2
    rwa [← SetLike.mem_coe, coe_pthPowers_eq_range] at h
  choose e he using hge
  have hsum : ∑ α, e α ^ p * x α = 0 := by
    rw [← hg]
    exact Finset.sum_congr rfl fun α _ => by rw [he]; rfl
  have hterm : ∀ α, e α ^ p * x α = 0 := by
    by_contra! hne
    obtain ⟨α₀, hα₀⟩ := hne
    set M := Finset.univ.sup fun α => Valued.v (e α ^ p * x α) with hM
    obtain ⟨β, -, hβ⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨α₀, Finset.mem_univ _⟩
      fun α => Valued.v (e α ^ p * x α)
    have hMβ : M = Valued.v (e β ^ p * x β) := hβ
    have hM0 : 0 < M := lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hα₀))
      (Finset.le_sup (f := fun α => Valued.v (e α ^ p * x α)) (Finset.mem_univ α₀))
    set ε := min M (C * M) with hε
    have hε0 : 0 < ε := lt_min hM0 (mul_pos hC.1 hM0)
    have hc : ∀ α, ∃ c : L, Valued.v ((f c - e α) ^ p * x α) < ε := fun α => by
      have hxα : 0 < Valued.v (x α) := zero_lt_iff.2 (hx0 α)
      obtain ⟨c, hc⟩ := hdense (e α) (lt_min one_pos (div_pos hε0 hxα))
      refine ⟨c, ?_⟩
      rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_sub_swap]
      calc Valued.v (e α - f c) ^ p * Valued.v (x α) ≤ Valued.v (e α - f c) * Valued.v (x α) := by
            gcongr
            exact pow_le_of_le_one zero_le (hc.le.trans (min_le_left _ _)) hp.out.ne_zero
        _ < ε := (lt_div_iff₀ hxα).1 (hc.trans_le (min_le_right _ _))
    choose c hc using hc
    have hsum' : f (∑ α, c α ^ p * pMonomial B α) = ∑ α, (f (c α) - e α) ^ p * x α := by
      simp only [sub_pow_char, sub_mul, Finset.sum_sub_distrib, hsum, sub_zero, map_sum, map_mul,
        map_pow]
      rfl
    have hlt : Valued.v (f (∑ α, c α ^ p * pMonomial B α)) < ε := by
      rw [hsum']
      exact Valuation.map_sum_lt _ hε0.ne' fun α _ => hc α
    have hβeq : Valued.v (f (c β ^ p * pMonomial B β)) = M := by
      rw [hMβ]
      refine Valuation.map_eq_of_sub_lt _ ?_
      have h : f (c β ^ p * pMonomial B β) - e β ^ p * x β = (f (c β) - e β) ^ p * x β := by
        rw [sub_pow_char, sub_mul, map_mul, map_pow]
      rw [h]
      exact (hc β).trans_le ((min_le_left _ _).trans hMβ.le)
    have h2 : C * M ≤ C * Finset.univ.sup
        (fun α => absVal ((c α ^ p * pMonomial B α : L) : HahnSeries ℝ κ)) := by
      gcongr
      rw [← hβeq, hv]
      exact Finset.le_sup (f := fun α => absVal ((c α ^ p * pMonomial B α : L) : HahnSeries ℝ κ))
        (Finset.mem_univ β)
    have h3 := h2.trans (hC.2 c)
    rw [← hv] at h3
    exact lt_irrefl _ (h3.trans_lt (hlt.trans_le (min_le_right _ _)))
  intro α
  have h := hterm α
  rw [mul_eq_zero, or_iff_left ((Valuation.ne_zero_iff _).1 (hx0 α)),
    pow_eq_zero_iff hp.out.ne_zero] at h
  exact Subtype.ext (by rw [← he α, h, zero_pow hp.out.ne_zero]; rfl)

/-- Theorem 16.4.2 of Volume 10, (iii) implies (i): if the `p`-monomials of the finite `p`-basis `B` of `L` are linearly independent over `L̂^p`, then the valuation of `L` has a thickness constant for `B`. -/
theorem exists_isThicknessConstant_of_linearIndependent_completion [Fact p.Prime] [CharP k p]
    {B : Finset L}
    (h : LinearIndependent (pthPowers (UniformSpace.Completion L) p)
      fun α : B → Fin p => ((pMonomial B α : L) : UniformSpace.Completion L)) :
    ∃ C, IsThicknessConstant L p B C := by
  classical
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  let f : L →+* UniformSpace.Completion L := UniformSpace.Completion.coeRingHom
  have hv : ∀ z : L, Valued.v (f z) = absVal (z : HahnSeries ℝ κ) := valued_coe_completion
  obtain ⟨C', hC'⟩ := exists_valuation_coeff_le h
  set X := Finset.univ.sup fun α : B → Fin p => Valued.v (f (pMonomial B α)) with hX
  refine ⟨(C' * X + 1)⁻¹, by positivity, fun c => ?_⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  refine Finset.sup_le fun α _ => ?_
  have h1 : Valued.v (f (c α) ^ p) ≤ C' * Valued.v (f (∑ β, c β ^ p * pMonomial B β)) := by
    refine (hC' (fun β => f (c β) ^ p) (fun β => pow_mem_pthPowers p _) α).trans_eq ?_
    rw [map_sum f]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow]
    rfl
  calc absVal ((c α ^ p * pMonomial B α : L) : HahnSeries ℝ κ)
        = Valued.v (f (c α) ^ p) * Valued.v (f (pMonomial B α)) := by
          rw [← hv, map_mul, map_pow, Valuation.map_mul]
    _ ≤ C' * Valued.v (f (∑ β, c β ^ p * pMonomial B β)) * X :=
          mul_le_mul' h1 (Finset.le_sup (f := fun α : B → Fin p => Valued.v (f (pMonomial B α)))
            (Finset.mem_univ α))
    _ = C' * X * absVal ((∑ β, c β ^ p * pMonomial B β : L) : HahnSeries ℝ κ) := by
          rw [hv]
          ring
    _ ≤ (C' * X + 1) * absVal ((∑ β, c β ^ p * pMonomial B β : L) : HahnSeries ℝ κ) := by
          gcongr
          exact le_self_add

/-- Theorem 16.4.2 of Volume 10, (ii) is equivalent to (iii): for a finite `p`-basis `B` of `L` over a perfect field `k`, `[L̂ : L̂^p] = [L : L^p]` exactly when the `p`-monomials of `B` are linearly independent over `L̂^p`. -/
theorem finrank_completion_eq_iff [Fact p.Prime] [CharP k p] [PerfectField k] {B : Finset L}
    (hB : IsPBasis k p B) :
    finrank (pthPowers (UniformSpace.Completion L) p) (UniformSpace.Completion L) =
        finrank (pthPowers L p) L ↔
      LinearIndependent (pthPowers (UniformSpace.Completion L) p)
        fun α : B → Fin p => ((pMonomial B α : L) : UniformSpace.Completion L) := by
  classical
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  have hL : finrank (pthPowers L p) L = p ^ B.card := by
    show finrank (pthPowers L p).toSubring L = _
    rw [← pSubring_eq_pthPowers (k := k)]
    exact finrank_pSubring_eq hB
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, span_pMonomial_completion hB,
    finrank_top, hL, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, eq_comm]

omit [(Valued.v : Valuation L ℝ≥0).IsNontrivial] in
/-- Theorem 16.4.2 of Volume 10, (iii) is equivalent to (iv): for a finite `p`-basis `B` of `L` over a perfect field `k`, the `p`-monomials of `B` are linearly independent over `L̂^p` exactly when `L̂/L` is separable in the sense of Definition 3.2.2. -/
theorem linearIndependent_completion_iff_preservesPIndep [Fact p.Prime] [CharP k p]
    [PerfectField k] {B : Finset L} (hB : IsPBasis k p B) :
    LinearIndependent (pthPowers (UniformSpace.Completion L) p)
        (fun α : B → Fin p => ((pMonomial B α : L) : UniformSpace.Completion L)) ↔
      PreservesPIndep p L (UniformSpace.Completion L) := by
  classical
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  have hB' : IsPBasis (⊥ : Subfield L) p B :=
    (isPBasis_congr (pSubring_eq_frobenius_range.trans (pSubring_bot p).symm) B).1 hB
  have hT : (pthPowers (UniformSpace.Completion L) p).toSubring =
      (frobenius (UniformSpace.Completion L) p).range := by
    ext x
    rw [Subfield.mem_toSubring, RingHom.mem_range, ← SetLike.mem_coe, coe_pthPowers_eq_range]
    rfl
  refine (linearIndependent_subring_congr hT _).trans ((isPIndependent_image_iff B).symm.trans ?_)
  exact ⟨preservesPIndep_of_isPBasis hB', fun h => IsPIndependent.image_of_preservesPIndep h hB'.1⟩

omit [(Valued.v : Valuation L ℝ≥0).IsNontrivial] in
open Classical in
/-- Theorem 16.4.2 of Volume 10, (i) is equivalent to (v): for a finite `p`-basis `B` of `L` over a perfect field `k`, with dual derivations `D b`, `b ∈ B`, the valuation of `L` is thick exactly when there is `C` with `|D_b g| ≤ C |g|` for all `b ∈ B` and `g ∈ L`. -/
theorem isThickValuation_iff_bounded_derivation [hp : Fact p.Prime] [CharP k p] [PerfectField k]
    {B : Finset L} (hB : IsPBasis k p B) {D : B → Derivation k L L}
    (hD : ∀ b b' : B, D b b' = if b = b' then 1 else 0) :
    IsThickValuation L p B ↔ ∃ C : ℝ≥0, ∀ (b : B) (g : L),
      absVal ((D b g : L) : HahnSeries ℝ κ) ≤ C * absVal (g : HahnSeries ℝ κ) := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have key : HasBoundedDerivations L ↔ ∀ b : B, ∃ C : ℝ≥0, ∀ g : L,
      absVal ((D b g : L) : HahnSeries ℝ κ) ≤ C * absVal (g : HahnSeries ℝ κ) := by
    have h := (isThick_tfae hB (absVal.comap (algebraMap L (HahnSeries ℝ κ)))).out 1 2
    simp only [← derivation_eq_pBasisPartial hB hD] at h
    exact h
  rw [← isThick_iff_isThickValuation hB, key]
  constructor
  · intro h
    choose C hC using h
    refine ⟨∑ b, C b, fun b g => (hC b g).trans ?_⟩
    gcongr
    exact Finset.single_le_sum (f := C) (fun _ _ => zero_le) (Finset.mem_univ b)
  · rintro ⟨C, hC⟩ b
    exact ⟨C, hC b⟩

open Classical in
/-- Theorem 16.4.2 of Volume 10. Let `k` be a perfect field of characteristic `p`, let `L` be a subfield of `Ω` over `k` with a nontrivial absolute value, let `B` be a finite `p`-basis of `L` over `k`, and let `D b`, `b ∈ B`, be the derivations dual to it. The following are equivalent: (i) the valuation of `L` is thick; (ii) `[L̂ : L̂^p] = [L : L^p]`; (iii) the `p`-monomials of `B` are linearly independent over `L̂^p`; (iv) `L̂/L` is separable in the sense of Definition 3.2.2; (v) there is `C` with `|D_b g| ≤ C |g|` for all `b` and `g`; (vi) every derivation of `L` over `k` is bounded. -/
theorem isThickValuation_tfae [Fact p.Prime] [CharP k p] [PerfectField k] {B : Finset L}
    (hB : IsPBasis k p B) {D : B → Derivation k L L}
    (hD : ∀ b b' : B, D b b' = if b = b' then 1 else 0) :
    List.TFAE [IsThickValuation L p B,
      finrank (pthPowers (UniformSpace.Completion L) p) (UniformSpace.Completion L) =
        finrank (pthPowers L p) L,
      LinearIndependent (pthPowers (UniformSpace.Completion L) p)
        fun α : B → Fin p => ((pMonomial B α : L) : UniformSpace.Completion L),
      PreservesPIndep p L (UniformSpace.Completion L),
      ∃ C : ℝ≥0, ∀ (b : B) (g : L),
        absVal ((D b g : L) : HahnSeries ℝ κ) ≤ C * absVal (g : HahnSeries ℝ κ),
      HasBoundedDerivations L] := by
  tfae_have 1 → 3 := fun ⟨_, _, hC⟩ => hC.linearIndependent_completion hB
  tfae_have 3 → 1 := fun h => ⟨hB, exists_isThicknessConstant_of_linearIndependent_completion h⟩
  tfae_have 2 ↔ 3 := finrank_completion_eq_iff hB
  tfae_have 3 ↔ 4 := linearIndependent_completion_iff_preservesPIndep hB
  tfae_have 1 ↔ 5 := isThickValuation_iff_bounded_derivation hB hD
  tfae_have 6 ↔ 1 := isThick_iff_isThickValuation hB
  tfae_finish

end Singularity.Monomialization
