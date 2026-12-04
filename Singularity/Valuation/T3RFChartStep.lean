/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3CaseAInfinite
import Singularity.Valuation.T3ChartDegreeBound
import Singularity.Valuation.T3ChartStepInput

/-!
# The chart step in Setting RF

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box D12 of the plan for (UP_m) when the value group is not finitely generated. It puts together links L2 to L9 of the note A11 for a field `K = k(x, w)` in Setting RF. The values of `x_1, ..., x_m` are free, `w` is transcendental over `K_0 = k(x)`, and the value group of `ν = v|K_0[X]` is not finitely generated. Then for each step `K/F` of degree `p` with a derivation `D'` that kills `F`, the field `F` has the property HR of Theorem 6.7.4.

## Main results

* `T3RFChartStep.hasFreeValues_comp_equiv`: free values along a change of the indices.
* `T3RFChartStep.eq_of_basis`: a basis of `ℤ^{m + n}` indexed by `Fin f ⊕ Fin n` has `f = m`.
* `T3RFChartStep.hasRationalHenselianSubfield_of_settingRF`: Theorem 6.7.4 in Setting RF. HR(`F`) holds for the restriction of `V` to `F`.

## The proof

The steps follow the note A11.

* L2: `T3SettingRF.settingRF` gives the facts of Setting RF (Definition 7.5.9, Lemma 7.5.10).
* L3: Proposition 7.5.22 (`T3CaseAInfinite.exists_isAdmissible_of_not_fg`, with the named hypothesis `LimitStepFacts` of Lemma 7.5.21) gives an infinite admissible sequence `Q`. Lemma 7.5.20 (`T3RFKeyChain.exists_isCaseA_coeff_mem`) gives one with coefficients in `L_0 = k[x^{±1}]`.
* L4: gap G4 (`T3ChartDegreeBound`) gives the degree bound `C` of `D'` and a level `n` with `d_n > C`. The polynomial `ψ = Q_{n+1}` has the least value of the monic polynomials of degree `d_{n+1}`, so `ν(ψ) < ν(Q_n^{e_n})` by Lemma 7.5.17. Proposition 7.5.27 (`T3AdaptedChart.exists_adapted_chart_principal`) gives the chart adapted to `D'`.
* L5 to L9: the chart has `m` parameters, because its cone basis is a basis of `ℤ^{m + n + 1}`. The values of the parameters are free (gap G1), and `T3ChartStepInput.hasRationalHenselianSubfield_of_chart_comp_equiv` (gaps G2 and G3) gives HR(`F`).

## The scope

* The main result has one named hypothesis, `LimitStepFacts` for `ν`. It is the named hypothesis of Lemma 7.5.21 (Lemma 3.46.13 of Chapter 3), and issue #673 allows it. `#print axioms` of the main results shows only `propext`, `Classical.choice` and `Quot.sound`.

## References

* The handbook, Volume 9, Section 7.5: Definition 7.5.9, Lemma 7.5.10, Lemma 7.5.17, Lemma 7.5.20, Lemma 7.5.21, Proposition 7.5.22 and Proposition 7.5.27; Section 6.7: Theorem 6.7.4.
* The research notes on Target T3: A11 (links L2 to L9) and D12-assembly-plan.md.
-/

open Polynomial IntermediateField IsLocalRing Module

universe u

namespace Singularity

namespace T3RFChartStep

open T3SettingRF T3RFKeyChain T2ChainM T3AdmissibleSequence T3KeyPolynomials T3CaseAInfinite
  T3ToricChart T3ToricChartData T3AdaptedChart T1DescentAssembly T3ChartGoodRing T3Assembly
  T3StepDerivationAlgebra T3GoodRingStepForm

section Index

/-- **Free values along a change of the indices.** -/
theorem hasFreeValues_comp_equiv {E : Type*} [Field E] {V : ValuationSubring E} {m f : ℕ}
    {z : Fin f → E} (hz : HasFreeValues V z) (e : Fin m ≃ Fin f) : HasFreeValues V (z ∘ e) := by
  intro a ha
  have hm : laurentMonomial z (a ∘ e.symm) = laurentMonomial (z ∘ e) a := by
    simp only [laurentMonomial, Function.comp_apply]
    rw [← e.prod_comp]
    simp only [Equiv.symm_apply_apply]
  have h := hz (a ∘ e.symm) (hm ▸ ha)
  funext i
  simpa using congrFun h (e i)

/-- **The number of parameters of the chart.** A basis of `ℤ^{m + n}` indexed by `Fin f ⊕ Fin n` has `f = m`. -/
theorem eq_of_basis {m n f : ℕ} (B : Basis (Fin f ⊕ Fin n) ℤ (Fin m ⊕ Fin n → ℤ)) : f = m := by
  have h := Module.finrank_eq_card_basis B
  rw [Module.finrank_fintype_fun_eq_card] at h
  simp only [Fintype.card_sum, Fintype.card_fin] at h
  omega

end Index

section Step

variable {p m : ℕ} {k K Ω : Type u} [Field k] [Field K] [Algebra k K] [CharP K p] [Field Ω]
  [IsAlgClosed Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
  {V : ValuationSubring K} {W : ValuationSubring Ω} [Algebra k V] [IsScalarTower k V K]
  {F : IntermediateField k K} {x : Fin m → K} {w : K}

/-- **Theorem 6.7.4 in Setting RF** (links L2 to L9 of the note A11). Let `V` have rank 1 and residue field `k`, let the values of `x_1, ..., x_m` be free, let `w` be transcendental over `K_0 = k(x)`, let `K = k(x, w)` have transcendence degree `m + 1`, and let the value group of `ν = rfValuation k V x w` not be finitely generated. Let `K/F` be a step of degree `p`, let `D' ≠ 0` kill `F` and map `w` and the `x_i` into `k[w, x]`, and let `P ⊆ {w, x_1, ..., x_m}` be a `p`-basis of `K`. Let `W` extend `V` to an algebraically closed field `Ω`. Then, with the named hypothesis `LimitStepFacts ν` of Lemma 7.5.21, HR(`F`) holds for the restriction of `V` to `F`. -/
theorem hasRationalHenselianSubfield_of_settingRF (hp : p.Prime)
    (hres : Function.Surjective (algebraMap k (ResidueField V))) (hVd : ringKrullDim V = 1)
    (hW : W.comap (algebraMap K Ω) = V) (hx : IsValueIndependent V x)
    (ht : Transcendental (adjoin k (Set.range x)) w) (hK : adjoin k (insert w (Set.range x)) = ⊤)
    (htr : Algebra.trdeg k K = m + 1) (H : LimitStepFacts (rfValuation k V x w))
    (hnfg : ¬ (valueGroup (rfValuation k V x w)).FG) (hF : IsPStep F K p)
    (D' : Derivation k K K) (hD'0 : D' ≠ 0) (hD'F : ∀ a ∈ F, D' a = 0)
    (hD : ∀ e ∈ insert w (Set.range x), D' e ∈ Algebra.adjoin k (insert w (Set.range x)))
    {P : Finset K} (hP : Singularity.Algebra.IsPBasis k p P)
    (hPX : ∀ b ∈ P, b = w ∨ ∃ i, b = x i) :
    HasRationalHenselianSubfield m k F (V.comap (algebraMap F K)) W := by
  classical
  let _ := rfAlgebra k x w
  obtain ⟨hrf, hu, hC, hsc, hv, hLspan, huL⟩ := settingRF hres hx ht
  have := hsc
  have : MulArchimedean V.ValueGroup := T5Bridge.mulArchimedean_valueGroup hVd
  obtain ⟨θ, hθ⟩ := exists_strictMono_nnreal V.ValueGroup
  have hk : ∀ c : k, algebraMap k K c ∈ V := fun c => by
    rw [IsScalarTower.algebraMap_apply k V K]
    exact (algebraMap k V c).2
  obtain ⟨Q₀, hQ₀⟩ := exists_isAdmissible_of_not_fg hrf hC H hnfg
  obtain ⟨Q, hA, hQL⟩ := exists_isCaseA_coeff_mem hVd hk hx ht hQ₀
  have hQL' : ∀ l, Q l ∈ liftsRing (laurentSubalgebra (k := k) hx.1).toSubring.subtype :=
    fun l => (lifts_iff_liftsRing _ _).1 ((lifts_iff_coeff_lifts _).2 fun i =>
      ⟨⟨_, mem_laurentSubalgebra_of_mem_laurentRing hx.1 (hQL l i)⟩, rfl⟩)
  obtain ⟨C₀, hD'C⟩ := T3ChartDegreeBound.exists_degree_bound hx.1 D' hD
  obtain ⟨n, hQn, hlevel⟩ := T3ChartDegreeBound.exists_level hrf hA C₀
  have hne : ∀ j : Fin (n + 1), aeval w (Q j) ≠ 0 := fun j h0 =>
    ht ⟨Q j, (hQn.monic j j.2).ne_zero, h0⟩
  let g : Fin m ⊕ Fin (n + 1) → Kˣ :=
    Sum.elim (fun i => Units.mk0 (x i) (hx.1 i)) fun j => Units.mk0 (aeval w (Q j)) (hne j)
  have hgu : ∀ i, ((g (Sum.inl i) : Kˣ) : K) = algebraMap (adjoin k (Set.range x))[X] K
      (C ((monomialHom hx.1 (Multiplicative.ofAdd (Pi.single i 1)) :
        (adjoin k (Set.range x))ˣ) : adjoin k (Set.range x))) := fun i => by
    rw [algebraMap_rfAlgebra, aeval_C, IntermediateField.algebraMap_apply, coe_monomialHom,
      toAdd_ofAdd]
    simp [g, laurentMonomial, Pi.single_apply]
  have hgQ : ∀ j : Fin (n + 1), ((g (Sum.inr j) : Kˣ) : K) =
      algebraMap (adjoin k (Set.range x))[X] K (Q j) := fun _ => rfl
  have hψv : rfValuation k V x w (Q (n + 1)) <
      rfValuation k V x w (Q n ^ idx (rfValuation k V x w) Q n) := by
    obtain ⟨-, -, -, q, hqm, hqd, hqv⟩ := exists_lt_pow_idx hrf hQn
    exact lt_of_le_of_lt ((hA (n + 2)).isLeast (n + 1) (by omega) q hqm hqd) hqv
  have hPX' : ∀ b ∈ P, b = algebraMap (adjoin k (Set.range x))[X] K X ∨
      ∃ i, b = ((g (Sum.inl i) : Kˣ) : K) := fun b hb =>
    (hPX b hb).imp (fun h => by rw [h, algebraMap_rfAlgebra, aeval_X]) fun ⟨i, hi⟩ => ⟨i, hi⟩
  obtain ⟨mexp, c, B, δ, -, hchart, ⟨Wc, hB⟩, -, -, hJ⟩ :=
    exists_adapted_chart_principal hθ hrf hu hv hQn hgu hgQ
      ((hA (n + 2)).monic (n + 1) (by omega)) ((hA (n + 2)).natDegree_eq (n + 1) (by omega)) hψv
      (laurentSubalgebra hx.1) hLspan huL (fun j _ => hQL' j) (hQL' (n + 1)) D' hD'0 C₀ hD'C
      hlevel hP hPX'
  -- The chart generates `K`: its monomials give the `x_i` and `Q_0(w) = w + c` with `c ∈ k(x)`.
  have hgen : IntermediateField.adjoin k (Set.range fun a : Fin m ⊕ Fin (n + 1) → ℤ =>
      ((evOf g (Multiplicative.ofAdd a) : Kˣ) : K)) = ⊤ := by
    have hgS : ∀ l, ((g l : Kˣ) : K) ∈ IntermediateField.adjoin k (Set.range
        fun a : Fin m ⊕ Fin (n + 1) → ℤ => ((evOf g (Multiplicative.ofAdd a) : Kˣ) : K)) :=
      fun l => IntermediateField.subset_adjoin k _ ⟨Pi.single l 1, by simp only [evOf_single]⟩
    have hK₀ : ∀ c : adjoin k (Set.range x), (c : K) ∈ IntermediateField.adjoin k (Set.range
        fun a : Fin m ⊕ Fin (n + 1) → ℤ => ((evOf g (Multiplicative.ofAdd a) : Kˣ) : K)) :=
      fun c => IntermediateField.adjoin_le_iff.2
        (Set.range_subset_iff.2 fun i => hgS (Sum.inl i)) c.2
    have hQ0 : Q 0 = X + C ((Q 0).coeff 0) := (hQn.monic 0 (by omega)).eq_X_add_C
      (by rw [hQn.natDegree_eq 0 (by omega), deg_zero])
    have hw : w = ((g (Sum.inr 0) : Kˣ) : K) - (((Q 0).coeff 0 : adjoin k (Set.range x)) : K) := by
      have h1 : ((g (Sum.inr 0) : Kˣ) : K) = aeval w (Q 0) := by simp [g]
      rw [h1]
      conv_rhs => arg 1; rw [hQ0]
      simp [IntermediateField.algebraMap_apply]
    rw [eq_top_iff, ← hK]
    refine IntermediateField.adjoin_le_iff.2 (Set.insert_subset_iff.2 ⟨?_,
      Set.range_subset_iff.2 fun i => hgS (Sum.inl i)⟩)
    rw [hw]
    exact sub_mem (hgS _) (hK₀ _)
  let e := finCongr (eq_of_basis B).symm
  exact T3ChartStepInput.hasRationalHenselianSubfield_of_chart_comp_equiv hp e hchart
    (Valuation.IsEquiv.refl) (T3ToricChart.adjoin_toricAlgebra_eq_top B (evOf g) hgen) htr
    (hasFreeValues_comp_equiv (hasFreeValues_chartX_evOf hθ Valuation.IsEquiv.refl hB) e) hF D'
    hD'F δ hJ hW hVd hres

end Step

end T3RFChartStep

end Singularity
