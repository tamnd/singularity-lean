/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.OrderPOperator
import Singularity.Flows.Proof.Level.Isometric.TowerDivision
import Singularity.Flows.Proof.Level.OrderPNilpotent

/-!
# Series fixed by an automorphism of order `p` in Artin-Schreier coordinates

This file is step Q4 of Lemma Q of the plan for Statement F (issue #1434). Let `τ` be a unit polydisc automorphism over a spherically complete field `P` of characteristic `p`, and let `V` be integral coordinates vanishing at the origin with `τ* V a₀ = V a₀ + π` and `τ* V b = V b` for `b ≠ a₀`, as given by `Singularity.Polydisc.exists_coords_of_orderP`. The Artin-Schreier family `W m = (X_m^p - π^(p-1) X_m)(V)` for `m = a₀` and `W m = V m` otherwise is fixed by `τ`, and so is every series `g(W)` with `g` bounded. Conversely, every bounded series fixed by `τ` is such a series `g(W)`, with `g` of the same sup norm.

## Main results

* `Singularity.Polydisc.comp_eq_subst`: the composition `f ∘ W` by `valuedSum` agrees with the formal substitution when the `W m` have constant terms `0`.
* `Singularity.Polydisc.comp_subst_of_comp_eq`: if `τ` fixes every `W m`, it fixes `g(W)` for bounded `g`.
* `Singularity.Polydisc.comp_subst_artinSchreierSubst`: `τ` fixes the Artin-Schreier family `W`.
* `Singularity.Polydisc.invariant_iff_of_orderP`: a bounded series is fixed by `τ` if and only if it is `g(W)` for a bounded `g`, and then `g` has its sup norm.

## Proof

When the `W m` have constant terms `0`, the coefficient of `X^u` in `W^v` vanishes for `|v| > |u|`, so the family defining a coefficient of `f ∘ W` has finite support and its sum is the finite sum of the formal substitution. Then `(g ∘ W) ∘ τ = g ∘ (W ∘ τ) = g ∘ W` by associativity of composition. In characteristic `p`, `τ* (V a₀^p - π^(p-1) V a₀) = (V a₀ + π)^p - π^(p-1) (V a₀ + π) = V a₀^p - π^(p-1) V a₀`.

For the converse, `W` is the substitution of the one-step tower `[AS_(a₀, π), V]`, so a bounded `f` is `Q(V a₀)` for a polynomial `Q` of degree below `p` with coefficients bounded series in `W`, and this expansion is unique. If `τ` fixes `f`, then `Q(V a₀ + π) = Q(V a₀)`, so by uniqueness `Q(x + π) = Q(x)`. Then `Q - Q(0)` has the `p` roots `k π`, `k < p`, in the domain of bounded series, so `Q` is the constant `Q(0)` and `f = Q(0)(W)`. The sup norm of `g(W)` is that of `g` since the tower is admissible.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j : ℕ}

/-- The composition `f ∘ W`, whose coefficients are sums `valuedSum` over the exponents `v`, is
the formal substitution `f(W)` when the `W m` have constant terms `0`: the coefficient of `X^u`
in `W^v` vanishes for `|v| > |u|`, so each of these families has finite support. -/
theorem comp_eq_subst {W : Fin j → MvPowerSeries (Fin j) P}
    (hW0 : ∀ m, constantCoeff (W m) = 0) (g : MvPowerSeries (Fin j) P) :
    comp w W g = subst W g := by
  classical
  ext u
  set F := (Finsupp.finite_of_degree_le (σ := Fin j) u.degree).toFinset
  have hF : ∀ v, v ∉ F → u.degree < v.degree := fun v hv => by
    simpa [F] using hv
  have hfin : ∀ v ∉ F, coeff v g * coeff u (v.prod fun i e => W i ^ e) = 0 := fun v hv => by
    rw [coeff_finsuppProd_eq_zero hW0 _ _ (hF v hv), mul_zero]
  change valuedSum w _ = _
  rw [(hasValuedSum_of_support_subset (w := w) F hfin).valuedSum_eq,
    coeff_subst (hasSubst_of_constantCoeff_zero hW0), finsum_eq_sum_of_support_subset _ ?_]
  · exact Finset.sum_congr rfl fun v _ => (smul_eq_mul _ _).symm
  · intro v hv
    by_contra hvF
    apply hv
    show coeff v g • coeff u (v.prod fun i e => W i ^ e) = 0
    rw [coeff_finsuppProd_eq_zero hW0 _ _ (hF v hvF), smul_zero]

/-- If a unit polydisc automorphism `τ` fixes every series of an integral family `W` with
constant terms `0`, then it fixes `g(W)` for every bounded series `g`. -/
theorem comp_subst_of_comp_eq (hsc : IsSphericallyComplete w) {τ W : Fin j → MvPowerSeries (Fin j) P}
    (hτ : IsUnitPolydiscAutomorphism w τ) (hW : ∀ m, HasIntegralCoeffs w (W m))
    (hW0 : ∀ m, constantCoeff (W m) = 0) (hWτ : ∀ m, comp w τ (W m) = W m)
    {g : MvPowerSeries (Fin j) P} (hg : IsUnitBounded w g) :
    comp w τ (subst W g) = subst W g := by
  have hW0' : ∀ m, w (constantCoeff (W m)) < 1 := fun m => by
    rw [hW0 m, map_zero]
    exact zero_lt_one
  rw [← comp_eq_subst hW0, ← comp_compFamily hsc hτ.1 hτ.2.1 hW hW0' hg,
    show compFamily w τ W = W from funext hWτ]

/-- In characteristic `p`, for integral coordinates `V` with constant terms `0`,
`τ* V a₀ = V a₀ + π` and `τ* V b = V b` for `b ≠ a₀`, the automorphism `τ` fixes the
Artin-Schreier family `W m = (X_m^p - π^(p-1) X_m)(V)` for `m = a₀` and `W m = V m` otherwise. -/
theorem comp_subst_artinSchreierSubst {p : ℕ} [Fact p.Prime] [CharP P p]
    (hsc : IsSphericallyComplete w) {τ V : Fin j → MvPowerSeries (Fin j) P}
    (hτ : IsUnitPolydiscAutomorphism w τ) (hV : ∀ m, HasIntegralCoeffs w (V m))
    (hV0 : ∀ m, constantCoeff (V m) = 0) {a₀ : Fin j} {π : P}
    (hVa : comp w τ (V a₀) = V a₀ + C π) (hVb : ∀ b, b ≠ a₀ → comp w τ (V b) = V b)
    (m : Fin j) :
    comp w τ (subst V (artinSchreierSubst p a₀ π m)) = subst V (artinSchreierSubst p a₀ π m) := by
  have hVs := hasSubst_of_constantCoeff_zero hV0
  by_cases hm : m = a₀
  · rw [hm]
    simp only [artinSchreierSubst, ↓reduceIte]
    rw [subst_sub hVs, subst_pow hVs, subst_mul hVs, subst_C, subst_X hVs]
    have hpow := comp_prod hsc hτ.1 hτ.2.1 (Finset.range p) fun _ _ => hV a₀
    simp only [Finset.prod_const, Finset.card_range] at hpow
    have : CharP (MvPowerSeries (Fin j) P) p := charP_of_injective_algebraMap' P p
    rw [comp_sub hsc hτ.1 hτ.2.1 ((hV a₀).pow p).isUnitBounded
        (IsGaussBounded.C_mul (hV a₀).isUnitBounded _),
      comp_C_mul hsc hτ.1 hτ.2.1 (hV a₀).isUnitBounded, hpow, hVa, add_pow_char, ← map_pow,
      mul_add, ← map_mul, pow_sub_one_mul (Fact.out : p.Prime).ne_zero]
    ring
  · simp only [artinSchreierSubst, hm, ↓reduceIte]
    rw [subst_X hVs]
    exact hVb m hm

/-- The substitution of the one-step tower `[AS_(a₀, π), V]` is the family `m ↦ AS_m(V)`. -/
theorem towerSubst_artinSchreier_aut (p : ℕ) (a₀ : Fin j) (π : P)
    (V : Fin j → MvPowerSeries (Fin j) P) :
    towerSubst p [TowerStep.artinSchreier a₀ π, TowerStep.aut V] =
      fun m => subst V (artinSchreierSubst p a₀ π m) := by
  funext m
  show subst (fun m => subst X (V m)) (artinSchreierSubst p a₀ π m) = _
  simp only [subst_X_self]

/-- The monomials of the one-step tower `[AS_(a₀, π), V]` are the powers `V a₀ ^ s`, `s < p`. -/
theorem towerMonomial_artinSchreier_aut (p : ℕ) (a₀ : Fin j) (π : P)
    (V : Fin j → MvPowerSeries (Fin j) P) (ρ : Fin 1 → Fin p) :
    towerMonomial p [TowerStep.artinSchreier a₀ π, TowerStep.aut V] ρ = V a₀ ^ (ρ 0 : ℕ) := by
  show subst X (V a₀) ^ (ρ 0 : ℕ) * 1 = _
  rw [subst_X_self, mul_one]

/-- **Series fixed by an automorphism of order `p`.** Over a spherically complete field of
characteristic `p`, let `τ` be a unit polydisc automorphism and `V` coordinates of the closed unit
polydisc vanishing at the origin with `τ* V a₀ = V a₀ + π` and `τ* V b = V b` for `b ≠ a₀`, where
`0 < |π| < 1`. A bounded series `f` is fixed by `τ` if and only if `f = g(W)` for the
Artin-Schreier family `W m = (X_m^p - π^(p-1) X_m)(V)` and a bounded series `g`, and then `g`
has the sup norm of `f`. -/
theorem invariant_iff_of_orderP {p : ℕ} [Fact p.Prime] [CharP P p]
    (hsc : IsSphericallyComplete w) {τ V : Fin j → MvPowerSeries (Fin j) P}
    (hτ : IsUnitPolydiscAutomorphism w τ) {a₀ : Fin j} {π : P} (hπ0 : π ≠ 0) (hπ1 : w π < 1)
    (hV : IsUnitPolydiscAutomorphism w V) (hV0 : ∀ m, constantCoeff (V m) = 0)
    (hVa : comp w τ (V a₀) = V a₀ + C π) (hVb : ∀ b, b ≠ a₀ → comp w τ (V b) = V b)
    {f : MvPowerSeries (Fin j) P} (hf : IsUnitBounded w f) :
    comp w τ f = f ↔ ∃ g, IsUnitBounded w g ∧
      f = subst (fun m => subst V (artinSchreierSubst p a₀ π m)) g ∧
        unitNorm w g = unitNorm w f := by
  classical
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set W : Fin j → MvPowerSeries (Fin j) P := fun m => subst V (artinSchreierSubst p a₀ π m)
    with hW_def
  have hl : IsAdmissibleTower w [TowerStep.artinSchreier a₀ π, TowerStep.aut V] := by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hπ1
    · exact ⟨hV, hV0⟩
  have hW : towerSubst p [TowerStep.artinSchreier a₀ π, TowerStep.aut V] = W :=
    towerSubst_artinSchreier_aut p a₀ π V
  have hWi : ∀ m, HasIntegralCoeffs w (W m) ∧ constantCoeff (W m) = 0 := fun m =>
    hW ▸ hasIntegralCoeffs_towerSubst hp hl m
  have hWτ : ∀ m, comp w τ (W m) = W m :=
    comp_subst_artinSchreierSubst hsc hτ (fun m => hV.1 m) hV0 hVa hVb
  have hfix : ∀ {g : MvPowerSeries (Fin j) P}, IsUnitBounded w g → comp w τ (subst W g) = subst W g :=
    fun hg => comp_subst_of_comp_eq hsc hτ (fun m => (hWi m).1) (fun m => (hWi m).2) hWτ hg
  refine ⟨fun hinv => ?_, fun ⟨g, hg, hfg, _⟩ => hfg ▸ hfix hg⟩
  -- the ring `S` of bounded series, the substitution `ψ = (· ∘ W)` and `T = τ*` on it
  let S := unitBounded (Fin j) w
  let ψ : S →+* S := ((substAlgHom (hasSubst_of_constantCoeff_zero fun m => (hWi m).2)).toRingHom.comp
    S.subtype).codRestrict _ fun a =>
      show IsUnitBounded w _ by simpa [coe_substAlgHom] using (unitNorm_subst_le hWi a.2).1
  have hψ : ∀ a : S, (ψ a : MvPowerSeries (Fin j) P) = subst W (a : MvPowerSeries (Fin j) P) :=
    fun a => by simp [ψ, coe_substAlgHom]
  let T : S →+* S :=
    { toFun := fun a => ⟨comp w τ a, IsUnitBounded.comp hτ.1 a.2⟩
      map_one' := Subtype.ext (comp_one (w := w) τ)
      map_mul' := fun a b => Subtype.ext (comp_mul hsc hτ.1 hτ.2.1 a.2 b.2)
      map_zero' := Subtype.ext (by simpa using comp_C hsc hτ.1 hτ.2.1 (0 : P))
      map_add' := fun a b => Subtype.ext (comp_add hsc hτ.1 hτ.2.1 a.2 b.2) }
  let v : S := ⟨V a₀, (show HasIntegralCoeffs w (V a₀) from hV.1 a₀).isUnitBounded⟩
  let c : S := ⟨C π, (hasIntegralCoeffs_C hπ1.le).isUnitBounded⟩
  have hψc : ψ c = c := Subtype.ext ((hψ c).trans (subst_C _))
  have hTψ : T.comp ψ = ψ := RingHom.ext fun a => Subtype.ext ((congrArg (comp w τ) (hψ a)).trans
    ((hfix a.2).trans (hψ a).symm))
  have hTv : T v = v + c := Subtype.ext hVa
  -- a polynomial of degree below `p` over `S` evaluated at `V a₀` is a sum along the tower
  have hsum : ∀ R : Polynomial S, R.natDegree < p →
      ((R.eval₂ ψ v : S) : MvPowerSeries (Fin j) P) =
        ∑ ρ : Fin 1 → Fin p, subst (towerSubst p [TowerStep.artinSchreier a₀ π, TowerStep.aut V])
          ((R.coeff (ρ 0) : S) : MvPowerSeries (Fin j) P) *
            towerMonomial p [TowerStep.artinSchreier a₀ π, TowerStep.aut V] ρ := by
    intro R hR
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin p)) _
      (fun s : Fin p => subst W ((R.coeff s : S) : MvPowerSeries (Fin j) P) * V a₀ ^ (s : ℕ))
      fun ρ => congrArg₂ (· * ·) (by rw [hW]; rfl) (towerMonomial_artinSchreier_aut p a₀ π V ρ),
      Fin.sum_univ_eq_sum_range (fun i => subst W ((R.coeff i : S) : MvPowerSeries (Fin j) P) *
        V a₀ ^ i) p, Polynomial.eval₂_eq_sum_range' ψ hR]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by rw [hψ]
  -- uniqueness of the expansion along the tower
  have h0 : unitNorm w (0 : MvPowerSeries (Fin j) P) = 0 :=
    le_antisymm (unitNorm_le_of_forall le_rfl fun t => by simp) (unitNorm_nonneg _)
  have huniq : ∀ R : Polynomial S, R.natDegree < p → R.eval₂ ψ v = 0 → R = 0 := by
    intro R hR hR0
    refine Polynomial.ext fun s => ?_
    rw [Polynomial.coeff_zero]
    by_cases hs : s < p
    · have hg : ∀ ρ : Fin 1 → Fin p,
          IsUnitBounded w ((R.coeff (ρ 0) : S) : MvPowerSeries (Fin j) P) := fun ρ =>
        (R.coeff (ρ 0)).2
      have h := unitNorm_le_unitNorm_sum_towerMonomial (p := p) hl
        (g := fun ρ : Fin 1 → Fin p => ((R.coeff (ρ 0) : S) : MvPowerSeries (Fin j) P)) hg
        (fun _ => ⟨s, hs⟩)
      have h' : unitNorm w ((R.coeff s : S) : MvPowerSeries (Fin j) P) ≤
          unitNorm w ((R.eval₂ ψ v : S) : MvPowerSeries (Fin j) P) := by
        rw [hsum R hR]
        exact h
      rw [hR0, ZeroMemClass.coe_zero, h0] at h'
      refine Subtype.ext (MvPowerSeries.ext fun t => ?_)
      have ht := IsUnitBounded.coeff_le (R.coeff s).2 t
      rw [le_antisymm h' (unitNorm_nonneg _)] at ht
      rw [ZeroMemClass.coe_zero, map_zero]
      exact (Valuation.zero_iff w).1 (by exact_mod_cast le_antisymm ht (NNReal.coe_nonneg _))
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  -- the expansion of `f`
  obtain ⟨g, hg, hfg⟩ := exists_eq_sum_towerMonomial (p := p) hsc hl hf
  obtain ⟨Q, hQdef⟩ : ∃ Q : Polynomial S,
      Q = ∑ ρ : Fin 1 → Fin p, Polynomial.monomial (ρ 0 : ℕ) (⟨g ρ, hg ρ⟩ : S) := ⟨_, rfl⟩
  have hQ : Q.natDegree < p := by
    rw [hQdef]
    have := Polynomial.natDegree_sum_le_of_forall_le (s := Finset.univ)
      (fun ρ : Fin 1 → Fin p => Polynomial.monomial (ρ 0 : ℕ) (⟨g ρ, hg ρ⟩ : S)) (n := p - 1)
      fun ρ _ => (Polynomial.natDegree_monomial_le _).trans (Nat.le_sub_one_of_lt (ρ 0).2)
    have := (Fact.out : p.Prime).pos
    omega
  have hfQ : ((Q.eval₂ ψ v : S) : MvPowerSeries (Fin j) P) = f := by
    rw [hfg, hQdef, Polynomial.eval₂_finsetSum]
    push_cast
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Polynomial.eval₂_monomial]
    push_cast
    rw [hψ, hW, towerMonomial_artinSchreier_aut p a₀ π V ρ]
  -- `τ*` acts on the expansion by the translation `V a₀ ↦ V a₀ + π`
  have hτQ : Q.eval₂ ψ (v + c) = Q.eval₂ ψ v := by
    have h := Polynomial.hom_eval₂ (p := Q) (f := ψ) (g := T) (x := v)
    rw [hTψ, hTv] at h
    rw [← h]
    exact Subtype.ext ((congrArg (comp w τ) hfQ).trans (hinv.trans hfQ.symm))
  have htaylor : Polynomial.taylor c Q = Q := by
    refine sub_eq_zero.1 (huniq _ ?_ ?_)
    · exact (Polynomial.natDegree_sub_le _ _).trans_lt
        (max_lt (by rwa [Polynomial.natDegree_taylor]) hQ)
    · rw [Polynomial.eval₂_sub, Polynomial.taylor_apply, Polynomial.eval₂_comp,
        Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C, hψc, hτQ, sub_self]
  -- `Q - Q(0)` has the `p` roots `k π`, `k < p`, so `Q` is constant
  have hroot : ∀ k : ℕ, Q.eval (((k : ℕ) : S) * c) = Q.eval 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← Polynomial.taylor_eval, htaylor, ih]
  have hinj : Function.Injective fun k : Fin p => ((k : ℕ) : S) * c := by
    intro k k' hkk
    have h := congrArg (fun x : S => constantCoeff (x : MvPowerSeries (Fin j) P)) hkk
    push_cast at h
    simp only [c, map_mul, map_natCast, constantCoeff_C] at h
    have h' := (CharP.natCast_eq_natCast P p).1 (mul_right_cancel₀ hπ0 h)
    rw [Nat.ModEq, Nat.mod_eq_of_lt k.2, Nat.mod_eq_of_lt k'.2] at h'
    exact Fin.ext h'
  have : IsDomain (MvPowerSeries (Fin j) P) := NoZeroDivisors.to_isDomain _
  have hconst : Q = Polynomial.C (Q.eval 0) := by
    refine sub_eq_zero.1 (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj
      (fun k => by simp [hroot]) ?_)
    rw [Fintype.card_fin]
    exact (Polynomial.natDegree_sub_le _ _).trans_lt
      (max_lt hQ (by rw [Polynomial.natDegree_C]; exact (Fact.out : p.Prime).pos))
  -- conclusion
  have hfe : f = subst W ((Q.eval 0 : S) : MvPowerSeries (Fin j) P) := by
    rw [← hfQ]
    conv_lhs => rw [hconst]
    rw [Polynomial.eval₂_C, hψ]
  refine ⟨_, (Q.eval 0).2, hfe, ?_⟩
  rw [hfe, ← hW, unitNorm_subst_towerSubst (p := p) hl (Q.eval 0).2]

end Polydisc

end Singularity
