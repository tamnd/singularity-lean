/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Abhyankar.ResidueField
import Singularity.Monomialization.OneVariable.Approximant
import Singularity.Monomialization.OneVariable.Descent
import Singularity.Monomialization.OneVariable.Krasner

/-!
# The unit start

Proposition 15.4.6 of Volume 10 of the handbook. Let `(l, U)` be a state with `|U| = 1`. Then the residue `Ū` is algebraic over `κ_l` and `Ū ∉ κ_l`, and `(l, U)` has a Krasner pair. If `Ū` is separable over `κ_l`, every Krasner pair is in case T, and a monic lift `P` of the minimal polynomial of `Ū` over `κ_l` and its root `a` with `ā = Ū` give the Krasner pair `(a, 0)`. If `Ū` is inseparable over `κ_l`, every Krasner pair is in case W-in. No Krasner pair is in case W-out.

## Main results

* `IsState.residue_not_mem_residueField`: Proposition 15.4.6, `Ū ∉ κ_l`.
* `IsState.isAlgebraic_residue`: Proposition 15.4.6, `Ū` is algebraic over `κ_l`.
* `IsState.exists_isKrasnerPair_of_absVal_eq_one`: Proposition 15.4.6, for `Ω` algebraically closed `(l, U)` has a Krasner pair.
* `IsKrasnerPair.isCaseWIn_of_absVal_eq_one`: a Krasner pair with `j ≥ 1` is in case W-in.
* `IsKrasnerPair.not_isCaseWOut`: Proposition 15.4.6(c), no Krasner pair is in case W-out.
* `isSeparable_residue_of_isIsolatedSimpleRoot`: the residue of an isolated simple root at radius `1` of a monic polynomial with coefficients in `l` of absolute value at most `1` is separable over `κ_l`.
* `IsKrasnerPair.isSeparable_residue`: a Krasner pair `(a, 0)` forces `Ū` separable over `κ_l`.
* `IsKrasnerPair.isCaseT_of_isSeparable_residue`: Proposition 15.4.6(a), if `Ū` is separable over `κ_l`, every Krasner pair is in case T.
* `IsKrasnerPair.isCaseWIn_of_not_isSeparable_residue`: Proposition 15.4.6(b), if `Ū` is inseparable over `κ_l`, every Krasner pair is in case W-in.
* `absVal_le_one_of_aeval_eq_zero` and `exists_map_eq_prod_residue`: a root of a monic polynomial with coefficients of absolute value at most `1` has absolute value at most `1`, and the reduction of a monic polynomial whose roots have absolute value at most `1` is the product of the `Y - r̄` over its roots `r`.
* `IsState.isKrasnerPair_of_lift`: Proposition 15.4.6(a), the lift, for `Ω` algebraically closed `(a, 0)` is a Krasner pair with minimal polynomial `P`.

## Choices

The residue field `κ_l` is `residueField l`, the field of residues of the elements of `l` of absolute value at most `1`. The reduction of a polynomial with coefficients of absolute value at most `1` is taken through a lift to the ring `absVal.integer` of `Ω` and `integerResidueHom`. The book shows that the roots of the minimal polynomial `f` of `a` have pairwise distinct residues; the proof here uses only the simple root `a`: the bound of `IsIsolatedSimpleRoot.absVal_hasseDeriv_mul_pow_le` at radius `1` gives `|f'(a)| = 1`, so `ā` is a simple root of the reduction of `f`, and its minimal polynomial over `κ_l` is separable. In the lift, the reduction of `P` is stated coefficientwise, `P̄_i = (minpoly κ_l Ū)_i`, and the book's factorization argument for the irreducibility of `P` over `l^h` is replaced by the degree of the minimal polynomial of `a` over `l^h`, whose reduction over `κ_{l^h} = κ_l` has the root `Ū`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {l : IntermediateField k (HahnSeries ℝ κ)} {U a : HahnSeries ℝ κ} {p j : ℕ}

/-- **Proposition 15.4.6**, the residue: for a state `(l, U)` with `|U| = 1`, `Ū ∉ κ_l`. If `Ū = c̄` with `c ∈ l` and `|c| ≤ 1`, then `|U - c| < 1`, against the state condition. -/
theorem IsState.residue_not_mem_residueField (hs : IsState l U) (hU : absVal U = 1) :
    residue U ∉ residueField l := by
  rintro ⟨c, ⟨hc, hc1⟩, hcU⟩
  rcases hs.absVal_lt_or with h | ⟨-, h⟩
  · exact h.ne hU
  · exact (h c hc).not_gt (absVal_sub_lt_one_of_residue_eq hU.le hc1 hcU.symm)

/-- **Proposition 15.4.6**, the residue: for a state `(l, U)` with `|U| ≤ 1`, `Ū` is algebraic over `κ_l`. The residue field of `l(U)` contains `κ_l` and `Ū` and has the transcendence degree `s(l)` of `κ_l` over `k`, which is finite. -/
theorem IsState.isAlgebraic_residue (hs : IsState l U) (hU : absVal U ≤ 1) :
    IsAlgebraic (residueField l) (residue U) := by
  have hR : ∀ L : IntermediateField k (HahnSeries ℝ κ),
      IntermediateField.adjoin k (residueSet L) = residueField L :=
    fun L => IntermediateField.adjoin_self k (residueField L)
  have hle : residueField l ≤ residueField (adjoinOne l U) :=
    fun _ ⟨f, ⟨hf, hf1⟩, hr⟩ => ⟨f, ⟨le_adjoinOne l U hf, hf1⟩, hr⟩
  obtain ⟨-, hfin, -⟩ := ratRank_add_residueTrdeg_le hs.isFunctionFieldIn.1
  have htr := hs.residueTrdeg_eq
  unfold Charts.residueTrdeg at htr hfin
  rw [hR, hR] at htr
  rw [hR] at hfin
  exact isAlgebraic_of_trdeg_eq hle htr hfin (mem_residueField mem_adjoinOne_self hU)

/-- **Proposition 15.4.6**, existence of a pair: for `Ω` algebraically closed, `p ≥ 2` the characteristic exponent of `k` and a state `(l, U)` with `|U| = 1`, there is a Krasner pair. The element `0` has `|U - 0| = 1 = δ`, Lemma 15.4.4(a) gives `τ'` algebraic over `l` with `|U - τ'| < 1`, and Theorem 15.4.5 gives the pair. -/
theorem IsState.exists_isKrasnerPair_of_absVal_eq_one [IsAlgClosed κ]
    [IsAlgClosed (HahnSeries ℝ κ)] [ExpChar k p] (hp : 2 ≤ p) (hs : IsState l U)
    (hU : absVal U = 1) : ∃ a j, IsKrasnerPair p l U a j := by
  have hδ := hs.distance_eq_one hU
  obtain ⟨τ, hτ, hτU⟩ := hs.exists_isAlgebraic_absVal_sub_lt isAlgebraic_zero
    (le_of_eq (by rw [sub_zero, hU, hδ]))
  exact exists_krasnerPair hp hs (by rw [hδ]; exact one_pos) hτ hτU

/-- **Proposition 15.4.6**, pairs with `j ≥ 1`: a Krasner pair `(a, j)` with `j ≥ 1` for a state `(l, U)` with `|U| = 1` is in case W-in. By (K3) no `c ∈ l(a)` has `|U - c| < 1`, so `|U - c|` is `1` or `|c|`, a value of `l(a)`. -/
theorem IsKrasnerPair.isCaseWIn_of_absVal_eq_one (hK : IsKrasnerPair p l U a j)
    (hU : absVal U = 1) (hj : 1 ≤ j) : IsCaseWIn l U a j := by
  refine ⟨hj, fun c hc => ?_⟩
  have hδ := hK.isState.distance_eq_one hU
  have h1 : 1 ≤ absVal (U - c) := not_lt.1 fun hlt =>
    hK.isMinimalPowerApproximation.2.2 0 hj c
      ⟨hc, by rw [pow_zero, pow_one, pow_one, hδ]; exact hlt⟩
  rcases le_or_gt (absVal c) 1 with hc1 | hc1
  · refine ⟨1, one_mem _, one_ne_zero, ?_⟩
    rw [map_one]
    exact (le_antisymm ((Valuation.map_sub _ _ _).trans (max_le hU.le hc1)) h1).symm
  · have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hc1
    refine ⟨c, hc, hc0, ?_⟩
    rw [Valuation.map_sub_swap]
    exact (Valuation.map_eq_of_sub_lt _
      (by rw [sub_sub_cancel_left, Valuation.map_neg, hU]; exact hc1)).symm

/-- **Proposition 15.4.6(c)**, unit start: no Krasner pair for a state `(l, U)` with `|U| = 1` is in case W-out. -/
theorem IsKrasnerPair.not_isCaseWOut (hK : IsKrasnerPair p l U a j) (hU : absVal U = 1) :
    ¬ IsCaseWOut l U a j := fun ⟨hj, c, hc, hcv⟩ =>
  hcv ((hK.isCaseWIn_of_absVal_eq_one hU hj).2 c hc)

/-- Proof of Proposition 15.4.6, pairs with `j = 0`: let `Ω` be algebraically closed, `f ∈ Ω[Y]` monic of positive degree with coefficients in `l` of absolute value at most `1`, and `a` with `|a| ≤ 1` an isolated simple root of `f` at radius `1`. Then `ā` is separable over `κ_l`. By the bound on the Hasse derivatives at radius `1`, `|f'(a)| = 1`, so `ā` is a root of the reduction of `f` at which its derivative does not vanish. -/
theorem isSeparable_residue_of_isIsolatedSimpleRoot [IsAlgClosed (HahnSeries ℝ κ)]
    {f : (HahnSeries ℝ κ)[X]} (hfm : f.Monic) (hn : 1 ≤ f.natDegree) (hfl : ∀ i, f.coeff i ∈ l)
    (hcoef : ∀ i, absVal (f.coeff i) ≤ 1) (hiso : IsIsolatedSimpleRoot f a 1)
    (ha : absVal a ≤ 1) : IsSeparable (residueField l) (residue a) := by
  set O := (absVal : Valuation (HahnSeries ℝ κ) ℝ≥0).integer
  set K := residueField l
  -- The lift `F` of `f` to the ring `O` and its reduction.
  obtain ⟨F, hF⟩ := (mem_lifts f).1
    ((lifts_iff_coeff_lifts (f := O.subtype) f).2 fun n => ⟨⟨f.coeff n, hcoef n⟩, rfl⟩)
  let u : O := ⟨a, ha⟩
  have hev : ∀ H : O[X], ((H.eval u : O) : HahnSeries ℝ κ) = (H.map O.subtype).eval a :=
    fun H => by
      rw [eval_map]
      exact (eval₂_at_apply O.subtype u).symm
  have hres : ∀ H : O[X],
      (H.map integerResidueHom).eval (residue a) = residue ((H.map O.subtype).eval a) :=
    fun H => by
      rw [← hev, eval_map]
      exact eval₂_at_apply integerResidueHom u
  -- `|f'(a)| = 1`.
  have hd1 : absVal (f.derivative.eval a) = 1 := by
    refine le_antisymm ?_ ?_
    · rw [← hF, derivative_map, ← hev]
      exact (F.derivative.eval u).2
    · have hH := hiso.absVal_hasseDeriv_mul_pow_le hn
      rwa [hasseDeriv_natDegree_eq_C, hfm.leadingCoeff, eval_C, map_one, one_pow,
        one_mul] at hH
  -- The reduction of `F` has its coefficients in `κ_l`; its lift `G` to `κ_l`.
  obtain ⟨G, hG⟩ := (mem_lifts (F.map integerResidueHom)).1
    ((lifts_iff_coeff_lifts (f := algebraMap K κ) _).2 fun n => by
      refine ⟨⟨(F.map integerResidueHom).coeff n, ?_⟩, rfl⟩
      rw [coeff_map]
      change residue ((F.coeff n : O) : HahnSeries ℝ κ) ∈ residueField l
      have hFn : ((F.coeff n : O) : HahnSeries ℝ κ) = f.coeff n := by
        rw [← hF, coeff_map]
        rfl
      rw [hFn]
      exact mem_residueField (hfl n) (hcoef n))
  have hGr : aeval (residue a) G = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hG, hres, hF, hiso.2.2.1.eq_zero]
    exact residue_eq_zero_of_absVal_lt_one (by rw [map_zero]; exact one_pos)
  have hGd : aeval (residue a) (derivative G) ≠ 0 := by
    rw [aeval_def, eval₂_eq_eval_map, ← derivative_map, hG, derivative_map, hres, ← derivative_map,
      hF]
    exact residue_ne_zero_of_absVal_eq_one hd1
  -- A root of `G` at which `G'` does not vanish is separable.
  have hG0 : G ≠ 0 := by
    rintro rfl
    simp at hGd
  have hint : IsIntegral K (residue a) := IsAlgebraic.isIntegral ⟨G, hG0, hGr⟩
  obtain ⟨h, hh⟩ := minpoly.dvd K (residue a) hGr
  refine (separable_iff_derivative_ne_zero (minpoly.irreducible hint)).2 fun hd => hGd ?_
  rw [hh, derivative_mul, hd, zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul]

/-- **Proposition 15.4.6**, pairs with `j = 0` force `Ū` separable: let `Ω` be algebraically closed and `(a, 0)` a Krasner pair for a state `(l, U)` with `|U| = 1`. Then `Ū` is separable over `κ_l`. By (K3), `|U - a| < 1`, so `ā = Ū`, and the minimal polynomial of `a` over `l` has coefficients of absolute value at most `1` by (K1) and (H3), and `a` as an isolated simple root at radius `1` by (K2). -/
theorem IsKrasnerPair.isSeparable_residue [IsAlgClosed (HahnSeries ℝ κ)]
    (hK : IsKrasnerPair p l U a 0) (hU : absVal U = 1) :
    IsSeparable (residueField l) (residue U) := by
  have hδ := hK.isState.distance_eq_one hU
  have hUa : absVal (U - a) < 1 := by
    have h := hK.absVal_sub_lt
    rwa [hδ] at h
  have ha1 : absVal a = 1 :=
    (Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap, hU]; exact hUa)).trans hU
  have hra : residue a = residue U :=
    residue_eq_of_absVal_sub_lt_one (by rw [Valuation.map_sub_swap]; exact hUa)
  have hai := hK.isSeparable.isIntegral
  have hiso := hK.isIsolatedSimpleRoot
  rw [hδ, one_pow] at hiso
  have hfm : ((minpoly l a).map (algebraMap l (HahnSeries ℝ κ))).Monic := (minpoly.monic hai).map _
  have hn : 1 ≤ ((minpoly l a).map (algebraMap l (HahnSeries ℝ κ))).natDegree := by
    rw [(minpoly.monic hai).natDegree_map]
    exact minpoly.natDegree_pos hai
  have hfl : ∀ i, ((minpoly l a).map (algebraMap l (HahnSeries ℝ κ))).coeff i ∈ l := fun i => by
    rw [coeff_map]
    exact ((minpoly l a).coeff i).2
  have hcoef : ∀ i, absVal (((minpoly l a).map (algebraMap l (HahnSeries ℝ κ))).coeff i) ≤ 1 :=
    fun i => by
      rw [coeff_map]
      exact absVal_coeff_minpoly_le_one hK.isSeparable hK.natDegree_minpoly_henselizationIn
        ha1.le i
  rw [← hra]
  exact isSeparable_residue_of_isIsolatedSimpleRoot hfm hn hfl hcoef hiso ha1.le

/-- **Proposition 15.4.6(a)**: let `p` be the characteristic exponent of `k` and `(l, U)` a state with `|U| = 1` and `Ū` separable over `κ_l`. Then every Krasner pair `(a, j)` is in case T. For `j ≥ 1` and `q = p^j`, (K3) gives `|U^q - a| < 1`, so `ā = Ū^q`. As `Ū` is separable over `κ_l`, `Ū ∈ κ_l(Ū^q) ⊆ κ_{l(a)}`, so some `c ∈ l(a)` has `|U - c| < 1`, a level `0` approximant against (K3). -/
theorem IsKrasnerPair.isCaseT_of_isSeparable_residue [ExpChar k p]
    (hK : IsKrasnerPair p l U a j) (hU : absVal U = 1)
    (hsep : IsSeparable (residueField l) (residue U)) : IsCaseT j := by
  by_contra hj0
  have hj : 1 ≤ j := Nat.one_le_iff_ne_zero.2 hj0
  have hδ := hK.isState.distance_eq_one hU
  obtain ⟨-, ⟨ha, hUa⟩, hmin⟩ := hK.isMinimalPowerApproximation
  rw [hδ, one_pow] at hUa
  have hUq : absVal (U ^ p ^ j) = 1 := by rw [map_pow, hU, one_pow]
  have ha1 : absVal a ≤ 1 := by
    rw [show a = U ^ p ^ j - (U ^ p ^ j - a) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le hUq.le hUa.le)
  have hra : residue a = residue U ^ p ^ j := by
    rw [← residue_pow hU.le]
    exact (residue_eq_of_absVal_sub_lt_one hUa).symm
  set K := residueField l
  have : ExpChar K p := expChar_of_injective_algebraMap (algebraMap k K).injective p
  have hmem : residue U ∈ IntermediateField.adjoin K {residue U ^ p ^ j} := by
    rw [← IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_pow_of_isSeparable K κ hsep p j]
    exact IntermediateField.mem_adjoin_simple_self K (residue U)
  have hle : (IntermediateField.adjoin K {residue U ^ p ^ j}).restrictScalars k ≤
      residueField (adjoinOne l a) := by
    rw [IntermediateField.restrictScalars_adjoin]
    refine IntermediateField.adjoin_le_iff.2 (Set.union_subset ?_ ?_)
    · exact fun _ ⟨f, ⟨hf, hf1⟩, hr⟩ => ⟨f, ⟨le_adjoinOne l a hf, hf1⟩, hr⟩
    · rintro _ rfl
      rw [← hra]
      exact mem_residueField ha ha1
  obtain ⟨c, ⟨hc, hc1⟩, hcU⟩ := hle ((IntermediateField.mem_restrictScalars k).2 hmem)
  exact hmin 0 hj c ⟨hc, by
    rw [pow_zero, pow_one, pow_one, hδ]
    exact absVal_sub_lt_one_of_residue_eq hU.le hc1 hcU.symm⟩

/-- **Proposition 15.4.6(b)**: let `Ω` be algebraically closed and `(l, U)` a state with `|U| = 1` and `Ū` inseparable over `κ_l`. Then every Krasner pair `(a, j)` is in case W-in: `j = 0` would make `Ū` separable, and a pair with `j ≥ 1` is in case W-in. -/
theorem IsKrasnerPair.isCaseWIn_of_not_isSeparable_residue [IsAlgClosed (HahnSeries ℝ κ)]
    (hK : IsKrasnerPair p l U a j) (hU : absVal U = 1)
    (hsep : ¬ IsSeparable (residueField l) (residue U)) : IsCaseWIn l U a j := by
  refine hK.isCaseWIn_of_absVal_eq_one hU (Nat.one_le_iff_ne_zero.2 fun hj => hsep ?_)
  subst hj
  exact hK.isSeparable_residue hU


/-- A root `r ∈ Ω` of a monic polynomial over a subfield `E` of `Ω` with coefficients of absolute value at most `1` has `|r| ≤ 1`: it is integral over the ring `absVal.integer`. -/
theorem absVal_le_one_of_aeval_eq_zero {E : IntermediateField k (HahnSeries ℝ κ)} {f : E[X]}
    (hf : f.Monic) (hc : ∀ i, absVal (f.coeff i : HahnSeries ℝ κ) ≤ 1) {r : HahnSeries ℝ κ}
    (hr : aeval r f = 0) : absVal r ≤ 1 := by
  set O := (absVal : Valuation (HahnSeries ℝ κ) ℝ≥0).integer
  obtain ⟨F, hF, -, hFm⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts (f := O.subtype) (f.map (algebraMap E (HahnSeries ℝ κ)))).2
      fun n => ⟨⟨(f.map (algebraMap E (HahnSeries ℝ κ))).coeff n, by rw [coeff_map]; exact hc n⟩,
        rfl⟩) (hf.map _)
  refine (Valuation.integer.integers absVal).mem_of_integral ⟨F, hFm, ?_⟩
  rw [← eval_map]
  change eval r (F.map O.subtype) = 0
  rw [hF, eval_map_algebraMap]
  exact hr

/-- The reduction of a monic polynomial `f` over a subfield `E` of `Ω` whose roots in `Ω` have absolute value at most `1`, for `Ω` algebraically closed: there is `G` over `κ_E` with the residues of the coefficients of `f` as coefficients, and `G` is the product of the `Y - r̄` over the roots `r` of `f` in `Ω`. -/
theorem exists_map_eq_prod_residue [IsAlgClosed (HahnSeries ℝ κ)]
    {E : IntermediateField k (HahnSeries ℝ κ)} {f : E[X]} (hf : f.Monic)
    (hr : ∀ r ∈ (f.map (algebraMap E (HahnSeries ℝ κ))).roots, absVal r ≤ 1) :
    ∃ G : (residueField E)[X],
      (∀ i, algebraMap (residueField E) κ (G.coeff i) = residue (f.coeff i : HahnSeries ℝ κ)) ∧
      G.map (algebraMap (residueField E) κ) =
        (((f.map (algebraMap E (HahnSeries ℝ κ))).roots.map residue).map fun ρ => X - C ρ).prod := by
  set O := (absVal : Valuation (HahnSeries ℝ κ) ℝ≥0).integer
  set s := (f.map (algebraMap E (HahnSeries ℝ κ))).roots with hs
  -- The roots lie in `O`; the product `F` of the `Y - r` over `O` lifts `f`.
  set s' : Multiset O := s.attach.map fun r => ⟨r.1, hr r.1 r.2⟩
  have hs' : s'.map O.subtype = s := by
    rw [Multiset.map_map]
    exact Multiset.attach_map_val s
  set F : O[X] := (s'.map fun r => X - C r).prod
  have hfΩ : (s.map fun r => X - C r).prod = f.map (algebraMap E (HahnSeries ℝ κ)) :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hf.map _)
      (IsAlgClosed.splits _).natDegree_eq_card_roots.symm
  have hF : F.map O.subtype = f.map (algebraMap E (HahnSeries ℝ κ)) := by
    rw [← hfΩ, ← hs']
    simp only [F, Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def,
      Polynomial.map_sub, map_X, map_C]
  have hcoef : ∀ i, ((F.coeff i : O) : HahnSeries ℝ κ) = (f.coeff i : HahnSeries ℝ κ) :=
    fun i => by
      have h := congrArg (fun q => q.coeff i) hF
      simp only [coeff_map] at h
      exact h
  -- The reduction of `F` has its coefficients in `κ_E`.
  obtain ⟨G, hG⟩ := (mem_lifts (F.map integerResidueHom)).1
    ((lifts_iff_coeff_lifts (f := algebraMap (residueField E) κ) _).2 fun n => by
      refine ⟨⟨(F.map integerResidueHom).coeff n, ?_⟩, rfl⟩
      rw [coeff_map]
      change residue ((F.coeff n : O) : HahnSeries ℝ κ) ∈ residueField E
      rw [hcoef]
      exact mem_residueField (f.coeff n).2 (hcoef n ▸ (F.coeff n).2))
  refine ⟨G, fun i => ?_, ?_⟩
  · have h := congrArg (fun q => q.coeff i) hG
    simp only [coeff_map] at h
    exact h.trans (congrArg residue (hcoef i))
  · rw [hG, ← hs']
    simp only [F, Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def,
      Polynomial.map_sub, map_X, map_C]
    rfl

/-- **Proposition 15.4.6(a)**, the lift: let `Ω` be algebraically closed, `(l, U)` a state with `|U| = 1` and `Ū` separable over `κ_l`, `P ∈ l[Y]` monic with coefficients of absolute value at most `1` whose reduction is the minimal polynomial of `Ū` over `κ_l`, and `a` a root of `P` with `ā = Ū`. Then `(a, 0)` is a Krasner pair with minimal polynomial `P`. The roots of `P` have absolute value at most `1` and pairwise distinct residues, the roots of the reduction, so they are pairwise at distance `1`. The minimal polynomial `Q` of `a` over `l^h` divides `P`, and its reduction over `κ_{l^h} = κ_l` has the root `Ū`, so `deg Q ≥ deg P`: this is (K1). Krasner's lemma over `l^h(τ')` gives (K4). -/
theorem IsState.isKrasnerPair_of_lift [IsAlgClosed (HahnSeries ℝ κ)] (hs : IsState l U)
    (hU : absVal U = 1) (hsep : IsSeparable (residueField l) (residue U)) {P : l[X]}
    (hPm : P.Monic) (hP1 : ∀ i, absVal (P.coeff i : HahnSeries ℝ κ) ≤ 1)
    (hPg : ∀ i, residue (P.coeff i : HahnSeries ℝ κ) =
      ((minpoly (residueField l) (residue U)).coeff i : κ))
    (haP : aeval a P = 0) (hra : residue a = residue U) :
    IsKrasnerPair p l U a 0 ∧ minpoly l a = P := by
  have hPΩ0 : P.map (algebraMap l (HahnSeries ℝ κ)) ≠ 0 := (hPm.map _).ne_zero
  have hmem : ∀ r, r ∈ (P.map (algebraMap l (HahnSeries ℝ κ))).roots ↔ aeval r P = 0 :=
    fun r => by rw [mem_roots hPΩ0, IsRoot, eval_map_algebraMap]
  have hbd : ∀ r ∈ (P.map (algebraMap l (HahnSeries ℝ κ))).roots, absVal r ≤ 1 := fun r hr =>
    absVal_le_one_of_aeval_eq_zero hPm hP1 ((hmem r).1 hr)
  -- The reduction of `P` is the product of the `Y - r̄` over the roots `r` of `P`.
  obtain ⟨G, hGc, hGm⟩ := exists_map_eq_prod_residue hPm hbd
  have hgG : (minpoly (residueField l) (residue U)).map (algebraMap (residueField l) κ) =
      ((((P.map (algebraMap l (HahnSeries ℝ κ))).roots.map residue).map
        fun ρ => X - C ρ).prod) := by
    rw [← hGm]
    ext i
    rw [coeff_map, coeff_map]
    exact (hPg i).symm.trans (hGc i).symm
  -- The residues of the roots of `P` are pairwise distinct.
  have ht : ((P.map (algebraMap l (HahnSeries ℝ κ))).roots.map residue).Nodup := by
    have h := nodup_roots (Polynomial.Separable.map (f := algebraMap (residueField l) κ) hsep)
    rwa [hgG, roots_multiset_prod_X_sub_C] at h
  have hfar : ∀ r ∈ (P.map (algebraMap l (HahnSeries ℝ κ))).roots,
      ∀ r' ∈ (P.map (algebraMap l (HahnSeries ℝ κ))).roots, r ≠ r' → 1 ≤ absVal (r - r') :=
    fun r hr r' hr' hne => not_lt.1 fun h =>
      hne (Multiset.inj_on_of_nodup_map ht r hr r' hr' (residue_eq_of_absVal_sub_lt_one h))
  have has := (hmem a).2 haP
  have ha1 : absVal a ≤ 1 := hbd a has
  have hPsep : P.Separable := (separable_map _).1 ((nodup_roots_iff_of_splits hPΩ0
    (IsAlgClosed.splits _)).1 (Multiset.Nodup.of_map _ ht))
  have haint : IsIntegral l a := ⟨P, hPm, haP⟩
  -- (K1): the minimal polynomial `Q` of `a` over `l^h` has degree `deg P`.
  have hle := le_henselizationIn l
  have hQdvd : minpoly (henselizationIn l) a ∣ P.map (IntermediateField.inclusion hle).toRingHom :=
    minpoly.dvd _ a (by rw [aeval_def, eval₂_map]; exact haP)
  have hQroots : ∀ r : HahnSeries ℝ κ, aeval r (minpoly (henselizationIn l) a) = 0 →
      aeval r P = 0 := fun r hr => by
    obtain ⟨c, hc⟩ := hQdvd
    have h : aeval r (P.map (IntermediateField.inclusion hle).toRingHom) = 0 := by
      rw [hc, map_mul, hr, zero_mul]
    rw [aeval_def, eval₂_map] at h
    exact h
  have hHsep : IsSeparable (henselizationIn l) a := (hPsep.map).of_dvd hQdvd
  have hQm := minpoly.monic hHsep.isIntegral
  have hQmem : ∀ r, r ∈ ((minpoly (henselizationIn l) a).map
      (algebraMap (henselizationIn l) (HahnSeries ℝ κ))).roots ↔
      aeval r (minpoly (henselizationIn l) a) = 0 :=
    fun r => by rw [mem_roots (hQm.map _).ne_zero, IsRoot, eval_map_algebraMap]
  obtain ⟨G', -, hG'm⟩ := exists_map_eq_prod_residue hQm fun r hr =>
    hbd r ((hmem r).2 (hQroots r ((hQmem r).1 hr)))
  have hprod : ∀ t : Multiset κ, (t.map fun ρ => X - C ρ).prod ≠ 0 := fun t =>
    (monic_multiset_prod_of_monic _ _ fun _ _ => monic_X_sub_C _).ne_zero
  have hG'0 : G' ≠ 0 := fun h => hprod _ (by rw [← hG'm, h, Polynomial.map_zero])
  have hG'r : aeval (residue U) G' = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hG'm]
    refine isRoot_of_mem_roots ?_
    rw [roots_multiset_prod_X_sub_C, ← hra]
    exact Multiset.mem_map_of_mem residue ((hQmem a).2 (minpoly.aeval _ a))
  have hG'deg : G'.natDegree = (minpoly (henselizationIn l) a).natDegree := by
    rw [← natDegree_map (algebraMap (residueField (henselizationIn l)) κ), hG'm,
      natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map,
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map]
  have hgdeg : (minpoly (residueField l) (residue U)).natDegree = P.natDegree := by
    rw [← natDegree_map (algebraMap (residueField l) κ), hgG,
      natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map,
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map]
  have hKH : (minpoly (residueField (henselizationIn l)) (residue U)).natDegree =
      (minpoly (residueField l) (residue U)).natDegree := by
    have h : ∀ K₁ K₂ : IntermediateField k κ, K₁ = K₂ →
        (minpoly K₁ (residue U)).natDegree = (minpoly K₂ (residue U)).natDegree := by
      rintro _ _ rfl
      rfl
    exact h _ _ (residueField_henselizationIn l)
  have hPQ : P.natDegree ≤ (minpoly (henselizationIn l) a).natDegree := by
    rw [← hgdeg, ← hKH, ← hG'deg]
    exact natDegree_le_of_dvd (minpoly.dvd _ _ hG'r) hG'0
  have hml : minpoly l a ∣ P := minpoly.dvd l a haP
  have hlP : (minpoly l a).natDegree ≤ P.natDegree := natDegree_le_of_dvd hml hPm.ne_zero
  have hQl : (minpoly (henselizationIn l) a).natDegree ≤ (minpoly l a).natDegree := by
    have h := natDegree_le_of_dvd (minpoly_dvd_map_inclusion hle a)
      (Polynomial.map_ne_zero (minpoly.ne_zero haint))
    rwa [natDegree_map] at h
  have hPeq : P = minpoly l a :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic haint) hPm hml (by omega)
  -- (K2) to (K4).
  have hδ := hs.distance_eq_one hU
  have hUa : absVal (U - a) < 1 := absVal_sub_lt_one_of_residue_eq hU.le ha1 hra.symm
  refine ⟨⟨hs, by rw [hδ]; exact one_pos, ?_, by omega, ?_, ?_, fun τ' hτ' hτ'U => ?_⟩,
    hPeq.symm⟩
  · rw [IsSeparable, ← hPeq]
    exact hPsep
  · rw [← hPeq, hδ, pow_zero, pow_one]
    refine ⟨one_pos, hPΩ0, ?_, ?_, fun a' ha' hne => hfar a' ha' a has hne⟩
    · rw [IsRoot, eval_map_algebraMap]
      exact haP
    · rw [derivative_map, eval_map]
      exact hPsep.eval₂_derivative_ne_zero _ haP
  · refine ⟨by rw [hδ]; exact one_pos, ⟨mem_adjoinOne_self, ?_⟩, fun i hi => absurd hi i.not_lt_zero⟩
    rw [pow_zero, pow_one, pow_one, hδ]
    exact hUa
  · rw [hδ] at hτ'U
    have hH : IsHenselianIn absVal (adjoinOne (henselizationIn l) τ') := by
      rw [← henselizationIn_adjoinOne hτ']
      exact isHenselianIn_henselizationIn _
    refine mem_of_absVal_sub_lt hH (le_adjoinOne _ τ') mem_adjoinOne_self hHsep
      fun a' ha' hne => ?_
    have hτa : absVal (τ' - a) < 1 :=
      absVal_sub_lt_of_lt (by rw [Valuation.map_sub_swap]; exact hτ'U) hUa
    exact hτa.trans_le (hfar a has a' ((hmem a').2 (hQroots a' ha')) hne.symm)

end Singularity.Monomialization
