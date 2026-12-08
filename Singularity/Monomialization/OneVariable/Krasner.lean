/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Induction.ContinuityOfRoots
import Singularity.Monomialization.Induction.Krasner
import Singularity.Monomialization.OneVariable.Cases

/-!
# Krasner approximation

Theorem 15.4.5 of Volume 10 of the handbook, in one big field `Ω = κ((t^ℝ))` with `Ω` algebraically closed: a state `(l, U)` with distance `δ > 0` that has an algebraic element `τ` with `|U - τ| < δ` has a Krasner pair.

## Main definitions

* `FrobeniusBarycentre k κ p`: Theorem 15.3.5, an open disc witness of degree `p^j m'` with `p ∤ m'` gives a level `j` approximant.

## Main results

* `exists_isSeparable_pow`: some `p`-power of an algebraic element is separable.
* `absVal_pow_sub_pow`: `|x^q - y^q| = |x - y|^q` for `q` a power of the characteristic exponent.
* `exists_decompositionField`: Steps 1 and 2 of the book's proof, the fixed field `E'` of the subgroup `H`.
* `exists_isRoot_near`: continuity of roots over a dense subfield, a root of a monic polynomial over `G` is near a root of a monic polynomial over `F` when `F` is dense in `G`.
* `exists_isSeparable_near`: Step 3 of the book's proof, an element separable over `l` near an element separable over `l^h`, from `exists_isRoot_near` and `isSeparable_of_mem_adjoinOne`.
* `exists_krasnerPair`: Theorem 15.4.5.

## The proof

The proof is the book's. Put `E₀ = l^h` and `δ = dist(U, l)`. A power `t = τ^r`, `r = p^e`, is separable over `E₀`. Let `M` be the splitting field of the minimal polynomial of `t` over `E₀` in `Ω`, a finite Galois extension of `E₀`, and `H` the subgroup of the `σ ∈ Gal(M/E₀)` with `|σ t - t| < δ^r`; the elements of `Gal(M/E₀)` are isometries by (H3). Over the fixed field `E'` of `H`, the conjugates of `t` are the `σ t`, `σ ∈ H`, so the conjugates of `τ` stay within `δ` of `τ`. If `dist(U, E') < δ` there is a level `0` approximant in `E'`; otherwise the minimal polynomial of `τ` over `E'` is an open disc witness, and Theorem 15.3.5 gives an approximant. A level `j` approximant `a₀ ∈ E'` of least level is moved to a root `a` of a monic `f ∈ l[Y]` by (H1) and continuity of roots, and Krasner's lemma (H4) over `E₀` gives `E₀(a) = E₀(a₀) ⊆ E'`. A conjugate `a'` of `a` with `|a' - a| < δ^q` is `σ a` for some `σ ∈ Gal(M/E₀)`; then `σ` moves `t` by less than `δ^r`, so `σ ∈ H` and `a' = a`. The last condition (K4) is Krasner's lemma applied to `τ'^q`.

The book extends `σ` to the algebraic closure of `E₀` in Step 5. Here the computation is done inside `M` with the elements `t^q` and `a^r` of `M`, which avoids the extension.

## What is not proved

Theorem 15.3.5, the Frobenius barycentre, is the named input `FrobeniusBarycentre`; the book proves it.
-/

open Polynomial
open scoped NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

variable (k κ) in
/-- Theorem 15.3.5, the Frobenius barycentre, in the big field `Ω = κ((t^ℝ))`: let `E` be a subfield of `Ω` with `ρ = dist(U, E) > 0`, and let `g` be an open disc witness for `U` over `E` of degree `m = p^j m'` with `p ∤ m'`. Then `E` contains a level `j` approximant of `U`: there is `b ∈ E` with `|U^q - b| < ρ^q`, where `q = p^j`. The book proves it, and the main line does not prove it yet. -/
def FrobeniusBarycentre (p : ℕ) : Prop :=
  ∀ (E : IntermediateField k (HahnSeries ℝ κ)) (U : HahnSeries ℝ κ) (g : Polynomial E) (j m : ℕ),
    IsOpenDiscWitness E U g → g.natDegree = p ^ j * m → ¬ p ∣ m →
      ∃ b, IsPowerApproximant p E U (distance E U) j b

/-- Let `F` be a field of characteristic exponent `p` and `x` integral over `F`. Then some power `x^(p^e)` is separable over `F`. -/
theorem exists_isSeparable_pow {F A : Type*} [Field F] [Field A] [Algebra F A] (p : ℕ)
    [ExpChar F p] {x : A} (hx : IsIntegral F x) : ∃ e : ℕ, IsSeparable F (x ^ p ^ e) := by
  obtain ⟨g, hg, e, he⟩ := (minpoly.irreducible hx).hasSeparableContraction p
  refine ⟨e, hg.of_dvd (minpoly.dvd F _ ?_)⟩
  rw [← expand_aeval, he, minpoly.aeval]

/-- If `p` is the characteristic exponent of `k`, then `|x^q - y^q| = |x - y|^q` in `Ω` for `q = p^j`. -/
theorem absVal_pow_sub_pow (p : ℕ) [ExpChar k p] (x y : HahnSeries ℝ κ) (j : ℕ) :
    absVal (x ^ p ^ j - y ^ p ^ j) = absVal (x - y) ^ p ^ j := by
  have : ExpChar (HahnSeries ℝ κ) p :=
    expChar_of_injective_algebraMap (algebraMap k (HahnSeries ℝ κ)).injective p
  rw [← sub_pow_expChar_pow x y j, map_pow]

/-- If `p` is the characteristic exponent of `k` and `q = p^j`, then `|x^q - y^q| < ρ^q` exactly when `|x - y| < ρ`. -/
theorem absVal_pow_sub_pow_lt_iff (p : ℕ) [ExpChar k p] (x y : HahnSeries ℝ κ) (j : ℕ)
    (ρ : ℝ≥0) : absVal (x ^ p ^ j - y ^ p ^ j) < ρ ^ p ^ j ↔ absVal (x - y) < ρ := by
  rw [absVal_pow_sub_pow (k := k) p]
  exact pow_lt_pow_iff_left₀ zero_le zero_le (pow_pos (expChar_pos k p) j).ne'

/-- For subfields `E ≤ F` of `Ω` and `x` integral over `E`, the minimal polynomial of `x` over `F` divides that over `E`, read in `F[X]`. -/
theorem minpoly_dvd_map_inclusion {E F : IntermediateField k (HahnSeries ℝ κ)} (h : E ≤ F)
    (x : HahnSeries ℝ κ) :
    minpoly F x ∣ (minpoly E x).map (IntermediateField.inclusion h).toRingHom :=
  minpoly.dvd F x (by
    rw [aeval_def, eval₂_map]
    exact minpoly.aeval E x)

/-- The ultrametric inequality in the form used below: if `|x - y| < ρ` and `|y - z| < ρ`, then `|x - z| < ρ`. -/
theorem absVal_sub_lt_of_lt {x y z : HahnSeries ℝ κ} {ρ : ℝ≥0} (hxy : absVal (x - y) < ρ)
    (hyz : absVal (y - z) < ρ) : absVal (x - z) < ρ := by
  have h := Valuation.map_add absVal (x - y) (y - z)
  rw [sub_add_sub_cancel] at h
  exact h.trans_lt (max_lt hxy hyz)

/-- Let `M` be a normal intermediate field of `L/K`, let `x ∈ M`, and let `y ∈ L` be a root of the minimal polynomial of `x` over `K`. Then `y = σ x` for some `K`-automorphism `σ` of `M`. -/
theorem exists_algEquiv_apply_eq_of_aeval {K L : Type*} [Field K] [Field L] [Algebra K L]
    {M : IntermediateField K L} [Normal K M] (x : M) {y : L} (h : aeval y (minpoly K x) = 0) :
    ∃ σ : M ≃ₐ[K] M, ((σ x : M) : L) = y := by
  have hx : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  obtain ⟨y', rfl⟩ := (Normal.splits' x).mem_range_of_isRoot
    (Polynomial.map_ne_zero (minpoly.ne_zero hx)) (i := algebraMap M L) (x := y) (by
      rw [IsRoot, Polynomial.map_map, ← IsScalarTower.algebraMap_eq, eval_map_algebraMap]
      exact h)
  rw [aeval_algebraMap_apply, map_eq_zero] at h
  obtain ⟨σ, hσ⟩ := isConjRoot_iff_exists_algEquiv.1 (isConjRoot_of_aeval_eq_zero hx h).symm
  exact ⟨σ, by rw [hσ]; rfl⟩

/-- **Step 3 of the proof of Theorem 15.4.5**, the degrees: let `a₀` be separable over `l^h`, and let `a` be a root of a monic `f ∈ l[Y]` whose degree is the degree of `a₀` over `l^h`. If `a₀ ∈ l^h(a)`, then `a` is separable over `l`, it has the same degree over `l` and over `l^h`, and `a ∈ l^h(a₀)`. -/
theorem isSeparable_of_mem_adjoinOne {l : IntermediateField k (HahnSeries ℝ κ)}
    {a₀ a : HahnSeries ℝ κ} (ha₀ : IsSeparable (henselizationIn l) a₀) {f : l[X]} (hfm : f.Monic)
    (hfn : f.natDegree = (minpoly (henselizationIn l) a₀).natDegree) (haf : aeval a f = 0)
    (ha₀a : a₀ ∈ adjoinOne (henselizationIn l) a) :
    IsSeparable l a ∧ (minpoly (henselizationIn l) a).natDegree = (minpoly l a).natDegree ∧
      a ∈ adjoinOne (henselizationIn l) a₀ := by
  set K := henselizationIn l
  have halg : IsAlgebraic l a := ⟨f, hfm.ne_zero, haf⟩
  -- `l^h(a₀) ⊆ l^h(a)` and `[l^h(a) : l^h] ≤ deg f = [l^h(a₀) : l^h]`.
  set ι := (IntermediateField.inclusion (le_henselizationIn l)).toRingHom
  have haK : IsIntegral K a := (isAlgebraic_of_le (le_henselizationIn l) halg).isIntegral
  have hdvdK : minpoly K a ∣ f.map ι := minpoly.dvd K a (by
    rw [aeval_def, eval₂_map]
    exact haf)
  have hdegK : (minpoly K a).natDegree ≤ (minpoly K a₀).natDegree :=
    (natDegree_le_of_dvd hdvdK (Polynomial.map_ne_zero hfm.ne_zero)).trans
      (by rw [natDegree_map, hfn])
  have : FiniteDimensional K (IntermediateField.adjoin K {a}) :=
    IntermediateField.adjoin.finiteDimensional haK
  have hle' : IntermediateField.adjoin K {a₀} ≤ IntermediateField.adjoin K {a} := by
    rw [adjoinOne_eq_adjoin_restrictScalars] at ha₀a
    exact IntermediateField.adjoin_simple_le_iff.2 ((IntermediateField.mem_restrictScalars k).1 ha₀a)
  have heq : IntermediateField.adjoin K {a₀} = IntermediateField.adjoin K {a} :=
    IntermediateField.eq_of_le_of_finrank_eq hle' (le_antisymm
      (IntermediateField.finrank_le_of_le_right hle') (by
        rw [IntermediateField.adjoin.finrank haK, IntermediateField.adjoin.finrank ha₀.isIntegral]
        exact hdegK))
  have hmemK : a ∈ IntermediateField.adjoin K {a₀} :=
    heq ▸ IntermediateField.mem_adjoin_simple_self K a
  have hdegKn : (minpoly K a).natDegree = (minpoly K a₀).natDegree := by
    rw [← IntermediateField.adjoin.finrank haK, ← heq,
      IntermediateField.adjoin.finrank ha₀.isIntegral]
  have hfK : f.map ι = minpoly K a := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic haK)
    (hfm.map _) hdvdK (by rw [natDegree_map, hfn, hdegKn])
  -- Separability: `a` lies in the separable extension `l^h(a₀)` of `l^h`.
  have hsepK : IsSeparable K a := by
    have := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K (HahnSeries ℝ κ)).2 ha₀
    have hy := Algebra.IsSeparable.isSeparable K (⟨a, hmemK⟩ : IntermediateField.adjoin K {a₀})
    unfold IsSeparable at hy ⊢
    rwa [show a = (IntermediateField.adjoin K {a₀}).val ⟨a, hmemK⟩ from rfl,
      minpoly.algHom_eq _ (IntermediateField.adjoin K {a₀}).val.injective]
  have hfsep : f.Separable := (separable_map ι).1 (hfK ▸ hsepK)
  refine ⟨hfsep.of_dvd (minpoly.dvd l a haf), le_antisymm ?_ ?_, ?_⟩
  · exact (natDegree_le_of_dvd (minpoly_dvd_map_inclusion (le_henselizationIn l) a)
      (Polynomial.map_ne_zero (minpoly.ne_zero halg.isIntegral))).trans (natDegree_map _).le
  · exact (natDegree_le_of_dvd (minpoly.dvd l a haf) hfm.ne_zero).trans (hfn.trans hdegKn.symm).le
  · rw [adjoinOne_eq_adjoin_restrictScalars]
    exact (IntermediateField.mem_restrictScalars k).2 hmemK

/-- **Step 3 of the proof of Theorem 15.4.5**, the coefficients: let `F` and `G` be subfields of `Ω` such that every element of `G` is a limit of elements of `F`. Then a monic `f₀ ∈ G[Y]` is approximated within `ε > 0` in the Gauss norm by a monic `f ∈ F[Y]` of the same degree. The book uses it for `G = l^h` and `F = l`, by (H1). -/
theorem exists_monic_gaussNorm_sub_le {F G : IntermediateField k (HahnSeries ℝ κ)}
    (hG : ∀ z ∈ G, ∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ F, absVal (z - c) < ε)
    {f₀ : G[X]} (hf₀ : f₀.Monic) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ f : F[X], f.Monic ∧ f.natDegree = f₀.natDegree ∧
      gaussNorm absVal 1 (f₀.map (algebraMap G (HahnSeries ℝ κ)) -
        f.map (algebraMap F (HahnSeries ℝ κ))) ≤ ε := by
  classical
  set n := f₀.natDegree
  have hc : ∀ i, ∃ c ∈ F, absVal ((f₀.coeff i : HahnSeries ℝ κ) - c) < ε := fun i =>
    hG _ (f₀.coeff i).2 ε hε
  choose c hcl hc using hc
  set g : F[X] := ∑ i ∈ Finset.range n, C (⟨c i, hcl i⟩ : F) * X ^ i
  have hsum : ∀ j, g.coeff j = if j < n then ⟨c j, hcl j⟩ else 0 := fun j => by
    simp only [g, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  have hdeg : g.degree < (n : WithBot ℕ) :=
    (degree_lt_iff_coeff_zero _ _).2 fun m hm => by simp [hsum, not_lt.2 hm]
  have hfm : (X ^ n + g).Monic := monic_X_pow_add hdeg
  have hfn : (X ^ n + g).natDegree = n := by
    rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  have hcoeff : ∀ j, (X ^ n + g).coeff j =
      if j < n then ⟨c j, hcl j⟩ else if j = n then 1 else 0 := fun j => by
    rw [coeff_add, coeff_X_pow, hsum]
    split_ifs <;> first | omega | simp
  refine ⟨X ^ n + g, hfm, hfn, Finset.sup_le fun j _ => ?_⟩
  rw [one_pow, mul_one, coeff_sub, coeff_map, coeff_map, hcoeff j]
  split_ifs with h1 h2
  · exact (hc j).le
  · rw [h2, hf₀.coeff_natDegree, map_one, map_one, sub_self, map_zero]
    exact zero_le
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero, map_zero, sub_self, map_zero]
    exact zero_le

variable [IsAlgClosed (HahnSeries ℝ κ)]

/-- **Steps 1 and 2 of the proof of Theorem 15.4.5**, the fixed field `E'`: let `t ∈ Ω` be separable over `l^h` and `ρ > 0`. Let `M` be the splitting field in `Ω` of the minimal polynomial of `t` over `l^h`, and `E'` the fixed field of the subgroup of the `σ ∈ Gal(M/l^h)` with `|σ t - t| < ρ`. Then `l^h ⊆ E'`, every element of `E'` is separable over `l^h`, every conjugate `x` of `t` over `E'` has `|x - t| < ρ`, and for `a ∈ E'` and a conjugate `a' ≠ a` over `l^h` there is a conjugate `t'` of `t` with `|t' - t| ≥ ρ` and `|t'^m - a'^n| = |t^m - a^n|` for all `m, n`. -/
theorem exists_decompositionField (l : IntermediateField k (HahnSeries ℝ κ))
    {t : HahnSeries ℝ κ} (ht : IsSeparable (henselizationIn l) t) {ρ : ℝ≥0} (hρ : 0 < ρ) :
    ∃ E : IntermediateField k (HahnSeries ℝ κ), henselizationIn l ≤ E ∧
      (∀ x ∈ E, IsSeparable (henselizationIn l) x) ∧
      (∀ x, aeval x (minpoly E t) = 0 → absVal (x - t) < ρ) ∧
      ∀ a ∈ E, ∀ a', IsConjRoot (henselizationIn l) a a' → a' ≠ a →
        ∃ t' : HahnSeries ℝ κ, ρ ≤ absVal (t' - t) ∧
          ∀ m n : ℕ, absVal (t' ^ m - a' ^ n) = absVal (t ^ m - a ^ n) := by
  classical
  set K := henselizationIn l
  obtain ⟨M, hM⟩ : ∃ M : IntermediateField K (HahnSeries ℝ κ),
      M = IntermediateField.adjoin K ((minpoly K t).rootSet (HahnSeries ℝ κ)) := ⟨_, rfl⟩
  have : (minpoly K t).IsSplittingField K M :=
    hM ▸ IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional K M := IsSplittingField.finiteDimensional M (minpoly K t)
  have : IsGalois K M := IsGalois.of_separable_splitting_field (p := minpoly K t) ht
  have hq0 : minpoly K t ≠ 0 := minpoly.ne_zero ht.isIntegral
  have htM : t ∈ M := hM ▸ IntermediateField.subset_adjoin K _
    ((mem_rootSet_of_ne hq0).2 (minpoly.aeval K t))
  set tM : M := ⟨t, htM⟩
  -- The elements of `M` are separable over `K`, and the `K`-automorphisms of `M` are isometries.
  have hsepM : ∀ y : M, IsSeparable K (y : HahnSeries ℝ κ) := fun y => by
    have hy := Algebra.IsSeparable.isSeparable K y
    unfold IsSeparable at hy ⊢
    rwa [show (y : HahnSeries ℝ κ) = M.val y from rfl, minpoly.algHom_eq M.val M.val.injective]
  have hiso : ∀ (σ : M ≃ₐ[K] M) (y : M),
      absVal ((σ y : M) : HahnSeries ℝ κ) = absVal (y : HahnSeries ℝ κ) := fun σ y => by
    have hc : IsConjRoot K (y : HahnSeries ℝ κ) ((σ y : M) : HahnSeries ℝ κ) := by
      change minpoly K (M.val y) = minpoly K (M.val (σ y))
      rw [minpoly.algHom_eq M.val M.val.injective, minpoly.algHom_eq M.val M.val.injective]
      exact (minpoly.algHom_eq (σ : M →ₐ[K] M) σ.injective y).symm
    simpa using absVal_aeval_eq_of_isConjRoot_henselizationIn l (hsepM y) hc X
  have hiso' : ∀ (σ : M ≃ₐ[K] M) (y z : M),
      absVal (((σ y : M) : HahnSeries ℝ κ) - ((σ z : M) : HahnSeries ℝ κ)) =
        absVal ((y : HahnSeries ℝ κ) - (z : HahnSeries ℝ κ)) :=
    fun σ y z => by
      have := hiso σ (y - z)
      rwa [map_sub, AddSubgroupClass.coe_sub, AddSubgroupClass.coe_sub] at this
  -- The subgroup `H` of the `σ` that move `t` by less than `ρ`.
  let H : Subgroup (M ≃ₐ[K] M) :=
    { carrier := {σ | absVal (((σ tM : M) : HahnSeries ℝ κ) - t) < ρ}
      mul_mem' := fun {σ σ'} hσ hσ' => by
        simp only [Set.mem_ofPred_eq, AlgEquiv.mul_apply] at hσ hσ' ⊢
        have e : ((σ (σ' tM) : M) : HahnSeries ℝ κ) - t =
            (((σ (σ' tM) : M) : HahnSeries ℝ κ) - ((σ tM : M) : HahnSeries ℝ κ)) +
              (((σ tM : M) : HahnSeries ℝ κ) - t) := by ring
        rw [e]
        exact (Valuation.map_add _ _ _).trans_lt (max_lt (by rw [hiso']; exact hσ') hσ)
      one_mem' := by simpa [tM] using hρ
      inv_mem' := fun {σ} hσ => by
        simp only [Set.mem_ofPred_eq] at hσ ⊢
        have := hiso' σ (σ⁻¹ tM) tM
        rw [show σ (σ⁻¹ tM) = tM from σ.apply_symm_apply tM] at this
        rw [← this, Valuation.map_sub_swap]
        exact hσ }
  set E : IntermediateField k (HahnSeries ℝ κ) :=
    ((IntermediateField.fixedField H).map M.val).restrictScalars k with hE
  have hmemE : ∀ {x}, x ∈ E ↔ ∃ y ∈ IntermediateField.fixedField H, (y : HahnSeries ℝ κ) = x :=
    fun {x} => by
      rw [hE, IntermediateField.mem_restrictScalars, IntermediateField.mem_map]
      rfl
  refine ⟨E, fun c hc => ?_, fun x hx => ?_, fun x hx => ?_, fun a ha a' haa' hne => ?_⟩
  · exact (IntermediateField.mem_restrictScalars k).2
      (((IntermediateField.fixedField H).map M.val).algebraMap_mem ⟨c, hc⟩)
  · obtain ⟨y, -, rfl⟩ := hmemE.1 hx
    exact hsepM y
  · -- The polynomial `∏_{σ ∈ H} (X - σ t)` has coefficients in `E` and vanishes at `t`.
    set PM : M[X] := ∏ σ : H, (X - C ((σ : M ≃ₐ[K] M) tM))
    have hPM : ∀ τ ∈ H, ∀ n, τ (PM.coeff n) = PM.coeff n := by
      intro τ hτ n
      have hmap : PM.map (τ : M →+* M) = PM := by
        simp only [PM, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
        exact Fintype.prod_equiv (Equiv.mulLeft (⟨τ, hτ⟩ : H)) _ _ fun σ => rfl
      conv_rhs => rw [← hmap]
      rw [coeff_map]
      rfl
    obtain ⟨Q, hQ⟩ : PM.map M.val.toRingHom ∈ Polynomial.lifts (algebraMap E (HahnSeries ℝ κ)) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [coeff_map]
      exact ⟨⟨_, hmemE.2 ⟨PM.coeff n,
        (IntermediateField.mem_fixedField_iff _ _).2 fun τ hτ => hPM τ hτ n, rfl⟩⟩, rfl⟩
    have heval : ∀ z : HahnSeries ℝ κ, aeval z Q =
        ∏ σ : H, (z - (((σ : M ≃ₐ[K] M) tM : M) : HahnSeries ℝ κ)) := fun z => by
      rw [aeval_def, ← eval_map, ← coe_mapRingHom, hQ]
      simp [PM, Polynomial.map_prod, eval_prod]
    have hQt : aeval t Q = 0 := by
      rw [heval]
      exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp [tM])
    obtain ⟨c, hc⟩ := minpoly.dvd E t hQt
    have hQx : aeval x Q = 0 := by rw [hc, map_mul, hx, zero_mul]
    rw [heval, Finset.prod_eq_zero_iff] at hQx
    obtain ⟨σ, -, hσ⟩ := hQx
    rw [sub_eq_zero.1 hσ]
    exact σ.2
  · -- A conjugate `a'` of `a` lies in `M` and is `σ a` for a `σ ∈ Gal(M/K)`.
    obtain ⟨aM, haM, rfl⟩ := hmemE.1 ha
    have hroot : aeval a' (minpoly K aM) = 0 := by
      rw [← minpoly.algHom_eq M.val M.val.injective aM]
      exact haa'.aeval_eq_zero
    obtain ⟨σ, hσ⟩ := exists_algEquiv_apply_eq_of_aeval aM hroot
    refine ⟨((σ tM : M) : HahnSeries ℝ κ), not_lt.1 fun hlt => hne ?_, fun m n => ?_⟩
    · have hfix := ((IntermediateField.mem_fixedField_iff _ _).1 haM) σ hlt
      rw [← hσ, hfix]
    · have := hiso σ (tM ^ m - aM ^ n)
      change absVal (M.val (σ (tM ^ m - aM ^ n))) = absVal (M.val (tM ^ m - aM ^ n)) at this
      simp only [map_sub, map_pow] at this
      rw [← hσ]
      exact this

/-- **Continuity of roots over a dense subfield**: let `F` and `G` be subfields of `Ω` such that every element of `G` is a limit of elements of `F`, let `f₀ ∈ G[Y]` be monic of positive degree with a root `α`, and let `γ > 0`. Then there are a monic `f ∈ F[Y]` of the same degree and a root `a` of `f` with `|a - α| < γ`. The coefficients of `f` are close to those of `f₀` (`exists_monic_gaussNorm_sub_le`), and (H9) moves `α` to a root of `f`. -/
theorem exists_isRoot_near {F G : IntermediateField k (HahnSeries ℝ κ)}
    (hG : ∀ z ∈ G, ∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ F, absVal (z - c) < ε)
    {f₀ : G[X]} (hf₀ : f₀.Monic) (hn : 0 < f₀.natDegree) {α : HahnSeries ℝ κ}
    (hα : aeval α f₀ = 0) {γ : ℝ≥0} (hγ : 0 < γ) :
    ∃ f : F[X], f.Monic ∧ f.natDegree = f₀.natDegree ∧
      ∃ a : HahnSeries ℝ κ, aeval a f = 0 ∧ absVal (a - α) < γ := by
  set n := f₀.natDegree
  obtain ⟨B, hB⟩ : ∃ B : ℝ≥0, B = max 1 (absVal α) ^ n := ⟨_, rfl⟩
  have hB1 : 0 < B + 1 := add_pos_of_nonneg_of_pos zero_le one_pos
  obtain ⟨f, hfm, hfn, hgauss⟩ :=
    exists_monic_gaussNorm_sub_le hG hf₀ (div_pos (pow_pos hγ n) hB1 : 0 < γ ^ n / (B + 1))
  obtain ⟨a, ha, hle⟩ := exists_isRoot_valuation_sub_pow_le
    (absVal : Valuation (HahnSeries ℝ κ) ℝ≥0) (hf₀.map (algebraMap G (HahnSeries ℝ κ)))
    (hfm.map (algebraMap F (HahnSeries ℝ κ)))
    (by rw [natDegree_map, natDegree_map, hfn]) (by rw [natDegree_map, hfn]; exact hn.ne')
    (IsAlgClosed.splits _) (by rwa [IsRoot, eval_map_algebraMap])
  rw [natDegree_map, hfn, ← hB] at hle
  refine ⟨f, hfm, hfn, a, by rwa [IsRoot, eval_map_algebraMap] at ha,
    lt_of_pow_lt_pow_left₀ n zero_le (hle.trans_lt ?_)⟩
  calc _ ≤ γ ^ n / (B + 1) * B := mul_le_mul_left hgauss B
    _ = γ ^ n * B / (B + 1) := div_mul_eq_mul_div _ _ _
    _ < γ ^ n := (div_lt_iff₀ hB1).2 (mul_lt_mul_of_pos_left (lt_add_one B) (pow_pos hγ n))

/-- **Step 3 of the proof of Theorem 15.4.5**, the move to `l`: let `a₀ ∈ Ω` be separable over `l^h` and `γ > 0`. Then there is `a` separable over `l` with `|a - a₀| < γ`, with `l^h(a) = l^h(a₀)`, and with minimal polynomials of the same degree over `l` and over `l^h`. The element `a` is a root of a monic `f ∈ l[Y]` whose coefficients are close to those of the minimal polynomial of `a₀` over `l^h` (by (H1) and continuity of roots), and Krasner's lemma (H4) gives `a₀ ∈ l^h(a)`. -/
theorem exists_isSeparable_near (l : IntermediateField k (HahnSeries ℝ κ)) {a₀ : HahnSeries ℝ κ}
    (ha₀ : IsSeparable (henselizationIn l) a₀) {γ : ℝ≥0} (hγ : 0 < γ) :
    ∃ a : HahnSeries ℝ κ, IsSeparable l a ∧
      (minpoly (henselizationIn l) a).natDegree = (minpoly l a).natDegree ∧
      a ∈ adjoinOne (henselizationIn l) a₀ ∧ absVal (a - a₀) < γ := by
  classical
  set K := henselizationIn l
  set f₀ := minpoly K a₀
  set n := f₀.natDegree
  have hn : 0 < n := minpoly.natDegree_pos ha₀.isIntegral
  have hf₀ : f₀.Monic := minpoly.monic ha₀.isIntegral
  -- `γ'` is at most `γ` and at most the distance from `a₀` to its other conjugates.
  obtain ⟨γ', hγ', hγ'γ, hγ'b⟩ : ∃ γ' : ℝ≥0, 0 < γ' ∧ γ' ≤ γ ∧
      ∀ b, aeval b f₀ = 0 → b ≠ a₀ → γ' ≤ absVal (a₀ - b) := by
    set S : Finset ℝ≥0 := insert γ
      (((f₀.aroots (HahnSeries ℝ κ)).toFinset.erase a₀).image fun b => absVal (a₀ - b))
    have hS : S.Nonempty := ⟨γ, Finset.mem_insert_self _ _⟩
    refine ⟨S.min' hS, (Finset.lt_min'_iff S hS).2 fun x hx => ?_,
      S.min'_le _ (Finset.mem_insert_self _ _), fun b hb hne => S.min'_le _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_erase.2
          ⟨hne, Multiset.mem_toFinset.2 (mem_aroots.2 ⟨hf₀.ne_zero, hb⟩)⟩)))⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hγ
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
      exact (Valuation.pos_iff _).2 (sub_ne_zero.2 (Finset.ne_of_mem_erase hb).symm)
  -- A root `a` of a monic `f ∈ l[Y]` is within `γ'` of `a₀`, by (H1) and continuity of roots.
  obtain ⟨f, hfm, hfn, a, haf, hlt⟩ := exists_isRoot_near
    (fun z hz ε hε => exists_absVal_sub_lt_of_mem_henselizationIn hz hε) hf₀ hn
    (minpoly.aeval K a₀) hγ'
  -- Krasner's lemma over `l^h(a)` gives `a₀ ∈ l^h(a)`.
  have hH : IsHenselianIn absVal (adjoinOne K a) := by
    rw [← henselizationIn_adjoinOne (⟨f, hfm.ne_zero, haf⟩ : IsAlgebraic l a)]
    exact isHenselianIn_henselizationIn _
  have ha₀a : a₀ ∈ adjoinOne K a := mem_of_absVal_sub_lt hH (le_adjoinOne K a)
    mem_adjoinOne_self ha₀ fun b hb hne => hlt.trans_le (hγ'b b hb hne)
  obtain ⟨h1, h2, h3⟩ := isSeparable_of_mem_adjoinOne ha₀ hfm hfn haf ha₀a
  exact ⟨a, h1, h2, h3, hlt.trans_le hγ'γ⟩

/-- **Theorem 15.4.5**: let `Ω` be algebraically closed and `p ≥ 2` the characteristic exponent of `k`, and assume Theorem 15.3.5 (`FrobeniusBarycentre`). Let `(l, U)` be a state with `δ = dist(U, l) > 0`, and let `τ ∈ Ω` be algebraic over `l` with `|U - τ| < δ`. Then `(l, U)` has a Krasner pair `(a, j)` (Definition 15.4.1). -/
theorem exists_krasnerPair {p : ℕ} [ExpChar k p] (hp : 2 ≤ p) (h1535 : FrobeniusBarycentre k κ p)
    {l : IntermediateField k (HahnSeries ℝ κ)} {U : HahnSeries ℝ κ} (hs : IsState l U)
    (hδ : 0 < distance l U) {τ : HahnSeries ℝ κ} (hτ : IsAlgebraic l τ)
    (hτU : absVal (U - τ) < distance l U) : ∃ a j, IsKrasnerPair p l U a j := by
  classical
  set K := henselizationIn l
  set δ := distance l U
  have : ExpChar K p := expChar_of_injective_algebraMap (algebraMap k K).injective p
  -- Step 1: a power `t = τ^r`, `r = p^e`, is separable over `l^h`; the field `E'`.
  obtain ⟨e, he⟩ := exists_isSeparable_pow p (isAlgebraic_of_le (le_henselizationIn l) hτ).isIntegral
  obtain ⟨E, hKE, hsepE, hconjE, hdecE⟩ := exists_decompositionField l he (pow_pos hδ (p ^ e))
  have hlE : l ≤ E := (le_henselizationIn l).trans hKE
  have hτE : IsIntegral E τ := (isAlgebraic_of_le hlE hτ).isIntegral
  -- Step 2: the conjugates of `τ` over `E'` are within `δ` of `τ`.
  have hroots : ∀ x, aeval x (minpoly E τ) = 0 → absVal (x - τ) < δ := fun x hx => by
    obtain ⟨c, hc⟩ : minpoly E τ ∣ expand E (p ^ e) (minpoly E (τ ^ p ^ e)) :=
      minpoly.dvd E τ (by rw [expand_aeval, minpoly.aeval])
    have hxr : aeval (x ^ p ^ e) (minpoly E (τ ^ p ^ e)) = 0 := by
      rw [← expand_aeval, hc, map_mul, hx, zero_mul]
    exact (absVal_pow_sub_pow_lt_iff (k := k) p x τ e δ).1 (hconjE _ hxr)
  -- Step 3: `E'` contains a power approximant of some level.
  have hdistE : distance E U ≤ δ := le_distance_iff.2 fun c hc => distance_le (hlE hc)
  have hex : ∃ j b, IsPowerApproximant p E U δ j b := by
    rcases hdistE.lt_or_eq with hlt | heq
    · obtain ⟨c, hc, hcU⟩ := exists_lt_of_distance_lt hlt
      exact ⟨0, c, hc, by simpa using hcU⟩
    · have hw : IsOpenDiscWitness E U (minpoly E τ) := by
        refine ⟨heq ▸ hδ, minpoly.monic hτE, minpoly.natDegree_pos hτE, fun x hx => ?_⟩
        rw [mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hτE)), IsRoot,
          eval_map_algebraMap] at hx
        rw [heq]
        exact absVal_sub_lt_of_lt hτU (by rw [Valuation.map_sub_swap]; exact hroots x hx)
      obtain ⟨j, m, hm, hdeg⟩ :=
        Nat.exists_eq_pow_mul_and_not_dvd (minpoly.natDegree_pos hτE).ne' p (by omega)
      obtain ⟨b, hb⟩ := h1535 E U (minpoly E τ) j m hw hdeg hm
      rw [heq] at hb
      exact ⟨j, b, hb⟩
  -- The least level `j`, with `q = p^j`.
  obtain ⟨a₀, ha₀⟩ := Nat.find_spec hex
  set j := Nat.find hex
  have hmin : ∀ i < j, ∀ c, ¬ IsPowerApproximant p E U δ i c := fun i hi c hc =>
    Nat.find_min hex hi ⟨c, hc⟩
  -- Step 4: move `a₀` to an element `a` separable over `l` with `l^h(a) = l^h(a₀) ⊆ E'`.
  obtain ⟨a, hsepl, hdeg, hmem, hclose⟩ :=
    exists_isSeparable_near l (hsepE a₀ ha₀.1) (pow_pos hδ (p ^ j))
  have haE : a ∈ E := adjoinOne_le hKE ha₀.1 hmem
  have haK : IsSeparable K a := hsepE a haE
  have happ : absVal (U ^ p ^ j - a) < δ ^ p ^ j :=
    absVal_sub_lt_of_lt ha₀.2 (by rw [Valuation.map_sub_swap]; exact hclose)
  -- Step 5: the other conjugates of `a` over `l^h` are at distance at least `δ^q`.
  have hτq : ∀ {τ' : HahnSeries ℝ κ}, absVal (U - τ') < δ →
      absVal (τ' ^ p ^ j - a) < δ ^ p ^ j := fun {τ'} h =>
    absVal_sub_lt_of_lt ((absVal_pow_sub_pow_lt_iff (k := k) p τ' U j δ).2
      (by rw [Valuation.map_sub_swap]; exact h)) happ
  have hfar : ∀ a', IsConjRoot K a a' → a' ≠ a → δ ^ p ^ j ≤ absVal (a' - a) := by
    intro a' hc hne
    obtain ⟨t', ht', hiso⟩ := hdecE a haE a' hc hne
    by_contra hlt
    rw [not_le] at hlt
    have hτa : absVal ((τ ^ p ^ e) ^ p ^ j - a ^ p ^ e) < (δ ^ p ^ e) ^ p ^ j := by
      rw [pow_right_comm τ (p ^ e) (p ^ j), pow_right_comm δ (p ^ e) (p ^ j),
        absVal_pow_sub_pow_lt_iff (k := k) p]
      exact hτq hτU
    have h1 : absVal (t' ^ p ^ j - a' ^ p ^ e) < (δ ^ p ^ e) ^ p ^ j := by
      rw [hiso]
      exact hτa
    have h2 : absVal (a' ^ p ^ e - a ^ p ^ e) < (δ ^ p ^ e) ^ p ^ j := by
      rw [pow_right_comm δ (p ^ e) (p ^ j), absVal_pow_sub_pow_lt_iff (k := k) p]
      exact hlt
    have h3 : absVal (a ^ p ^ e - (τ ^ p ^ e) ^ p ^ j) < (δ ^ p ^ e) ^ p ^ j := by
      rw [Valuation.map_sub_swap]
      exact hτa
    exact (not_lt.2 ht') ((absVal_pow_sub_pow_lt_iff (k := k) p t' (τ ^ p ^ e) j _).1
      (absVal_sub_lt_of_lt (absVal_sub_lt_of_lt h1 h2) h3))
  -- The conjugates of `a` over `l` are conjugates over `l^h`.
  have hlK : (minpoly l a).map (IntermediateField.inclusion (le_henselizationIn l)).toRingHom =
      minpoly K a :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic haK.isIntegral)
      ((minpoly.monic hsepl.isIntegral).map _) (minpoly_dvd_map_inclusion _ a)
      (by rw [natDegree_map, hdeg])
  have hconjl : ∀ a', aeval a' (minpoly l a) = 0 → IsConjRoot K a a' := fun a' h =>
    isConjRoot_of_aeval_eq_zero haK.isIntegral (by
      rw [← hlK, aeval_def, eval₂_map]
      exact h)
  refine ⟨a, j, ⟨hs, hδ, hsepl, hdeg, ⟨pow_pos hδ _,
    Polynomial.map_ne_zero (minpoly.ne_zero hsepl.isIntegral), ?_, ?_, ?_⟩,
    ⟨hδ, ⟨mem_adjoinOne_self, happ⟩, fun i hi c hc => hmin i hi c ⟨adjoinOne_le hlE haE hc.1, hc.2⟩⟩,
    fun τ' hτ' hτ'U => ?_⟩⟩
  · rw [IsRoot, eval_map_algebraMap, minpoly.aeval]
  · rw [derivative_map, eval_map]
    exact hsepl.eval₂_derivative_ne_zero _ (minpoly.aeval l a)
  · intro a' ha' hne
    rw [mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hsepl.isIntegral)), IsRoot,
      eval_map_algebraMap] at ha'
    exact hfar a' (hconjl a' ha') hne
  · -- (K4): Krasner's lemma over `l^h(τ')` with `β = τ'^q`.
    have hH : IsHenselianIn absVal (adjoinOne K τ') := by
      rw [← henselizationIn_adjoinOne hτ']
      exact isHenselianIn_henselizationIn _
    refine mem_of_absVal_sub_lt hH (le_adjoinOne K τ') (pow_mem mem_adjoinOne_self _) haK
      fun a' ha' hne => (hτq hτ'U).trans_le ?_
    rw [Valuation.map_sub_swap]
    exact hfar a' (isConjRoot_of_aeval_eq_zero haK.isIntegral ha') hne

end Singularity.Monomialization
