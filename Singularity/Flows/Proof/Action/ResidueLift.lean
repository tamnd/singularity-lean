/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Singularity.Flows.Proof.Large.Residue

/-!
# Frobenius-stable elements and lifts of residue polynomials

This file is a step of item F41 of the plan for Statement F (issue #1434), used for the residue
hypothesis of the curve setting of a level in `Singularity/Flows/Proof/Action/ResidueConstant.lean`.

* An element of a field of characteristic `p` that lies in the field generated over `F` by the
  `p^N`-th powers of a finitely generated extension `F(S)`, for every `N`, is algebraic over `F`.
  The proof counts degrees over a transcendence basis through the element.
* A polynomial over the residues of a subfield `S` of a valued field lifts to a polynomial with
  coefficients in `S` of absolute value at most `1`, whose values and derivative values reduce to
  those of the polynomial.

## Main results

* `Singularity.isAlgebraic_of_forall_mem_adjoin_pow`: Frobenius-stable elements of a finitely
  generated extension are algebraic.
* `Singularity.LargeField.exists_lift_of_resSubfield`: lifting a polynomial over the residues of a
  subfield.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

noncomputable section

namespace Singularity

section FieldLemma

open Polynomial IntermediateField

/-- **A transcendental element is not a rational function of a proper power of itself.** If `y`
is transcendental over `K` and `r > 1`, then `y` is not in `K(y ^ r)`: from `y = a(y^r) / b(y^r)`
the polynomial `X b(X^r) - a(X^r)` vanishes at `y`, so it is zero, and its two terms have degrees
`1 + r deg b` and `r deg a`, which differ modulo `r`. -/
theorem notMem_adjoin_pow_of_transcendental {K E : Type*} [Field K] [Field E] [Algebra K E]
    {y : E} (hy : Transcendental K y) {r : ℕ} (hr : 1 < r) : y ∉ K⟮y ^ r⟯ := by
  intro hmem
  obtain ⟨a, b, hab⟩ := (mem_adjoin_simple_iff K y).1 hmem
  have hy0 : y ≠ 0 := fun h => hy (by rw [h]; exact isAlgebraic_zero)
  have hb : aeval (y ^ r) b ≠ 0 := fun h => hy0 (by rw [hab, h, div_zero])
  have hab' : y * aeval (y ^ r) b = aeval (y ^ r) a := (eq_div_iff hb).1 hab
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hb (map_zero _)
  have h0 : X * expand K r b - expand K r a = 0 := by
    by_contra hne
    refine hy ⟨_, hne, ?_⟩
    rw [map_sub, map_mul, aeval_X, expand_aeval, expand_aeval, hab', sub_self]
  have hdeg := congrArg natDegree (sub_eq_zero.1 h0)
  rw [natDegree_X_mul ((expand_ne_zero (by omega)).2 hb0), natDegree_expand,
    natDegree_expand] at hdeg
  have h1 : r ∣ 1 :=
    (Nat.dvd_add_right (dvd_mul_left r _)).1 (by rw [hdeg]; exact dvd_mul_left r _)
  have := Nat.dvd_one.1 h1
  omega

/-- **Frobenius-stable elements of a finitely generated extension are algebraic.** Let `E` have
characteristic `p` and let `S` be a finite subset of `E`. If `x` lies in the field generated over
`F` by the `p ^ N`-th powers of `F(S)` for every `N`, then `x` is algebraic over `F`.

Suppose not. Take a set `J` with `x ∈ J ⊆ S ∪ {x}`, algebraically independent over `F`, over which
`S` is algebraic, and put `F₁ = F(J \ {x})`, `G = F(J)`, `L = G(S)` and `D = [L : G]`. For
`q = p ^ D > D`, the `q`-th powers of `G` lie in `T = F₁(x ^ q)`, so `T(L ^ q)` has degree at most
`[L ^ q : G ^ q] = D` over `T` and contains `x`. Since `x ^ q ∈ T`, the minimal polynomial of `x`
over `T` is `X ^ (p ^ m) - y` with `p ^ m ≤ D < q`. Then `x ^ (p ^ m)`, which is transcendental
over `F₁`, lies in `F₁((x ^ (p ^ m)) ^ (p ^ (D - m)))`, which is impossible. -/
theorem isAlgebraic_of_forall_mem_adjoin_pow {F E : Type*} [Field F] [Field E] [Algebra F E]
    (p : ℕ) [hp : Fact p.Prime] [CharP E p] {S : Set E} (hS : S.Finite) {x : E}
    (h : ∀ N : ℕ, x ∈ IntermediateField.adjoin F
      ((fun y => y ^ p ^ N) '' (IntermediateField.adjoin F S : Set E))) :
    IsAlgebraic F x := by
  by_contra hx
  have hxt : Transcendental F x := hx
  -- an independent set containing `x` over which `S` is algebraic
  have hI : (AlgebraicIndependent.matroid F E).Indep {x} := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact (algebraicIndependent_singleton_iff (⟨x, rfl⟩ : ({x} : Set E))).2 hxt
  obtain ⟨J, hJ, hxJ⟩ := hI.subset_isBasis_of_subset (Set.singleton_subset_iff.2
    (Set.mem_insert x S)) (Set.subset_univ _)
  obtain ⟨hJind, -, hJalg⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 hJ
  have hxJ : x ∈ J := Set.singleton_subset_iff.1 hxJ
  set F₁ : IntermediateField F E := adjoin F (J \ {x})
  have hx₁ : Transcendental F₁ x := by
    have hJ' : insert x (J \ {x}) = J := by
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hxJ]
    have := ((AlgebraicIndepOn.insert_iff (s := J \ {x}) (fun h => h.2 rfl)).1
      (by rwa [hJ'])).2
    rw [Set.image_id] at this
    exact (IntermediateField.transcendental_adjoin_iff).2 this
  set G : IntermediateField F E := adjoin F J
  have hSG : ∀ s ∈ S, IsIntegral G s := fun s hs =>
    ((IntermediateField.isAlgebraic_adjoin_iff).2 (hJalg s (Set.mem_insert_of_mem x hs))).isIntegral
  have := hS.to_subtype
  set L : IntermediateField G E := adjoin G S
  have : FiniteDimensional G L := IntermediateField.finiteDimensional_adjoin hSG
  set D := Module.finrank G L
  have hDq : D < p ^ D := Nat.lt_pow_self hp.out.one_lt
  set φ : E →+* E := iterateFrobenius E p D
  have hφ : ∀ y, φ y = y ^ p ^ D := fun y => iterateFrobenius_def p D y
  set T : IntermediateField F₁ E := F₁⟮x ^ p ^ D⟯
  have hF₁T : ∀ z ∈ F₁, z ∈ T := fun z hz => T.algebraMap_mem (⟨z, hz⟩ : F₁)
  have hFT : ∀ c : F, algebraMap F E c ∈ T := fun c => hF₁T _ (F₁.algebraMap_mem c)
  have hGT : G.toSubfield.map φ ≤ T.toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, RingHom.map_field_closure, Subfield.closure_le]
    rintro _ ⟨z, ⟨c, rfl⟩ | hz, rfl⟩
    · rw [hφ, ← map_pow]
      exact hFT _
    · rw [hφ]
      by_cases hzx : z = x
      · rw [hzx]
        exact mem_adjoin_simple_self F₁ _
      · exact hF₁T _ (pow_mem (subset_adjoin F (J \ {x}) (show z ∈ J \ {x} from ⟨hz, hzx⟩)) _)
  set M₁ : Subfield E := G.toSubfield.map φ
  have hGL : ∀ g : G, (g : E) ∈ L := fun g => L.algebraMap_mem g
  set L₁ : Subfield E := L.toSubfield.map φ
  have hML : ∀ m : M₁, (m : E) ∈ L₁ := fun m => by
    obtain ⟨g, hg, hgm⟩ := Subfield.mem_map.1 m.2
    exact Subfield.mem_map.2 ⟨g, hGL ⟨g, hg⟩, hgm⟩
  let K : IntermediateField M₁ E := T.toSubfield.toIntermediateField fun m => hGT m.2
  let L' : IntermediateField M₁ E := L₁.toIntermediateField hML
  -- `L'` has degree `D` over `M₁`
  have hφi : Function.Injective φ := φ.injective
  let i : G → M₁ := fun g => ⟨φ (g : E), Subfield.mem_map.2 ⟨g, g.2, rfl⟩⟩
  have hi : Function.Bijective i := by
    refine ⟨fun a b hab => Subtype.ext (hφi (congrArg Subtype.val hab)), fun m => ?_⟩
    obtain ⟨g, hg, hgm⟩ := Subfield.mem_map.1 m.2
    exact ⟨⟨g, hg⟩, Subtype.ext hgm⟩
  let j₀ : L →+ L' :=
    { toFun := fun z => ⟨φ (z : E), Subfield.mem_map.2 ⟨z, z.2, rfl⟩⟩
      map_zero' := Subtype.ext (by
        change φ ((0 : L) : E) = 0
        rw [IntermediateField.coe_zero, map_zero])
      map_add' := fun a b => Subtype.ext (by
        change φ ((a + b : L) : E) = φ (a : E) + φ (b : E)
        rw [IntermediateField.coe_add, map_add]) }
  have hj : Function.Bijective j₀ := by
    refine ⟨fun a b hab => Subtype.ext (hφi (congrArg Subtype.val hab)), fun m => ?_⟩
    obtain ⟨z, hz, hzm⟩ := Subfield.mem_map.1 m.2
    exact ⟨⟨z, hz⟩, Subtype.ext hzm⟩
  have hrank : Module.rank G L = Module.rank M₁ L' :=
    rank_eq_of_equiv_equiv i (AddEquiv.ofBijective j₀ hj) hi fun g z =>
      Subtype.ext (by change φ ((g : E) * z) = φ g * φ z; exact map_mul φ _ _)
  have : FiniteDimensional M₁ L' :=
    Module.rank_lt_aleph0_iff.1 (by rw [← hrank]; exact Module.rank_lt_aleph0 G L)
  set A : IntermediateField K E := adjoin K (L' : Set E)
  have hDr : (D : Cardinal) = Module.rank M₁ L' := (Module.finrank_eq_rank G L).trans hrank
  have hA : Module.rank K A ≤ D := by
    rw [hDr]
    exact IntermediateField.adjoin_rank_le_of_isAlgebraic_right K L'
  have : FiniteDimensional K A :=
    Module.rank_lt_aleph0_iff.1 (hA.trans_lt (Cardinal.natCast_lt_aleph0))
  -- `x` lies in `A`
  have hE₀L : ∀ z ∈ adjoin F S, z ∈ L := by
    intro z hz
    have hle : (adjoin F S).toSubfield ≤ L.toSubfield := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro _ (⟨c, rfl⟩ | hs)
      · exact hGL ⟨_, G.algebraMap_mem c⟩
      · exact subset_adjoin G S hs
    exact hle hz
  have hxA : x ∈ A := by
    have hle : (adjoin F ((fun y => y ^ p ^ D) '' (adjoin F S : Set E))).toSubfield ≤
        A.toSubfield := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro _ (⟨c, rfl⟩ | ⟨z, hz, rfl⟩)
      · exact A.algebraMap_mem (⟨_, hFT c⟩ : K)
      · exact subset_adjoin K (L' : Set E) (Subfield.mem_map.2 ⟨z, hE₀L z hz, hφ z⟩)
    exact hle (h D)
  -- the minimal polynomial of `x` over `K`
  have : CharP K p := ((algebraMap K E).charP_iff_charP p).2 inferInstance
  have : ExpChar K p := ExpChar.prime hp.out
  have hdeg : (minpoly K x).natDegree ≤ D := by
    have : Module.Free K A := Module.Free.of_divisionRing K A
    have h1 := minpoly.natDegree_le (A := K) (⟨x, hxA⟩ : A)
    have h2 : minpoly K x = minpoly K (⟨x, hxA⟩ : A) :=
      minpoly.algebraMap_eq (algebraMap A E).injective (⟨x, hxA⟩ : A)
    rw [h2]
    exact h1.trans (Module.finrank_le_of_rank_le hA)
  have hsep : (minpoly K x).natSepDegree = 1 :=
    (minpoly.natSepDegree_eq_one_iff_pow_mem p).2
      ⟨D, ⟨x ^ p ^ D, mem_adjoin_simple_self F₁ _⟩, rfl⟩
  obtain ⟨m, y, hmy⟩ := (minpoly.natSepDegree_eq_one_iff_eq_X_pow_sub_C p).1 hsep
  rw [hmy, natDegree_X_pow_sub_C] at hdeg
  have hmD : m < D := (Nat.pow_lt_pow_iff_right hp.out.one_lt).1 (hdeg.trans_lt hDq)
  have hxm : x ^ p ^ m ∈ T := by
    have h0 := minpoly.aeval K x
    rw [hmy, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h0
    rw [h0]
    exact y.2
  have hpow : (x ^ p ^ m) ^ p ^ (D - m) = x ^ p ^ D := by
    rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hmD.le]
  have hne := notMem_adjoin_pow_of_transcendental (hx₁.pow (pow_pos hp.out.pos m))
    (Nat.one_lt_pow (Nat.sub_ne_zero_of_lt hmD) hp.out.one_lt)
  rw [hpow] at hne
  exact hne hxm

end FieldLemma

namespace LargeField

open Polynomial IsLocalRing

variable {P : Type*} [Field P] {v : Valuation P ℝ≥0}

/-- The residue field of a field of characteristic `p` has characteristic `p`. -/
theorem charP_residueField (p : ℕ) [Fact p.Prime] [CharP P p] : CharP (ResidueField v) p := by
  refine (CharP.charP_iff_prime_eq_zero Fact.out).2 ?_
  have h : (p : v.valuationSubring) = 0 := Subtype.ext (by simp)
  rw [← map_natCast (residue v.valuationSubring) p, h, map_zero]

/-- **Lifting a polynomial over the residues of a subfield.** Every polynomial `g` over the
residues of a subfield `S` of `P` lifts to a polynomial `G` with coefficients in `S` of absolute
value at most `1`. At every `x` of absolute value at most `1`, the values of `G` and of its
derivative have absolute value at most `1`, and their residues are the values of `g` and of its
derivative at the residue of `x`. -/
theorem exists_lift_of_resSubfield {S : Subfield P} (g : (resSubfield v S)[X]) :
    ∃ G : P[X], (∀ i, G.coeff i ∈ S ∧ v (G.coeff i) ≤ 1) ∧ ∀ x : P, v x ≤ 1 →
      v (G.eval x) ≤ 1 ∧ v (G.derivative.eval x) ≤ 1 ∧
        res v (G.eval x) = aeval (res v x) g ∧
          res v (G.derivative.eval x) = aeval (res v x) (derivative g) := by
  set R : Subring v.valuationSubring := S.toSubring.comap v.valuationSubring.subtype
  set f : R →+* ResidueField v := (residue v.valuationSubring).comp R.subtype
  have hg : g.map (algebraMap (resSubfield v S) (ResidueField v)) ∈ lifts f := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_map]
    obtain ⟨e, he, he1, hres⟩ := mem_resSubfield.1 (g.coeff n).2
    refine ⟨⟨⟨e, he1⟩, he⟩, ?_⟩
    change residue v.valuationSubring ⟨e, he1⟩ = _
    rw [← res_of_le_one he1, hres]
    rfl
  obtain ⟨G₁, hG₁⟩ := (mem_lifts _).1 hg
  have hG : (G₁.map R.subtype).map (residue v.valuationSubring) =
      g.map (algebraMap (resSubfield v S) (ResidueField v)) := by
    rw [map_map]
    exact hG₁
  refine ⟨(G₁.map R.subtype).map v.valuationSubring.subtype, fun i => ?_, fun x hx => ?_⟩
  · rw [coeff_map, coeff_map]
    exact ⟨(G₁.coeff i).2, (G₁.coeff i : v.valuationSubring).2⟩
  have hev : ∀ H : v.valuationSubring[X], (H.map v.valuationSubring.subtype).eval x =
      v.valuationSubring.subtype (H.eval ⟨x, hx⟩) := fun H => by
    change (H.map v.valuationSubring.subtype).eval (v.valuationSubring.subtype ⟨x, hx⟩) = _
    rw [eval_map, eval₂_at_apply]
  have hres : ∀ H : v.valuationSubring[X], res v (v.valuationSubring.subtype (H.eval ⟨x, hx⟩)) =
      (H.map (residue v.valuationSubring)).eval (res v x) := fun H =>
    (res_coe (H.eval ⟨x, hx⟩)).trans (by rw [res_of_le_one hx, eval_map, eval₂_at_apply])
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hev]
    exact ((G₁.map R.subtype).eval ⟨x, hx⟩).2
  · rw [derivative_map, hev]
    exact ((G₁.map R.subtype).derivative.eval ⟨x, hx⟩).2
  · rw [hev, hres, hG, eval_map, ← aeval_def]
  · rw [derivative_map, hev, hres, ← derivative_map, hG, derivative_map, eval_map, ← aeval_def]

end LargeField

end Singularity
