/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.DefectOneFinitelyGenerated
import Singularity.Valuation.PrimeToPLattice
import Singularity.Valuation.PropertyM

/-!
# The statements of Target T2 and Target T3: the tame part and the wild part of corank one

This file states Target T2 and Target T3 of the milestone HR2 as definitions of type `Prop`. Let `k` be an algebraically closed field of characteristic `p`, let `K/k` be a function field of transcendence degree `r + 1`, and let `V` be a valuation of `K/k` of rank 1 with residue field `k` and rational rank `r`. Then the transcendence defect of `V` is 1. Let `Γ` be the value group of `V` in additive notation. The group `Γ` has no torsion and its rational rank is `r`, so `dim_{F_p} Γ/pΓ ≤ r`. This file does not prove this inequality. Target T2 (the tame part) asks that `V` has local uniformization and that `K` has the property M when `dim_{F_p} Γ/pΓ = r`. Target T3 (the wild part) asks for the same conclusion when `dim_{F_p} Γ/pΓ < r`. Target T3 is stated in two parts, for local uniformization and for the property M. The milestone issue of Target T3 is #673.

Target T2 has a written proof in the project. This proof has readings inside the project only, and it is not published. For a prime `p`, the two statements of Target T2 of this file are proved in Lean in `Singularity/Valuation/T2Proof.lean`. This is a result of this project, and no reader outside the project has checked it. For a prime `p`, the two statements of Target T3 of this file are proved in Lean in `Singularity/Valuation/T3Main.lean` (`Singularity.T3Main.localUniformizationWildCorankOne_holds` and `Singularity.T3Main.propertyMWildCorankOne_holds`). The written proof is Volume 9, Section 7.14 of the handbook. This is also a result of this project, and no reader outside the project has checked it. For `r = 1`, that is for surfaces, local uniformization is a theorem of Abhyankar [Abh56]. The definitions of this file are propositions. They are not axioms, and no theorem of the library assumes them. Nothing in this file proves local uniformization or the property M.

The file proves only easy relations around the statements. For an isomorphism `e : G ≃ ℤ ^ r`, the images under `e⁻¹` of the standard basis vectors are independent modulo `p`, and a group in which each element is divisible by `p` has no family that is independent modulo `p`. If a subgroup `H` of `G` contains `d G` for an integer `d` prime to `p`, then `pG ∩ H = pH` (this is in `Singularity/Valuation/PrimeToPLattice.lean`), and independence modulo `p` in `H` gives independence modulo `p` in `G`. This is the algebraic core of the statement on the value group in Volume 9, Chapter 4 of the handbook. If `Γ` is finitely generated, then `Γ` is isomorphic to `ℤ ^ r` and `dim_{F_p} Γ/pΓ = r`, so Target T2 gives Target T1 of the milestone HR1. The cell `(r, 1)` of `Singularity.LocalUniformizationDefectOneCell` gives the local uniformization part of Target T2 and Target T3. The two parts together give local uniformization for each valuation of the class, with no condition on `Γ/pΓ`.

## Main definitions

* `Singularity.IsIndependentModP`: the family `g` of elements of an additive group `G` is independent modulo `p`, that is, the classes of the `g i` in `G/pG` are linearly independent over `F_p`.
* `Singularity.LocalUniformizationTameCorankOne`: the statement of Target T2 for local uniformization.
* `Singularity.PropertyMTameCorankOne`: the statement of Target T2 for the property M.
* `Singularity.LocalUniformizationWildCorankOne`: the statement of Target T3 for local uniformization.
* `Singularity.PropertyMWildCorankOne`: the statement of Target T3 for the property M.

## Main results

* `Singularity.isIndependentModP_of_linearEquiv`: for an isomorphism `e : G ≃ ℤ ^ r`, the images under `e⁻¹` of the standard basis vectors are independent modulo `p`.
* `Singularity.not_isIndependentModP_of_divisible`: for `p ≥ 2`, a group in which each element is `p` times an element has no nonempty family that is independent modulo `p`.
* `Singularity.isIndependentModP_of_addSubgroup_of_coprime`: if `H` is a subgroup of `G` with `d G ⊆ H` and `d` is prime to `p`, then a family of elements of `H` that is independent modulo `p` in `H` is independent modulo `p` in `G`.
* `Singularity.localUniformizationTameCorankOne_of_defectOneCell`: the cell `(r, 1)` gives the statement of Target T2 for local uniformization.
* `Singularity.localUniformizationWildCorankOne_of_defectOneCell`: the cell `(r, 1)` gives the statement of Target T3.
* `Singularity.localUniformizationDefectOneFinitelyGenerated_of_tameCorankOne`: the statement of Target T2 for local uniformization gives the statement of Target T1.
* `Singularity.localUniformization_of_tame_of_wild`: the statements of Target T2 and Target T3 for local uniformization together give local uniformization for each valuation of the class.
* `Singularity.propertyM_of_tame_of_wild`: the statements of Target T2 and Target T3 for the property M together give the property M for each valuation of the class.

## The proof

Let `e : G ≃ ℤ ^ r` be an isomorphism of groups and let `g i = e⁻¹(e_i)`, where `e_i` is the standard basis vector. If `∑ c_i g_i = p h`, then apply `e`. The left side gives the vector `c`, and the right side gives `p e(h)`. So `c_i = p e(h)_i` for each `i`, and `p` divides each `c_i`.

If each element of `G` is divisible by `p`, take an index `i` and write `g i = p h`. Then the relation `1 g_i = p h` has the coefficient 1 at `i`. Independence modulo `p` gives `p ∣ 1`, which is false for `p ≥ 2`.

Let `H` be a subgroup of `G` with `d G ⊆ H`, and let `d` be prime to `p`. Take integers `a` and `b` with `a d + b p = 1`. If `p y ∈ H`, then `y = a (d y) + b (p y)` is in `H` (`Singularity.mem_of_nsmul_mem_of_coprime` of `Singularity/Valuation/PrimeToPLattice.lean`). So `pG ∩ H = pH`, and the map from `H/pH` to `G/pG` is injective. Now let `g` be a family of elements of `H` that is independent modulo `p` in `H`, and let `∑ c_i g_i = p h` with `h` in `G`. The left side is in `H`, so `h` is in `H`, and the relation is a relation in `H`. So `p` divides each `c_i`. In the handbook this is the step from a value group `Γ` to a value group `Γ'` that contains `Γ` with an index prime to `p`. It shows that the condition of Target T2 stays true after a tame extension of the value group.

A valuation of Target T1 has a finitely generated value group of rational rank `r`, so the value group is isomorphic to `ℤ ^ r` (`Singularity.nonempty_valueGroup_linearEquiv_fin`). The first result then gives `r` elements that are independent modulo `p`, and Target T2 applies. A valuation with residue field `k` has residue transcendence degree 0 (`Singularity.residueTrdeg_eq_zero_of_surjective`), so it lies in the cell `(r, 1)`. Each valuation of the class satisfies the condition of Target T2 or its negation, the condition of Target T3.

## The choices

The field `k`, the function field `K`, the valuation `V` and the hypotheses on them have the same form as in `Singularity.LocalUniformizationDefectOneFinitelyGenerated`. The hypothesis that the value group is finitely generated is replaced by a condition on `Γ/pΓ`. The conclusions are `HasLocalUniformization k V` and `HasPropertyM k V`.

The classes of `g_1, ..., g_r` in `Γ/pΓ` are linearly independent over `F_p` if and only if each relation `∑ c_i g_i ∈ pΓ` with `c_i ∈ ℤ` has `p ∣ c_i` for each `i`. The map from `ℤ` to `F_p` is surjective, so each relation over `F_p` lifts to a relation with integer coefficients. This is the definition `Singularity.IsIndependentModP`. It does not use the quotient `Γ/pΓ` or a vector space over `ZMod p`, so the statement uses only the group `Γ` and the integers. The condition `dim_{F_p} Γ/pΓ ≥ r` is the existence of `r` elements of `Γ` that are independent modulo `p`. With the inequality `dim_{F_p} Γ/pΓ ≤ r`, the condition `≥ r` is the same as the condition `= r`. The Lean statements use the form `≥ r`. This form is correct without the inequality, which is not proved in Lean. For `p = 0` the condition is linear independence over `ℤ`.

There is an equivalent form of the condition of Target T2. There are elements `x_1, ..., x_r` of `K` whose values are linearly independent over `ℚ` and generate a subgroup `Γ_0` such that `Γ/Γ_0` has no element of order `p`. This file does not state or prove this equivalence.

The theorem `Singularity.localUniformization_of_tame_of_wild` states its conclusion with explicit binders. This conclusion is the cell `(r, 1)` restricted to an algebraically closed field `k` and to valuations with residue field `k`.

## What is not proved

This file does not prove local uniformization or the property M for any valuation. The definitions `Singularity.LocalUniformizationTameCorankOne`, `Singularity.PropertyMTameCorankOne`, `Singularity.LocalUniformizationWildCorankOne` and `Singularity.PropertyMWildCorankOne` are statements. They are not theorems of the library.

* The proof of the statements of Target T2 is not in this file. For a prime `p` it is in `Singularity/Valuation/T2Proof.lean`, and for `p = 0` and each `p` it is in `Archive/Singularity/Valuation/T2CharZero.lean` (`Singularity.T2CharZero.localUniformizationTameCorankOne_all` and `Singularity.T2CharZero.propertyMTameCorankOne_all`). The proof of the statements of Target T3 is not in this file. It is in `Singularity/Valuation/T3Main.lean`.
* The file does not prove the inequality `dim_{F_p} Γ/pΓ ≤ r`.
* The file does not prove the equivalent form of the condition with elements `x_1, ..., x_r` of `K`.
* The file keeps the two statements of Target T2 separate, and also the two statements of Target T3. The property M gives local uniformization (`Singularity.hasLocalUniformization_of_hasPropertyM` in `Singularity/Valuation/PropertyMLocalUniformization.lean`), but this file does not use it.
* The file does not prove that the cell `(r, 1)` follows from Target T2 and Target T3. The cell also contains fields `k` that are not algebraically closed.
* The file does not prove that the class of Target T2 or of Target T3 contains a valuation for a given `r`.

## References

* Volume 9, Chapter 4 of the handbook (Target T1). Lemma 4.3.3 is the statement on a tame index.
* Volume 9, Section 3.47 of the handbook (the property M).
* Volume 9, Chapter 5 of the handbook (Target T2). Theorem 5.1.1 is the statement of Target T2.
* Volume 9, Chapter 6 of the handbook (Target T3). Section 6.8 has a written proof of the property M when the `p`-degree of the completion of `K` is at most `r`. The case of `p`-degree `r + 1` is open.
* [Abh56] S. S. Abhyankar, *Local uniformization on algebraic surfaces over ground fields of characteristic p ≠ 0*, Ann. of Math. 63 (1956).
-/

open IsLocalRing

universe u

namespace Singularity

section ModP

/-- **Independence modulo `p`.** The family `g` of elements of the additive group `G` is independent modulo `p` if each relation `∑ c_i g_i = p h` with integer coefficients `c_i` has `p ∣ c_i` for each `i`. This says that the classes of the `g i` in `G/pG` are linearly independent over `F_p`. -/
def IsIndependentModP (p : ℕ) {ι : Type*} [Fintype ι] {G : Type*} [AddCommGroup G]
    (g : ι → G) : Prop :=
  ∀ (c : ι → ℤ) (h : G), ∑ i, c i • g i = p • h → ∀ i, (p : ℤ) ∣ c i

/-- **A basis of `ℤ ^ r` is independent modulo `p`.** Let `e : G ≃ ℤ ^ r` be an isomorphism of modules over `ℤ`. Then the images under `e⁻¹` of the standard basis vectors are independent modulo `p`, for each `p`. -/
theorem isIndependentModP_of_linearEquiv {G : Type*} [AddCommGroup G] {r : ℕ}
    (e : G ≃ₗ[ℤ] (Fin r → ℤ)) (p : ℕ) :
    IsIndependentModP p (fun i : Fin r => e.symm (Pi.single i (1 : ℤ))) := by
  intro c h hc i
  have h1 : e (∑ j, c j • e.symm (Pi.single j (1 : ℤ))) = e (p • h) := congrArg e hc
  rw [map_sum, map_nsmul] at h1
  simp only [map_zsmul, LinearEquiv.apply_symm_apply] at h1
  have h2 := congrFun h1 i
  simp [Finset.sum_apply, Pi.single_apply] at h2
  exact ⟨e h i, by simpa using h2⟩

/-- **A divisible group has no family that is independent modulo `p`.** Let `p ≥ 2`, let `ι` be nonempty, and let each element of `G` be `p` times an element of `G`. Then no family `g : ι → G` is independent modulo `p`. -/
theorem not_isIndependentModP_of_divisible {p : ℕ} (hp : 2 ≤ p) {ι : Type*} [Fintype ι]
    [Nonempty ι] {G : Type*} [AddCommGroup G] (hG : ∀ x : G, ∃ y : G, x = p • y)
    (g : ι → G) : ¬ IsIndependentModP p g := by
  classical
  intro hg
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨y, hy⟩ := hG (g i)
  have hsum : ∑ j, (Pi.single i (1 : ℤ) : ι → ℤ) j • g j = p • y := by
    rw [Fintype.sum_eq_single i, Pi.single_eq_same, one_zsmul, hy]
    intro j hj
    rw [Pi.single_eq_of_ne hj, zero_zsmul]
  have hdvd : (p : ℤ) ∣ (Pi.single i (1 : ℤ) : ι → ℤ) i :=
    hg (Pi.single i (1 : ℤ)) y hsum i
  rw [Pi.single_eq_same] at hdvd
  have h1 : (p : ℤ) = 1 := Int.eq_one_of_dvd_one (Int.natCast_nonneg p) hdvd
  omega

/-- **Independence modulo `p` goes up along a tame index.** Let `H` be a subgroup of `G` such that `d • x ∈ H` for each `x` in `G`, with `d` prime to `p`. Then a family of elements of `H` that is independent modulo `p` in `H` is independent modulo `p` in `G`. So the map from `H/pH` to `G/pG` is injective. -/
theorem isIndependentModP_of_addSubgroup_of_coprime {G : Type*} [AddCommGroup G]
    {H : AddSubgroup G} {d p : ℕ} (hd : ∀ x : G, d • x ∈ H) (hdp : Nat.Coprime d p)
    {ι : Type*} [Fintype ι] {g : ι → H} (hg : IsIndependentModP p g) :
    IsIndependentModP p (fun i => (g i : G)) := by
  intro c h hc i
  have hmem : p • h ∈ H := by
    rw [← hc]
    exact sum_mem fun j _ => H.zsmul_mem (g j).2 (c j)
  have hh : h ∈ H := mem_of_nsmul_mem_of_coprime H hdp (hd h) hmem
  refine hg c ⟨h, hh⟩ ?_ i
  apply H.subtype_injective
  rw [map_sum, map_nsmul]
  simp only [map_zsmul]
  exact hc

end ModP

section Statements

/-- **The statement of Target T2 of the milestone HR2, for local uniformization**, for the rational rank `r`: let `k` be an algebraically closed field with `CharP k p`, let `K` be a function field over `k` with `trdeg_k K = r + 1`, and let `V` be a valuation of `K/k` of rank 1 (`dim V = 1`) with residue field `k` (the map from `k` to the residue field is surjective) and with rational rank `r`. Let `r` elements of the value group be independent modulo `p`, that is `dim_{F_p} Γ/pΓ ≥ r`. Then `V` has local uniformization.

This is the tame part of the transcendence defect 1. This is a definition of a proposition, not an axiom. It has a written proof in the project that is not published. For a prime `p` it is proved in Lean (`Singularity.T2Proof.localUniformizationTameCorankOne_holds`). It gives Target T1 (`Singularity.localUniformizationDefectOneFinitelyGenerated_of_tameCorankOne`). -/
def LocalUniformizationTameCorankOne (p r : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = (r + 1 : ℕ) →
      ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
        ringKrullDim V = 1 → Function.Surjective (algebraMap k (ResidueField V)) →
          rationalRank V = r →
            (∃ g : Fin r → Additive V.ValueGroupˣ, IsIndependentModP p g) →
              HasLocalUniformization k V

/-- **The statement of Target T2 of the milestone HR2, for the property M**: the hypotheses of `Singularity.LocalUniformizationTameCorankOne`, with the conclusion that `K` has the property M for `V` (`Singularity.HasPropertyM`). This is a definition of a proposition, not an axiom. It has a written proof in the project that is not published. For a prime `p` it is proved in Lean (`Singularity.T2Proof.propertyMTameCorankOne_holds`). -/
def PropertyMTameCorankOne (p r : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = (r + 1 : ℕ) →
      ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
        ringKrullDim V = 1 → Function.Surjective (algebraMap k (ResidueField V)) →
          rationalRank V = r →
            (∃ g : Fin r → Additive V.ValueGroupˣ, IsIndependentModP p g) →
              HasPropertyM k V

/-- **The statement of Target T3 of the milestone HR2, for local uniformization**: the hypotheses of `Singularity.LocalUniformizationTameCorankOne`, with the condition that no `r` elements of the value group are independent modulo `p`, that is `dim_{F_p} Γ/pΓ < r`. Then `V` has local uniformization.

This is the wild part of the transcendence defect 1. This is a definition of a proposition, not an axiom. It is proved in Lean with no named hypothesis (`Singularity.T3Main.localUniformizationWildCorankOne_holds`). This is a result of this project, and no reader outside the project has checked it. -/
def LocalUniformizationWildCorankOne (p r : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = (r + 1 : ℕ) →
      ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
        ringKrullDim V = 1 → Function.Surjective (algebraMap k (ResidueField V)) →
          rationalRank V = r →
            (¬ ∃ g : Fin r → Additive V.ValueGroupˣ, IsIndependentModP p g) →
              HasLocalUniformization k V

/-- **The statement of Target T3 of the milestone HR2, for the property M**: the hypotheses of `Singularity.LocalUniformizationWildCorankOne`, with the conclusion that `K` has the property M for `V` (`Singularity.HasPropertyM`). This is a definition of a proposition, not an axiom. The reduction to named hypotheses is in `Singularity/Valuation/T3Assembly.lean` (milestone issue #673). It is proved in Lean with no named hypothesis (`Singularity.T3Main.propertyMWildCorankOne_holds`). This is a result of this project, and no reader outside the project has checked it. -/
def PropertyMWildCorankOne (p r : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = (r + 1 : ℕ) →
      ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
        ringKrullDim V = 1 → Function.Surjective (algebraMap k (ResidueField V)) →
          rationalRank V = r →
            (¬ ∃ g : Fin r → Additive V.ValueGroupˣ, IsIndependentModP p g) →
              HasPropertyM k V

end Statements

section Relations

variable {p r : ℕ}

/-- **The cell `(r, 1)` gives the statement of Target T2 for local uniformization.** A valuation with residue field `k` has residue transcendence degree 0 (`Singularity.residueTrdeg_eq_zero_of_surjective`), so it lies in the cell `(r, 1)`. The theorem does not prove the cell or Target T2. -/
theorem localUniformizationTameCorankOne_of_defectOneCell
    (h : LocalUniformizationDefectOneCell.{u} p r) :
    LocalUniformizationTameCorankOne.{u} p r := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hr _
  exact h k K hK htr V hV (residueTrdeg_eq_zero_of_surjective V hres) hr

/-- **The cell `(r, 1)` gives the statement of Target T3.** A valuation with residue field `k` has residue transcendence degree 0, so it lies in the cell `(r, 1)`. The theorem does not prove the cell or Target T3. -/
theorem localUniformizationWildCorankOne_of_defectOneCell
    (h : LocalUniformizationDefectOneCell.{u} p r) :
    LocalUniformizationWildCorankOne.{u} p r := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hr _
  exact h k K hK htr V hV (residueTrdeg_eq_zero_of_surjective V hres) hr

/-- **Target T2 gives Target T1.** A finitely generated value group of rational rank `r` is isomorphic to `ℤ ^ r` (`Singularity.nonempty_valueGroup_linearEquiv_fin`), and the images of the standard basis vectors are `r` elements that are independent modulo `p` (`Singularity.isIndependentModP_of_linearEquiv`). The theorem does not prove Target T1 or Target T2. -/
theorem localUniformizationDefectOneFinitelyGenerated_of_tameCorankOne
    (h : LocalUniformizationTameCorankOne.{u} p r) :
    LocalUniformizationDefectOneFinitelyGenerated.{u} p r := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres _ hr
  obtain ⟨e⟩ := nonempty_valueGroup_linearEquiv_fin V hr
  exact h k K hK htr V hV hres hr ⟨_, isIndependentModP_of_linearEquiv e p⟩

/-- **Target T2 and Target T3 together give local uniformization for the class.** If the statements of Target T2 and Target T3 for local uniformization hold, then each valuation `V` of rank 1 with residue field `k` and rational rank `r`, of a function field of transcendence degree `r + 1` over an algebraically closed field `k` of characteristic `p`, has local uniformization. There is no condition on `Γ/pΓ`. The conclusion is the cell `(r, 1)` restricted to an algebraically closed field `k` and to valuations with residue field `k`. The theorem does not prove Target T2 or Target T3. -/
theorem localUniformization_of_tame_of_wild (hT : LocalUniformizationTameCorankOne.{u} p r)
    (hW : LocalUniformizationWildCorankOne.{u} p r) :
    ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
      IsFunctionField k K → Algebra.trdeg k K = (r + 1 : ℕ) →
        ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
          ringKrullDim V = 1 → Function.Surjective (algebraMap k (ResidueField V)) →
            rationalRank V = r → HasLocalUniformization k V := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hr
  by_cases hg : ∃ g : Fin r → Additive V.ValueGroupˣ, IsIndependentModP p g
  · exact hT k K hK htr V hV hres hr hg
  · exact hW k K hK htr V hV hres hr hg

/-- **Target T2 and Target T3 together give the property M for the class.** If the statements of Target T2 and Target T3 for the property M hold, then `K` has the property M for each valuation `V` of rank 1 with residue field `k` and rational rank `r`, of a function field of transcendence degree `r + 1` over an algebraically closed field `k` of characteristic `p`. There is no condition on `Γ/pΓ`. The theorem does not prove Target T2 or Target T3. -/
theorem propertyM_of_tame_of_wild (hT : PropertyMTameCorankOne.{u} p r)
    (hW : PropertyMWildCorankOne.{u} p r) :
    ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
      IsFunctionField k K → Algebra.trdeg k K = (r + 1 : ℕ) →
        ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
          ringKrullDim V = 1 → Function.Surjective (algebraMap k (ResidueField V)) →
            rationalRank V = r → HasPropertyM k V := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hr
  by_cases hg : ∃ g : Fin r → Additive V.ValueGroupˣ, IsIndependentModP p g
  · exact hT k K hK htr V hV hres hr hg
  · exact hW k K hK htr V hV hres hr hg

end Relations

end Singularity
