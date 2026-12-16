/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.HenselFun
import Singularity.Charts.Proof.EtaleIdentity

/-!
# Henselian functions: ring operations, inverses, polynomial expressions, identity principle

The Henselian functions of `(A, I)` (`HenselFun.IsHenselFun`) are closed under the ring
operations, with the residues combining the same way, and under inversion, with any inverse of the
residue modulo `I` as new residue. Polynomial expressions in Henselian coordinates, with
coefficients mapped by a Henselian family of ring homs, are Henselian. Over a normal domain with
`I` prime, a Henselian function that vanishes at one injective admissible point vanishes at every
admissible point.

## Main results

* `HenselFun.IsHenselFun.add`, `HenselFun.IsHenselFun.mul`, `HenselFun.IsHenselFun.neg`: sums,
  products and negatives.
* `HenselFun.IsHenselFun.inv`: if `u a ≡ 1 mod I`, then `π ↦ (f π)⁻¹` is Henselian with residue
  `u`.
* `HenselFun.IsHenselFun.eval₂`: polynomial expressions in Henselian coordinates.
* `HenselFun.IsHenselFun.eq_zero`: the identity principle.

## Proof outline

Two Henselian functions are represented over one system by putting their systems side by side
(`HenselSystem.append`); each solution of the joint system splits into a solution of each. The
inverse adds one variable `t` and one equation `t · z(Y) - 1`, whose derivative in `t` is `z(Y)`,
a unit modulo `I` at the root. Polynomial expressions follow by induction on the polynomial. The
identity principle is the system form `HenselSystem.eval₂_eq_zero` applied at the solutions given
by `HenselSystem.exists_isSolution`.

This is items H2, H5, H6 and H7 of block B2 of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal

universe u

namespace Singularity.Charts.HenselFun

variable {κ : Type u} [Field κ]

local notation "Ω" => HahnSeries ℝ κ

variable {A : Type u} [CommRing A] {I : Ideal A}

namespace IsHenselFun

variable {f g : (A →+* HahnSeries ℝ κ) → HahnSeries ℝ κ} {a b : A}

/-- A tuple on `Fin (m + n)` is the concatenation of its two blocks. -/
private theorem eq_append {α : Type*} {m n : ℕ} (y : Fin (m + n) → α) :
    y = Fin.append (fun i => y (Fin.castAdd n i)) fun j => y (Fin.natAdd m j) :=
  (Fin.append_castAdd_natAdd (f := y)).symm

/-- **Two Henselian functions over one system.** Put the two systems side by side and rename the
two polynomials into the joint variables. -/
theorem exists_common (hf : IsHenselFun I f a) (hg : IsHenselFun I g b) :
    ∃ (p : HenselSystem A I) (z w : MvPolynomial (Fin p.m) A),
      aeval p.y₀ z - a ∈ I ∧ aeval p.y₀ w - b ∈ I ∧
        ∀ π : A →+* Ω, IsAdmissiblePoint I π → ∀ y, p.IsSolution π y →
          f π = eval₂ π y z ∧ g π = eval₂ π y w := by
  obtain ⟨p, z, hz, hfz⟩ := hf
  obtain ⟨q, w, hw, hgw⟩ := hg
  refine ⟨p.append q, rename (Fin.castAdd q.m) z, rename (Fin.natAdd p.m) w, ?_, ?_, ?_⟩
  · change aeval (Fin.append p.y₀ q.y₀) (rename (Fin.castAdd q.m) z) - a ∈ I
    rwa [aeval_rename, append_comp_castAdd]
  · change aeval (Fin.append p.y₀ q.y₀) (rename (Fin.natAdd p.m) w) - b ∈ I
    rwa [aeval_rename, append_comp_natAdd]
  · intro π hπ y hy
    obtain ⟨y₁, y₂, rfl⟩ : ∃ y₁ y₂, y = Fin.append y₁ y₂ :=
      ⟨_, _, eq_append (m := p.m) (n := q.m) y⟩
    rw [HenselSystem.isSolution_append] at hy
    have e₁ : eval₂ π (Fin.append y₁ y₂) (rename (Fin.castAdd q.m) z) = eval₂ π y₁ z := by
      rw [eval₂_rename, append_comp_castAdd]
    have e₂ : eval₂ π (Fin.append y₁ y₂) (rename (Fin.natAdd p.m) w) = eval₂ π y₂ w := by
      rw [eval₂_rename, append_comp_natAdd]
    exact ⟨(hfz π hπ _ hy.1).trans e₁.symm, (hgw π hπ _ hy.2).trans e₂.symm⟩

/-- **Sums** of Henselian functions are Henselian, with the sum of the residues. -/
theorem add (hf : IsHenselFun I f a) (hg : IsHenselFun I g b) :
    IsHenselFun I (fun π => f π + g π) (a + b) := by
  obtain ⟨p, z, w, hz, hw, h⟩ := exists_common hf hg
  refine ⟨p, z + w, ?_, fun π hπ y hy => ?_⟩
  · rw [map_add, add_sub_add_comm]
    exact I.add_mem hz hw
  · change f π + g π = _
    rw [eval₂_add, (h π hπ y hy).1, (h π hπ y hy).2]

/-- **Products** of Henselian functions are Henselian, with the product of the residues. -/
theorem mul (hf : IsHenselFun I f a) (hg : IsHenselFun I g b) :
    IsHenselFun I (fun π => f π * g π) (a * b) := by
  obtain ⟨p, z, w, hz, hw, h⟩ := exists_common hf hg
  refine ⟨p, z * w, ?_, fun π hπ y hy => ?_⟩
  · convert I.add_mem (I.mul_mem_right (aeval p.y₀ w) hz) (I.mul_mem_left a hw) using 1
    simp only [map_mul]
    ring
  · change f π * g π = _
    rw [eval₂_mul, (h π hπ y hy).1, (h π hπ y hy).2]

/-- **Negatives** of Henselian functions are Henselian, with the negative residue. -/
theorem neg (hf : IsHenselFun I f a) : IsHenselFun I (fun π => -f π) (-a) := by
  obtain ⟨p, z, hz, hfz⟩ := hf
  refine ⟨p, -z, ?_, fun π hπ y hy => ?_⟩
  · convert I.neg_mem hz using 1
    rw [map_neg]
    ring
  · change -f π = _
    rw [eval₂_neg, hfz π hπ y hy]

/-- The equation `t · z(Y) - 1` of the inverse, in the variables `Y` of `p` and one new
variable `t`. -/
private noncomputable def invEq (p : HenselSystem A I) (z : MvPolynomial (Fin p.m) A) :
    Fin 1 → MvPolynomial (Fin (p.m + 1)) A :=
  fun _ => X (Fin.natAdd p.m 0) * rename (Fin.castAdd 1) z - 1

private theorem aeval_invEq (p : HenselSystem A I) (z : MvPolynomial (Fin p.m) A) (u : A)
    (j : Fin 1) : aeval (Fin.append p.y₀ ![u]) (invEq p z j) = u * aeval p.y₀ z - 1 := by
  rw [invEq, map_sub, map_mul, aeval_X, aeval_rename, append_comp_castAdd, Fin.append_right,
    map_one]
  rfl

private theorem pderiv_invEq (p : HenselSystem A I) (z : MvPolynomial (Fin p.m) A) (j : Fin 1) :
    pderiv (Fin.natAdd p.m 0) (invEq p z j) = rename (Fin.castAdd 1) z := by
  rw [invEq, map_sub, Derivation.leibniz, pderiv_natAdd_rename_castAdd, pderiv_X_self,
    smul_zero, zero_add, smul_eq_mul, mul_one, Derivation.map_one_eq_zero, sub_zero]

/-- **Inverses.** If `u a ≡ 1 mod I`, then `π ↦ (f π)⁻¹` is Henselian with residue `u`: add the
variable `t` and the equation `t · z(Y) = 1`. -/
theorem inv {u : A} (hf : IsHenselFun I f a) (hu : u * a - 1 ∈ I) :
    IsHenselFun I (fun π => (f π)⁻¹) u := by
  obtain ⟨p, z, hz, hfz⟩ := hf
  have hres : u * aeval p.y₀ z - 1 ∈ I := by
    have e : u * aeval p.y₀ z - 1 = (u * a - 1) + u * (aeval p.y₀ z - a) := by ring
    rw [e]
    exact I.add_mem hu (I.mul_mem_left _ hz)
  have hH : ∀ j, aeval (Fin.append p.y₀ ![u]) (invEq p z j) ∈ I := fun j => by
    rw [aeval_invEq]
    exact hres
  have hJ : ∃ w, aeval (Fin.append p.y₀ ![u])
      (Matrix.of fun i j : Fin 1 => pderiv (Fin.natAdd p.m j) (invEq p z i)).det * w - 1 ∈ I := by
    refine ⟨u, ?_⟩
    rw [Matrix.det_fin_one, Matrix.of_apply, pderiv_invEq, aeval_rename, append_comp_castAdd,
      mul_comm]
    exact hres
  refine ⟨p.extend (invEq p z) ![u] hH hJ, X (Fin.natAdd p.m 0), ?_, fun π hπ y hy => ?_⟩
  · change aeval (Fin.append p.y₀ ![u]) (X (Fin.natAdd p.m 0)) - u ∈ I
    rw [aeval_X, Fin.append_right, Matrix.cons_val_zero, sub_self]
    exact I.zero_mem
  · obtain ⟨y₁, y₂, rfl⟩ : ∃ y₁ y₂, y = Fin.append y₁ y₂ :=
      ⟨_, _, eq_append (m := p.m) (n := 1) y⟩
    rw [HenselSystem.isSolution_extend] at hy
    obtain ⟨hp, hH0, -⟩ := hy
    have h0 : eval₂ π (Fin.append y₁ y₂)
        (X (Fin.natAdd p.m 0) * rename (Fin.castAdd 1) z - 1) = 0 := hH0 0
    rw [eval₂_sub, eval₂_mul, eval₂_X, eval₂_rename, append_comp_castAdd, Fin.append_right,
      eval₂_one, sub_eq_zero] at h0
    show (f π)⁻¹ = eval₂ π (Fin.append y₁ y₂) (X (Fin.natAdd p.m 0))
    rw [eval₂_X, Fin.append_right, hfz π hπ _ hp]
    exact inv_eq_of_mul_eq_one_right (by rw [mul_comm]; exact h0)

/-- **Polynomial expressions** over a second ring `B` in Henselian coordinates `y`, with the
coefficients mapped by a Henselian family `T` of ring homs that reduces to `τ` modulo `I`, are
Henselian, with any residue that reduces to the expression at the residues. -/
theorem eval₂ {B : Type u} [CommRing B] (T : (A →+* Ω) → (B →+* Ω)) (τ : B →+* A ⧸ I)
    (hT : ∀ b a, Ideal.Quotient.mk I a = τ b → IsHenselFun I (fun π => T π b) a)
    {σ : Type*} (y : (A →+* Ω) → σ → Ω) (y₀ : σ → A)
    (hy : ∀ l, IsHenselFun I (fun π => y π l) (y₀ l)) (P : MvPolynomial σ B) (a : A)
    (ha : Ideal.Quotient.mk I a = MvPolynomial.eval₂ τ (fun l => Ideal.Quotient.mk I (y₀ l)) P) :
    IsHenselFun I (fun π => MvPolynomial.eval₂ (T π) (y π) P) a := by
  induction P using MvPolynomial.induction_on generalizing a with
  | C c =>
    rw [MvPolynomial.eval₂_C] at ha
    exact (hT c a ha).congr fun π _ => MvPolynomial.eval₂_C _ _ _
  | add P Q hP hQ =>
    obtain ⟨a₁, ha₁⟩ := Ideal.Quotient.mk_surjective
      (MvPolynomial.eval₂ τ (fun l => Ideal.Quotient.mk I (y₀ l)) P)
    obtain ⟨a₂, ha₂⟩ := Ideal.Quotient.mk_surjective
      (MvPolynomial.eval₂ τ (fun l => Ideal.Quotient.mk I (y₀ l)) Q)
    refine (((hP a₁ ha₁).add (hQ a₂ ha₂)).of_sub_mem ?_).congr fun π _ =>
      MvPolynomial.eval₂_add _ _
    rw [← Ideal.Quotient.eq, map_add, ha₁, ha₂, ha, MvPolynomial.eval₂_add]
  | mul_X P l hP =>
    obtain ⟨a₁, ha₁⟩ := Ideal.Quotient.mk_surjective
      (MvPolynomial.eval₂ τ (fun l => Ideal.Quotient.mk I (y₀ l)) P)
    refine (((hP a₁ ha₁).mul (hy l)).of_sub_mem ?_).congr fun π _ => by
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    rw [← Ideal.Quotient.eq, map_mul, ha₁, ha, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]

/-- **The identity principle**, function form. Over a normal domain with `I` prime, a Henselian
function that vanishes at one injective admissible point vanishes at every admissible point. -/
theorem eq_zero [IsDomain A] [IsIntegrallyClosed A] [I.IsPrime] (hf : IsHenselFun I f a)
    {π₀ : A →+* Ω} (h₀ : IsAdmissiblePoint I π₀) (hinj : Function.Injective π₀) (hf₀ : f π₀ = 0)
    {π : A →+* Ω} (hπ : IsAdmissiblePoint I π) : f π = 0 := by
  obtain ⟨p, z, -, hfz⟩ := hf
  obtain ⟨y₀', hy₀'⟩ := p.exists_isSolution h₀
  obtain ⟨y, hy⟩ := p.exists_isSolution hπ
  rw [hfz π hπ y hy]
  exact p.eval₂_eq_zero h₀ hinj hπ hy₀' hy ((hfz π₀ h₀ y₀' hy₀').symm.trans hf₀)

end IsHenselFun

end Singularity.Charts.HenselFun
