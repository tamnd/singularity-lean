/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.HenselFun

/-!
# Henselian functions: presentations

A square system indexed by any finite type, with a root modulo `I` and a Jacobian determinant that
is a unit modulo `I`, is a Hensel system after a numbering of the index type, with the same
solutions. A Hensel system `q` refines `p` when the variables of `p` embed in those of `q`, the root
going along and each solution of `q` restricting to a solution of `p`; any two systems have a
common refinement. A representation `(p, z)` of a Henselian function moves to every refinement of
`p`, and finitely many Henselian functions have representations over one common system.

## Main results

* `HenselSystem.exists_of_fintype`: square systems indexed by a finite type.
* `HenselSystem.Refines`, `HenselSystem.exists_common_refines`: refinements, and a common
  refinement of two systems.
* `HenselFun.Represents`, `HenselFun.Represents.of_refines`, `HenselFun.exists_represents_finset`:
  representations, their transport to a refinement, and a common system for a finite family.

This is items P1, P3 and P4 of block B2 of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

universe u

namespace Singularity.Charts

variable {κ : Type u} [Field κ]

local notation "Ω" => HahnSeries ℝ κ

variable {A : Type u} [CommRing A] {I : Ideal A}

namespace HenselSystem

section Fintype

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (e : ι ≃ Fin n)

omit [Fintype ι] [DecidableEq ι] in
/-- Renaming along `e` and evaluating at `y₀ ∘ e⁻¹` is evaluating at `y₀`. -/
private theorem aeval_comp_symm_rename (y₀ : ι → A) (P : MvPolynomial ι A) :
    aeval (y₀ ∘ e.symm) (rename e P) = aeval y₀ P := by
  rw [aeval_rename, Function.comp_assoc, e.symm_comp_self, Function.comp_id]

/-- The Jacobian determinant of the renamed system is the renamed Jacobian determinant. -/
private theorem aeval_jacobianDet_rename (G : ι → MvPolynomial ι A) (y₀ : ι → A) :
    aeval (y₀ ∘ e.symm) (jacobianDet fun k => rename e (G (e.symm k))) =
      aeval y₀ (Matrix.of fun i j => pderiv j (G i)).det := by
  have hM : (Matrix.of fun k l : Fin n => pderiv l (rename e (G (e.symm k)))) =
      (rename (R := A) e).toRingHom.mapMatrix
        ((Matrix.of fun i j => pderiv j (G i)).submatrix e.symm e.symm) := by
    refine Matrix.ext fun k l => ?_
    change pderiv l (rename e (G (e.symm k))) = rename e (pderiv (e.symm l) (G (e.symm k)))
    rw [← pderiv_rename e.injective, e.apply_symm_apply]
  rw [jacobianDet, hM, ← RingHom.map_det, Matrix.det_submatrix_equiv_self]
  exact aeval_comp_symm_rename e y₀ _

variable (G : ι → MvPolynomial ι A) (y₀ : ι → A) (hG : ∀ i, aeval y₀ (G i) ∈ I)
  (hJ : ∃ w : A, aeval y₀ (Matrix.of fun i j => pderiv j (G i)).det * w - 1 ∈ I)

/-- The system `G` with its variables and equations numbered along `e`. -/
private noncomputable def ofEquiv : HenselSystem A I where
  m := n
  G k := rename e (G (e.symm k))
  y₀ := y₀ ∘ e.symm
  hG k := by
    rw [aeval_comp_symm_rename]
    exact hG _
  hJ := by
    obtain ⟨w, hw⟩ := hJ
    exact ⟨w, by rwa [aeval_jacobianDet_rename]⟩

private theorem isSolution_ofEquiv (π : A →+* Ω) (y : Fin n → Ω) :
    (ofEquiv e G y₀ hG hJ).IsSolution π y ↔
      (∀ i, eval₂ π (y ∘ e) (G i) = 0) ∧ ∀ i, absVal (y (e i) - π (y₀ i)) < 1 := by
  change ((∀ k, eval₂ π y (rename e (G (e.symm k))) = 0) ∧
    ∀ k, absVal (y k - π (y₀ (e.symm k))) < 1) ↔ _
  simp only [eval₂_rename]
  refine and_congr ⟨fun h i => ?_, fun h k => h _⟩ ⟨fun h i => ?_, fun h k => ?_⟩
  · simpa using h (e i)
  · simpa using h (e i)
  · simpa using h (e.symm k)

end Fintype

/-- **Square systems indexed by a finite type.** A square system indexed by `ι`, with a root modulo
`I` and a Jacobian determinant that is a unit modulo `I`, is a Hensel system after a numbering of
`ι`, with the same solutions. -/
theorem exists_of_fintype {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ι → MvPolynomial ι A) (y₀ : ι → A) (hG : ∀ i, aeval y₀ (G i) ∈ I)
    (hJ : ∃ w : A, aeval y₀ (Matrix.of fun i j => pderiv j (G i)).det * w - 1 ∈ I) :
    ∃ (q : HenselSystem A I) (e : ι ≃ Fin q.m), (∀ i, q.y₀ (e i) = y₀ i) ∧
      ∀ (π : A →+* Ω) (y : Fin q.m → Ω), q.IsSolution π y ↔
        (∀ i, MvPolynomial.eval₂ π (y ∘ e) (G i) = 0) ∧
          ∀ i, absVal (y (e i) - π (y₀ i)) < 1 :=
  ⟨ofEquiv (Fintype.equivFin ι) G y₀ hG hJ, Fintype.equivFin ι,
    fun i => congrArg y₀ ((Fintype.equivFin ι).symm_apply_apply i),
    fun π y => isSolution_ofEquiv (Fintype.equivFin ι) G y₀ hG hJ π y⟩

/-- `q` **refines** `p`: the variables of `p` embed in those of `q`, the root going along, and over
every Hahn field of the universe of `A`, each solution of `q` at an admissible point restricts to
a solution of `p`. -/
def Refines (p q : HenselSystem A I) : Prop :=
  ∃ ρ : Fin p.m → Fin q.m, (∀ i, q.y₀ (ρ i) = p.y₀ i) ∧
    ∀ (K : Type u) [Field K] (π : A →+* HahnSeries ℝ K), IsAdmissiblePoint I π →
      ∀ y, q.IsSolution π y → p.IsSolution π (y ∘ ρ)

/-- The solutions of `p.append q` are the pairs of solutions, read off the two blocks. -/
private theorem isSolution_append_iff (p q : HenselSystem A I) {π : A →+* Ω}
    (y : Fin (p.m + q.m) → Ω) :
    (p.append q).IsSolution π y ↔
      p.IsSolution π (y ∘ Fin.castAdd q.m) ∧ q.IsSolution π (y ∘ Fin.natAdd p.m) := by
  obtain ⟨y₁, y₂, rfl⟩ : ∃ y₁ y₂, y = Fin.append y₁ y₂ :=
    ⟨_, _, (Fin.append_castAdd_natAdd (m := p.m) (n := q.m) (f := y)).symm⟩
  rw [isSolution_append, append_comp_castAdd, append_comp_natAdd]

/-- **Common refinement.** Any two Hensel systems are refined by the two side by side. -/
theorem exists_common_refines (p p' : HenselSystem A I) :
    ∃ q : HenselSystem A I, p.Refines q ∧ p'.Refines q :=
  ⟨p.append p',
    ⟨Fin.castAdd p'.m, fun i => Fin.append_left p.y₀ p'.y₀ i,
      fun _ _ _ _ y hy => ((isSolution_append_iff p p' y).1 hy).1⟩,
    ⟨Fin.natAdd p.m, fun i => Fin.append_right p.y₀ p'.y₀ i,
      fun _ _ _ _ y hy => ((isSolution_append_iff p p' y).1 hy).2⟩⟩

end HenselSystem

namespace HenselFun

/-- `(p, z)` **represents** `f` with residue `a`: `z(y₀) ≡ a mod I` and `f π = z^π(y)` at every
solution `y` of `p` over every admissible `π`. -/
def Represents (p : HenselSystem A I) (z : MvPolynomial (Fin p.m) A) (f : (A →+* Ω) → Ω)
    (a : A) : Prop :=
  aeval p.y₀ z - a ∈ I ∧
    ∀ π : A →+* Ω, IsAdmissiblePoint I π → ∀ y, p.IsSolution π y → f π = MvPolynomial.eval₂ π y z

/-- A representation moves to a refinement, by renaming the polynomial. -/
theorem Represents.of_refines {p q : HenselSystem A I} (h : p.Refines q)
    {z : MvPolynomial (Fin p.m) A} {f : (A →+* Ω) → Ω} {a : A} (hf : Represents p z f a) :
    ∃ z' : MvPolynomial (Fin q.m) A, Represents q z' f a := by
  obtain ⟨ρ, hρ, hsol⟩ := h
  have e : q.y₀ ∘ ρ = p.y₀ := funext hρ
  refine ⟨rename ρ z, ?_, fun π hπ y hy => ?_⟩
  · rw [aeval_rename, e]
    exact hf.1
  · rw [eval₂_rename]
    exact hf.2 π hπ _ (hsol κ π hπ y hy)

/-- **A common system for a finite family.** Finitely many Henselian functions have
representations over one Hensel system. -/
theorem exists_represents_finset {ι : Type*} (s : Finset ι) (f : ι → (A →+* Ω) → Ω)
    (a : ι → A) (h : ∀ i ∈ s, IsHenselFun I (f i) (a i)) :
    ∃ (q : HenselSystem A I) (z : ι → MvPolynomial (Fin q.m) A),
      ∀ i ∈ s, Represents q (z i) (f i) (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨HenselSystem.empty, fun _ => 0, fun i hi => by simp at hi⟩
  | @insert j s hj ih =>
    obtain ⟨q, z, hz⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨p, w, hw⟩ := h j (Finset.mem_insert_self j s)
    obtain ⟨r, hqr, hpr⟩ := HenselSystem.exists_common_refines q p
    choose z' hz' using fun i (hi : i ∈ s) => (hz i hi).of_refines hqr
    obtain ⟨w', hw'⟩ := Represents.of_refines (z := w) (f := f j) (a := a j) hpr hw
    refine ⟨r, fun i => if hi : i ∈ s then z' i hi else w', fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · simp only [hj, ↓reduceDIte]
      exact hw'
    · simp only [hi, ↓reduceDIte]
      exact hz' i hi

end HenselFun

end Singularity.Charts
