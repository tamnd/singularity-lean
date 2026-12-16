/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.HenselFunRing
import Singularity.Charts.Proof.HenselFunPresent

/-!
# Henselian functions: Hensel closure, composition, and the closure properties

Let `T` carry each admissible point of `(A, I)` to a point of a second ring `B`, with Henselian
coordinates that reduce to `τ : B → A / I` modulo `I`. A square system over `B` with a simple root
modulo `I` then has Henselian solution functions (`HenselFun.IsHenselFun.hensel`). If `τ` kills an
ideal `J` of `B`, then `T` sends admissible points of `(A, I)` to admissible points of `(B, J)`,
and Henselian functions of `(B, J)` composed with `T` are Henselian (`HenselFun.IsHenselFun.comp`).
With the earlier files this proves every closure property (`HenselFun.henselFun_closure`).

## Proof outline

For the Hensel closure, represent the finitely many coefficients of the system over one Hensel
system `q` (`HenselFun.exists_represents_finset`), and replace each coefficient by its
representing polynomial in the variables of `q`. The new equations extend `q`
(`HenselSystem.extend`): modulo `I`, with the variables of `q` set to the root of `q`, they reduce
to the system mapped by `τ`, and so do their derivatives in the new variables. The solution
functions are the new coordinates of the unique solution of the extended system. For composition,
lift the system of a representation over `B` in the same way and evaluate the polynomial at the
lifted solution (`HenselFun.IsHenselFun.eval₂`).

This is items X1, X2 and X3 of block B2 of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

universe u

namespace Singularity.Charts.HenselFun

variable {κ : Type u} [Field κ]

local notation "Ω" => HahnSeries ℝ κ

variable {A : Type u} [CommRing A] {I : Ideal A}

section Lift

variable {B : Type*} [CommRing B] {k m : ℕ}

/-- The polynomial `P` over `B` in `m` variables, with each coefficient `b` replaced by the
polynomial `c b` in `k` further variables, placed in front. -/
private noncomputable def liftCoeffs (c : B → MvPolynomial (Fin k) A) (P : MvPolynomial (Fin m) B) :
    MvPolynomial (Fin (k + m)) A :=
  ∑ s ∈ P.support, rename (Fin.castAdd m) (c (P.coeff s)) * rename (Fin.natAdd k) (monomial s 1)

/-- Evaluating the lift is evaluating `P` with the coefficients evaluated. -/
private theorem eval₂_liftCoeffs (c : B → MvPolynomial (Fin k) A) (P : MvPolynomial (Fin m) B)
    (π : A →+* Ω) (T : B →+* Ω) (u : Fin k → Ω) (v : Fin m → Ω)
    (hc : ∀ s ∈ P.support, eval₂ π u (c (P.coeff s)) = T (P.coeff s)) :
    eval₂ π (Fin.append u v) (liftCoeffs c P) = eval₂ T v P := by
  conv_rhs => rw [P.as_sum]
  rw [liftCoeffs, eval₂_sum, eval₂_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [eval₂_mul, eval₂_rename, eval₂_rename, append_comp_castAdd, append_comp_natAdd, hc s hs,
    eval₂_monomial, eval₂_monomial, map_one, one_mul]

variable (I) in
/-- Reduction modulo `I` with the first `k` variables set to `v₀`. -/
private noncomputable def resHom (v₀ : Fin k → A) (m : ℕ) :
    MvPolynomial (Fin (k + m)) A →+* MvPolynomial (Fin m) (A ⧸ I) :=
  eval₂Hom (C.comp (Ideal.Quotient.mk I)) (Fin.append (fun i => C (Ideal.Quotient.mk I (v₀ i))) X)

private theorem resHom_C (v₀ : Fin k → A) (a : A) :
    resHom I v₀ m (C a) = C (Ideal.Quotient.mk I a) := by
  rw [resHom, eval₂Hom_C, RingHom.comp_apply]

private theorem resHom_X_castAdd (v₀ : Fin k → A) (i : Fin k) :
    resHom I v₀ m (X (Fin.castAdd m i)) = C (Ideal.Quotient.mk I (v₀ i)) := by
  rw [resHom, eval₂Hom_X', Fin.append_left]

private theorem resHom_X_natAdd (v₀ : Fin k → A) (j : Fin m) :
    resHom I v₀ m (X (Fin.natAdd k j)) = X j := by
  rw [resHom, eval₂Hom_X', Fin.append_right]

/-- Evaluation modulo `I` factors through `resHom`. -/
private theorem mk_aeval_append (v₀ : Fin k → A) (w : Fin m → A)
    (x : MvPolynomial (Fin (k + m)) A) :
    Ideal.Quotient.mk I (aeval (Fin.append v₀ w) x) =
      eval (fun l => Ideal.Quotient.mk I (w l)) (resHom I v₀ m x) := by
  induction x using MvPolynomial.induction_on with
  | C a => rw [aeval_C, resHom_C, eval_C, Algebra.algebraMap_self, RingHom.id_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    simp only [map_mul, hp]
    congr 1
    induction n using Fin.addCases with
    | left i => rw [aeval_X, Fin.append_left, resHom_X_castAdd, eval_C]
    | right j => rw [aeval_X, Fin.append_right, resHom_X_natAdd, eval_X]

private theorem resHom_pderiv_X (v₀ : Fin k → A) (j : Fin m) (n : Fin (k + m)) :
    resHom I v₀ m (pderiv (Fin.natAdd k j) (X n)) = pderiv j (resHom I v₀ m (X n)) := by
  induction n using Fin.addCases with
  | left i =>
    rw [← rename_X (Fin.castAdd m), pderiv_natAdd_rename_castAdd, map_zero, rename_X,
      resHom_X_castAdd, pderiv_C]
  | right l =>
    rw [resHom_X_natAdd, pderiv_X, pderiv_X]
    rcases eq_or_ne l j with rfl | h
    · rw [Pi.single_eq_same, Pi.single_eq_same, map_one]
    · have h' : Fin.natAdd k l ≠ Fin.natAdd k j := fun e =>
        h (Fin.ext (by simpa [Fin.ext_iff] using e))
      simp [h, h']

/-- `resHom` takes derivatives in the last `m` variables to derivatives. -/
private theorem resHom_pderiv (v₀ : Fin k → A) (j : Fin m) (x : MvPolynomial (Fin (k + m)) A) :
    resHom I v₀ m (pderiv (Fin.natAdd k j) x) = pderiv j (resHom I v₀ m x) := by
  induction x using MvPolynomial.induction_on with
  | C a => rw [pderiv_C, map_zero, resHom_C, pderiv_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hp, resHom_pderiv_X]

private theorem resHom_rename_castAdd (v₀ : Fin k → A) (x : MvPolynomial (Fin k) A) :
    resHom I v₀ m (rename (Fin.castAdd m) x) = C (Ideal.Quotient.mk I (aeval v₀ x)) := by
  induction x using MvPolynomial.induction_on with
  | C a => rw [rename_C, resHom_C, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp => simp only [map_mul, hp, rename_X, resHom_X_castAdd, aeval_X]

private theorem resHom_rename_natAdd (v₀ : Fin k → A) (x : MvPolynomial (Fin m) A) :
    resHom I v₀ m (rename (Fin.natAdd k) x) = map (Ideal.Quotient.mk I) x := by
  induction x using MvPolynomial.induction_on with
  | C a => rw [rename_C, resHom_C, map_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp => simp only [map_mul, hp, rename_X, resHom_X_natAdd, map_X]

/-- Modulo `I`, at the root `v₀` of the first variables, the lift of `P` is `P` mapped by `τ`. -/
private theorem resHom_liftCoeffs (τ : B →+* A ⧸ I) (v₀ : Fin k → A)
    (c : B → MvPolynomial (Fin k) A) (P : MvPolynomial (Fin m) B)
    (hc : ∀ s ∈ P.support, Ideal.Quotient.mk I (aeval v₀ (c (P.coeff s))) = τ (P.coeff s)) :
    resHom I v₀ m (liftCoeffs c P) = map τ P := by
  conv_rhs => rw [P.as_sum]
  rw [liftCoeffs, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [map_mul, resHom_rename_castAdd, resHom_rename_natAdd, MvPolynomial.map_monomial,
    map_one, hc s hs, C_mul_monomial, mul_one]

/-- The Jacobian determinant of the lifted system in the last `m` variables reduces to the
Jacobian determinant of `G` mapped by `τ`. -/
private theorem resHom_det_liftCoeffs (τ : B →+* A ⧸ I) (v₀ : Fin k → A)
    (c : B → MvPolynomial (Fin k) A) (G : Fin m → MvPolynomial (Fin m) B)
    (hc : ∀ i, ∀ s ∈ (G i).support,
      Ideal.Quotient.mk I (aeval v₀ (c ((G i).coeff s))) = τ ((G i).coeff s)) :
    resHom I v₀ m (Matrix.of fun i j : Fin m => pderiv (Fin.natAdd k j) (liftCoeffs c (G i))).det =
      map τ (jacobianDet G) := by
  rw [RingHom.map_det, jacobianDet, RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [resHom_pderiv, resHom_liftCoeffs τ v₀ c (G i) (hc i), pderiv_map]

end Lift

namespace IsHenselFun

/-- **Hensel closure.** Let `T` carry each admissible point of `(A, I)` to a point of `B` with
Henselian coordinates, reducing to `τ` modulo `I`. A square system over `B` with a root modulo
`I` at which the Jacobian determinant is a unit has Henselian solution functions. -/
theorem hensel {B : Type u} [CommRing B] (T : (A →+* Ω) → (B →+* Ω)) (τ : B →+* A ⧸ I)
    (hT : ∀ b a, Ideal.Quotient.mk I a = τ b → IsHenselFun I (fun π => T π b) a)
    {m : ℕ} (G : Fin m → MvPolynomial (Fin m) B) (y₀ : Fin m → A)
    (hG : ∀ i, MvPolynomial.eval₂ τ (fun l => Ideal.Quotient.mk I (y₀ l)) (G i) = 0)
    (hJ : IsUnit (MvPolynomial.eval₂ τ (fun l => Ideal.Quotient.mk I (y₀ l)) (jacobianDet G))) :
    ∃ y : (A →+* Ω) → Fin m → Ω, (∀ l, IsHenselFun I (fun π => y π l) (y₀ l)) ∧
      ∀ π : A →+* Ω, IsAdmissiblePoint I π → ∀ i, MvPolynomial.eval₂ (T π) (y π) (G i) = 0 := by
  classical
  choose r hr using fun b : B => Ideal.Quotient.mk_surjective (I := I) (τ b)
  let S : Finset B := Finset.univ.biUnion fun i => (G i).support.image (G i).coeff
  have hS : ∀ i, ∀ s ∈ (G i).support, (G i).coeff s ∈ S := fun i s hs =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hs⟩
  obtain ⟨q, c, hc⟩ :=
    exists_represents_finset S (fun b π => T π b) r fun b _ => hT b (r b) (hr b)
  have hres : ∀ i, ∀ s ∈ (G i).support,
      Ideal.Quotient.mk I (aeval q.y₀ (c ((G i).coeff s))) = τ ((G i).coeff s) := by
    intro i s hs
    rw [← hr, Ideal.Quotient.eq]
    exact (hc _ (hS i s hs)).1
  have hH : ∀ i, aeval (Fin.append q.y₀ y₀) (liftCoeffs c (G i)) ∈ I := by
    intro i
    rw [← Ideal.Quotient.eq_zero_iff_mem, mk_aeval_append, resHom_liftCoeffs τ q.y₀ c (G i) (hres i),
      eval_map]
    exact hG i
  have hJ' : ∃ w, aeval (Fin.append q.y₀ y₀)
      (Matrix.of fun i j : Fin m => pderiv (Fin.natAdd q.m j) (liftCoeffs c (G i))).det * w - 1 ∈
        I := by
    obtain ⟨u, hu⟩ := hJ
    obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (I := I) (↑u⁻¹ : A ⧸ I)
    refine ⟨w, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hw, mk_aeval_append,
      resHom_det_liftCoeffs τ q.y₀ c G hres, eval_map, ← hu, Units.mul_inv, sub_self]
  let p := q.extend (fun i => liftCoeffs c (G i)) y₀ hH hJ'
  have key : ∀ π : A →+* Ω, IsAdmissiblePoint I π → ∀ y, p.IsSolution π y →
      ∀ i, MvPolynomial.eval₂ (T π) (fun l => y (Fin.natAdd q.m l)) (G i) = 0 := by
    intro π hπ y hy i
    obtain ⟨y₁, y₂, rfl⟩ : ∃ y₁ y₂, y = Fin.append y₁ y₂ :=
      ⟨_, _, (Fin.append_castAdd_natAdd (m := q.m) (n := m) (f := y)).symm⟩
    obtain ⟨hq, hH0, -⟩ :=
      (HenselSystem.isSolution_extend (p := q) (fun i => liftCoeffs c (G i)) y₀ hH hJ' y₁ y₂).1 hy
    have h0 : MvPolynomial.eval₂ π (Fin.append y₁ y₂) (liftCoeffs c (G i)) = 0 := hH0 i
    rw [eval₂_liftCoeffs c (G i) π (T π) y₁ y₂
      fun s hs => ((hc _ (hS i s hs)).2 π hπ y₁ hq).symm] at h0
    simpa only [Fin.append_right] using h0
  refine ⟨fun π l => if hπ : IsAdmissiblePoint I π then
      (p.exists_isSolution hπ).choose (Fin.natAdd q.m l) else 0, fun l => ?_, fun π hπ i => ?_⟩
  · refine ⟨p, X (Fin.natAdd q.m l), ?_, fun π hπ y hy => ?_⟩
    · change aeval (Fin.append q.y₀ y₀) (X (Fin.natAdd q.m l)) - y₀ l ∈ I
      rw [aeval_X, Fin.append_right, sub_self]
      exact I.zero_mem
    · simp only [hπ, ↓reduceDIte]
      rw [(p.existsUnique_isSolution hπ).unique (p.exists_isSolution hπ).choose_spec hy]
      exact (eval₂_X π y _).symm
  · simp only [hπ, ↓reduceDIte]
    exact key π hπ _ (p.exists_isSolution hπ).choose_spec i

/-- **Composition.** Under the hypotheses of `hensel`, if `τ` kills the ideal `J` of `B`, then
`T` sends admissible points of `(A, I)` to admissible points of `(B, J)`, and a Henselian function
of `(B, J)` composed with `T` is Henselian, with any residue that reduces to the image of its
residue under `τ`. -/
theorem comp {B : Type u} [CommRing B] (J : Ideal B) (T : (A →+* Ω) → (B →+* Ω))
    (τ : B →+* A ⧸ I)
    (hT : ∀ b a, Ideal.Quotient.mk I a = τ b → IsHenselFun I (fun π => T π b) a)
    (hJτ : ∀ b ∈ J, τ b = 0) :
    (∀ π, IsAdmissiblePoint I π → IsAdmissiblePoint J (T π)) ∧
      ∀ (g : (B →+* Ω) → Ω) (b : B) (a : A), IsHenselFun J g b →
        Ideal.Quotient.mk I a = τ b → IsHenselFun I (fun π => g (T π)) a := by
  have hadm : ∀ π, IsAdmissiblePoint I π → IsAdmissiblePoint J (T π) := by
    intro π hπ
    refine ⟨fun b => ?_, fun b hb => ?_⟩
    · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := I) (τ b)
      exact ((hT b a ha).absVal_sub_lt_and_le_one hπ).2
    · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := I) (τ b)
      have haI : a ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, ha]
        exact hJτ b hb
      have h := ((hT b a ha).absVal_sub_lt_and_le_one hπ).1
      simpa using Valuation.map_add_lt _ h (hπ.2 a haI)
  refine ⟨hadm, fun g b a hg hab => ?_⟩
  obtain ⟨p, z, hz, hgz⟩ := hg
  choose y₀ hy₀ using fun l => Ideal.Quotient.mk_surjective (I := I) (τ (p.y₀ l))
  have hev : ∀ P : MvPolynomial (Fin p.m) B,
      MvPolynomial.eval₂ τ (fun l => Ideal.Quotient.mk I (y₀ l)) P = τ (aeval p.y₀ P) := by
    intro P
    rw [aeval_def, eval₂_comp_left, Algebra.algebraMap_self, RingHom.comp_id]
    congr 1
    funext l
    exact hy₀ l
  obtain ⟨y, hyH, hyE⟩ := hensel T τ hT p.G y₀ (fun i => (hev _).trans (hJτ _ (p.hG i))) (by
    obtain ⟨w, hw⟩ := p.hJ
    have h := hJτ _ hw
    rw [map_sub, map_mul, map_one, sub_eq_zero] at h
    rw [hev]
    exact ⟨⟨_, _, h, (mul_comm _ _).trans h⟩, rfl⟩)
  have hsol : ∀ π, IsAdmissiblePoint I π → p.IsSolution (T π) (y π) := by
    intro π hπ
    refine ⟨hyE π hπ, fun l => ?_⟩
    have h₁ := ((hyH l).absVal_sub_lt_and_le_one hπ).1
    have h₂ := ((hT (p.y₀ l) (y₀ l) (hy₀ l)).absVal_sub_lt_and_le_one hπ).1
    have e : y π l - T π (p.y₀ l) = (y π l - π (y₀ l)) - (T π (p.y₀ l) - π (y₀ l)) := by ring
    rw [e]
    exact Valuation.map_sub_lt _ h₁ h₂
  have ha : Ideal.Quotient.mk I a =
      MvPolynomial.eval₂ τ (fun l => Ideal.Quotient.mk I (y₀ l)) z := by
    have h := hJτ _ hz
    rw [map_sub, sub_eq_zero] at h
    rw [hev, hab, h]
  exact (IsHenselFun.eval₂ T τ hT y y₀ hyH z a ha).congr fun π hπ =>
    hgz (T π) (hadm π hπ) (y π) (hsol π hπ)

end IsHenselFun

/-- **The closure properties** of the Henselian functions hold for every ring `A` and ideal `I`
of the universe of `κ`, over any field `κ`. -/
theorem henselFun_closure (κ : Type u) [Field κ] : ClosureProperties κ := fun _ _ _ =>
  { existsUnique_isSolution := fun p {_} hπ => p.existsUnique_isSolution hπ
    apply := isHenselFun_apply
    add := IsHenselFun.add
    mul := IsHenselFun.mul
    neg := IsHenselFun.neg
    of_sub_mem := IsHenselFun.of_sub_mem
    congr := IsHenselFun.congr
    absVal_sub_lt_and_le_one := IsHenselFun.absVal_sub_lt_and_le_one
    inv := IsHenselFun.inv
    hensel := IsHenselFun.hensel
    comp := IsHenselFun.comp }

end Singularity.Charts.HenselFun
