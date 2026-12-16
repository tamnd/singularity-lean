/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.EtaleHenselRoot
import Singularity.Charts.Proof.EtaleIdentity

/-!
# Values of Hensel systems in Hensel closed rings

This file is item Θ5-2 of the ball-map descent for Statement C. Let `p` be a Hensel system over `A` modulo `I`: a square system `G` with a root `y₀` modulo `I` at which the Jacobian determinant is a unit modulo `I`. Let `y` be a solution of `p` over an admissible point `π : A → Ω`, and let `S` be a Hensel closed subring of `Ω` that contains `π(A)`. Then every coordinate of `y` lies in `S`. There is also a relative form: if `π(a) / μ ∈ S` for all `a ∈ I`, then `(q(y) - π(a₀)) / μ ∈ S` for every polynomial `q` over `A` with `q(y₀) ≡ a₀` modulo `I`.

## Main results

* `Charts.exists_eval₂_sub_eval₂_eq_sum`: first order divided differences. For a polynomial `g` and two points `x`, `x₀`, the difference `g(x) - g(x₀)` is `∑ h_j (x_j - x₀_j)` with each `h_j ≡ ∂_j g(x₀)` modulo the ideal of the differences `x_k - x₀_k`.
* `Charts.HenselSystem.IsSolution.mem_of_isHenselClosed`: the coordinates of a solution over an admissible point `π` lie in every Hensel closed `S ⊇ π(A)`.
* `Charts.HenselSystem.IsSolution.sub_div_mem_of_isHenselClosed`, `Charts.HenselSystem.IsSolution.div_mem_of_isHenselClosed`: the relative form `(q(y) - π(a₀)) / μ ∈ S`.

## The proofs

The solution gives a ring hom `χ` from the étale algebra `E = (A[Y] / (G))_J` into the closed unit ball, with `χ = π` on `A` and `χ(Y_i) = y_i` (`HenselSystem.exists_ringHom_of_isSolution`). Modulo the open unit ball, `χ` factors through the reduction `E → A / I`, so every value `χ(e)` is within distance `< 1` of some `π(a)`, which lies in `S`. The étale criterion `IsHenselClosed.map_mem_of_etale` then puts every value of `χ` in `S`, and `y_i = χ(Y_i)` in particular.

For the relative form, work in `T = S ∩ 𝒪`, which contains `π(A)` and the solution. Divided differences give `0 = G(y) = G(π y₀) + H (y - π y₀)` for a matrix `H` over `T` with `H ≡ (∂_j G_i)(π y₀)` modulo the elements of absolute value `< 1`. So `|det H| = |π(J(y₀))| = 1`, and `det H` is a unit of `T` because `S` contains the inverses of its elements of absolute value `1`. In the ideal `{x ∈ T : x / μ ∈ S}` of `T`, the entries of `G(π y₀) = π(G(y₀))` lie in it because `G(y₀) ∈ I`, so `det H · (y - π y₀) = -adj(H) G(π y₀)` lies in it, and so does `y - π y₀`. A last divided difference for `q` gives the claim.

## The choices

* The relative form takes no hypothesis `μ ≠ 0`: for `μ = 0` both sides of the division are `0` in Lean, and the claim holds trivially.
* No completeness of `S` and no inclusion `S ⊆ 𝒪` is assumed; the unit argument runs in `S ∩ 𝒪`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial
open scoped Matrix

universe u

namespace Singularity.Charts

/-- **First order divided differences.** For a polynomial `g` over `A`, a ring hom `φ : A → R` and two points `x`, `x₀` of `R`, there are `h_j ∈ R` with `g(x) - g(x₀) = ∑ h_j (x_j - x₀_j)` and `h_j ≡ ∂_j g(x₀)` modulo the ideal of the differences `x_k - x₀_k`. -/
theorem exists_eval₂_sub_eval₂_eq_sum {A R : Type*} [CommRing A] [CommRing R] {m : ℕ}
    (φ : A →+* R) (x x₀ : Fin m → R) (g : MvPolynomial (Fin m) A) :
    ∃ h : Fin m → R, eval₂ φ x g - eval₂ φ x₀ g = ∑ j, h j * (x j - x₀ j) ∧
      ∀ j, h j - eval₂ φ x₀ (pderiv j g) ∈ Ideal.span (Set.range fun k => x k - x₀ k) := by
  classical
  set d := Ideal.span (Set.range fun k => x k - x₀ k)
  have hd : ∀ k, x k - x₀ k ∈ d := fun k => Ideal.subset_span ⟨k, rfl⟩
  induction g using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp, fun j => by simp⟩
  | add g g' hg hg' =>
    obtain ⟨h, h1, h2⟩ := hg
    obtain ⟨h', h1', h2'⟩ := hg'
    refine ⟨h + h', ?_, fun j => ?_⟩
    · simp only [eval₂_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, ← h1, ← h1']
      ring
    · simp only [map_add, eval₂_add, Pi.add_apply]
      convert d.add_mem (h2 j) (h2' j) using 1
      ring
  | mul_X g i hg =>
    obtain ⟨h, h1, h2⟩ := hg
    refine ⟨fun j => h j * x i + if j = i then eval₂ φ x₀ g else 0, ?_, fun j => ?_⟩
    · simp only [eval₂_mul, eval₂_X, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [show ∑ j, h j * x i * (x j - x₀ j) = (∑ j, h j * (x j - x₀ j)) * x i by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring, ← h1]
      ring
    · have e : eval₂ φ x₀ (pderiv j (g * X i)) =
          eval₂ φ x₀ (pderiv j g) * x₀ i + if j = i then eval₂ φ x₀ g else 0 := by
        rw [pderiv_mul, pderiv_X]
        by_cases hji : j = i
        · subst hji
          simp
        · have hij : i ≠ j := Ne.symm hji
          simp [hji, hij]
      rw [e]
      convert d.add_mem (d.mul_mem_right (x i) (h2 j)) (d.mul_mem_left
        (eval₂ φ x₀ (pderiv j g)) (hd i)) using 1
      ring

variable {κ : Type u} [Field κ]

local notation "Ω" => HahnSeries ℝ κ

variable {A : Type u} [CommRing A] {I : Ideal A}

namespace HenselSystem

/-- **Values of a Hensel system.** The coordinates of a solution `y` of a Hensel system over an admissible point `π` lie in every Hensel closed subring `S` of `Ω` that contains `π(A)`. -/
theorem IsSolution.mem_of_isHenselClosed {p : HenselSystem A I} {π : A →+* Ω}
    (hπ : IsAdmissiblePoint I π) {y : Fin p.m → Ω} (hy : p.IsSolution π y)
    {S : Subring Ω} (hS : IsHenselClosed S) (hπS : ∀ a, π a ∈ S) (i : Fin p.m) : y i ∈ S := by
  obtain ⟨χ, πb, h1, h2, h3⟩ := p.exists_ringHom_of_isSolution hπ hy
  have hres : ∀ e, ∃ c ∈ S,
      absVal (((absVal (κ := κ)).integer.subtype.comp χ) e - c) < 1 := by
    intro e
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (p.reduction e)
    refine ⟨π a, hπS a, ?_⟩
    have hred : p.reduction (algebraMap A (SystemEtale p.G) a) = Ideal.Quotient.mk I a := by
      rw [← (SystemEtale.ofPoly p.G).commutes, reduction_ofPoly, MvPolynomial.algebraMap_eq,
        aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    have h0 : Ideal.Quotient.mk openUnitBall (χ (e - algebraMap A (SystemEtale p.G) a)) = 0 := by
      rw [h3, map_sub, hred, ha, sub_self, map_zero]
    have h4 := mem_openUnitBall.1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
    rw [map_sub] at h4
    change absVal ((χ e : Ω) - (χ (algebraMap A (SystemEtale p.G) a) : Ω)) < 1 at h4
    rw [h1] at h4
    exact h4
  have h5 := hS.map_mem_of_etale π hπS ((absVal (κ := κ)).integer.subtype.comp χ)
    (fun a => h1 a) (fun e => (χ e).2) hres (SystemEtale.ofPoly p.G (X i))
  rw [← (h2 (X i)).trans (eval₂_X _ _ _)]
  exact h5

/-- **Relative values of a Hensel system.** Let `y` be a solution of a Hensel system over an admissible point `π`, let `S` be a Hensel closed subring of `Ω` that contains `π(A)`, and let `μ ∈ Ω` with `π(a) / μ ∈ S` for all `a ∈ I`. Then `(q(y) - π(a₀)) / μ ∈ S` for every polynomial `q` over `A` with `q(y₀) - a₀ ∈ I`. -/
theorem IsSolution.sub_div_mem_of_isHenselClosed {p : HenselSystem A I} {π : A →+* Ω}
    (hπ : IsAdmissiblePoint I π) {y : Fin p.m → Ω} (hy : p.IsSolution π y)
    {S : Subring Ω} (hS : IsHenselClosed S) (hπS : ∀ a, π a ∈ S) {μ : Ω}
    (hIμ : ∀ a ∈ I, π a / μ ∈ S) {q : MvPolynomial (Fin p.m) A} {a₀ : A}
    (hq : aeval p.y₀ q - a₀ ∈ I) : (eval₂ π y q - π a₀) / μ ∈ S := by
  classical
  let T : Subring Ω := S ⊓ (absVal (κ := κ)).integer
  have hy1 : ∀ i, absVal (y i) ≤ 1 := fun i => by
    have h := Valuation.map_add absVal (y i - π (p.y₀ i)) (π (p.y₀ i))
    rw [sub_add_cancel] at h
    exact h.trans (max_le (hy.2 i).le (hπ.1 _))
  let πT : A →+* T := π.codRestrict T fun a => Subring.mem_inf.2 ⟨hπS a, hπ.1 a⟩
  let yT : Fin p.m → T := fun i =>
    ⟨y i, Subring.mem_inf.2 ⟨hy.mem_of_isHenselClosed hπ hS hπS i, hy1 i⟩⟩
  let y₀T : Fin p.m → T := fun i => πT (p.y₀ i)
  have hcoe : ∀ (x : Fin p.m → T) (g : MvPolynomial (Fin p.m) A),
      ((eval₂ πT x g : T) : Ω) = eval₂ π (fun i => (x i : Ω)) g := fun x g =>
    eval₂_comp_left T.subtype πT x g
  have hval₀ : ∀ g : MvPolynomial (Fin p.m) A,
      ((eval₂ πT y₀T g : T) : Ω) = π (aeval p.y₀ g) := fun g => by
    rw [hcoe, aeval_def, eval₂_comp_left, Algebra.algebraMap_self, RingHom.comp_id]
    rfl
  -- The elements of absolute value `< 1`, and the elements `x` with `x / μ ∈ S`.
  let N : Ideal T :=
    Ideal.comap (Subring.inclusion (inf_le_right : T ≤ (absVal (κ := κ)).integer)) openUnitBall
  have hN : ∀ x : T, x ∈ N ↔ absVal (x : Ω) < 1 := fun _ => Iff.rfl
  let J : Ideal T :=
    { carrier := {x | (x : Ω) / μ ∈ S}
      add_mem' := fun {a b} ha hb => by
        change ((a : Ω) + b) / μ ∈ S
        rw [add_div]
        exact add_mem ha hb
      zero_mem' := by
        change (0 : Ω) / μ ∈ S
        rw [zero_div]
        exact zero_mem S
      smul_mem' := fun c x hx => by
        change ((c : Ω) * x) / μ ∈ S
        rw [mul_div_assoc]
        exact mul_mem (Subring.mem_inf.1 c.2).1 hx }
  have hJ : ∀ x : T, x ∈ J ↔ (x : Ω) / μ ∈ S := fun _ => Iff.rfl
  -- Divided differences of the system.
  have hspanN : Ideal.span (Set.range fun k => yT k - y₀T k) ≤ N :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun k => (hN _).2 (hy.2 k))
  choose h hh1 hh2 using fun i => exists_eval₂_sub_eval₂_eq_sum πT yT y₀T (p.G i)
  have hG0 : ∀ i, eval₂ πT yT (p.G i) = 0 := fun i => Subtype.ext ((hcoe _ _).trans (hy.1 i))
  let H : Matrix (Fin p.m) (Fin p.m) T := Matrix.of h
  have hHδ : H *ᵥ (fun k => yT k - y₀T k) = -fun i => eval₂ πT y₀T (p.G i) := by
    funext i
    simp only [Matrix.mulVec, dotProduct, H, Matrix.of_apply, Pi.neg_apply]
    rw [← hh1 i, hG0 i, zero_sub]
  -- The determinant of `H` is a unit of `T`.
  have hdetN : H.det - eval₂ πT y₀T (jacobianDet p.G) ∈ N := by
    rw [← Ideal.Quotient.eq, jacobianDet, ← coe_eval₂Hom]
    simp only [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, coe_eval₂Hom, H]
    exact Ideal.Quotient.eq.2 (hspanN (hh2 i j))
  have hJ1 : absVal (π (aeval p.y₀ (jacobianDet p.G))) = 1 := by
    obtain ⟨w, hw⟩ := p.hJ
    have h1 := hπ.2 _ hw
    rw [map_sub, map_mul, map_one] at h1
    have h2 := Valuation.map_eq_of_sub_lt absVal (by rwa [map_one] : absVal
      (π (aeval p.y₀ (jacobianDet p.G)) * π w - 1) < absVal 1)
    rw [map_one, map_mul] at h2
    exact le_antisymm (hπ.1 _) (h2.symm.le.trans (mul_le_of_le_one_right zero_le (hπ.1 w)))
  have hdet1 : absVal ((H.det : T) : Ω) = 1 := by
    have h1 := (hN _).1 hdetN
    rw [AddSubgroupClass.coe_sub, hval₀] at h1
    rw [← hJ1]
    exact Valuation.map_eq_of_sub_lt _ (by rwa [hJ1])
  have hu : IsUnit H.det := by
    have hne : ((H.det : T) : Ω) ≠ 0 := fun h0 => by simp [h0] at hdet1
    have hinv : ((H.det : T) : Ω)⁻¹ ∈ T := Subring.mem_inf.2
      ⟨hS.1 _ (Subring.mem_inf.1 (H.det).2).1 hdet1, by
        change absVal _ ≤ 1
        rw [map_inv₀, hdet1, inv_one]⟩
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hne)⟩
  -- The differences `y - π y₀` lie in `J`.
  have hgJ : ∀ i, eval₂ πT y₀T (p.G i) ∈ J := fun i => by
    rw [hJ, hval₀]
    exact hIμ _ (p.hG i)
  have hδJ : ∀ k, yT k - y₀T k ∈ J := by
    intro k
    have e := congrFun (congrArg (fun v => H.adjugate *ᵥ v) hHδ) k
    simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_neg, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at e
    rw [← Ideal.unit_mul_mem_iff_mem J hu, e]
    refine J.neg_mem ?_
    simp only [Matrix.mulVec, dotProduct]
    exact J.sum_mem fun i _ => J.mul_mem_left _ (hgJ i)
  -- The divided difference of `q`.
  obtain ⟨hq', hq1, -⟩ := exists_eval₂_sub_eval₂_eq_sum πT yT y₀T q
  have hq₀ : eval₂ πT y₀T q = πT (aeval p.y₀ q) := Subtype.ext (hval₀ q)
  have hmem : eval₂ πT yT q - πT a₀ ∈ J := by
    have e : eval₂ πT yT q - πT a₀ =
        (eval₂ πT yT q - eval₂ πT y₀T q) + πT (aeval p.y₀ q - a₀) := by
      rw [map_sub, hq₀]
      ring
    rw [e, hq1]
    refine J.add_mem (J.sum_mem fun j _ => J.mul_mem_left _ (hδJ j)) ?_
    rw [hJ]
    exact hIμ _ hq
  rw [hJ] at hmem
  rw [AddSubgroupClass.coe_sub, hcoe] at hmem
  exact hmem

/-- **Relative values of a Hensel system**, at `a₀ = q(y₀)`: `(q(y) - π(q(y₀))) / μ ∈ S` whenever `π(a) / μ ∈ S` for all `a ∈ I`. -/
theorem IsSolution.div_mem_of_isHenselClosed {p : HenselSystem A I} {π : A →+* Ω}
    (hπ : IsAdmissiblePoint I π) {y : Fin p.m → Ω} (hy : p.IsSolution π y)
    {S : Subring Ω} (hS : IsHenselClosed S) (hπS : ∀ a, π a ∈ S) {μ : Ω}
    (hIμ : ∀ a ∈ I, π a / μ ∈ S) (q : MvPolynomial (Fin p.m) A) :
    (eval₂ π y q - π (aeval p.y₀ q)) / μ ∈ S :=
  hy.sub_div_mem_of_isHenselClosed hπ hS hπS hIμ (by rw [sub_self]; exact I.zero_mem)

end HenselSystem

/-! ### Tests -/

/-- Test: the solutions lie in the closed unit ball `𝒪`, which is Hensel closed. -/
example {p : HenselSystem A I} {π : A →+* Ω} (hπ : IsAdmissiblePoint I π) {y : Fin p.m → Ω}
    (hy : p.IsSolution π y) (i : Fin p.m) : absVal (y i) ≤ 1 :=
  hy.mem_of_isHenselClosed hπ isHenselClosed_integer hπ.1 i

/-- Test: over `μ = 1` and `S = 𝒪`, the relative form says `|q(y) - π(q(y₀))| ≤ 1`. -/
example {p : HenselSystem A I} {π : A →+* Ω} (hπ : IsAdmissiblePoint I π) {y : Fin p.m → Ω}
    (hy : p.IsSolution π y) (q : MvPolynomial (Fin p.m) A) :
    absVal (eval₂ π y q - π (aeval p.y₀ q)) ≤ 1 := by
  have := hy.div_mem_of_isHenselClosed hπ isHenselClosed_integer hπ.1
    (fun a _ => by rw [div_one]; exact hπ.1 a) q
  rwa [div_one] at this

end Singularity.Charts
