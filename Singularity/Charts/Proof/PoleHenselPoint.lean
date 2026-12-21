/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.BallPointHensel
import Singularity.Charts.Proof.NearLiftPoint
import Singularity.Charts.Tower.CentredExtend
import Singularity.Charts.GaussEmbedding

/-!
# Points of the Hensel ring with prescribed values on the tuple

Let `C` be a regular local chart of `L` with ring `R`, and `a` a Gauss tuple of radius `1` over
`L`. Given a point `Q` of `R` that moves every element by less than `1` and takes values in a
subfield `M`, and a Gauss tuple `t` of radius `1` over `M`, this file builds a local contraction
of `H(C, a)` that equals `Q` on `R` and sends `a` to `t`. It is the point used by the pole
divisibility step.

## Main results

* `Charts.IsRegularLocalChart.exists_point_chartHensel`: the local contraction of `H(C, a)`.

## The proof

Every element of the model of the product chart is `P(a)` for a polynomial `P` with coefficients
in `R`. Since `a` is Gauss over `L`, the absolute value of `P(a)` is the largest absolute value of
a coefficient, so `P` is determined by `P(a)` and `P(a) ↦ P^Q(t)` is a well defined map. Since `t`
is Gauss over `M`, the absolute value of `P^Q(t)` is the largest of the `|Q P_d|`. As `Q` moves
each coefficient by less than `1`, it keeps `|P_d| ≤ 1` and sends `|P_d| < 1` exactly to
`|Q P_d| < 1`. So the map is a contraction that keeps units, extends to the local ring
(`Charts.localRingExt`), and is a centred point of the product chart. It then extends to `H(C, a)`
by `Charts.Tower.IsCentredPt.existsUnique_extend_chartHensel`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization MvPolynomial

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-- At a Gauss tuple of radius `1`, the absolute value of `P(t)` is that of some coefficient of
`P`, and bounds every coefficient of `P`. -/
private theorem gauss_one_coeff {F : IntermediateField k Ω} {N : ℕ} {t : Fin N → Ω}
    (ht : IsGaussTuple F t fun _ => 1) (P : MvPolynomial (Fin N) F) :
    (∃ d, absVal (aeval t P) = absVal (P.coeff d : Ω)) ∧
      ∀ d, absVal (P.coeff d : Ω) ≤ absVal (aeval t P) := by
  classical
  have hP : absVal (aeval t P) = P.support.sup fun d => absVal (P.coeff d : Ω) := by
    rw [ht P]
    refine Finset.sup_congr rfl fun d _ => ?_
    simp [Finsupp.prod]
  refine ⟨?_, fun d => ?_⟩
  · rcases P.support.eq_empty_or_nonempty with he | hne
    · have h0 : (0 : Fin N →₀ ℕ) ∉ P.support := by simp [he]
      refine ⟨0, ?_⟩
      rw [hP, he, notMem_support_iff.1 h0]
      simp
    · obtain ⟨d, -, hd⟩ := Finset.exists_mem_eq_sup _ hne fun d => absVal (P.coeff d : Ω)
      exact ⟨d, hP.trans hd⟩
  · rw [hP]
    by_cases hd : d ∈ P.support
    · exact Finset.le_sup (f := fun d => absVal (P.coeff d : Ω)) hd
    · rw [notMem_support_iff.1 hd, ZeroMemClass.coe_zero, map_zero]
      exact zero_le

namespace IsRegularLocalChart

variable {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

/-- The point of the product chart: it equals `Q` on `R`, sends `a` to `t`, and satisfies the two
contraction clauses of a centred point. -/
private theorem exists_chartPt_of_gauss (hC : IsRegularLocalChart L C) {N : ℕ}
    {a : Fin N → Ω} (ha : IsGaussTuple L a fun _ => 1) (Q : C.ring →ₐ[k] Ω)
    (hQ : ∀ f : C.ring, absVal (Q f - (f : Ω)) < 1) {M : IntermediateField k Ω}
    (hQM : ∀ f : C.ring, Q f ∈ M) {t : Fin N → Ω} (ht : IsGaussTuple M t fun _ => 1) :
    ∃ π : Tower.ChartPt C a, (∀ f, absVal (π f) ≤ 1) ∧
      (∀ f : (productChart C a).ring, absVal (f : Ω) < 1 → absVal (π f) < 1) ∧
      (∀ f (hf : f ∈ C.ring), π ⟨f, ring_le_productChart hf⟩ = Q ⟨f, hf⟩) ∧
      ∀ j, π ⟨a j, mem_localRing_of_mem (mem_productChart_model j)⟩ = t j := by
  classical
  -- `Q` keeps the closed unit ball of `R`, and the open one exactly.
  have hQc : ∀ c : C.ring, absVal (Q c) ≤ 1 ∧ (absVal (Q c) < 1 ↔ absVal (c : Ω) < 1) := by
    intro c
    have hc1 : absVal (c : Ω) ≤ 1 := absVal_le_one_of_mem_localRing hC.model.2.2.2 c.2
    have h1 := absVal.map_add (c : Ω) (Q c - c)
    have h2 := absVal.map_sub (Q c) (Q c - c)
    rw [add_sub_cancel] at h1
    rw [sub_sub_cancel] at h2
    exact ⟨h1.trans (max_le hc1 (hQ c).le), fun h => h2.trans_lt (max_lt h (hQ c)),
      fun h => h1.trans_lt (max_lt h (hQ c))⟩
  have hL : ∀ c : C.ring, (c : Ω) ∈ L := by
    rintro ⟨_, x, hx, s, hs, -, rfl⟩
    exact div_mem (hC.model.2.1 hx) (hC.model.2.1 hs)
  let φL : C.ring →+* L := C.ring.val.toRingHom.codRestrict L hL
  let φM : C.ring →+* M := Q.toRingHom.codRestrict M hQM
  -- Evaluation at `a`, and the point `P(a) ↦ P^Q(t)` on polynomials.
  let Ψ : MvPolynomial (Fin N) C.ring →ₐ[k] Ω := (aeval a).restrictScalars k
  let Θ : MvPolynomial (Fin N) C.ring →ₐ[k] Ω :=
    { eval₂Hom Q.toRingHom t with
      commutes' := fun c => by simp [MvPolynomial.algebraMap_apply] }
  have hφL : (algebraMap L Ω).comp φL = algebraMap C.ring Ω := RingHom.ext fun _ => rfl
  have hφM : (algebraMap M Ω).comp φM = Q.toRingHom := RingHom.ext fun _ => rfl
  have gL : ∀ ψ, (∃ d, absVal (Ψ ψ) = absVal (ψ.coeff d : Ω)) ∧
      ∀ d, absVal (ψ.coeff d : Ω) ≤ absVal (Ψ ψ) := by
    intro ψ
    have h := gauss_one_coeff ha (map φL ψ)
    simp only [coeff_map] at h
    rw [aeval_def, eval₂_map, hφL, ← aeval_def] at h
    exact h
  have gM : ∀ ψ, (∃ d, absVal (Θ ψ) = absVal (Q (ψ.coeff d))) ∧
      ∀ d, absVal (Q (ψ.coeff d)) ≤ absVal (Θ ψ) := by
    intro ψ
    have h := gauss_one_coeff ht (map φM ψ)
    simp only [coeff_map] at h
    rw [aeval_def, eval₂_map, hφM] at h
    exact h
  have key : ∀ ψ, absVal (Θ ψ) ≤ 1 ∧ (absVal (Θ ψ) < 1 ↔ absVal (Ψ ψ) < 1) := by
    intro ψ
    obtain ⟨⟨d₁, h₁⟩, h₁'⟩ := gL ψ
    obtain ⟨⟨d₂, h₂⟩, h₂'⟩ := gM ψ
    refine ⟨h₂.trans_le (hQc _).1, fun h => ?_, fun h => ?_⟩
    · rw [h₁]
      exact (hQc (ψ.coeff d₁)).2.1 ((h₂' d₁).trans_lt h)
    · rw [h₂]
      exact (hQc (ψ.coeff d₂)).2.2 ((h₁' d₂).trans_lt h)
  have hinj : Function.Injective Ψ := by
    have hΨ : ⇑Ψ = ⇑(aeval a : MvPolynomial (Fin N) L →ₐ[L] Ω) ∘ map φL := funext fun ψ => by
      show aeval a ψ = aeval a (map φL ψ)
      rw [aeval_def, aeval_def, eval₂_map, hφL]
    rw [hΨ]
    exact (show Function.Injective (aeval a : MvPolynomial (Fin N) L →ₐ[L] Ω) from
      ha.algebraicIndependent fun _ => one_pos).comp
      (map_injective _ fun x y h => Subtype.ext (show (φL x : Ω) = φL y from congrArg _ h))
  let e := AlgEquiv.ofInjective Ψ hinj
  let π₀ : Ψ.range →ₐ[k] Ω := Θ.comp (e.symm : Ψ.range →ₐ[k] MvPolynomial (Fin N) C.ring)
  have hπ₀ : ∀ ψ, π₀ (e ψ) = Θ ψ := fun ψ => by
    show Θ (e.symm (e ψ)) = Θ ψ
    rw [e.symm_apply_apply]
  have he : ∀ ψ, ((e ψ : Ψ.range) : Ω) = Ψ ψ := fun ψ => AlgEquiv.ofInjective_apply _ _ _
  have hT : ∀ x : Ψ.range, absVal (π₀ x) ≤ 1 ∧ (absVal (π₀ x) < 1 ↔ absVal (x : Ω) < 1) := by
    intro x
    obtain ⟨ψ, rfl⟩ := e.surjective x
    rw [hπ₀, he]
    exact key ψ
  have hne : ∀ s : Ψ.range, absVal (s : Ω) = 1 → π₀ s ≠ 0 := fun s hs h0 =>
    ((hT s).2.1 (by rw [h0, map_zero]; exact zero_lt_one)).ne hs
  -- The ring of the product chart lies in the local ring of the image of `Ψ`.
  have hΨC : ∀ c : C.ring, Ψ (MvPolynomial.C c) = c := fun c => by
    show aeval a (MvPolynomial.C c) = c
    rw [aeval_C]
    rfl
  have hΨX : ∀ j, Ψ (X j) = a j := fun j => by
    show aeval a (X j) = a j
    rw [aeval_X]
  have hle : (productChart C a).ring ≤ localRing Ψ.range := by
    refine localRing_mono (Algebra.adjoin_le ?_)
    rintro x (hx | ⟨j, rfl⟩)
    · exact (AlgHom.mem_range Ψ).2 ⟨MvPolynomial.C ⟨x, mem_localRing_of_mem hx⟩, hΨC _⟩
    · exact (AlgHom.mem_range Ψ).2 ⟨X j, hΨX j⟩
  let π : Tower.ChartPt C a := (localRingExt π₀ hne).comp (Subalgebra.inclusion hle)
  have hπ : ∀ (x : (productChart C a).ring) ψ, (x : Ω) = Ψ ψ → π x = Θ ψ := by
    intro x ψ hx
    show localRingExt π₀ hne (Subalgebra.inclusion hle x) = Θ ψ
    refine (localRingExt_apply π₀ hne _ (p := (e ψ, 1)) (by simp) ?_).trans ?_
    · simp only [Subalgebra.coe_inclusion, hx, he, OneMemClass.coe_one, div_one]
    · simp only [map_one, div_one, hπ₀]
  have hcent : ∀ x : (productChart C a).ring,
      absVal (π x) ≤ 1 ∧ (absVal (x : Ω) < 1 → absVal (π x) < 1) := by
    intro x
    obtain ⟨g, hg, s, hs, hs1, hx⟩ := hle x.2
    have hdiv : π x = π₀ ⟨g, hg⟩ / π₀ ⟨s, hs⟩ :=
      localRingExt_apply π₀ hne (Subalgebra.inclusion hle x) (p := (⟨g, hg⟩, ⟨s, hs⟩)) hs1 hx
    have hs' : absVal (π₀ ⟨s, hs⟩) = 1 :=
      le_antisymm (hT _).1 (not_lt.1 fun h => ((hT ⟨s, hs⟩).2.1 h).ne hs1)
    rw [hdiv, map_div₀, hs', div_one]
    refine ⟨(hT _).1, fun hx1 => (hT _).2.2 ?_⟩
    rwa [hx, map_div₀, hs1, div_one] at hx1
  exact ⟨π, fun x => (hcent x).1, fun x => (hcent x).2,
    fun f hf => (hπ _ (MvPolynomial.C ⟨f, hf⟩) (hΨC ⟨f, hf⟩).symm).trans (eval₂_C _ _ _),
    fun j => (hπ _ (X j) (hΨX j).symm).trans (eval₂_X _ _ _)⟩

/-- **A point of `H(C, a)`.** Let `C` be a regular local chart of `L` with ring `R`, `a` a Gauss
tuple of radius `1` over `L`, `Q` a point of `R` within distance `< 1` of the identity with values
in a subfield `M`, and `t` a Gauss tuple of radius `1` over `M`. Then some local contraction
`σ` of `H(C, a)` restricts to `Q` on `R` and sends `a` to `t`. -/
theorem exists_point_chartHensel (hC : IsRegularLocalChart L C) {N : ℕ} {a : Fin N → Ω}
    (ha : IsGaussTuple L a fun _ => 1) (Q : C.ring →ₐ[k] HahnSeries ℝ κ)
    (hQ : ∀ f : C.ring, absVal (Q f - (f : HahnSeries ℝ κ)) < 1)
    {M : IntermediateField k (HahnSeries ℝ κ)} (hQM : ∀ f : C.ring, Q f ∈ M) {t : Fin N → Ω}
    (ht : IsGaussTuple M t fun _ => 1) :
    ∃ σ : chartHenselSubring C a →+* HahnSeries ℝ κ, IsLocalContraction σ ∧
      (∀ f (hf : f ∈ C.ring), σ ⟨f, mem_chartHenselSubring_of_mem_ring hf⟩ = Q ⟨f, hf⟩) ∧
      ∀ j, σ ⟨a j, mem_chartHenselSubring_apply j⟩ = t j := by
  obtain ⟨π, h1, h2, hR, ha'⟩ := exists_chartPt_of_gauss hC ha Q hQ hQM ht
  have hcent : Tower.IsCentredPt (Fin.elim0 : Fin 0 → (productChart C a).ring) π :=
    ⟨fun f _ => h1 f, h2, fun i => i.elim0⟩
  obtain ⟨σ, ⟨hσ, hσπ⟩, -⟩ :=
    hcent.existsUnique_extend_chartHensel hC ha fun i => (ha.absVal_eq i).le
  exact ⟨σ, hσ, fun f hf => (hσπ ⟨f, ring_le_productChart hf⟩).trans (hR f hf),
    fun j => (hσπ _).trans (ha' j)⟩

end IsRegularLocalChart

end Singularity.Charts
