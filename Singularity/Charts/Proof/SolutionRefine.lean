/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.StableChartFlat
import Singularity.Charts.Rescaled
import Singularity.Charts.Proof.CorankZeroStable

/-!
# A toric refinement of the chart of a solution

The monomial blow up of Lemma M in the descent step of Statement C (item SC15). Let `S` be a solution of Statement C, or of Statement `C♭`, with chart `C`, and let `Φ` be a finite set of monomials of `C`. A toric refinement `C'` of `C` (Proposition 13.2.2(b)) makes every `φ ∈ Φ` an adapted monomial, so `φ ∈ R'` when `|φ| ≤ 1`, and `S` with `C` replaced by `C'` is still a solution. Only the chart changes: the new variables, the flows and the extensions `α'_l` are those of `S`.

* (1) and the charts come from `Monomialization.exists_toricRefinement` for `Ψ ∪ {u_b} ∪ Φ`.
* (2) Stability passes to a toric refinement for isometric automorphisms (Lemma 20.3.3(c), `Charts.IsStableAt.toricRefinement`).
* (3b) passes to a toric refinement by Lemma 21.1.8(c) (`Charts.IsToricRefinement.rescaled_mem_ring`). It needs that `α'_l` has constant coefficient the identity and fixes `k`, which follows from the same facts for `α_l` (`Charts.Datum.Solution.constantCoeff_α'`, `Charts.Datum.Solution.α'_algebraMap`).
* (3c) The first case passes because `R ⊆ R'`. In the second case write `β(x) = α'_l(x)(vX)`. Then `β(z_i) / z_i = ∏_j (β(z'_j) / z'_j)^(M_ij)`, and each factor has constant coefficient `1` and coefficients in `R'`, so of absolute value at most `1`. If the coefficients of index `1, …, e` of every factor had absolute value `< 1`, the ultrametric inequality would give the same for the product (`Charts.IsToricRefinement.exists_absVal_eq_one`).

## Main results

* `Charts.Datum.Solution.IsFlatSolution.exists_toricRefine`: the refinement for Statement `C♭`.
* `Charts.Datum.Solution.IsSolution.exists_toricRefine`: the refinement for Statement C.
-/

open NNReal

universe u

namespace Singularity.Charts

open scoped Classical

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section Visible

variable {L : IntermediateField k (HahnSeries ℝ κ)}

/-- The series with constant coefficient `1` whose coefficients of index `1, …, e` have absolute value `< 1` are closed under products, by the ultrametric inequality. -/
theorem absVal_coeff_mul_lt_one {e : ℕ} {F G : PowerSeries L}
    (hF0 : PowerSeries.constantCoeff F = 1) (hG0 : PowerSeries.constantCoeff G = 1)
    (hF : ∀ n, 1 ≤ n → n ≤ e → absVal ((PowerSeries.coeff n F : L) : HahnSeries ℝ κ) < 1)
    (hG : ∀ n, 1 ≤ n → n ≤ e → absVal ((PowerSeries.coeff n G : L) : HahnSeries ℝ κ) < 1)
    {n : ℕ} (hn1 : 1 ≤ n) (hne : n ≤ e) :
    absVal ((PowerSeries.coeff n (F * G) : L) : HahnSeries ℝ κ) < 1 := by
  have hle : ∀ m ≤ e, absVal ((PowerSeries.coeff m G : L) : HahnSeries ℝ κ) ≤ 1 := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0, IntermediateField.coe_one, map_one]
    · exact (hG m hm1 hm).le
  rw [PowerSeries.coeff_mul, show ∀ x : L, (x : HahnSeries ℝ κ) = L.val x from fun _ => rfl,
    map_sum]
  refine Valuation.map_sum_lt _ one_ne_zero fun p hp => ?_
  obtain ⟨a, b⟩ := p
  have hab : a + b = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [map_mul, map_mul]
  change absVal ((PowerSeries.coeff a F : L) : HahnSeries ℝ κ) *
    absVal ((PowerSeries.coeff b G : L) : HahnSeries ℝ κ) < 1
  rcases Nat.eq_zero_or_pos a with rfl | ha1
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hF0, IntermediateField.coe_one, map_one,
      one_mul]
    exact hG b (by omega) (by omega)
  · exact (mul_le_of_le_one_right (by positivity) (hle b (by omega))).trans_lt
      (hF a ha1 (by omega))

variable (α : L →+* PowerSeries L) (hα0 : ∀ f : L, PowerSeries.constantCoeff (α f) = f) (v : L)

include hα0 in
/-- Clause (3c) of Statement C passes to a toric refinement `C'` of `C`, in its second case. Let `β(x) = α(x)(vX)`. If `v^e coeff_e α(z_i) / z_i` has absolute value `1` for some `e ≥ 1`, and the elements `v^e' coeff_e' α(z'_j) / z'_j` have absolute value at most `1`, then one of them has absolute value `1` for some `1 ≤ e' ≤ e`. Indeed `β(z_i) / z_i = ∏_j (β(z'_j) / z'_j)^(M_ij)`, and the series with constant coefficient `1` whose coefficients of index `1, …, e` have absolute value `< 1` are closed under products. -/
theorem IsToricRefinement.exists_absVal_eq_one {C : Chart k κ} {z' : Fin C.r → HahnSeries ℝ κ}
    {w' : Fin C.s → HahnSeries ℝ κ} {M : Matrix (Fin C.r) (Fin C.r) ℕ}
    (hT : IsToricRefinement L C z' w' M) (hz : ∀ i, C.z i ≠ 0)
    (hle : ∀ j e, absVal ((v : HahnSeries ℝ κ) ^ e * seriesCoeff L α e (z' j) / z' j) ≤ 1)
    {i : Fin C.r} {e : ℕ} (he1 : 1 ≤ e)
    (he : absVal ((v : HahnSeries ℝ κ) ^ e * seriesCoeff L α e (C.z i) / C.z i) = 1) :
    ∃ e', 1 ≤ e' ∧ e' ≤ e ∧
      ∃ j, absVal ((v : HahnSeries ℝ κ) ^ e' * seriesCoeff L α e' (z' j) / z' j) = 1 := by
  by_contra hne
  push Not at hne
  -- the series `β(x) / x`
  let F : L →* PowerSeries L :=
    { toFun := fun x => PowerSeries.rescale v (α x) * PowerSeries.C x⁻¹
      map_one' := by rw [map_one, map_one, inv_one, map_one, mul_one]
      map_mul' := fun x y => by
        rw [map_mul, map_mul, mul_inv, map_mul]
        ring }
  have hcoeff : ∀ (x : L) n, ((PowerSeries.coeff n (F x) : L) : HahnSeries ℝ κ) =
      (v : HahnSeries ℝ κ) ^ n * seriesCoeff L α n x / x := fun x n => by
    change ((PowerSeries.coeff n (PowerSeries.rescale v (α x) * PowerSeries.C x⁻¹) : L) :
      HahnSeries ℝ κ) = _
    rw [PowerSeries.coeff_mul_C, IntermediateField.coe_mul, coe_coeff_rescale,
      IntermediateField.coe_inv, div_eq_mul_inv]
  have hF0 : ∀ x : L, x ≠ 0 → PowerSeries.constantCoeff (F x) = 1 := fun x hx => by
    change PowerSeries.constantCoeff (PowerSeries.rescale v (α x) * PowerSeries.C x⁻¹) = 1
    rw [map_mul, PowerSeries.constantCoeff_C, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      hα0, mul_inv_cancel₀ hx]
  -- the property of the series that is closed under products
  let P : PowerSeries L → Prop := fun H => PowerSeries.constantCoeff H = 1 ∧
    ∀ n, 1 ≤ n → n ≤ e → absVal ((PowerSeries.coeff n H : L) : HahnSeries ℝ κ) < 1
  have hP1 : P 1 := ⟨map_one _, fun n hn _ => by
    rw [PowerSeries.coeff_one, ite_eq_right (by omega), IntermediateField.coe_zero, map_zero]
    exact one_pos⟩
  have hPmul : ∀ H₁ H₂, P H₁ → P H₂ → P (H₁ * H₂) := fun H₁ H₂ h₁ h₂ =>
    ⟨by rw [map_mul, h₁.1, h₂.1, one_mul], fun n hn1 hne' =>
      absVal_coeff_mul_lt_one h₁.1 h₂.1 h₁.2 h₂.2 hn1 hne'⟩
  have hPpow : ∀ H, P H → ∀ m : ℕ, P (H ^ m) := fun H hH m => by
    induction m with
    | zero => rw [pow_zero]; exact hP1
    | succ m ih => rw [pow_succ]; exact hPmul _ _ ih hH
  have hz'0 := hT.ne_zero hz
  let Z : Fin C.r → L := fun j => ⟨z' j, hT.mem j⟩
  have hZ0 : ∀ j, Z j ≠ 0 := fun j h => hz'0 j (congrArg Subtype.val h)
  have hPZ : ∀ j, P (F (Z j)) := fun j => ⟨hF0 _ (hZ0 j), fun n hn1 hne' => by
    rw [hcoeff]
    exact lt_of_le_of_ne (hle j n) (hne n hn1 hne' j)⟩
  have hziL : C.z i ∈ L := by
    rw [hT.z_eq i]
    exact prod_mem fun j _ => pow_mem (hT.mem j) _
  have hzi : (∏ j, Z j ^ M i j : L) = ⟨C.z i, hziL⟩ := by
    apply Subtype.ext
    rw [IntermediateField.coe_prod]
    simp only [IntermediateField.coe_pow]
    exact (hT.z_eq i).symm
  have hP : P (F (∏ j, Z j ^ M i j)) := by
    rw [map_prod]
    exact Finset.prod_induction _ P hPmul hP1 fun j _ => by rw [map_pow]; exact hPpow _ (hPZ j) _
  have h := hP.2 e he1 le_rfl
  rw [hcoeff, hzi] at h
  exact (ne_of_lt h) he

end Visible

namespace Datum

variable {D : Datum k κ}

/-- The extension `α'_l` of a candidate solution has constant coefficient the identity when `α_l` has, and `α'_l` agrees with `α_l` on `K` and fixes `u`: the constant coefficient of `α'_l` is a ring map of `K(u)` that fixes `K` and `u`. -/
theorem Solution.constantCoeff_α' (hα0 : ∀ l (f : D.field), PowerSeries.constantCoeff (D.α l f) = f)
    {S : D.Solution}
    (hext : ∀ l, ∀ f ∈ D.field, ∀ e,
      seriesCoeff S.field (S.α' l) e f = seriesCoeff D.field (D.α l) e f)
    (hfix : ∀ l b,
      S.α' l (ofAmbient S.field (S.u b)) = PowerSeries.C (ofAmbient S.field (S.u b)))
    (l : Fin D.m) (f : adjoinTuple D.field S.u) : PowerSeries.constantCoeff (S.α' l f) = f := by
  let c₀ : adjoinTuple D.field S.u →+* adjoinTuple D.field S.u :=
    PowerSeries.constantCoeff.comp (S.α' l)
  have hK : ∀ x (hx : x ∈ D.field) (hS : x ∈ adjoinTuple D.field S.u), c₀ ⟨x, hS⟩ = ⟨x, hS⟩ :=
      fun x hx hS => by
    apply Subtype.ext
    have h := hext l x hx 0
    simp only [seriesCoeff, ofAmbient_of_mem (L := S.field) hS, ofAmbient_of_mem hx] at h
    have h₂ := congrArg Subtype.val (hα0 l ⟨x, hx⟩)
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply] at h₂
    show ((PowerSeries.constantCoeff (S.α' l ⟨x, hS⟩) : adjoinTuple D.field S.u) :
      HahnSeries ℝ κ) = x
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact h.trans h₂
  have key : ∀ x (hx : x ∈ IntermediateField.adjoin k
      ((D.field : Set (HahnSeries ℝ κ)) ∪ Set.range S.u)), c₀ ⟨x, hx⟩ = ⟨x, hx⟩ := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, rfl⟩
      · exact hK x hx _
      · apply Subtype.ext
        have h := hfix l b
        rw [ofAmbient_of_mem (L := S.field) (mem_adjoinTuple D.field S.u b)] at h
        exact (congrArg (fun F => ((PowerSeries.constantCoeff F : S.field) : HahnSeries ℝ κ))
          h).trans (by rw [PowerSeries.constantCoeff_C])
    | algebraMap c => exact hK _ (D.field.algebraMap_mem c) _
    | add x y hx hy ihx ihy =>
      change c₀ (⟨x, hx⟩ + ⟨y, hy⟩) = ⟨x, hx⟩ + ⟨y, hy⟩
      rw [map_add, ihx, ihy]
    | inv x hx ih =>
      change c₀ (⟨x, hx⟩ : adjoinTuple D.field S.u)⁻¹ = (⟨x, hx⟩ : adjoinTuple D.field S.u)⁻¹
      rw [map_inv₀, ih]
    | mul x y hx hy ihx ihy =>
      change c₀ (⟨x, hx⟩ * ⟨y, hy⟩) = ⟨x, hx⟩ * ⟨y, hy⟩
      rw [map_mul, ihx, ihy]
  exact key f f.2

/-- The extension `α'_l` of a candidate solution fixes `k` when it agrees with the `k`-algebra map `α_l` on `K`. -/
theorem Solution.α'_algebraMap {S : D.Solution}
    (hext : ∀ l, ∀ f ∈ D.field, ∀ e,
      seriesCoeff S.field (S.α' l) e f = seriesCoeff D.field (D.α l) e f)
    (l : Fin D.m) (c : k) :
    S.α' l (algebraMap k (adjoinTuple D.field S.u) c) =
      PowerSeries.C (algebraMap k (adjoinTuple D.field S.u) c) := by
  have hcD : algebraMap k (HahnSeries ℝ κ) c ∈ D.field := D.field.algebraMap_mem c
  have hcS : algebraMap k (HahnSeries ℝ κ) c ∈ S.field := S.field.algebraMap_mem c
  have eS : ofAmbient S.field (algebraMap k (HahnSeries ℝ κ) c) =
      algebraMap k (adjoinTuple D.field S.u) c := by
    rw [ofAmbient_of_mem hcS]
    exact Subtype.ext (by simp)
  have eD : ofAmbient D.field (algebraMap k (HahnSeries ℝ κ) c) =
      algebraMap k (adjoinTuple D.K₀ D.T) c := by
    rw [ofAmbient_of_mem hcD]
    exact Subtype.ext (by simp)
  refine PowerSeries.ext fun e => Subtype.ext ?_
  have h := hext l _ hcD e
  simp only [seriesCoeff] at h
  rw [eS, eD, AlgHom.commutes, PowerSeries.algebraMap_apply] at h
  have hD2 : ((PowerSeries.coeff e (PowerSeries.C (algebraMap k (adjoinTuple D.K₀ D.T) c)) :
      adjoinTuple D.K₀ D.T) : HahnSeries ℝ κ) =
      if e = 0 then algebraMap k (HahnSeries ℝ κ) c else 0 := by
    rw [PowerSeries.coeff_C]
    split_ifs <;> simp
  have hS2 : ((PowerSeries.coeff e (PowerSeries.C (algebraMap k (adjoinTuple D.field S.u) c)) :
      adjoinTuple D.field S.u) : HahnSeries ℝ κ) =
      if e = 0 then algebraMap k (HahnSeries ℝ κ) c else 0 := by
    rw [PowerSeries.coeff_C]
    split_ifs <;> simp
  exact h.trans (hD2.trans hS2.symm)

/-- **The monomial blow up of Lemma M** (item SC15), for Statement `C♭`. Let `S` be a solution of `C♭` for a class `G` of isometric automorphisms, for a datum whose translations `α_l` have constant coefficient the identity, and let `Φ` be a finite set of monomials of the chart `C` of `S`. There is a toric refinement `C' = toricChart C b` of `C` (Proposition 13.2.2(b)) such that `S` with chart `C'` is a solution of `C♭`, `R ⊆ R'`, `z_i = ∏_j z'_j^(M_ij)` with all `M_ij ≥ 1`, and every `φ ∈ Φ` is an adapted monomial of `C'`. -/
theorem Solution.IsFlatSolution.exists_toricRefine {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    (hGiso : ∀ g, G g → IsIsometric g)
    (hα0 : ∀ l (f : D.field), PowerSeries.constantCoeff (D.α l f) = f)
    {S : D.Solution} (hS : S.IsFlatSolution G)
    (Φ : Finset (HahnSeries ℝ κ)) (hΦ : ∀ φ ∈ Φ, IsMonomial S.C φ) :
    ∃ b : Module.Basis (Fin S.C.r) ℤ (Fin S.C.r → ℤ),
      ({ S with C := toricChart S.C b } : D.Solution).IsFlatSolution G ∧
      S.C.ring ≤ (toricChart S.C b).ring ∧
      (∀ i, S.C.z i = ∏ j, zMonomial S.C (b j) ^ b.repr (Pi.single i 1) j) ∧
      (∀ i j, 1 ≤ b.repr (Pi.single i 1) j) ∧
      ∀ φ ∈ Φ, IsAdapted (toricChart S.C b) φ := by
  set Ψ₁ : Finset (HahnSeries ℝ κ) := D.Ψ ∪ Finset.univ.image S.u ∪ Φ with hΨ₁def
  have hΨ₁ : ∀ ψ ∈ Ψ₁, IsMonomial S.C ψ := fun ψ hψ => by
    simp only [Ψ₁, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hψ
    rcases hψ with (hψ | ⟨b, rfl⟩) | hψ
    · exact (hS.adapted_Ψ ψ hψ).1
    · exact (hS.adapted_u b).1
    · exact hΦ ψ hψ
  obtain ⟨b, hT, hle, hx, hα, -, hmd, had, -⟩ := exists_toricRefinement hS.chart Ψ₁ hΨ₁
  have hTR := isToricRefinement_toricChart b hT hx hα
  have hz := hS.chart.z_ne_zero
  have hL : (S.C.model : Set (HahnSeries ℝ κ)) ⊆ S.field := hS.chart.model.2.1
  have hint := fun l => hTR.rescaled_mem_ring (v := ⟨S.u (S.ℓ l), mem_adjoinTuple _ _ _⟩)
    (Solution.constantCoeff_α' hα0 hS.extension hS.extension_fix l)
    (Solution.α'_algebraMap hS.extension l) hL hz (hS.integral l) (hS.integral_z l)
  have hden : HasMonomialDenominators (toricChart S.C b)
      (Algebra.adjoin k ((D.A : Set (HahnSeries ℝ κ)) ∪ Set.range S.u)) := by
    have h := hmd (Algebra.adjoin k ((D.A : Set (HahnSeries ℝ κ)) ∪ Set.range S.u)).toSubring
      (by rw [Subalgebra.coe_toSubring]; exact hS.denominators)
    rwa [Subalgebra.coe_toSubring] at h
  refine ⟨b, ?_, hle, hx, hα, fun φ hφ => had φ (by simp [Ψ₁, hφ])⟩
  exact
    { radius_pos := hS.radius_pos
      radius_lt_one := hS.radius_lt_one
      gauss := hS.gauss
      chart := hT
      denominators := hden
      adapted_Ψ := fun ψ hψ => had ψ (by simp [Ψ₁, hψ])
      adapted_u := fun b' => had _ (by simp [Ψ₁])
      flow := hS.flow
      flow_eq := hS.flow_eq
      flow_fix := hS.flow_fix
      flow_stable := fun t => (hS.flow_stable t).toricRefinement hTR hz (hGiso _ (hS.flow t).1)
      torus := hS.torus
      torus_isTorusFlow := hS.torus_isTorusFlow
      torus_stable := fun b' =>
        (hS.torus_stable b').toricRefinement hTR hz (hGiso _ (hS.torus b').1)
      extension := hS.extension
      extension_fix := hS.extension_fix
      cap := hS.cap
      integral := fun l => (hint l).1
      integral_z := fun l => (hint l).2 }

/-- **The monomial blow up of Lemma M** (item SC15), for Statement C. Let `S` be a solution of Statement C for a class `G` of isometric automorphisms, for a datum whose translations `α_l` have constant coefficient the identity, and let `Φ` be a finite set of monomials of the chart `C` of `S`. There is a toric refinement `C' = toricChart C b` of `C` (Proposition 13.2.2(b)) such that `S` with chart `C'` is a solution of Statement C, `R ⊆ R'`, `z_i = ∏_j z'_j^(M_ij)` with all `M_ij ≥ 1`, and every `φ ∈ Φ` is an adapted monomial of `C'`. Clause (3c) passes by `Charts.IsToricRefinement.exists_absVal_eq_one`. -/
theorem Solution.IsSolution.exists_toricRefine {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    (hGiso : ∀ g, G g → IsIsometric g)
    (hα0 : ∀ l (f : D.field), PowerSeries.constantCoeff (D.α l f) = f)
    {S : D.Solution} (hS : S.IsSolution G)
    (Φ : Finset (HahnSeries ℝ κ)) (hΦ : ∀ φ ∈ Φ, IsMonomial S.C φ) :
    ∃ b : Module.Basis (Fin S.C.r) ℤ (Fin S.C.r → ℤ),
      ({ S with C := toricChart S.C b } : D.Solution).IsSolution G ∧
      S.C.ring ≤ (toricChart S.C b).ring ∧
      (∀ i, S.C.z i = ∏ j, zMonomial S.C (b j) ^ b.repr (Pi.single i 1) j) ∧
      (∀ i j, 1 ≤ b.repr (Pi.single i 1) j) ∧
      ∀ φ ∈ Φ, IsAdapted (toricChart S.C b) φ := by
  obtain ⟨b, h₁, hle, hx, hα, hΦ'⟩ := hS.isFlatSolution.exists_toricRefine hGiso hα0 Φ hΦ
  have hTR := isToricRefinement_toricChart b h₁.chart hx hα
  refine ⟨b, ?_, hle, hx, hα, hΦ'⟩
  exact
    { radius_pos := h₁.radius_pos
      radius_lt_one := h₁.radius_lt_one
      gauss := h₁.gauss
      chart := h₁.chart
      denominators := h₁.denominators
      adapted_Ψ := h₁.adapted_Ψ
      adapted_u := h₁.adapted_u
      flow := h₁.flow
      flow_eq := h₁.flow_eq
      flow_fix := h₁.flow_fix
      flow_stable := h₁.flow_stable
      torus := h₁.torus
      torus_isTorusFlow := h₁.torus_isTorusFlow
      torus_stable := h₁.torus_stable
      extension := h₁.extension
      extension_fix := h₁.extension_fix
      cap := h₁.cap
      radius := hS.radius
      integral := h₁.integral
      integral_z := h₁.integral_z
      visible := fun l hl => by
        obtain ⟨e, he1, ⟨f, hf, hf1⟩ | ⟨i, hi⟩⟩ := hS.visible l hl
        · exact ⟨e, he1, Or.inl ⟨f, hle hf, hf1⟩⟩
        · obtain ⟨e', he'1, -, j, hj⟩ := hTR.exists_absVal_eq_one (S.α' l)
            (Solution.constantCoeff_α' hα0 hS.extension hS.extension_fix l)
            ⟨S.u (S.ℓ l), mem_adjoinTuple _ _ _⟩ hS.chart.z_ne_zero
            (fun j e => h₁.chart.model.absVal_le_one (h₁.integral_z l j e)) he1 hi
          exact ⟨e', he'1, Or.inr ⟨j, hj⟩⟩ }

end Datum

end Singularity.Charts
