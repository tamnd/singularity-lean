/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.FibrePermuteBase
import Singularity.Flows.Proof.Level.DeckFiniteTop
import Singularity.Flows.Proof.Level.FibreValue
import Singularity.Flows.Proof.Level.Isometric.BaseDescentRel

/-!
# Fibres permuted by isometries: base coordinates and fibre norms

This file is part of item F23 of the plan for the proof of Statement F (issue #1434). Let `S` be a
power series model over a state frame whose base map has a Jacobian of constant absolute value,
and let `g` be an isometric `k`-automorphism of a large valued field `P` with `g(η(h)) = Φ(h)(a)`
for a point `a` of the open unit polydisc. Let `b'` be a point with `g(Φ(h)(b)) = Φ(h)(b')` for
every `h`. Then `g` moves fibres to fibres: points `b`, `c` have the same base coordinates exactly
when `b'`, `c'` do, and the sup norm of `∑ g(x_s) Φ(h_s)` on the fibre over `b'` is the sup norm of
`∑ x_s Φ(h_s)` on the fibre over `b`.

## Main results

* `Singularity.Model.PowerSeriesModel.exists_symm_point`: the inverse of `g` also moves the
  generic point to a point of the open unit polydisc.
* `Singularity.Model.PowerSeriesModel.sameBase_iff_of_isometry`: base coordinates.
* `Singularity.Model.PowerSeriesModel.fibreNorm_of_isometry`: fibre norms.

## Proof

The automorphism `τ` of the closed unit polydisc maps the open unit polydisc onto itself, so some
point `v` has `τ(v) = 0`, and `g⁻¹(η(h)) = Φ(h)(g⁻¹(v))`. So both `g` and `g⁻¹` have point maps
`θ` and `θ'` that keep base coordinates together. Points of the open unit polydisc are separated by
the values of the `Φ(h)`, so `b' = θ(b)` and `b = θ'(b')`. A point `q` over `b'` has `θ'(q)` over
`b`, and the value of `∑ g(x_s) Φ(h_s)` at `q` is `g` of the value of `∑ x_s Φ(h_s)` at `θ'(q)`.
So every value on the first fibre has the absolute value of some value on the second, and the sup
norms of the restrictions to the fibres are sups of values.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav
Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Model

open Polydisc Hull

namespace PowerSeriesModel

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  {w : Valuation P ℝ≥0} {p : ℕ} [Fact p.Prime] [CharP K p] [CharP P p] {v : Valuation K ℝ≥0}
  {η : K →ₐ[k] P} {n s j : ℕ} {t : Fin n → K}

/-- **The inverse isometry.** Under the hypotheses of `exists_pointMap_of_isometry`, the inverse
of `g` moves the generic point to a point of the open unit polydisc. -/
theorem exists_symm_point [PerfectField k] (hS : StateFrame k p v t s)
    (hP : IsLargeValuedField k w) (S : PowerSeriesModel p w η t j) (g : P ≃ₐ[k] P)
    (hg : ∀ x, w (g x) = w x) {a : Fin n → P} (ha : InOpenUnitPolydisc w a)
    (hga : ∀ h : S.M, g (η h) = valueAt w a (S.Φ h)) :
    ∃ a' : Fin n → P, InOpenUnitPolydisc w a' ∧ ∀ h : S.M, g.symm (η h) = valueAt w a' (S.Φ h) := by
  obtain ⟨y, hy⟩ := exists_isUniversalFibre hS S
  obtain ⟨τ, hτ, -, -, hpt⟩ := exists_pointMap_of_isometry hS hP S g hg ha hga
  have hsc := hP.isSphericallyComplete
  obtain ⟨c, hc, hc0⟩ := hτ.exists_valueAt_eq hsc (y := 0) fun _ => by simp
  have hb : InOpenUnitPolydisc w fun i => g.symm (c i) := fun i => by
    rw [← hg, AlgEquiv.apply_symm_apply]
    exact hc i
  have e : (fun l => valueAt w (fun i => g (g.symm (c i))) (τ l)) = 0 := by
    simp only [AlgEquiv.apply_symm_apply]
    exact hc0
  refine ⟨_, hb, fun h => ?_⟩
  have h1 : g (valueAt w (fun i => g.symm (c i)) (S.Φ h)) = η h :=
    ((hpt _ hb).2 h).trans ((congrArg (fun z => valueAt w z (S.Φ h)) e).trans
      (((hasValueAt_zero (w := w) _).valueAt_eq).trans (hy.isContractiveFibre.constantCoeff_eq h)))
  rw [← h1, AlgEquiv.symm_apply_apply]

omit [Fact p.Prime] [CharP K p] [CharP P p] in
/-- Values of a combination `∑_s c_s Φ(h_s)` at a point of the open unit polydisc. -/
theorem hasValueAt_sum_smul (hsc : IsSphericallyComplete w) (S : PowerSeriesModel p w η t j)
    (hU : ∀ h u, w (coeff u (S.Φ h)) ≤ w (η h)) {r : ℕ} (c : Fin r → P) (h : Fin r → S.M)
    {q : Fin n → P} (hq : InOpenUnitPolydisc w q) :
    HasValueAt w q (∑ s, c s • S.Φ (h s)) (∑ s, c s * valueAt w q (S.Φ (h s))) := by
  simp only [smul_eq_C_mul]
  exact HasValueAt.sum fun s _ => (hasValueAt_valueAt hsc (hU (h s)) hq).C_mul (c s)

omit [Fact p.Prime] [CharP K p] [CharP P p] in
/-- **One inequality of fibre norms.** Let `e` be an isometry, `θ'` a point map of `e⁻¹` that keeps
base coordinates together, and `b'` a point with `e(Φ(h)(b)) = Φ(h)(b')` and `θ'(b') = b`. Then
the fibre norm of `e(x)` over `b'` is at most the fibre norm of `x` over `b`. -/
theorem fibreNorm_le_of_isometry (hP : IsLargeValuedField k w) (S : PowerSeriesModel p w η t j)
    (hj : j ≤ n) (hU : ∀ h u, w (coeff u (S.Φ h)) ≤ w (η h)) (e : P ≃ₐ[k] P)
    (he : ∀ x, w (e x) = w x) {θ' : (Fin n → P) → Fin n → P}
    (hθo : ∀ b, InOpenUnitPolydisc w b → InOpenUnitPolydisc w (θ' b))
    (hθv : ∀ b, InOpenUnitPolydisc w b → ∀ h : S.M,
      e.symm (valueAt w b (S.Φ h)) = valueAt w (θ' b) (S.Φ h))
    (hθb : ∀ b c : Fin n → P, (∀ m : Fin j, b (Fin.castLE hj m) = c (Fin.castLE hj m)) →
      ∀ m : Fin j, θ' b (Fin.castLE hj m) = θ' c (Fin.castLE hj m))
    {b b' : Fin n → P} (hb : InOpenUnitPolydisc w b) (hb' : InOpenUnitPolydisc w b')
    (hθb' : θ' b' = b) {r : ℕ} (x : Fin r → P) (h : Fin r → S.M) :
    S.fibreNorm hj (fun m => b' (Fin.castLE hj m)) (fun s => e (x s)) h ≤
      S.fibreNorm hj (fun m => b (Fin.castLE hj m)) x h := by
  have hsc := hP.isSphericallyComplete
  have hΦb : ∀ h, IsUnitBounded w (S.Φ h) := fun h => isUnitBounded_of_le (hU h)
  have hbb : InOpenUnitPolydisc w fun m : Fin j => b (Fin.castLE hj m) := fun m => hb _
  have hbb' : InOpenUnitPolydisc w fun m : Fin j => b' (Fin.castLE hj m) := fun m => hb' _
  have hF : ∀ c : Fin r → P, IsUnitBounded w (∑ s, c s • S.Φ (h s)) := fun c => by
    choose B hB using fun s => (hΦb (h s)).exists_le
    refine isUnitBounded_of_le (C := ∑ s, w (c s) * B s) fun u => ?_
    rw [map_sum]
    refine Valuation.map_sum_le w fun s _ => ?_
    rw [coeff_smul, map_mul]
    have h1 : w (c s) * w (coeff u (S.Φ (h s))) ≤ w (c s) * B s := by
      gcongr
      exact hB s u
    exact h1.trans (Finset.single_le_sum (f := fun s => w (c s) * B s) (fun _ _ => bot_le)
      (Finset.mem_univ s))
  unfold fibreNorm
  rw [sum_smul_restrictFibreAt hj hsc _ (fun s => hΦb _) hbb',
    sum_smul_restrictFibreAt hj hsc _ (fun s => hΦb _) hbb]
  refine (unitNorm_restrictFibreAt_le_iff hj hP (hF _) hbb').2 fun y hy z hz => ?_
  have hq := inOpenUnitPolydisc_fibrePoint hj hbb' hy
  set q := fibrePoint hj (fun m => b' (Fin.castLE hj m)) y
  have hq0 := hθo q hq
  have hbase : ∀ m : Fin j, θ' q (Fin.castLE hj m) = b (Fin.castLE hj m) := fun m => by
    rw [hθb q b' (fun m => fibrePoint_castLE hj _ _ m) m, hθb']
  have hfib : fibrePoint hj (fun m => b (Fin.castLE hj m)) (fun i => θ' q i) = θ' q :=
    funext fun l => by
      simp only [fibrePoint]
      split_ifs with hl
      · exact (hbase ⟨l, hl⟩).symm
      · rfl
  have hy0 : InOpenUnitPolydisc w fun i : FibreIndex n j => θ' q i := fun i => hq0 _
  have hz0 : HasValueAt w (fibrePoint hj (fun m => b (Fin.castLE hj m)) fun i => θ' q i)
      (∑ s, x s • S.Φ (h s)) (∑ s, x s * valueAt w (θ' q) (S.Φ (h s))) := by
    rw [hfib]
    exact hasValueAt_sum_smul hsc S hU x h hq0
  have hle := (unitNorm_restrictFibreAt_le_iff hj hP (hF _) hbb).1 le_rfl _ hy0 _ hz0
  have hval : z = e (∑ s, x s * valueAt w (θ' q) (S.Φ (h s))) := by
    rw [hz.valueAt_eq.symm.trans (hasValueAt_sum_smul hsc S hU (fun s => e (x s)) h hq).valueAt_eq,
      map_sum e]
    exact Finset.sum_congr rfl fun s _ => by rw [map_mul e, ← hθv q hq, AlgEquiv.apply_symm_apply]
  rw [hval, he]
  exact hle

/-- **Base coordinates move together.** Let `b'` and `c'` be points with
`g(Φ(h)(b)) = Φ(h)(b')` and `g(Φ(h)(c)) = Φ(h)(c')`. Then `b`, `c` have the same base coordinates
exactly when `b'`, `c'` do. Also `b = θ'(b')` for the point map `θ'` of `g⁻¹`. -/
theorem sameBase_iff_of_isometry [PerfectField k] (hS : StateFrame k p v t s)
    (hP : IsLargeValuedField k w) (S : PowerSeriesModel p w η t j) (hj : j ≤ n)
    (hJ : HasConstantNorm w (jacobian (S.baseMap hj))) (g : P ≃ₐ[k] P)
    (hg : ∀ x, w (g x) = w x) {a : Fin n → P} (ha : InOpenUnitPolydisc w a)
    (hga : ∀ h : S.M, g (η h) = valueAt w a (S.Φ h)) {b b' c c' : Fin n → P}
    (hb : InOpenUnitPolydisc w b) (hb' : InOpenUnitPolydisc w b') (hc : InOpenUnitPolydisc w c)
    (hc' : InOpenUnitPolydisc w c')
    (hbb' : ∀ h : S.M, g (valueAt w b (S.Φ h)) = valueAt w b' (S.Φ h))
    (hcc' : ∀ h : S.M, g (valueAt w c (S.Φ h)) = valueAt w c' (S.Φ h)) :
    (∀ m : Fin j, b (Fin.castLE hj m) = c (Fin.castLE hj m)) ↔
      ∀ m : Fin j, b' (Fin.castLE hj m) = c' (Fin.castLE hj m) := by
  have hsc := hP.isSphericallyComplete
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hΦ := S.isVirtualCoordinates
  have hgs : ∀ x, w (g.symm x) = w x := fun x => by rw [← hg, AlgEquiv.apply_symm_apply]
  obtain ⟨θ, hθo, hθv, hθb⟩ := exists_fibrePointMap hS hP S hj hJ g hg ha hga
  obtain ⟨a', ha', hga'⟩ := exists_symm_point hS hP S g hg ha hga
  obtain ⟨θ', hθ'o, hθ'v, hθ'b⟩ := exists_fibrePointMap hS hP S hj hJ g.symm hgs ha' hga'
  have e1 : ∀ {b b'}, InOpenUnitPolydisc w b → InOpenUnitPolydisc w b' →
      (∀ h : S.M, g (valueAt w b (S.Φ h)) = valueAt w b' (S.Φ h)) → b' = θ b ∧ b = θ' b' :=
    fun hb hb' hbb' => ⟨hΦ.eq_of_forall_valueAt_eq hp hsc hb' (hθo _ hb) fun h =>
      (hbb' h).symm.trans (hθv _ hb h),
      hΦ.eq_of_forall_valueAt_eq hp hsc hb (hθ'o _ hb') fun h => by
        rw [← hθ'v _ hb' h, ← hbb' h, AlgEquiv.symm_apply_apply]⟩
  obtain ⟨eb, eb'⟩ := e1 hb hb' hbb'
  obtain ⟨ec, ec'⟩ := e1 hc hc' hcc'
  constructor
  · intro h
    rw [eb, ec]
    exact hθb b c h
  · intro h
    rw [eb', ec']
    exact hθ'b b' c' h

/-- **Fibre norms move with the isometry.** Let `b'` be a point with `g(Φ(h)(b)) = Φ(h)(b')`. The
sup norm of `∑ g(x_s) Φ(h_s)` on the fibre over `b'` is the sup norm of `∑ x_s Φ(h_s)` on the fibre
over `b`. -/
theorem fibreNorm_of_isometry [PerfectField k] (hS : StateFrame k p v t s)
    (hP : IsLargeValuedField k w) (S : PowerSeriesModel p w η t j) (hj : j ≤ n)
    (hJ : HasConstantNorm w (jacobian (S.baseMap hj))) (g : P ≃ₐ[k] P)
    (hg : ∀ x, w (g x) = w x) {a : Fin n → P} (ha : InOpenUnitPolydisc w a)
    (hga : ∀ h : S.M, g (η h) = valueAt w a (S.Φ h)) {b b' : Fin n → P}
    (hb : InOpenUnitPolydisc w b) (hb' : InOpenUnitPolydisc w b')
    (hbb' : ∀ h : S.M, g (valueAt w b (S.Φ h)) = valueAt w b' (S.Φ h)) {r : ℕ} (x : Fin r → P)
    (h : Fin r → S.M) :
    S.fibreNorm hj (fun m => b' (Fin.castLE hj m)) (fun s => g (x s)) h =
      S.fibreNorm hj (fun m => b (Fin.castLE hj m)) x h := by
  obtain ⟨y, hy⟩ := exists_isUniversalFibre hS S
  have hU := hy.isContractiveFibre.valuation_coeff_le
  have hsc := hP.isSphericallyComplete
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hΦ := S.isVirtualCoordinates
  have hgs : ∀ x, w (g.symm x) = w x := fun x => by rw [← hg, AlgEquiv.apply_symm_apply]
  obtain ⟨θ, hθo, hθv, hθb⟩ := exists_fibrePointMap hS hP S hj hJ g hg ha hga
  obtain ⟨a', ha', hga'⟩ := exists_symm_point hS hP S g hg ha hga
  obtain ⟨θ', hθ'o, hθ'v, hθ'b⟩ := exists_fibrePointMap hS hP S hj hJ g.symm hgs ha' hga'
  have eb : θ b = b' := (hΦ.eq_of_forall_valueAt_eq hp hsc hb' (hθo _ hb) fun h =>
    (hbb' h).symm.trans (hθv _ hb h)).symm
  have eb' : θ' b' = b := (hΦ.eq_of_forall_valueAt_eq hp hsc hb (hθ'o _ hb') fun h => by
    rw [← hθ'v _ hb' h, ← hbb' h, AlgEquiv.symm_apply_apply]).symm
  refine le_antisymm (fibreNorm_le_of_isometry hP S hj hU g hg hθ'o hθ'v hθ'b hb hb' eb' x h) ?_
  have h2 := fibreNorm_le_of_isometry hP S hj hU g.symm hgs hθo hθv hθb hb' hb eb
    (fun s => g (x s)) h
  simp only [AlgEquiv.symm_apply_apply] at h2
  exact h2

end PowerSeriesModel

end Model

end Singularity
