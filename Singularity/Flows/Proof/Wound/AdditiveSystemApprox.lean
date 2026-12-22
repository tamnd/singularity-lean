/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.Immediate
import Singularity.Flows.Proof.Wound.EtaleDefs

/-!
# Additive systems approximated over `K1`, from the distance reduction

This file is part of item F33 of the plan for the proof of Statement F (issue #1434), step ET3. The
descent of a frame from an immediate extension (`Singularity.Wound.FrameDescendsFromImmediate`)
takes the approximation property `Singularity.Wound.AdditiveSystemApprox p w K1` of one pair of a
field and a subfield as a hypothesis. Here it is derived from the distance reduction for additive
systems (`Singularity.Wound.AdditiveDistReduction`), which holds for every field.

The distance reduction works inside an ambient field `P`. Its points lie in a subfield `L` that is
immediate over `K1`, and its anisotropy hypothesis is asked only on `K1`. The approximation
property for the field `L` asks for anisotropy on all of `L`, which is stronger, and has the same
conclusion. So the property for `L` follows by moving the data between `L` and `P` along the
inclusion of `L`. For `L = ⊤` nothing needs moving.

## Main results

* `Singularity.Wound.map_additiveSystemEval`: a ring map commutes with the value of an additive
  system.
* `Singularity.Wound.additiveSystemApprox_of_additiveDistReduction`: the field `L`, immediate over
  the closed field `K1` between `K' (s, θ)` and its closure, has the approximation property over
  `K1`.
* `Singularity.Wound.additiveSystemApprox_of_additiveDistReduction_top`: the same for `L = ⊤`,
  stated in `P` itself.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav
Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open MvPolynomial NNReal Polynomial

universe u

namespace Singularity

namespace Wound

variable (p : ℕ)

/-- A ring map commutes with the value of an additive system. -/
theorem map_additiveSystemEval {E E' : Type*} [Field E] [Field E'] (f : E →+* E') {N c : ℕ}
    (d : Fin N → ℕ) (α : Fin N → ℕ → Fin c → E) (x : Fin N → E) (b : Fin c) :
    f (additiveSystemEval p d α x b) =
      additiveSystemEval p d (fun l i b => f (α l i b)) (fun l => f (x l)) b := by
  simp only [additiveSystemEval, map_sum, map_mul, map_pow]

/-- **Additive systems are approximated over `K1` inside an immediate extension.** Let `K'` be a
perfect spherically complete subfield of `P` with every positive value, `θ` a simple root of a
monic integral polynomial over `K' (s)`, `K1` a closed subfield between `K' (s, θ)` and its closure,
and `L ⊇ K1` immediate over `K1` with orthonormal `p`-basis `s`. Given the distance reduction, the
field `L` has the approximation property for additive systems over `K1`. -/
theorem additiveSystemApprox_of_additiveDistReduction (hADR : AdditiveDistReduction.{u} p)
    {P : Type u} [Field P] [CharP P p] (w : Valuation P ℝ≥0) (K' K1 L : Subfield P)
    (hsph : IsSphericallyComplete (w.comap K'.subtype)) (hperf : ∀ x ∈ K', ∃ y ∈ K', y ^ p = x)
    (hval : ∀ r : ℝ≥0, 0 < r → ∃ x ∈ K', w x = r) {e : ℕ} (s : Fin e → P) (θ : P) (g : P[X])
    (hG : ∀ (G : MvPolynomial (Fin e) K') I, w (G.coeff I) ≤ w (MvPolynomial.aeval s G))
    (hs : Arc.IsOrthonormalPBasisOf w p L.toSubring s) (hmon : g.Monic)
    (hco : ∀ i, g.coeff i ∈ K' ⊔ Subfield.closure (Set.range s) ∧ w (g.coeff i) ≤ 1)
    (hθ : g.eval θ = 0) (hder : w ((derivative g).eval θ) = 1)
    (hle : K' ⊔ Subfield.closure (insert θ (Set.range s)) ≤ K1)
    (hcl : (K1 : Set P) ⊆
      Polydisc.valuedClosure w ↑(K' ⊔ Subfield.closure (insert θ (Set.range s))))
    (hclosed : Polydisc.IsValuedClosed w (K1 : Set P)) (hKL : K1 ≤ L)
    (himm : IsImmediateSubfield w K1 L) :
    AdditiveSystemApprox p (w.comap L.subtype) (K1.comap L.subtype) := by
  intro N c d α hα haniso ξ hξ hv l
  -- Read the system and the point in `P`; the anisotropy on `K1` comes from that on `L`.
  obtain ⟨y, hy, hlt⟩ := hADR P w K' K1 L hsph hperf hval e s θ g hG hs hmon hco hθ hder hle hcl
    hclosed hKL himm N c d (fun l i b => (α l i b : P))
    (fun l i b => ⟨(hα l i b).1, by simpa [Valuation.comap_apply] using (hα l i b).2⟩)
    (fun x hx l₀ => by
      obtain ⟨b, hb⟩ := haniso (fun l => ⟨x l, hKL (hx l)⟩) l₀
      refine ⟨b, ?_⟩
      simpa [Valuation.comap_apply, map_sum, map_mul, map_pow] using hb)
    (fun l => (ξ l : P)) (fun l => (ξ l).2)
    (fun l R hR => by
      obtain ⟨z, hz, hzlt⟩ := hξ l R hR
      exact ⟨z, hz, by simpa [Valuation.comap_apply] using hzlt⟩)
    (fun b => by
      obtain ⟨z, hz, hzlt⟩ := hv b
      refine ⟨z, hz, ?_⟩
      rw [Valuation.comap_apply, map_sub, map_additiveSystemEval] at hzlt
      exact hzlt) l
  exact ⟨⟨y, hKL hy⟩, hy, by simpa [Valuation.comap_apply] using hlt⟩

/-- **Additive systems are approximated over `K1`, in the ambient field.** The case `L = ⊤` of
`Singularity.Wound.additiveSystemApprox_of_additiveDistReduction`: when `s` is an orthonormal
`p`-basis of `P` and `P` is immediate over `K1`, the field `P` has the approximation property for
additive systems over `K1`. -/
theorem additiveSystemApprox_of_additiveDistReduction_top (hADR : AdditiveDistReduction.{u} p)
    {P : Type u} [Field P] [CharP P p] (w : Valuation P ℝ≥0) (K' K1 : Subfield P)
    (hsph : IsSphericallyComplete (w.comap K'.subtype)) (hperf : ∀ x ∈ K', ∃ y ∈ K', y ^ p = x)
    (hval : ∀ r : ℝ≥0, 0 < r → ∃ x ∈ K', w x = r) {e : ℕ} (s : Fin e → P) (θ : P) (g : P[X])
    (hG : ∀ (G : MvPolynomial (Fin e) K') I, w (G.coeff I) ≤ w (MvPolynomial.aeval s G))
    (hs : Arc.IsOrthonormalPBasisOf w p (⊤ : Subfield P).toSubring s) (hmon : g.Monic)
    (hco : ∀ i, g.coeff i ∈ K' ⊔ Subfield.closure (Set.range s) ∧ w (g.coeff i) ≤ 1)
    (hθ : g.eval θ = 0) (hder : w ((derivative g).eval θ) = 1)
    (hle : K' ⊔ Subfield.closure (insert θ (Set.range s)) ≤ K1)
    (hcl : (K1 : Set P) ⊆
      Polydisc.valuedClosure w ↑(K' ⊔ Subfield.closure (insert θ (Set.range s))))
    (hclosed : Polydisc.IsValuedClosed w (K1 : Set P))
    (himm : ∀ x : P, x ≠ 0 → ∃ y ∈ K1, w (x - y) < w x) :
    AdditiveSystemApprox p w K1 := fun N c d α hα haniso ξ hξ hv l =>
  hADR P w K' K1 ⊤ hsph hperf hval e s θ g hG hs hmon hco hθ hder hle hcl hclosed le_top
    (fun x _ hx => himm x hx) N c d α hα (fun x _ l₀ => haniso x l₀) ξ
    (fun _ => Subfield.mem_top _) hξ hv l

end Wound

end Singularity
