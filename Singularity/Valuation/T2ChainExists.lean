/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Category.Grp.Injective
import Singularity.Valuation.T2DefectStep
import Singularity.Valuation.T1ChainTower
import Singularity.Valuation.T1Perturbation

/-!
# The chain for Target T2

This file is a step to Target T2 of the milestone HR2 (issue #580, item B5). It proves the hypothesis `Singularity.T2Assembly.ChainExists` of `Singularity/Valuation/T2Assembly.lean` (Volume 9, Proposition 5.4.10 of the handbook, parts 2 and 3) for each prime `p` and each `r`. The result is `chainExists_holds`.

## The setting

Let `φ : G → Ωˣ` be the monomials of Lemma 3.55.11, where `G` is the value group of `V`, and let `B = h(k(φ(G)))` be the union base. Let `t ∈ K` have a finite distance to `B`. Put `N = B(t)^h` and `K^h = h(K)`. The proposition gives `n₀ ≥ 1` prime to `p`, a homomorphism `ψ : G → Ωˣ` with `ψ(u) ^ n₀ = φ(u)`, and a tower `L₀ ⊆ L₁ ⊆ ... ⊆ L_n` of Artin-Schreier defect steps. Here `t` is a coordinate of `L₀` over the union base `B' = h(k(ψ(G)))` of `G' = n₀⁻¹G`, and `L_n = K^h(ψ(G))`. We use multiplicative notation for the values.

## Main results

* `exists_root_hom`: the root monomials `ψ` with `ψ(u) ^ n₀ = φ(u)` (Lemma 5.4.1, part 1). The group `Ωˣ` is divisible, so it is an injective abelian group (Baer's criterion).
* `exists_sum_of_mem_sup`: the coset decomposition of Lemma 5.4.5. Let `E` contain the monomials `φ(u)`. Then each element of `E(ψ(G))` is a finite sum `∑ e_a ψ(a)` with `e_a ∈ E`, over representatives `a` of distinct cosets of `G ^ n₀`. The representative of `G ^ n₀` is `1`.
* `exists_max`: if each nonzero `e_a` has the value of a monomial `φ(w)`, then the terms of this sum have distinct values, so the value of the sum is the greatest value of a term.
* `isHenselianIn_sup_range`: if `E` is henselian and `ψ(u) ^ n₀ ∈ E` for each `u`, then `E(ψ(G))` is henselian.
* `chainExists_holds`: `Singularity.T2Assembly.ChainExists p r` holds for each prime `p` and each `r`.

## The proof

The proof is the proof of `Singularity.T1ChainTower.chainTower_holds`, with the changed lines of the proof of Proposition 5.4.10.

* Step (a). The field `N = B(t)^h` lies in `K^h`, because `K^h` is henselian and contains `B` and `t`. It contains `k(x, t)`, because `x_i = φ(g_i)`.
* Step (b). Let `M` be the splitting field over `N` of the minimal polynomial of a primitive element of `K` over `k(x, t)`. Then `M / N` is finite Galois and `K^h ⊆ M`. Let `n₀` be the index of the kernel of the ramification character of `M / N`. It is prime to `p`. Then `exists_root_hom` gives `ψ`.
* Step (d). Put `L₀ = B'(t)^h`. The field `N(ψ(G))` is henselian and contains `B'` and `t`, so `L₀ ⊆ N(ψ(G))`. The field `L₀` contains `φ(u) = ψ(u) ^ n₀` and `t`, so `N ⊆ L₀`. Each value of `K^h(ψ(G))` is the value of a root monomial `ψ(c)` (Lemma 5.4.5, from `exists_sum_of_mem_sup` and `exists_max` with `E = K^h`). Each residue is a residue of `k`. So `L₀ / B'` is immediate.
* The distance (Lemma 5.4.7, part 2). Let `c ∈ B'`. Then `c ∈ B(ψ(G))`, so `c = ∑ e_a ψ(a)` with `e_a ∈ B`. The element `t - c` is the sum `(t - e_1) + ∑_{a ≠ 1} (-e_a) ψ(a)` with coefficients in `N`. By `exists_max`, its value is at least the value of `t - e_1`, which is at least the bound for `B`. So the bound for `B` is a bound for `B'`.
* The transcendence. The base `B'` is algebraically maximal (`Singularity.T2DefectStep.rootBaseMaximal_holds`). If `t` were algebraic over `B'`, then `t` would have a best approximation `b ∈ B'` (Kaplansky). The element `t - b ≠ 0` lies in `L₀`, and `L₀ / B'` is immediate. So some `b' ∈ B'` is nearer to `t - b` than `0`, and `b + b'` is a better approximation. This is false.
* Step (c). Each value of `N` is the value of a monomial `φ(u)`, and `ψ(u) ∈ L₀` has `w(ψ(u)) ^ n₀ = w(φ(u))`. So the tame part of `M / N` is absorbed by `L₀` (`Singularity.tamePartAbsorbed_of_henselian`).
* Step (e). The extension `M L₀ / L₀` is finite Galois with a `p`-group, and it contains `K^h(ψ(G))`. The tower of Artin-Schreier steps from `L₀` to `K^h(ψ(G))` comes from `Singularity.exists_artinSchreier_tower_le_of_isPGroup`. Each step is immediate, because `L_{i+1} ⊆ K^h(ψ(G))`, each value of `K^h(ψ(G))` is the value of some `ψ(c) ∈ B' ⊆ L_i`, and each residue is a residue of `k`.

## The radical projection K6

The proof of Proposition 5.4.10 does not use the radical projection K6. The kernel K6 enters only through Theorem 5.3.8, which is an input of Proposition 5.4.9 (the hypothesis `Singularity.T2Assembly.DefectStep`, item B6). Step (f) of the proof of Proposition 5.4.10 is the induction with Proposition 5.4.9. In Lean it is a separate step (`Singularity.T2Assembly`), and it is not a part of `ChainExists`.

## What is not proved

* This file proves `ChainExists` with no extra hypothesis. Step (f) of Proposition 5.4.10 and part 4 use Proposition 5.4.9 (`Singularity.T2Assembly.DefectStep`, item B6). This file does not prove it.
* Target T2 is not proved here. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Proposition 5.4.10, Lemmas 5.4.1, 5.4.5 and 5.4.7, and Proposition 4.5.14 (the model for Target T1).
-/

open Polynomial IntermediateField

namespace Singularity

namespace T2ChainExists

open T1DescentAssembly T2Assembly T1ChainTower T1ChainTameDescent T2UnionMaximal T2DefectStep

universe u

/-! ### The root monomials -/

section Roots

variable {G Ω : Type*} [CommGroup G] [Field Ω] [IsAlgClosed Ω]

/-- **The root monomials** (Volume 9, Lemma 5.4.1, part 1, of the handbook). Let `G` be a commutative group in which `u ↦ u ^ q` is injective, and let `φ : G → Ωˣ` be a homomorphism. Then there is a homomorphism `ψ : G → Ωˣ` with `ψ(u) ^ q = φ(u)` for each `u`. The group `Ωˣ` is divisible, so it is an injective abelian group (Baer's criterion), and `ψ` extends `u ^ q ↦ φ(u)` from the subgroup `G ^ q` to `G`. -/
theorem exists_root_hom {q : ℕ} (hinj : Function.Injective fun u : G => u ^ q)
    (φ : G →* Ωˣ) : ∃ ψ : G →* Ωˣ, ∀ u, ψ u ^ q = φ u := by
  have hsurj : ∀ {n : ℕ}, n ≠ 0 → Function.Surjective (fun a : Additive Ωˣ => n • a) := by
    intro n hn a
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((Additive.toMul a : Ωˣ) : Ω)
      (Nat.pos_of_ne_zero hn)
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hn] at hz
      exact (Additive.toMul a).ne_zero hz.symm
    refine ⟨Additive.ofMul (Units.mk0 z hz0), ?_⟩
    apply Additive.toMul.injective
    ext
    simp [toMul_nsmul, hz]
  let _ : DivisibleBy (Additive Ωˣ) ℕ := divisibleByOfSMulRightSurj _ _ hsurj
  let _ : DivisibleBy (Additive Ωˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible (Additive Ωˣ)).extension_property_addMonoidHom
    (MonoidHom.toAdditive (powMonoidHom q : G →* G)) (fun a b hab => hinj hab)
    (MonoidHom.toAdditive φ)
  refine ⟨MonoidHom.toAdditive.symm h, fun u => ?_⟩
  have h1 := DFunLike.congr_fun hh (Additive.ofMul u)
  have h2 : (MonoidHom.toAdditive.symm h) u ^ q =
      Additive.toMul (h (Additive.ofMul (u ^ q))) := by
    rw [ofMul_pow, map_nsmul, toMul_nsmul]
    rfl
  rw [h2]
  exact congrArg Additive.toMul h1

end Roots

/-! ### The coset representatives -/

section Reps

variable {G : Type*} [CommGroup G] (H : Subgroup G)

open Classical in
/-- A representative of the coset `uH`. The representative of `H` is `1`. -/
noncomputable def rep (u : G) : G :=
  if (u : G ⧸ H) = 1 then 1 else (u : G ⧸ H).out

theorem mk_rep (u : G) : ((rep H u : G) : G ⧸ H) = u := by
  unfold rep
  split_ifs with h
  · rw [h, QuotientGroup.mk_one]
  · exact QuotientGroup.out_eq' _

theorem rep_eq_of_mk_eq {a b : G} (h : (a : G ⧸ H) = b) : rep H a = rep H b := by
  unfold rep
  rw [h]

theorem rep_one : rep H 1 = 1 := by
  unfold rep
  simp

theorem rep_rep (u : G) : rep H (rep H u) = rep H u :=
  rep_eq_of_mk_eq H (mk_rep H u)

/-- Each `u` is `rep(u) v ^ q` for some `v`, for the subgroup `H = G ^ q`. -/
theorem exists_eq_rep_mul_pow (q : ℕ) (u : G) :
    ∃ v : G, u = rep (powMonoidHom q : G →* G).range u * v ^ q := by
  have h := mk_rep (powMonoidHom q : G →* G).range u
  rw [QuotientGroup.eq] at h
  obtain ⟨v, hv⟩ := MonoidHom.mem_range.1 h
  refine ⟨v, ?_⟩
  rw [powMonoidHom_apply] at hv
  rw [hv, mul_inv_cancel_left]

theorem mk_eq_of_pow_mul_eq {q : ℕ} {a b w w' : G} (h : w ^ q * a = w' ^ q * b) :
    (a : G ⧸ (powMonoidHom q : G →* G).range) = b := by
  rw [QuotientGroup.eq]
  refine MonoidHom.mem_range.2 ⟨w * w'⁻¹, ?_⟩
  rw [powMonoidHom_apply]
  have h' : b = (w' ^ q)⁻¹ * (w ^ q * a) := by rw [h, inv_mul_cancel_left]
  rw [h', mul_pow, inv_pow, mul_comm (w' ^ q)⁻¹, mul_comm (w ^ q) a, mul_assoc,
    inv_mul_cancel_left]

end Reps

/-! ### The decomposition along the cosets -/

section Decomposition

variable {k Ω G : Type*} [Field k] [Field Ω] [Algebra k Ω] [CommGroup G] {φ ψ : G →* Ωˣ}
  {q : ℕ}

/-- **The coset decomposition** (Volume 9, Lemma 5.4.5, the decomposition `B₁(x^{G'}) = ⊕ x^{ã} B₁`). Let `E` contain the monomials `φ(u)`, and let `ψ(u) ^ q = φ(u)` with `q > 0`. Then each `z ∈ E(ψ(G))` is a finite sum `∑ e_a ψ(a)` with `e_a ∈ E`, where the `a` are representatives of distinct cosets of `G ^ q`, and `1` is one of them. -/
theorem exists_sum_of_mem_sup {E : IntermediateField k Ω} (hE : ∀ u, (φ u : Ω) ∈ E)
    (hq : 0 < q) (hψ : ∀ u, ψ u ^ q = φ u) {z : Ω}
    (hz : z ∈ E ⊔ adjoin k (Set.range fun u => (ψ u : Ω))) :
    ∃ (S : Finset G) (e : G → Ω), (∀ a, e a ∈ E) ∧ 1 ∈ S ∧
      (∀ a ∈ S, rep (powMonoidHom q : G →* G).range a = a) ∧
      z = ∑ a ∈ S, e a * (ψ a : Ω) := by
  classical
  set H := (powMonoidHom q : G →* G).range with hH
  rw [← restrictScalars_adjoin_eq_sup, mem_restrictScalars] at hz
  have halg : ∀ y ∈ Set.range (fun u => (ψ u : Ω)), IsAlgebraic E y := by
    rintro _ ⟨u, rfl⟩
    refine ⟨X ^ q - C ⟨φ u, hE u⟩, X_pow_sub_C_ne_zero hq _, ?_⟩
    rw [map_sub, map_pow, aeval_X, aeval_C]
    show (ψ u : Ω) ^ q - (φ u : Ω) = 0
    rw [← Units.val_pow_eq_pow_val, hψ, sub_self]
  rw [← mem_toSubalgebra, adjoin_toSubalgebra_of_isAlgebraic halg, ← Subalgebra.mem_toSubmodule,
    Algebra.adjoin_eq_span] at hz
  have hcl : (Submonoid.closure (Set.range fun u => (ψ u : Ω)) : Set Ω) =
      Set.range fun u => (ψ u : Ω) := by
    have h := MonoidHom.mclosure_range ((Units.coeHom Ω).comp ψ)
    have h' : Set.range ((Units.coeHom Ω).comp ψ) = Set.range fun u => (ψ u : Ω) := rfl
    rw [h'] at h
    rw [h, MonoidHom.coe_mrange]
    rfl
  rw [hcl] at hz
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hz
  choose v hv using exists_eq_rep_mul_pow (G := G) q
  have hψv : ∀ i, (ψ i : Ω) = (ψ (rep H i) : Ω) * (φ (v i) : Ω) := by
    intro i
    conv_lhs => rw [hv i]
    rw [map_mul, map_pow, hψ, Units.val_mul]
  set T := c.support.image (rep H) with hT
  refine ⟨insert 1 T, fun a => ∑ i ∈ c.support with rep H i = a, (c i : Ω) * (φ (v i) : Ω),
    fun a => sum_mem fun i _ => mul_mem (c i).2 (hE _), Finset.mem_insert_self _ _, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact rep_one H
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
      exact rep_rep H i
  · rw [Finset.sum_insert_of_eq_zero_if_notMem]
    · rw [← hc, Finsupp.sum]
      have h1 : ∀ a ∈ T, (∑ i ∈ c.support with rep H i = a, (c i : Ω) * (φ (v i) : Ω)) *
          (ψ a : Ω) = ∑ i ∈ c.support with rep H i = a,
            (c i : Ω) * (φ (v i) : Ω) * (ψ (rep H i) : Ω) := by
        intro a _
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [(Finset.mem_filter.1 hi).2]
      rw [Finset.sum_congr rfl h1, Finset.sum_fiberwise_of_maps_to
        (fun i hi => Finset.mem_image_of_mem (rep H) hi)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, hψv i]
      show (c i : Ω) * _ = _
      ring
    · intro h1
      dsimp only
      rw [Finset.sum_eq_zero, zero_mul]
      intro i hi
      exact absurd (Finset.mem_image.2 ⟨i, (Finset.mem_filter.1 hi).1,
        (Finset.mem_filter.1 hi).2⟩) h1

end Decomposition

/-! ### The value of a sum over distinct cosets -/

section Max

variable {Ω G : Type*} [Field Ω] [CommGroup G] {W : ValuationSubring Ω} {φ ψ : G →* Ωˣ}
  {q : ℕ}

omit [CommGroup G] in
theorem valuation_mul_eq {G : Type*} [CommGroup G] {φ ψ : G →* Ωˣ} (hψ : ∀ u, ψ u ^ q = φ u)
    (w a : G) : W.valuation ((φ w : Ω) * (ψ a : Ω)) = W.valuation (ψ (w ^ q * a) : Ω) := by
  rw [map_mul ψ, map_pow, hψ, Units.val_mul]

/-- Two root monomials with the same value are equal, if a root monomial of value `1` is `1`. -/
theorem eq_of_valuation_eq (h1 : ∀ u, W.valuation (ψ u : Ω) = 1 → u = 1) {c d : G}
    (h : W.valuation (ψ c : Ω) = W.valuation (ψ d : Ω)) : c = d := by
  have hd0 : W.valuation (ψ d : Ω) ≠ 0 := (Valuation.ne_zero_iff _).2 (ψ d).ne_zero
  have : W.valuation (ψ (c * d⁻¹) : Ω) = 1 := by
    rw [map_mul, map_inv, Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, h,
      mul_inv_cancel₀ hd0]
  exact mul_inv_eq_one.1 (h1 _ this)

/-- **The terms over distinct cosets have distinct values** (Volume 9, Lemma 5.4.5, the orthogonality of the decomposition). Let `a ≠ b` be representatives of cosets of `G ^ q`, and let `e_a, e_b ≠ 0` have the values of monomials `φ(w)`, `φ(w')`. Then `e_a ψ(a)` and `e_b ψ(b)` have distinct values. -/
theorem valuation_ne (h1 : ∀ u, W.valuation (ψ u : Ω) = 1 → u = 1) (hψ : ∀ u, ψ u ^ q = φ u)
    {a b : G} (ha : rep (powMonoidHom q : G →* G).range a = a)
    (hb : rep (powMonoidHom q : G →* G).range b = b) (hab : a ≠ b) {ea eb : Ω} {w w' : G}
    (hea : W.valuation ea = W.valuation (φ w : Ω)) (heb : W.valuation eb = W.valuation (φ w' : Ω)) :
    W.valuation (ea * ψ a) ≠ W.valuation (eb * ψ b) := by
  intro h
  rw [map_mul, map_mul, hea, heb, ← map_mul, ← map_mul, valuation_mul_eq hψ,
    valuation_mul_eq hψ] at h
  have h' := eq_of_valuation_eq h1 h
  refine hab ?_
  rw [← ha, ← hb]
  exact rep_eq_of_mk_eq _ (mk_eq_of_pow_mul_eq h')

/-- **The value of a sum over distinct cosets is the greatest value of a term** (Volume 9, Lemma 5.4.5). -/
theorem exists_max (h1 : ∀ u, W.valuation (ψ u : Ω) = 1 → u = 1) (hψ : ∀ u, ψ u ^ q = φ u)
    {S : Finset G} (hS : ∀ a ∈ S, rep (powMonoidHom q : G →* G).range a = a) (hne : S.Nonempty)
    {f : G → Ω} (hf : ∀ a ∈ S, f a ≠ 0 → ∃ w, W.valuation (f a) = W.valuation (φ w : Ω)) :
    ∃ a₀ ∈ S, W.valuation (∑ a ∈ S, f a * ψ a) = W.valuation (f a₀ * ψ a₀) ∧
      ∀ a ∈ S, W.valuation (f a * ψ a) ≤ W.valuation (f a₀ * ψ a₀) := by
  classical
  obtain ⟨a₀, ha₀, hmax⟩ := S.exists_max_image (fun a => W.valuation (f a * ψ a)) hne
  refine ⟨a₀, ha₀, ?_, hmax⟩
  by_cases h0 : f a₀ = 0
  · have hall : ∀ a ∈ S, f a * ψ a = 0 := fun a ha => by
      have h := hmax a ha
      rw [h0, zero_mul, map_zero] at h
      exact (Valuation.zero_iff _).1 (le_antisymm h zero_le)
    rw [Finset.sum_eq_zero hall, h0, zero_mul]
  · refine Valuation.map_sum_eq_of_lt _ ha₀ fun a ha => ?_
    obtain ⟨haS, hne'⟩ := Finset.mem_sdiff.1 ha
    have hne'' : a ≠ a₀ := by simpa using hne'
    refine lt_of_le_of_ne (hmax a haS) ?_
    by_cases hfa : f a = 0
    · rw [hfa, zero_mul, map_zero]
      exact ((Valuation.ne_zero_iff _).2 (mul_ne_zero h0 (ψ a₀).ne_zero)).symm
    · obtain ⟨w, hw⟩ := hf a haS hfa
      obtain ⟨w', hw'⟩ := hf a₀ ha₀ h0
      exact valuation_ne h1 hψ (hS a haS) (hS a₀ ha₀) hne'' hw hw'

end Max

/-! ### Henselian fields -/

section Henselian

variable {k Ω : Type*} [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {W : ValuationSubring Ω}

/-- Let `E` be henselian and let `y_i ^ q ∈ E` with `q ≥ 1`, for an arbitrary family `y`. Then `E(y) = E ⊔ k(y)` is henselian. This is `Singularity.T1ChainTameDescent.isHenselianIn_sup` for an arbitrary index. -/
theorem isHenselianIn_sup_range {E : IntermediateField k Ω} (hE : IsHenselianIn W.valuation E)
    {ι : Type*} {q : ℕ} (hq : 0 < q) {y : ι → Ω} (hy : ∀ i, y i ^ q ∈ E) :
    IsHenselianIn W.valuation (E ⊔ adjoin k (Set.range y)) := by
  rw [← restrictScalars_adjoin_eq_sup]
  have : Algebra.IsAlgebraic E (adjoin E (Set.range y)) := by
    refine isAlgebraic_adjoin fun z hz => ?_
    obtain ⟨i, rfl⟩ := hz
    refine IsAlgebraic.isIntegral ⟨X ^ q - C ⟨y i ^ q, hy i⟩, X_pow_sub_C_ne_zero hq _, ?_⟩
    rw [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  exact isHenselianIn_restrictScalars_of_isAlgebraic W.valuation hE _

end Henselian

/-! ### The chain -/

section Chain

variable {p r : ℕ}

theorem toField_mono {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {N : IntermediateField k Ω}
    {C : IntermediateField N Ω} {B : IntermediateField N C} {E₁ E₂ : IntermediateField B C}
    (h : E₁ ≤ E₂) : T1ChainTower.toField E₁ ≤ T1ChainTower.toField E₂ := fun _ hz =>
  let ⟨hC, hE⟩ := mem_toField.1 hz
  mem_toField.2 ⟨hC, h hE⟩

/-- **The chain exists** (Volume 9, Proposition 5.4.10 of the handbook). For each prime `p` and each `r`, the hypothesis `Singularity.T2Assembly.ChainExists p r` holds.

Proof. See the module documentation. -/
theorem chainExists_holds [hp : Fact p.Prime] : T2Assembly.ChainExists.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS g x φ t hd hφ hind hsep hdist
  classical
  set ι := IsScalarTower.toAlgHom k K Ω with hι
  set t' := algebraMap K Ω t with ht'
  set B := unionBase k W φ with hB
  set Fh := henselization W.valuation ι.fieldRange with hFh
  set K₀ := adjoin k (insert t (Set.range x)) with hK₀
  set N := henselization W.valuation (B ⊔ k⟮t'⟯) with hN
  have hNhens : IsHenselianIn W.valuation N := (isHenselizationIn_henselization _ _).isHenselianIn
  have hFhhens : IsHenselianIn W.valuation Fh :=
    (isHenselizationIn_henselization _ _).isHenselianIn
  have hBhens : IsHenselianIn W.valuation B := (isHenselizationIn_henselization _ _).isHenselianIn
  have hBN : B ≤ N := le_sup_left.trans (isHenselizationIn_henselization _ _).le
  have ht'N : t' ∈ N := (isHenselizationIn_henselization W.valuation _).le
    ((le_sup_right : k⟮t'⟯ ≤ B ⊔ k⟮t'⟯) (mem_adjoin_simple_self k t'))
  have hφB : ∀ u, (φ u : Ω) ∈ B := fun u => mem_unionBase φ u
  have ht'Fh : t' ∈ Fh := (isHenselizationIn_henselization W.valuation _).le ⟨t, rfl⟩
  have hBFh : B ≤ Fh := unionBase_le_henselization hφ
  have hNFh : N ≤ Fh := (isHenselizationIn_henselization _ _).le_of_isHenselianIn _ hFhhens
    (sup_le hBFh (adjoin_simple_le_iff.2 ht'Fh))
  have hK₀N : ∀ a ∈ K₀, algebraMap K Ω a ∈ N := by
    have : K₀ ≤ N.comap ι := by
      rw [hK₀, adjoin_le_iff]
      rintro _ (rfl | ⟨i, rfl⟩)
      · exact ht'N
      · show algebraMap K Ω (x i) ∈ N
        rw [← hφ.apply_eq i]
        exact hBN (hφB _)
    exact fun a ha => this ha
  -- The finiteness of `K` over `K₀`.
  have hfin : FiniteDimensional K₀ K := by
    obtain ⟨S, hS'⟩ := hS.data.isFunctionField
    have htop : adjoin K₀ (S : Set K) = ⊤ := by
      rw [eq_top_iff]
      intro a _
      have ha : a ∈ adjoin k (S : Set K) := hS' ▸ IntermediateField.mem_top
      exact (adjoin_le_iff.2 (subset_adjoin K₀ (S : Set K)) :
        adjoin k (S : Set K) ≤ (adjoin K₀ (S : Set K)).restrictScalars k) ha
    have : FiniteDimensional K₀ (adjoin K₀ (S : Set K)) :=
      finiteDimensional_adjoin fun a _ => (Algebra.IsSeparable.isSeparable K₀ a).isIntegral
    rw [htop] at this
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  -- A primitive element `α` of `K` over `K₀`.
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K₀ K
  set α' := algebraMap K Ω α with hα'
  let φ₀ : K₀ →+* N := ((algebraMap K Ω).comp (algebraMap K₀ K)).codRestrict N fun a =>
    hK₀N a a.2
  set P : N[X] := (minpoly K₀ α).map φ₀ with hP
  have hPsep : P.Separable := Polynomial.Separable.map (Algebra.IsSeparable.isSeparable K₀ α)
  have hP0 : P ≠ 0 := hPsep.ne_zero
  have hPα : aeval α' P = 0 := by
    have hcomp : (algebraMap N Ω).comp φ₀ = (algebraMap K Ω).comp (algebraMap K₀ K) := rfl
    rw [hP, aeval_def, eval₂_map, hcomp, hα', ← hom_eval₂, ← aeval_def, minpoly.aeval,
      map_zero]
  have hαalg : IsAlgebraic N α' := ⟨P, hP0, hPα⟩
  -- The field `K^h` lies in `N(α)`.
  have hFhα : Fh ≤ N ⊔ k⟮α'⟯ := by
    refine (isHenselizationIn_henselization W.valuation _).le_of_isHenselianIn _
      (isHenselianIn_sup_adjoin W.valuation hNhens hαalg) ?_
    intro z hz
    obtain ⟨a, rfl⟩ := AlgHom.mem_fieldRange.1 hz
    have htop : K₀ ⊔ k⟮α⟯ = ⊤ := by
      rw [← restrictScalars_adjoin_eq_sup, hα, restrictScalars_top]
    have hle : K₀ ⊔ k⟮α⟯ ≤ (N ⊔ k⟮α'⟯).comap ι := by
      refine sup_le (fun b hb => (le_sup_left : N ≤ N ⊔ k⟮α'⟯) (hK₀N b hb)) ?_
      rw [adjoin_simple_le_iff]
      exact (le_sup_right : k⟮α'⟯ ≤ N ⊔ k⟮α'⟯) (mem_adjoin_simple_self k α')
    exact hle (htop ▸ IntermediateField.mem_top : a ∈ K₀ ⊔ k⟮α⟯)
  -- The Galois closure `M` of `K^h` over `N`.
  set M : IntermediateField N Ω := adjoin N (P.rootSet Ω) with hM
  have : IsSplittingField N M P := adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : IsGalois N M := IsGalois.of_separable_splitting_field hPsep
  have : FiniteDimensional N M := IsSplittingField.finiteDimensional M P
  have hαM : α' ∈ M := subset_adjoin _ _ ((mem_rootSet).2 ⟨hP0, hPα⟩)
  have hFhM : Fh ≤ M.restrictScalars k :=
    hFhα.trans (sup_le (fun z hz => M.algebraMap_mem ⟨z, hz⟩) (adjoin_simple_le_iff.2 hαM))
  -- The ramification character.
  have : CharP N p := charP_of_injective_algebraMap (algebraMap k N).injective p
  have : HenselianLocalRing (W.comap (algebraMap N Ω)) := by
    have h := hNhens
    unfold IsHenselianIn at h
    rwa [ValuationSubring.valuationSubring_valuation] at h
  have hinv : ∀ (σ : M ≃ₐ[N] M) (z : M),
      W.valuation.comap (algebraMap M Ω) (σ z) = W.valuation.comap (algebraMap M Ω) z := by
    intro σ z
    simp only [Valuation.comap_apply]
    refine valuation_eq_of_isConjRoot_of_henselian W
      (IsIntegral.algebraMap (IsIntegral.of_finite N z)) ?_
    show minpoly N ((z : M) : Ω) = minpoly N ((σ z : M) : Ω)
    rw [← IntermediateField.minpoly_eq, ← IntermediateField.minpoly_eq]
    exact (minpoly.algEquiv_eq σ z).symm
  have hres : ∀ u : M, W.valuation.comap (algebraMap M Ω) u = 1 →
      ∃ c : N, W.valuation.comap (algebraMap M Ω) (u - algebraMap N M c) < 1 := by
    intro u hu
    obtain ⟨e, he⟩ := exists_valuation_sub_lt_one_of_isT2Setting hS (le_of_eq hu)
    refine ⟨algebraMap k N e, ?_⟩
    have h1 : algebraMap M Ω (u - algebraMap N M (algebraMap k N e)) =
        algebraMap M Ω u - algebraMap k Ω e := by
      rw [map_sub]
      rfl
    rw [Valuation.comap_apply, h1]
    exact he
  have hroots : ∀ n : ℕ, n.Coprime p → ∃ ζ : N, IsPrimitiveRoot ζ n := fun n hn =>
    exists_isPrimitiveRoot_of_isSepClosed p k hn
  set q := (ramificationCharacter (W.valuation.comap (algebraMap M Ω)) hinv hres).ker.index
    with hq
  have hqp : q.Coprime p := by
    have h := finrank_fixedField_ker_ramificationCharacter_coprime
      (W.valuation.comap (algebraMap M Ω)) hinv hres p
    rwa [finrank_fixedField_eq_index] at h
  have hq0 : 0 < q := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0, Nat.coprime_zero_left] at hqp
    exact hp.out.one_lt.ne' hqp
  -- The root monomials `ψ` of `G' = q⁻¹ G`.
  obtain ⟨ψ, hψ⟩ := exists_root_hom (Ω := Ω)
    (pow_left_strictMono (M := V.ValueGroupˣ) hq0.ne').injective φ
  have h1ψ : ∀ u, W.valuation (ψ u : Ω) = 1 → u = 1 := fun u hu =>
    eq_one_of_valuation_root_eq_one hS hφ hψ hu
  have hψE : ∀ E : IntermediateField k Ω, (∀ u, (φ u : Ω) ∈ E) → ∀ u, (ψ u : Ω) ^ q ∈ E := by
    intro E hE u
    rw [← Units.val_pow_eq_pow_val, hψ]
    exact hE u
  set Y := adjoin k (Set.range fun u => (ψ u : Ω)) with hY
  set B' := unionBase k W ψ with hB'
  set L0 := henselization W.valuation (B' ⊔ k⟮t'⟯) with hL0
  have hL0hens : IsHenselianIn W.valuation L0 :=
    (isHenselizationIn_henselization _ _).isHenselianIn
  have hFhY : IsHenselianIn W.valuation (Fh ⊔ Y) :=
    isHenselianIn_sup_range hFhhens hq0 (hψE Fh fun u => hφ.mem u)
  have hBY : IsHenselianIn W.valuation (B ⊔ Y) := isHenselianIn_sup_range hBhens hq0 (hψE B hφB)
  have hNY : IsHenselianIn W.valuation (N ⊔ Y) :=
    isHenselianIn_sup_range hNhens hq0 (hψE N fun u => hBN (hφB u))
  have hYB' : Y ≤ B' := (isHenselizationIn_henselization _ _).le
  have hB'L0 : B' ≤ L0 := le_sup_left.trans (isHenselizationIn_henselization _ _).le
  have ht'L0 : t' ∈ L0 := (isHenselizationIn_henselization W.valuation _).le
    ((le_sup_right : k⟮t'⟯ ≤ B' ⊔ k⟮t'⟯) (mem_adjoin_simple_self k t'))
  have hB'BY : B' ≤ B ⊔ Y :=
    (isHenselizationIn_henselization _ _).le_of_isHenselianIn _ hBY le_sup_right
  have hL0NY : L0 ≤ N ⊔ Y :=
    (isHenselizationIn_henselization _ _).le_of_isHenselianIn _ hNY
      (sup_le (hB'BY.trans (sup_le_sup_right hBN Y))
        (adjoin_simple_le_iff.2 ((le_sup_left : N ≤ N ⊔ Y) ht'N)))
  have hL0FhY : L0 ≤ Fh ⊔ Y := hL0NY.trans (sup_le_sup_right hNFh Y)
  have hBL0 : B ≤ L0 := by
    refine (isHenselizationIn_henselization _ _).le_of_isHenselianIn _ hL0hens ?_
    rw [adjoin_le_iff]
    rintro _ ⟨u, rfl⟩
    show ((φ u : Ωˣ) : Ω) ∈ L0
    rw [← hψ u, Units.val_pow_eq_pow_val]
    exact pow_mem (hB'L0 (hYB' (subset_adjoin k _ ⟨u, rfl⟩))) q
  have hNL0 : N ≤ L0 := (isHenselizationIn_henselization _ _).le_of_isHenselianIn _ hL0hens
    (sup_le hBL0 (adjoin_simple_le_iff.2 ht'L0))
  -- Each value of `K^h(ψ(G))` is the value of a root monomial.
  have hvalY : ∀ u ∈ Fh ⊔ Y, u ≠ 0 → ∃ c, W.valuation u = W.valuation (ψ c : Ω) := by
    intro u hu hu0
    obtain ⟨S, e, heE, h1S, hrep, rfl⟩ := exists_sum_of_mem_sup (fun u => hφ.mem u) hq0 hψ hu
    have hf : ∀ a ∈ S, e a ≠ 0 → ∃ w, W.valuation (e a) = W.valuation (φ w : Ω) :=
      fun a _ h => (exists_valuation_monomial_eq hS hφ (heE a) h).imp fun _ hw => hw.symm
    obtain ⟨a₀, ha₀, hv, -⟩ := exists_max h1ψ hψ hrep ⟨1, h1S⟩ hf
    have he0 : e a₀ ≠ 0 := by
      rintro h
      rw [h, zero_mul, map_zero, Valuation.zero_iff] at hv
      exact hu0 hv
    obtain ⟨w, hw⟩ := hf a₀ ha₀ he0
    refine ⟨w ^ q * a₀, ?_⟩
    rw [hv, map_mul, hw, ← map_mul, valuation_mul_eq hψ]
  have hvalB' : ∀ u ∈ Fh ⊔ Y, u ≠ 0 → ∃ b ∈ B', W.valuation u = W.valuation b := by
    intro u hu hu0
    obtain ⟨c, hc⟩ := hvalY u hu hu0
    exact ⟨ψ c, hYB' (subset_adjoin k _ ⟨c, rfl⟩), hc⟩
  have hresk : ∀ (E : IntermediateField k Ω) (u : Ω), W.valuation u = 1 →
      ∃ b ∈ E, W.valuation (u - b) < 1 := by
    intro E u hu
    obtain ⟨e, he⟩ := exists_valuation_sub_lt_one_of_isT2Setting hS (le_of_eq hu)
    exact ⟨algebraMap k Ω e, E.algebraMap_mem e, he⟩
  -- The distance of `t` to the union base of `G'`.
  obtain ⟨y, hy0, hy⟩ := hdist
  have hdist' : ∀ c ∈ B', W.valuation y ≤ W.valuation (t' - c) := by
    intro c hc
    obtain ⟨S, e, heB, h1S, hrep, rfl⟩ := exists_sum_of_mem_sup hφB hq0 hψ (hB'BY hc)
    set f : V.ValueGroupˣ → Ω := fun a => (if a = 1 then t' else 0) - e a with hf
    have hsum : t' - ∑ a ∈ S, e a * (ψ a : Ω) = ∑ a ∈ S, f a * (ψ a : Ω) := by
      simp only [hf, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        h1S, ↓reduceIte, map_one, Units.val_one, mul_one]
    have hfN : ∀ a, f a ∈ N := by
      intro a
      refine sub_mem ?_ (hBN (heB a))
      split_ifs
      · exact ht'N
      · exact zero_mem N
    have hf' : ∀ a ∈ S, f a ≠ 0 → ∃ w, W.valuation (f a) = W.valuation (φ w : Ω) :=
      fun a _ h => (exists_valuation_monomial_eq hS hφ (hNFh (hfN a)) h).imp fun _ hw => hw.symm
    obtain ⟨a₀, ha₀, hv, hmax⟩ := exists_max h1ψ hψ hrep ⟨1, h1S⟩ hf'
    have h1 : f 1 * (ψ 1 : Ω) = t' - e 1 := by
      simp only [hf, ↓reduceIte, map_one, Units.val_one, mul_one]
    calc W.valuation y ≤ W.valuation (t' - e 1) := hy _ (heB 1)
      _ = W.valuation (f 1 * (ψ 1 : Ω)) := by rw [h1]
      _ ≤ W.valuation (f a₀ * (ψ a₀ : Ω)) := hmax 1 h1S
      _ = W.valuation (t' - ∑ a ∈ S, e a * (ψ a : Ω)) := by rw [hsum, hv]
  -- The field `L₀ = B'(t)^h` is immediate over `B'`.
  have hvalL0 : ∀ u ∈ L0, u ≠ 0 → ∃ b ∈ B', W.valuation u = W.valuation b :=
    fun u hu hu0 => hvalB' u (hL0FhY hu) hu0
  have hresL0 : ∀ u ∈ L0, W.valuation u = 1 → ∃ b ∈ B', W.valuation (u - b) < 1 :=
    fun u _ hu => hresk B' u hu
  -- The coordinate.
  have hcoord : IsCoordinateOver W B' L0 t' := by
    refine ⟨?_, rfl, hvalL0, hresL0, ⟨y, hy0, hdist'⟩⟩
    intro halg
    have hmaxl := rootBaseMaximal_holds p r k K Ω V W hp.out hS g x φ q ψ hd hφ hq0 hqp hψ
    obtain ⟨b, hb⟩ := exists_bestApprox_of_isAlgebraicallyMaximalIn W.valuation hmaxl halg
    have hbB' : (b : Ω) ∈ B' := b.2
    have hu : t' - b ∈ L0 := sub_mem ht'L0 (hB'L0 hbB')
    have hy0' : W.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy0
    have hu0 : t' - b ≠ 0 := by
      intro h
      have h' := hdist' b hbB'
      rw [h, map_zero] at h'
      exact hy0' (le_antisymm h' zero_le)
    obtain ⟨b', hb'B, hlt⟩ := T1Perturbation.exists_sub_lt_of_immediate hB'L0 hvalL0 hresL0 hu hu0
    have h2 := hb ⟨b + b', add_mem hbB' hb'B⟩
    have h3 : t' - algebraMap B' Ω ⟨b + b', add_mem hbB' hb'B⟩ = t' - b - b' := by
      show t' - (b + b') = _
      ring
    rw [h3] at h2
    exact absurd (lt_of_lt_of_le hlt h2) (lt_irrefl _)
  -- The tame part is absorbed by `L₀`.
  set N' : IntermediateField N Ω := extendScalars hNL0 with hN'
  have : HenselianLocalRing (W.valuation.comap (algebraMap N' Ω)).valuationSubring := hL0hens
  have : IsSepClosed (IsLocalRing.ResidueField
      (W.valuation.comap (algebraMap N' Ω)).valuationSubring) := by
    let ιN : k →+* N' := (algebraMap k Ω).codRestrict N' fun e => L0.algebraMap_mem e
    have : IsAlgClosed (IsLocalRing.ResidueField
        (W.valuation.comap (algebraMap N' Ω)).valuationSubring) := by
      refine Charts.isAlgClosed_residueField_of_representatives _ ιN (fun e => ?_) fun u hu => ?_
      · rcases eq_or_ne e 0 with rfl | he
        · rw [map_zero, map_zero]
          exact zero_le_one
        · exact le_of_eq (valuation_algebraMap_eq_one_of_isT2Setting hS he)
      · obtain ⟨e, he⟩ := exists_valuation_sub_lt_one_of_isT2Setting hS hu
        exact ⟨e, he⟩
    infer_instance
  have hdiv : ∀ b : N, b ≠ 0 →
      ∃ y' ∈ N', W.valuation y' ^ q = W.valuation (algebraMap N Ω b) := by
    intro b hb
    have hbΩ : (b : Ω) ≠ 0 := fun h => hb (Subtype.ext h)
    obtain ⟨u, hu⟩ := exists_valuation_monomial_eq hS hφ (hNFh b.2) hbΩ
    refine ⟨ψ u, hB'L0 (hYB' (subset_adjoin k _ ⟨u, rfl⟩)), ?_⟩
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hψ]
    exact hu
  have htame : TamePartAbsorbed p M N' :=
    tamePartAbsorbed_of_henselian p M N' W.valuation hinv hres hroots dvd_rfl hqp hdiv
  -- The base change to `L₀` and the tower.
  obtain ⟨hGal, hfin', hpg⟩ := isGalois_isPGroup_sup p M N' htame
  set C := M ⊔ N' with hC
  set N₁ := restrict (le_sup_right : N' ≤ C) with hN₁
  have hC1 : M.restrictScalars k ≤ C.restrictScalars k := fun z hz => (le_sup_left : M ≤ C) hz
  have hC2 : L0 ≤ C.restrictScalars k := fun z hz => (le_sup_right : N' ≤ C) hz
  have hFYC : Fh ⊔ Y ≤ C.restrictScalars k :=
    sup_le (hFhM.trans hC1) ((hYB'.trans hB'L0).trans hC2)
  set F₀ : IntermediateField N Ω := extendScalars (hNFh.trans le_sup_left : N ≤ Fh ⊔ Y)
    with hF₀
  have hF₀C : F₀ ≤ C := fun z hz => hFYC hz
  have hN₁F₁ : N₁ ≤ restrict hF₀C := by
    intro c hc
    rw [mem_restrict] at hc ⊢
    exact hL0FhY hc
  have : CharP N₁ p := charP_of_injective_algebraMap (algebraMap N N₁).injective p
  obtain ⟨n, E, θ, hE0, hEn, hstep⟩ :=
    exists_artinSchreier_tower_le_of_isPGroup p hpg (extendScalars hN₁F₁)
  have hL0eq : T1ChainTower.toField (E 0) = L0 := by
    rw [hE0, toField_bot, lift_restrict]
    rfl
  have hLn : T1ChainTower.toField (E n) = Fh ⊔ Y := by
    rw [hEn]
    ext z
    rw [mem_toField]
    constructor
    · rintro ⟨hz, hzF⟩
      exact (mem_restrict hF₀C ⟨z, hz⟩).1 hzF
    · intro hz
      exact ⟨hFYC hz, (mem_restrict hF₀C ⟨z, hFYC hz⟩).2 hz⟩
  have hL0le : ∀ i, L0 ≤ T1ChainTower.toField (E i) := fun i => by
    rw [← hL0eq, hE0]
    exact toField_mono bot_le
  have hEle : ∀ i j, i ≤ j → j ≤ n → E i ≤ E j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih =>
      intro hj
      rw [(hstep j (by omega)).1]
      exact (ih (by omega)).trans le_sup_left
  refine ⟨q, ψ, n, fun i => ((θ i : C) : Ω), fun i => T1ChainTower.toField (E i), hq0, hqp, hψ,
    ?_, ?_, ?_⟩
  · show IsCoordinateOver W B' (T1ChainTower.toField (E 0)) t'
    rw [hL0eq]
    exact hcoord
  · intro i hi
    obtain ⟨h1, h2, h3, -⟩ := hstep i hi
    have hsup : T1ChainTower.toField (E (i + 1)) =
        T1ChainTower.toField (E i) ⊔ k⟮((θ i : C) : Ω)⟯ := by
      rw [h1, toField_sup_adjoin]
    have hle : T1ChainTower.toField (E i) ⊔ k⟮((θ i : C) : Ω)⟯ ≤ Fh ⊔ Y := by
      rw [← hsup, ← hLn]
      exact toField_mono (hEle _ _ (by omega) le_rfl)
    refine ⟨⟨?_, fun h => h2 ((coe_mem_toField _).1 h), ?_, ?_⟩, hsup⟩
    · have h := (coe_mem_toField (E := E i) (θ i ^ p - θ i)).2 h3
      push_cast at h
      exact h
    · intro u hu hu0
      obtain ⟨b, hb, hub⟩ := hvalB' u (hle hu) hu0
      exact ⟨b, hL0le i (hB'L0 hb), hub⟩
    · intro u _ hu
      exact hresk _ u hu
  · show T1ChainTower.toField (E n) = _
    exact hLn

end Chain

end T2ChainExists

end Singularity
