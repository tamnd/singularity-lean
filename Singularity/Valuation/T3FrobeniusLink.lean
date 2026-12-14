/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3SeparableTower
import Singularity.Valuation.T1Henselization
import Singularity.Valuation.T1KummerArtinSchreier

/-!
# The Frobenius map and one link of the tower

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B8 of the proof tree. It proves parts 2 and 4 of Lemma 7.4.12 (Lemma 6.9.1) of Volume 9 of the handbook, the claims of part 1 on the Frobenius images of `k(S)` and of `F_n`, and Proposition 7.4.22 (Proposition 6.9.12), parts 1 to 3.

Let `Ω` be an algebraically closed field of characteristic `p` with a valuation ring `W`, and let `k ⊆ Ω` be a perfect field. Let `φ_n(u) = u ^ p ^ n` be the Frobenius map of `Ω`. In the handbook `Ω` is the completion of an algebraic closure of `F`. Here `Ω` is any algebraically closed field, and the henselization `h_Ω(E)` is `Singularity.henselization W.valuation E`.

## Main definitions

* `Singularity.T3FrobeniusLink.HRWith k W L y t`: HR(`L`) holds with `(y, t)` for a subfield `L` of `Ω`. The field `L` contains `y` and `t`, the `y_i` are not `0`, their values are linearly independent over `ℚ`, and `L ⊆ h_Ω(k(y, t))`. This is the form of HR in Lemma 7.4.12, part 3.

## Main results

* `Singularity.T3FrobeniusLink.mem_henselization_iff_of_ringEquiv` and `Singularity.T3FrobeniusLink.isHenselianIn_iff_of_ringEquiv`: a ring automorphism `ψ` of `Ω` that keeps `W` carries henselian fields to henselian fields and `h_Ω(E)` onto `h_Ω(ψ(E))`.
* `Singularity.T3FrobeniusLink.mem_adjoin_iff_pow_mem`: for perfect `k`, the map `φ_n` carries `k(S)` onto `k(S ^ {p ^ n})` (Lemma 7.4.12, part 1, the key step).
* `Singularity.T3FrobeniusLink.isHenselianIn_iff_pow` and `Singularity.T3FrobeniusLink.mem_henselization_iff_pow`: Lemma 7.4.12, part 2. A field `A` is henselian if and only if `φ_n(A)` is henselian, and `φ_n(h_Ω(E)) = h_Ω(φ_n(E))`.
* `Singularity.T3FrobeniusLink.hrWith_frobenius_iff`: Lemma 7.4.12, part 4. HR(`L`) holds with `(y, t)` if and only if HR(`φ_n(L)`) holds with `(φ_n(y), φ_n(t))`.
* `Singularity.T3FrobeniusLink.map_closure_eq_towerField` and `Singularity.T3FrobeniusLink.hrWith_closure_iff_towerField`: `φ_n(F_n) = E_n` (Lemma 7.4.12, part 1), so HR(`F_n`) holds if and only if HR(`E_n`) holds (Lemma 7.4.12, part 4).
* `Singularity.T3FrobeniusLink.hrWith_link`: Proposition 7.4.22, part 1. Let `F | k(x)` be separable, let `σ ∈ E_{j-1}` and `b = σ ^ p`, and let HR(`E_j`) hold with `(y, b)`. Then `σ ∉ E_j`, `E_{j-1} = E_j(σ)` and HR(`E_{j-1}`) holds with `(y, σ)`.
* `Singularity.T3FrobeniusLink.hrWith_of_hrWith_towerField`: Proposition 7.4.22, part 2. If HR(`E_n`) holds with `(y, c ^ p ^ n)`, then HR(`F`) holds with `(y, c)`.
* `Singularity.T3FrobeniusLink.isSeparatingWith_of_hrWith`, `Singularity.T3FrobeniusLink.isPBasis_of_hrWith` and `Singularity.T3FrobeniusLink.hrWith_towerField_of_hrWith`: Proposition 7.4.22, part 3. If `trdeg_k F = m + 1` and HR(`F`) holds with `(y, t)`, then `F | k(y)` is separable with `t`, `(y, t)` is a `p`-basis of `F`, and HR(`F^{p^n}(y)`) holds with `(y, t ^ p ^ n)` for each `n ≥ 0`.

## The proof

Let `ψ` be a ring automorphism of `Ω` that keeps `W`, and let `ψ` map `E` onto `E'`. The preimage of `h_Ω(E')` under `ψ` is a subfield that contains `E`. It is henselian, because `ψ` is a ring isomorphism from it onto `h_Ω(E')` that keeps the valuation rings (`Singularity.henselianLocalRing_comap_left_of_comap_eq`). By the universal property of the henselization it contains `h_Ω(E)`. So `ψ(h_Ω(E)) ⊆ h_Ω(E')`, and `ψ⁻¹` gives the other inclusion. The Frobenius map `φ_n` keeps `W`, since `w(u ^ p ^ n) ≤ 1` if and only if `w(u) ≤ 1`. This replaces the argument of the handbook with the uniqueness of the extension of the valuation. For perfect `k` the map `φ_n` carries `k` onto `k`, so it carries `k(S)` onto `k(S ^ {p ^ n})`. This gives Lemma 7.4.12, parts 2 and 4.

For Proposition 7.4.22, part 1, put `A = k(y, b)`. Each element of `E_j` lies in `h_Ω(A)`, so it is separable over `A`. The `p ^ j`-th powers of the elements of `F` lie in `E_j`, so `F` is algebraic over `A`. The transcendence degree of `F` is `m + 1`, so `(y, b)` is algebraically independent. If `σ ∈ E_j`, then `σ` is separable over `A` and `σ ^ p = b ∈ A`, so `A(σ) = A(σ ^ p) = A` and `σ ∈ A`. Then `b` is a `p`-th power in `A`. This is false, because `(y, b)` is a `p`-basis of `A` and `b ∉ A^p(y)` (Lemma 7.4.21 for the field `A`, `Singularity.T3SeparableTower.IsSeparatingWith.towerField_link`). So `σ ∉ E_j`, and `E_j(σ) = E_{j-1}` because `[E_{j-1} : E_j] = p` is prime. Last, `h_Ω(k(y, σ))` contains `b = σ ^ p`, so it contains `h_Ω(A)` and `E_j`, and with `σ` it contains `E_{j-1}`. Part 2 is induction on `n` with part 1. Part 3 uses the same separability argument for `F` itself, and the Frobenius map for the last claim.

## The scope

* In the handbook the fields `L` of HR are in the Setting, and HR(`L`) is the existence of a rational henselian subfield `k(y, t)` with `L ⊆ h_Ω(k(y, t))`. Lemma 7.4.12, part 3, says that this is `HRWith`. Here `HRWith` is the definition, so part 3 has no separate proof. The Setting conditions on `L` (such as the transcendence degree and the residue field) are not part of `HRWith`.
* The first claim of Lemma 7.4.12, part 2, `h_H(E) = h_Ω(E)` for a henselian field `H`, is not needed here: all henselizations in this file are taken in `Ω`.
* The claims of Lemma 7.4.12, part 1, on the completions `\hat K_n` and `\hat F_n`, on `d(F_n)` and on the Setting are not proved here. They need the completions of Section 7.4.
* In Proposition 7.4.22, part 3, the claim that `F^{p^n}(y)` is in the Setting is not proved here.
* Propositions 7.4.15, 7.4.18 and 7.4.25, Theorem 7.4.19 and Corollary 7.4.20 are not proved here. They need the theorem of Temkin with the facts (A1) to (A6) on analytic curves, the theorem of Knaf and Kuhlmann, Theorems 7.2.15 and 7.3.12, the perturbation theorem 3.52.6 and the completions. The library has no analytic curves.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.4: Lemma 7.4.12 (Lemma 6.9.1), parts 1, 2 and 4, Lemma 7.4.21 (Lemma 6.9.11) and Proposition 7.4.22 (Proposition 6.9.12).
* The handbook, Volume 9, Section 6.9: Lemma 6.9.1 and Proposition 6.9.12.
* The handbook, Volume 9, Section 3.52: Lemma 3.52.1, part 1 (the universal property of the henselization).
-/

open IntermediateField

namespace Singularity

namespace T3FrobeniusLink

open T1DescentAssembly T3InseparableBase T3SeparableTower

/-! ### Transport by a ring automorphism that keeps the valuation -/

section Transport

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] (W : ValuationSubring Ω)

/-- The preimage of an intermediate field `H` under a ring automorphism `ψ` of `Ω`, as an intermediate field. Here `ψ` maps the image of `k` into `H`. -/
def comapField (ψ : Ω ≃+* Ω) (H : IntermediateField k Ω)
    (hk : ∀ c : k, ψ (algebraMap k Ω c) ∈ H) : IntermediateField k Ω :=
  (H.toSubfield.comap (ψ : Ω →+* Ω)).toIntermediateField hk

theorem mem_comapField {ψ : Ω ≃+* Ω} {H : IntermediateField k Ω}
    {hk : ∀ c : k, ψ (algebraMap k Ω c) ∈ H} {u : Ω} : u ∈ comapField ψ H hk ↔ ψ u ∈ H :=
  Iff.rfl

variable {W}

/-- Let `ψ` keep `W`. If `H` is henselian, then the preimage of `H` under `ψ` is henselian. -/
theorem isHenselianIn_comapField {ψ : Ω ≃+* Ω} (hψ : ∀ u, ψ u ∈ W ↔ u ∈ W)
    {H : IntermediateField k Ω} (hk : ∀ c : k, ψ (algebraMap k Ω c) ∈ H)
    (hH : IsHenselianIn W.valuation H) : IsHenselianIn W.valuation (comapField ψ H hk) := by
  have : HenselianLocalRing (W.valuation.valuationSubring.comap (algebraMap H Ω)) := hH
  have hψ' : W.valuation.valuationSubring.comap (ψ : Ω →+* Ω) = W.valuation.valuationSubring := by
    rw [ValuationSubring.valuationSubring_valuation]
    ext u
    exact hψ u
  let e : comapField ψ H hk ≃+* H :=
    { toFun := fun a => ⟨ψ a, a.2⟩
      invFun := fun b => ⟨ψ.symm b, by
        show ψ (ψ.symm b) ∈ H
        rw [ψ.apply_symm_apply]
        exact b.2⟩
      left_inv := fun a => Subtype.ext (ψ.symm_apply_apply a.1)
      right_inv := fun b => Subtype.ext (ψ.apply_symm_apply b.1)
      map_mul' := fun a b => Subtype.ext (map_mul ψ a.1 b.1)
      map_add' := fun a b => Subtype.ext (map_add ψ a.1 b.1) }
  exact henselianLocalRing_comap_left_of_comap_eq _ hψ' (algebraMap _ Ω) (algebraMap H Ω) e
    fun _ => rfl

/-- **Henselian fields under an automorphism.** Let `ψ` keep `W`, and let `ψ` map `E` onto `E'`. If `E'` is henselian, then `E` is henselian. -/
theorem isHenselianIn_of_ringEquiv {ψ : Ω ≃+* Ω} (hψ : ∀ u, ψ u ∈ W ↔ u ∈ W)
    {E E' : IntermediateField k Ω} (hE : ∀ u, u ∈ E ↔ ψ u ∈ E')
    (h : IsHenselianIn W.valuation E') : IsHenselianIn W.valuation E := by
  have hk : ∀ c : k, ψ (algebraMap k Ω c) ∈ E' := fun c => (hE _).1 (E.algebraMap_mem c)
  have hEq : E = comapField ψ E' hk := by
    ext u
    exact hE u
  rw [hEq]
  exact isHenselianIn_comapField hψ hk h

theorem symm_mem_iff {ψ : Ω ≃+* Ω} (hψ : ∀ u, ψ u ∈ W ↔ u ∈ W) (u : Ω) :
    ψ.symm u ∈ W ↔ u ∈ W := by
  rw [← hψ, ψ.apply_symm_apply]

theorem symm_mem_iff' {ψ : Ω ≃+* Ω} {E E' : IntermediateField k Ω}
    (hE : ∀ u, u ∈ E ↔ ψ u ∈ E') (u : Ω) : u ∈ E' ↔ ψ.symm u ∈ E := by
  rw [hE, ψ.apply_symm_apply]

/-- **Henselian fields under an automorphism, both ways.** Let `ψ` keep `W`, and let `ψ` map `E` onto `E'`. Then `E` is henselian if and only if `E'` is henselian. -/
theorem isHenselianIn_iff_of_ringEquiv {ψ : Ω ≃+* Ω} (hψ : ∀ u, ψ u ∈ W ↔ u ∈ W)
    {E E' : IntermediateField k Ω} (hE : ∀ u, u ∈ E ↔ ψ u ∈ E') :
    IsHenselianIn W.valuation E ↔ IsHenselianIn W.valuation E' :=
  ⟨isHenselianIn_of_ringEquiv (symm_mem_iff hψ) (symm_mem_iff' hE),
    isHenselianIn_of_ringEquiv hψ hE⟩

variable [IsAlgClosed Ω]

/-- **The henselization under an automorphism.** Let `ψ` keep `W`, and let `ψ` map `E` into `E'`. Then `ψ` maps `E^h` into `E'^h`. -/
theorem apply_mem_henselization {ψ : Ω ≃+* Ω} (hψ : ∀ u, ψ u ∈ W ↔ u ∈ W)
    {E E' : IntermediateField k Ω} (hE : ∀ u ∈ E, ψ u ∈ E') {z : Ω}
    (hz : z ∈ henselization W.valuation E) : ψ z ∈ henselization W.valuation E' := by
  have h' := isHenselizationIn_henselization W.valuation E'
  have hk : ∀ c : k, ψ (algebraMap k Ω c) ∈ henselization W.valuation E' :=
    fun c => h'.le (hE _ (E.algebraMap_mem c))
  have hle : henselization W.valuation E ≤ comapField ψ _ hk :=
    (isHenselizationIn_henselization W.valuation E).le_of_isHenselianIn _
      (isHenselianIn_comapField hψ hk h'.isHenselianIn) fun u hu => h'.le (hE u hu)
  exact hle hz

/-- **`ψ(E^h) = ψ(E)^h`.** Let `ψ` keep `W`, and let `ψ` map `E` onto `E'`. Then `z ∈ E^h` if and only if `ψ z ∈ E'^h`. -/
theorem mem_henselization_iff_of_ringEquiv {ψ : Ω ≃+* Ω} (hψ : ∀ u, ψ u ∈ W ↔ u ∈ W)
    {E E' : IntermediateField k Ω} (hE : ∀ u, u ∈ E ↔ ψ u ∈ E') {z : Ω} :
    z ∈ henselization W.valuation E ↔ ψ z ∈ henselization W.valuation E' := by
  refine ⟨apply_mem_henselization hψ fun u hu => (hE u).1 hu, fun hz => ?_⟩
  have := apply_mem_henselization (symm_mem_iff hψ) (fun u hu => (symm_mem_iff' hE u).1 hu) hz
  rwa [ψ.symm_apply_apply] at this

end Transport

/-! ### The Frobenius map -/

section Frobenius

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}
  {p : ℕ} [hp : Fact p.Prime] [CharP Ω p] [CharP k p] [PerfectRing k p]

omit [CharP Ω p] [CharP k p] [PerfectRing k p] in
/-- The Frobenius map `u ↦ u ^ p ^ n` keeps the valuation ring: `u ^ p ^ n ∈ W` if and only if `u ∈ W`. -/
theorem pow_mem_iff (n : ℕ) (u : Ω) : u ^ p ^ n ∈ W ↔ u ∈ W := by
  rw [← ValuationSubring.valuation_le_one_iff, ← ValuationSubring.valuation_le_one_iff, map_pow,
    pow_le_one_iff (pow_ne_zero n hp.out.ne_zero)]

omit [CharP Ω p] [CharP k p] [PerfectRing k p] in
/-- The Frobenius map keeps the elements of value `1`. -/
theorem valuation_pow_eq_one_iff (n : ℕ) (u : Ω) :
    W.valuation (u ^ p ^ n) = 1 ↔ W.valuation u = 1 := by
  rw [map_pow, pow_eq_one_iff_of_nonneg zero_le (pow_ne_zero n hp.out.ne_zero)]

variable [IsAlgClosed Ω]

omit [CharP k p] [PerfectRing k p] in
theorem frobeniusEquiv_apply (n : ℕ) (u : Ω) : iterateFrobeniusEquiv Ω p n u = u ^ p ^ n := by
  rw [coe_iterateFrobeniusEquiv, iterateFrobenius_def]

/-- **The Frobenius map on `k(S)`** (Volume 9, Lemma 7.4.12, part 1, of the handbook, the key step). Let `k` be perfect. Then `u ∈ k(S)` if and only if `u ^ p ^ n ∈ k(S ^ {p ^ n})`. So the map `u ↦ u ^ p ^ n` carries `k(S)` onto `k(S ^ {p ^ n})`. -/
theorem mem_adjoin_iff_pow_mem (n : ℕ) (S : Set Ω) (u : Ω) :
    u ∈ adjoin k S ↔ u ^ p ^ n ∈ adjoin k ((· ^ p ^ n) '' S) := by
  set ψ := iterateFrobeniusEquiv Ω p n
  have hψ : ∀ v, ψ v = v ^ p ^ n := frobeniusEquiv_apply n
  have hk : ∀ c : k, ψ (algebraMap k Ω c) ∈ adjoin k ((· ^ p ^ n) '' S) := fun c => by
    rw [hψ, ← map_pow]
    exact IntermediateField.algebraMap_mem _ _
  have hk' : ∀ c : k, ψ.symm (algebraMap k Ω c) ∈ adjoin k S := fun c => by
    obtain ⟨d, rfl⟩ := (bijective_iterateFrobenius k p n).2 c
    have : ψ.symm (algebraMap k Ω (iterateFrobenius k p n d)) = algebraMap k Ω d := by
      rw [ψ.symm_apply_eq, hψ, iterateFrobenius_def, map_pow]
    rw [this]
    exact IntermediateField.algebraMap_mem _ _
  constructor
  · intro hu
    have hle : adjoin k S ≤ comapField ψ _ hk := by
      refine adjoin_le_iff.2 fun v hv => ?_
      rw [SetLike.mem_coe, mem_comapField, hψ]
      exact subset_adjoin k _ ⟨v, hv, rfl⟩
    have := hle hu
    rwa [mem_comapField, hψ] at this
  · intro hu
    have hle : adjoin k ((· ^ p ^ n) '' S) ≤ comapField ψ.symm _ hk' := by
      refine adjoin_le_iff.2 ?_
      rintro _ ⟨v, hv, rfl⟩
      show ψ.symm (v ^ p ^ n) ∈ adjoin k S
      rw [← hψ, ψ.symm_apply_apply]
      exact subset_adjoin k _ hv
    have := hle hu
    rwa [mem_comapField, ← hψ, ψ.symm_apply_apply] at this

omit [CharP k p] [PerfectRing k p] in
/-- **Henselian fields under the Frobenius map** (Volume 9, Lemma 7.4.12, part 2, of the handbook, the second claim). Let `u ↦ u ^ p ^ n` map `A` onto `A'`. Then `A` is henselian if and only if `A'` is henselian. -/
theorem isHenselianIn_iff_pow (n : ℕ) {A A' : IntermediateField k Ω}
    (hA : ∀ u, u ∈ A ↔ u ^ p ^ n ∈ A') :
    IsHenselianIn W.valuation A ↔ IsHenselianIn W.valuation A' :=
  isHenselianIn_iff_of_ringEquiv (ψ := iterateFrobeniusEquiv Ω p n)
    (fun u => by rw [frobeniusEquiv_apply, pow_mem_iff]) fun u => by rw [frobeniusEquiv_apply, hA]

omit [CharP k p] [PerfectRing k p] in
/-- **`φ_n(h(E)) = h(φ_n(E))`** (Volume 9, Lemma 7.4.12, part 2, of the handbook, the third claim). Let `φ_n(u) = u ^ p ^ n` map `E` onto `E'`. Then `z ∈ E^h` if and only if `z ^ p ^ n ∈ E'^h`. -/
theorem mem_henselization_iff_pow (n : ℕ) {E E' : IntermediateField k Ω}
    (hE : ∀ u, u ∈ E ↔ u ^ p ^ n ∈ E') {z : Ω} :
    z ∈ henselization W.valuation E ↔ z ^ p ^ n ∈ henselization W.valuation E' := by
  rw [← frobeniusEquiv_apply n z]
  exact mem_henselization_iff_of_ringEquiv (fun u => by rw [frobeniusEquiv_apply, pow_mem_iff])
    fun u => by rw [frobeniusEquiv_apply, hE]

/-- **`φ_n(k(S)^h) = k(S^{p^n})^h`** (Volume 9, Lemma 7.4.12, part 2, of the handbook, for `E = k(S)`). Let `k` be perfect. Then `z ∈ k(S)^h` if and only if `z ^ p ^ n ∈ k(S ^ {p ^ n})^h`. -/
theorem mem_henselization_adjoin_iff_pow (n : ℕ) (S : Set Ω) {z : Ω} :
    z ∈ henselization W.valuation (adjoin k S) ↔
      z ^ p ^ n ∈ henselization W.valuation (adjoin k ((· ^ p ^ n) '' S)) :=
  mem_henselization_iff_pow n (mem_adjoin_iff_pow_mem n S)

end Frobenius


/-! ### The condition HR with a given pair -/

section HR

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {m : ℕ}

variable (k) in
/-- **HR(`L`) with `(y, t)`** (Volume 9, Section 7.4 of the handbook, in the form of Lemma 7.4.12, part 3, which is Lemma 6.9.1, part 3). The field `L ⊆ Ω` contains `y_1, ..., y_m` and `t`, the `y_i` are not `0`, the values of the `y_i` are linearly independent over `ℚ`, and `L ⊆ h_Ω(k(y, t))`. -/
structure HRWith (W : ValuationSubring Ω) (L : Subfield Ω) (y : Fin m → Ω) (t : Ω) : Prop where
  /-- The family `y` lies in `L`. -/
  mem_y : ∀ i, y i ∈ L
  /-- The element `t` lies in `L`. -/
  mem_t : t ∈ L
  /-- The elements `y_i` are not `0`. -/
  ne_zero : ∀ i, y i ≠ 0
  /-- The values of the `y_i` are linearly independent over `ℚ`. -/
  hasFreeValues : HasFreeValues W y
  /-- The field `L` lies in the henselization of `k(y, t)`. -/
  le_henselization : ∀ a ∈ L, a ∈ henselization W.valuation (adjoin k (insert t (Set.range y)))

variable {W : ValuationSubring Ω} {p : ℕ} [hp : Fact p.Prime] [CharP Ω p] [CharP k p]
  [PerfectRing k p] [IsAlgClosed Ω]

omit [CharP k p] [PerfectRing k p] [IsAlgClosed Ω] in
theorem pow_mem_map_iff (n : ℕ) {L : Subfield Ω} {u : Ω} :
    u ^ p ^ n ∈ L.map (iterateFrobenius Ω p n) ↔ u ∈ L := by
  refine ⟨fun h => ?_, fun h => ⟨u, h, by rw [iterateFrobenius_def]⟩⟩
  obtain ⟨v, hv, hvu⟩ := Subfield.mem_map.1 h
  have hvu' : v = u := (iterateFrobenius Ω p n).injective (by rw [hvu, iterateFrobenius_def])
  rwa [← hvu']

omit [CharP k p] [PerfectRing k p] [IsAlgClosed Ω] in
theorem hasFreeValues_pow_iff (n : ℕ) {y : Fin m → Ω} :
    HasFreeValues W (fun i => y i ^ p ^ n) ↔ HasFreeValues W y := by
  have h : ∀ a, laurentMonomial (fun i => y i ^ p ^ n) a = laurentMonomial y a ^ p ^ n := by
    intro a
    have := map_laurentMonomial (iterateFrobenius Ω p n) y a
    simp only [iterateFrobenius_def] at this
    exact this.symm
  simp only [HasFreeValues, h, valuation_pow_eq_one_iff]

/-- **HR under the Frobenius map** (Volume 9, Lemma 7.4.12, part 4, of the handbook, which is Lemma 6.9.1, part 4). HR(`L`) holds with `(y, t)` if and only if HR(`φ_n(L)`) holds with `(φ_n(y), φ_n(t))`, where `φ_n(u) = u ^ p ^ n`. -/
theorem hrWith_frobenius_iff (n : ℕ) {L : Subfield Ω} {y : Fin m → Ω} {t : Ω} :
    HRWith k W L y t ↔
      HRWith k W (L.map (iterateFrobenius Ω p n)) (fun i => y i ^ p ^ n) (t ^ p ^ n) := by
  have hS : (· ^ p ^ n) '' insert t (Set.range y) =
      insert (t ^ p ^ n) (Set.range fun i => y i ^ p ^ n) := by
    rw [Set.image_insert_eq, ← Set.range_comp]
    rfl
  have hh : ∀ z, z ∈ henselization W.valuation (adjoin k (insert t (Set.range y))) ↔
      z ^ p ^ n ∈ henselization W.valuation
        (adjoin k (insert (t ^ p ^ n) (Set.range fun i => y i ^ p ^ n))) := fun z => by
    rw [← hS]
    exact mem_henselization_adjoin_iff_pow n _
  constructor
  · intro h
    refine ⟨fun i => (pow_mem_map_iff n).2 (h.mem_y i), (pow_mem_map_iff n).2 h.mem_t,
      fun i => pow_ne_zero _ (h.ne_zero i), (hasFreeValues_pow_iff n).2 h.hasFreeValues, ?_⟩
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Subfield.mem_map.1 ha
    rw [iterateFrobenius_def, ← hh]
    exact h.le_henselization b hb
  · intro h
    refine ⟨fun i => (pow_mem_map_iff n).1 (h.mem_y i), (pow_mem_map_iff n).1 h.mem_t,
      fun i => fun h0 => h.ne_zero i (by rw [h0, zero_pow (pow_ne_zero n hp.out.ne_zero)]),
      (hasFreeValues_pow_iff n).1 h.hasFreeValues, ?_⟩
    intro a ha
    rw [hh]
    exact h.le_henselization _ ((pow_mem_map_iff n).2 ha)

/-- **HR under the Frobenius map, without the pair** (Volume 9, Lemma 7.4.12, part 4, of the handbook). HR(`L`) holds for some pair if and only if HR(`φ_n(L)`) holds for some pair. -/
theorem exists_hrWith_frobenius_iff (n : ℕ) {L : Subfield Ω} :
    (∃ (y : Fin m → Ω) (t : Ω), HRWith k W L y t) ↔
      ∃ (y : Fin m → Ω) (t : Ω), HRWith k W (L.map (iterateFrobenius Ω p n)) y t := by
  constructor
  · rintro ⟨y, t, h⟩
    exact ⟨_, _, (hrWith_frobenius_iff n).1 h⟩
  · rintro ⟨y, t, h⟩
    obtain ⟨t', -, rfl⟩ := Subfield.mem_map.1 h.mem_t
    choose y' hy'm hy' using fun i => Subfield.mem_map.1 (h.mem_y i)
    have hy : y = fun i => y' i ^ p ^ n := funext fun i => by rw [← hy' i, iterateFrobenius_def]
    rw [hy, iterateFrobenius_def] at h
    exact ⟨y', t', (hrWith_frobenius_iff n).2 h⟩

end HR

/-! ### The fields `F_n` and `E_n` -/

section Tower

variable {k F Ω : Type*} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {W : ValuationSubring Ω} {p : ℕ} [hp : Fact p.Prime] [CharP F p]
  [CharP Ω p] [CharP k p] [PerfectRing k p] [IsAlgClosed Ω] {m : ℕ}

omit [IsScalarTower k F Ω] [CharP k p] [PerfectRing k p] [IsAlgClosed Ω] in
/-- **`φ_n(F_n) = E_n`** (Volume 9, Lemma 7.4.12, part 1, of the handbook, the second claim). Let `u_i ^ p ^ n = x_i` in `Ω`, and let `F_n = F(u)`. Then the map `φ_n(a) = a ^ p ^ n` carries `F_n` onto `E_n = F^{p^n}(x)`. -/
theorem map_closure_eq_towerField (n : ℕ) {x : Fin m → F} {u : Fin m → Ω}
    (hu : ∀ i, u i ^ p ^ n = algebraMap F Ω (x i)) :
    (Subfield.closure (Set.range (algebraMap F Ω) ∪ Set.range u)).map (iterateFrobenius Ω p n) =
      (towerField p x n).map (algebraMap F Ω) := by
  rw [RingHom.map_field_closure, towerField, RingHom.map_field_closure, Set.image_union,
    Set.image_union]
  congr 2
  · ext a
    simp only [Set.mem_image, Set.mem_range, SetLike.mem_coe, mem_powField]
    constructor
    · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
      exact ⟨b ^ p ^ n, ⟨b, rfl⟩, by rw [iterateFrobenius_def, map_pow]⟩
    · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
      exact ⟨algebraMap F Ω b, ⟨b, rfl⟩, by rw [iterateFrobenius_def, map_pow]⟩
  · rw [← Set.range_comp, ← Set.range_comp]
    congr 1
    funext i
    simp only [Function.comp_apply, iterateFrobenius_def, hu]

omit [Algebra k F] [IsScalarTower k F Ω] in
/-- **HR(`F_n`) if and only if HR(`E_n`)** (Volume 9, Lemma 7.4.12, part 4, of the handbook, the last claim). Let `u_i ^ p ^ n = x_i` in `Ω`. Then HR(`F(u)`) holds with `(y, t)` if and only if HR(`E_n`) holds with `(y ^ p ^ n, t ^ p ^ n)`. -/
theorem hrWith_closure_iff_towerField (n : ℕ) {x : Fin m → F} {u : Fin m → Ω}
    (hu : ∀ i, u i ^ p ^ n = algebraMap F Ω (x i)) {y : Fin m → Ω} {t : Ω} :
    HRWith k W (Subfield.closure (Set.range (algebraMap F Ω) ∪ Set.range u)) y t ↔
      HRWith k W ((towerField p x n).map (algebraMap F Ω)) (fun i => y i ^ p ^ n)
        (t ^ p ^ n) := by
  rw [← map_closure_eq_towerField n hu]
  exact hrWith_frobenius_iff n

end Tower


/-! ### One link of the tower -/

section Link

variable {k F Ω : Type*} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {W : ValuationSubring Ω} {m : ℕ}

/-- The field `k(ι y, ι t)` in `Ω` is the image of the field `k(y, t)` in `F`. -/
theorem adjoin_insert_eq_map (y : Fin m → F) (t : F) :
    adjoin k (insert (algebraMap F Ω t) (Set.range fun i => algebraMap F Ω (y i))) =
      (adjoin k (Set.range (pairFamily y t))).map (IsScalarTower.toAlgHom k F Ω) := by
  rw [adjoin_map, ← Set.range_comp]
  have : (IsScalarTower.toAlgHom k F Ω) ∘ pairFamily y t =
      pairFamily (fun i => algebraMap F Ω (y i)) (algebraMap F Ω t) := by
    funext o
    cases o <;> rfl
  rw [this, range_pairFamily]

omit [IsScalarTower k F Ω] in
theorem mem_map_algebraMap_iff {L : Subfield F} {a : F} :
    algebraMap F Ω a ∈ L.map (algebraMap F Ω) ↔ a ∈ L := by
  refine ⟨fun h => ?_, fun h => ⟨a, h, rfl⟩⟩
  obtain ⟨b, hb, hba⟩ := Subfield.mem_map.1 h
  rwa [← (algebraMap F Ω).injective hba]

/-- An element of the henselization `E^h` is separable over `E`. -/
theorem isSeparable_of_mem_henselization {E : IntermediateField k Ω} {z : Ω}
    (hz : z ∈ henselization W.valuation E) : IsSeparable E z :=
  mem_separableClosure_iff.1 (henselizationOver_le_separableClosure (F := E) _ hz)

/-- Let `ι : F → Ω` and `R ⊆ F`. If `ι a` is separable over `ι(R)`, then `a` is separable over `R`. -/
theorem isSeparable_of_map (R : IntermediateField k F) {a : F}
    (h : IsSeparable (R.map (IsScalarTower.toAlgHom k F Ω)) (algebraMap F Ω a)) :
    IsSeparable R a := by
  set ι := IsScalarTower.toAlgHom k F Ω
  set e := R.equivMap ι
  set P := minpoly (R.map ι) (algebraMap F Ω a)
  set q := P.map ((e.symm : R.map ι ≃+* R) : R.map ι →+* R)
  have hcomp : (algebraMap F Ω).comp ((algebraMap R F).comp
      ((e.symm : R.map ι ≃+* R) : R.map ι →+* R)) = algebraMap (R.map ι) Ω := by
    ext s
    have : ι (e.symm s : F) = s := by
      have h1 := congrArg Subtype.val (e.apply_symm_apply s)
      exact h1
    exact this
  have hq : Polynomial.aeval a q = 0 := by
    apply (algebraMap F Ω).injective
    rw [map_zero, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂, hcomp,
      ← Polynomial.aeval_def]
    exact minpoly.aeval _ _
  exact Polynomial.Separable.of_dvd
    (Polynomial.Separable.map (f := ((e.symm : R.map ι ≃+* R) : R.map ι →+* R)) h)
    (minpoly.dvd R a hq)

/-- **The separability of `F | k(x, t)` gives the transcendence degree.** If `F | k(x)` is separable with `t`, then `trdeg_k F = m + 1`. -/
theorem trdeg_eq_of_isSeparatingWith {x : Fin m → F} {t : F} (h : IsSeparatingWith k x t) :
    Algebra.trdeg k F = m + 1 := by
  have := h.isSeparable
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range (pairFamily x t))) F :=
    ⟨fun a => isAlgebraic_adjoin_iff.1 (Algebra.IsSeparable.isSeparable _ a).isIntegral.isAlgebraic⟩
  have hb := h.algebraicIndependent.isTranscendenceBasis_iff_isAlgebraic.2 this
  have := hb.lift_cardinalMk_eq_trdeg
  simpa using this.symm

/-- **Algebraic independence from the transcendence degree.** Let `trdeg_k F = m + 1`, and let `F` be algebraic over `k(y, b)`. Then `(y, b)` is algebraically independent over `k`. -/
theorem algebraicIndependent_of_isAlgebraic (htr : Algebra.trdeg k F = m + 1) {y : Fin m → F}
    {b : F} (halg : ∀ a : F, IsAlgebraic (adjoin k (Set.range (pairFamily y b))) a) :
    AlgebraicIndependent k (pairFamily y b) := by
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range (pairFamily y b))) F :=
    ⟨fun a => isAlgebraic_adjoin_iff.1 (halg a)⟩
  refine (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k
    (pairFamily y b) ?_).1
  rw [htr]
  simp

variable {p : ℕ} [hp : Fact p.Prime] [CharP F p] [CharP k p] [PerfectRing k p]

omit [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω] [CharP F p] in
/-- **`b` is not a `p`-th power in `k(y, b)`** (Volume 9, the proof of Proposition 7.4.22, part 1, of the handbook, with fact (F3) and Lemma 7.2.2, part 3). Let `(y, b)` be algebraically independent over `k`. Then no `σ ∈ k(y, b)` has `σ ^ p = b`. -/
theorem pow_ne_of_mem_adjoin {y : Fin m → F} {b : F}
    (hind : AlgebraicIndependent k (pairFamily y b)) {σ : F}
    (hσ : σ ∈ adjoin k (Set.range (pairFamily y b))) : σ ^ p ≠ b := by
  intro hb
  set R := adjoin k (Set.range (pairFamily y b))
  have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  let y' : Fin m → R := fun i => ⟨y i, subset_adjoin k _ ⟨some i, rfl⟩⟩
  let b' : R := ⟨b, subset_adjoin k _ ⟨none, rfl⟩⟩
  have hfam : R.val ∘ pairFamily y' b' = pairFamily y b := funext fun o => by cases o <;> rfl
  have hind' : AlgebraicIndependent k (pairFamily y' b') :=
    AlgebraicIndependent.of_comp R.val (by rw [hfam]; exact hind)
  have htop : ∀ z : R, z ∈ adjoin k (Set.range (pairFamily y' b')) := by
    intro z
    have hz : (z : F) ∈ (adjoin k (Set.range (pairFamily y' b'))).map R.val := by
      rw [adjoin_map, ← Set.range_comp, hfam]
      exact z.2
    obtain ⟨w, hw, hwz⟩ := hz
    rwa [← Subtype.ext hwz]
  have hsep : Algebra.IsSeparable (adjoin k (Set.range (pairFamily y' b'))) R :=
    ⟨fun z => isSeparable_algebraMap (F := adjoin k (Set.range (pairFamily y' b'))) ⟨z, htop z⟩⟩
  have hS : IsSeparatingWith k y' b' := ⟨hind', hsep⟩
  apply (hS.towerField_link (p := p) 0).2.2.2.2.1
  have hb' : b' = (⟨σ, hσ⟩ : R) ^ p ^ 1 := by
    rw [pow_one]
    exact Subtype.ext hb.symm
  rw [pow_zero, pow_one, hb']
  exact powField_le_towerField 1 (pow_mem_powField 1 _)

variable [CharP Ω p] [IsAlgClosed Ω]

omit [CharP Ω p] in
/-- **One link of the tower** (Volume 9, Proposition 7.4.22, part 1, of the handbook, which is Proposition 6.9.12, part 1). Let `F | k(x)` be separable with `t`, and let `n ≥ 0`, so `j = n + 1` in the handbook. Let `y ∈ F ^ m` and `σ ∈ E_n`, put `b = σ ^ p`, and assume that HR(`E_{n+1}`) holds with `(y, b)`. Then `σ ∉ E_{n+1}`, `E_n = E_{n+1}(σ)`, and HR(`E_n`) holds with `(y, σ)`. -/
theorem hrWith_link {x : Fin m → F} {t : F} (h : IsSeparatingWith k x t) (n : ℕ)
    {y : Fin m → F} {σ : F} (hσ : σ ∈ towerField p x n)
    (hy : HRWith k W ((towerField p x (n + 1)).map (algebraMap F Ω))
      (fun i => algebraMap F Ω (y i)) (algebraMap F Ω (σ ^ p))) :
    σ ∉ towerField p x (n + 1) ∧
      towerField p x n = Subfield.closure (insert σ (towerField p x (n + 1) : Set F)) ∧
      HRWith k W ((towerField p x n).map (algebraMap F Ω)) (fun i => algebraMap F Ω (y i))
        (algebraMap F Ω σ) := by
  set ι := algebraMap F Ω
  set b := σ ^ p
  set R := adjoin k (Set.range (pairFamily y b))
  have heq := adjoin_insert_eq_map (k := k) (Ω := Ω) y b
  have hsep : ∀ a ∈ towerField p x (n + 1), IsSeparable R a := fun a ha => by
    have := hy.le_henselization _ (mem_map_algebraMap_iff.2 ha)
    rw [heq] at this
    exact isSeparable_of_map R (isSeparable_of_mem_henselization this)
  -- the family `(y, b)` is algebraically independent
  have hind : AlgebraicIndependent k (pairFamily y b) := by
    refine algebraicIndependent_of_isAlgebraic (trdeg_eq_of_isSeparatingWith h) fun a => ?_
    have ha := hsep _ (powField_le_towerField (n + 1) (pow_mem_powField (n + 1) a))
    exact ha.isIntegral.isAlgebraic.of_pow (pow_pos hp.out.pos _)
  -- `σ ∉ E_{n+1}`
  have hnot : σ ∉ towerField p x (n + 1) := by
    intro hmem
    have hs := hsep σ hmem
    have : ExpChar R p := expChar_of_injective_algebraMap (algebraMap k R).injective p
    have hadj := adjoin_simple_eq_adjoin_pow_expChar_pow_of_isSeparable R F hs p 1
    rw [pow_one] at hadj
    have hbR : b ∈ R := subset_adjoin k _ ⟨none, rfl⟩
    have hbot : R⟮σ ^ p⟯ = ⊥ := adjoin_simple_eq_bot_iff.2 (mem_bot.2 ⟨⟨b, hbR⟩, rfl⟩)
    have hσR : σ ∈ (⊥ : IntermediateField R F) := by
      rw [← hbot, ← hadj]
      exact mem_adjoin_simple_self R σ
    obtain ⟨c, hc⟩ := mem_bot.1 hσR
    have hσR' : σ ∈ R := by
      rw [← hc]
      exact c.2
    exact pow_ne_of_mem_adjoin hind hσR' rfl
  -- `E_n = E_{n+1}(σ)`
  have hlink := (h.towerField_link (p := p) n).2.2.1
  set M := Subfield.closure (insert σ (towerField p x (n + 1) : Set F))
  have h1 : towerField p x (n + 1) ≤ M := fun a ha =>
    Subfield.subset_closure (Set.mem_insert_of_mem _ ha)
  have h2 : M ≤ towerField p x n :=
    Subfield.closure_le.2 (Set.insert_subset hσ (towerField_succ_le n))
  have hmul := Subfield.relfinrank_mul_relfinrank h1 h2
  rw [hlink] at hmul
  have hne : (towerField p x (n + 1)).relfinrank M ≠ 1 := by
    rw [Ne, Subfield.relfinrank_eq_one_iff]
    exact fun hle => hnot (hle (Subfield.subset_closure (Set.mem_insert σ _)))
  have hdvd : (towerField p x (n + 1)).relfinrank M ∣ p := Dvd.intro _ hmul
  have hp' : (towerField p x (n + 1)).relfinrank M = p :=
    (hp.out.eq_one_or_self_of_dvd _ hdvd).resolve_left hne
  rw [hp'] at hmul
  have hM1 : M.relfinrank (towerField p x n) = 1 := by
    have := hp.out.pos
    nlinarith [hmul]
  have hEq : towerField p x n = M := le_antisymm (Subfield.relfinrank_eq_one_iff.1 hM1) h2
  refine ⟨hnot, hEq, ?_⟩
  -- HR(`E_n`) with `(y, σ)`
  set H' := henselization W.valuation
    (adjoin k (insert (ι σ) (Set.range fun i => ι (y i))))
  have hAle : adjoin k (insert (ι b) (Set.range fun i => ι (y i))) ≤
      adjoin k (insert (ι σ) (Set.range fun i => ι (y i))) := by
    refine adjoin_le_iff.2 (Set.insert_subset ?_ fun u hu => subset_adjoin k _
      (Set.mem_insert_of_mem _ hu))
    rw [SetLike.mem_coe, map_pow]
    exact pow_mem (subset_adjoin k _ (Set.mem_insert _ _)) p
  have hhle := (isHenselizationIn_henselization W.valuation _).mono hAle
    (isHenselizationIn_henselization W.valuation _)
  have hle : M ≤ H'.toSubfield.comap ι := by
    refine Subfield.closure_le.2 (Set.insert_subset ?_ fun a ha => ?_)
    · exact (isHenselizationIn_henselization W.valuation _).le
        (subset_adjoin k _ (Set.mem_insert _ _))
    · exact hhle (hy.le_henselization _ (mem_map_algebraMap_iff.2 ha))
  refine ⟨fun i => mem_map_algebraMap_iff.2 (towerField_succ_le n
    (mem_map_algebraMap_iff.1 (hy.mem_y i))), mem_map_algebraMap_iff.2 hσ, hy.ne_zero,
    hy.hasFreeValues, ?_⟩
  intro a ha
  obtain ⟨c, hc, rfl⟩ := Subfield.mem_map.1 ha
  rw [hEq] at hc
  exact hle hc

omit [CharP Ω p] in
/-- **Up the tower** (Volume 9, Proposition 7.4.22, part 2, of the handbook, which is Proposition 6.9.12, part 2). Let `F | k(x)` be separable with `t`, let `n ≥ 0`, `y ∈ F ^ m` and `c ∈ F`, and assume that HR(`E_n`) holds with `(y, c ^ p ^ n)`. Then HR(`F`) holds with `(y, c)`. -/
theorem hrWith_of_hrWith_towerField {x : Fin m → F} {t : F} (h : IsSeparatingWith k x t)
    {y : Fin m → F} (n : ℕ) {c : F}
    (hy : HRWith k W ((towerField p x n).map (algebraMap F Ω)) (fun i => algebraMap F Ω (y i))
      (algebraMap F Ω (c ^ p ^ n))) :
    HRWith k W (algebraMap F Ω).fieldRange (fun i => algebraMap F Ω (y i)) (algebraMap F Ω c) := by
  induction n generalizing c with
  | zero =>
    rw [RingHom.fieldRange_eq_map, ← towerField_zero (p := p) (x := x)]
    simpa using hy
  | succ n ih =>
    have hσ : c ^ p ^ n ∈ towerField p x n := powField_le_towerField n (pow_mem_powField n c)
    have hc : c ^ p ^ (n + 1) = (c ^ p ^ n) ^ p := by rw [pow_succ, pow_mul]
    rw [hc] at hy
    exact ih (hrWith_link h n hσ hy).2.2

omit [IsAlgClosed Ω] in
/-- **HR(`F`) gives a separable extension** (Volume 9, Proposition 7.4.22, part 3, of the handbook, which is Proposition 6.9.12, part 3, the first claim). Let `trdeg_k F = m + 1`, and assume that HR(`F`) holds with `(y, t)`. Then `F | k(y)` is separable with `t`. Here `F | k` need not be separable. -/
theorem isSeparatingWith_of_hrWith (htr : Algebra.trdeg k F = m + 1) {y : Fin m → F} {t : F}
    (hy : HRWith k W (algebraMap F Ω).fieldRange (fun i => algebraMap F Ω (y i))
      (algebraMap F Ω t)) : IsSeparatingWith k y t := by
  have heq := adjoin_insert_eq_map (k := k) (Ω := Ω) y t
  have hsep : ∀ a : F, IsSeparable (adjoin k (Set.range (pairFamily y t))) a := fun a => by
    have := hy.le_henselization _ ⟨a, rfl⟩
    rw [heq] at this
    exact isSeparable_of_map _ (isSeparable_of_mem_henselization this)
  exact ⟨algebraicIndependent_of_isAlgebraic htr fun a => (hsep a).isIntegral.isAlgebraic,
    ⟨hsep⟩⟩

omit [CharP Ω p] [IsAlgClosed Ω] in
/-- **HR(`F`) gives a `p`-basis** (Volume 9, Proposition 7.4.22, part 3, of the handbook, the claim on the `p`-basis). Let `trdeg_k F = m + 1`, and assume that HR(`F`) holds with `(y, t)`. Then `(y, t)` is a `p`-basis of `F`. -/
theorem isPBasis_of_hrWith [DecidableEq F] (htr : Algebra.trdeg k F = m + 1) {y : Fin m → F}
    {t : F} (hy : HRWith k W (algebraMap F Ω).fieldRange (fun i => algebraMap F Ω (y i))
      (algebraMap F Ω t)) :
    Singularity.Algebra.IsPBasis (⊥ : Subfield F) p (insert t (Finset.univ.image y)) :=
  (isSeparatingWith_of_hrWith htr hy).isPBasis

omit [Algebra k F] [IsScalarTower k F Ω] in
/-- **HR down the tower of `y`** (Volume 9, Proposition 7.4.22, part 3, of the handbook, the last claim). Assume that HR(`F`) holds with `(y, t)`, and let `n ≥ 0`. Then HR(`k(y).F^{p^n}`) holds with `(y, t ^ p ^ n)`. Here `k(y).F^{p^n} = F^{p^n}(y)` is the field `E_n` of the family `y`. -/
theorem hrWith_towerField_of_hrWith {y : Fin m → F} {t : F}
    (hy : HRWith k W (algebraMap F Ω).fieldRange (fun i => algebraMap F Ω (y i))
      (algebraMap F Ω t)) (n : ℕ) :
    HRWith k W ((towerField p y n).map (algebraMap F Ω)) (fun i => algebraMap F Ω (y i))
      (algebraMap F Ω (t ^ p ^ n)) := by
  set ι := algebraMap F Ω
  set H' := henselization W.valuation
    (adjoin k (insert (ι (t ^ p ^ n)) (Set.range fun i => ι (y i))))
  have hAle : adjoin k ((· ^ p ^ n) '' insert (ι t) (Set.range fun i => ι (y i))) ≤
      adjoin k (insert (ι (t ^ p ^ n)) (Set.range fun i => ι (y i))) := by
    refine adjoin_le_iff.2 ?_
    rintro _ ⟨u, hu, rfl⟩
    rcases hu with rfl | ⟨i, rfl⟩
    · show ι t ^ p ^ n ∈ adjoin k _
      rw [← map_pow]
      exact subset_adjoin k _ (Set.mem_insert _ _)
    · have hyi : ι (y i) ∈ adjoin k (insert (ι (t ^ p ^ n)) (Set.range fun i => ι (y i))) :=
        subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
      exact pow_mem hyi _
  have hhle := (isHenselizationIn_henselization W.valuation _).mono hAle
    (isHenselizationIn_henselization W.valuation _)
  have hle : towerField p y n ≤ H'.toSubfield.comap ι := by
    refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
    · intro c hc
      obtain ⟨a, rfl⟩ := mem_powField.1 hc
      have ha := hy.le_henselization _ ⟨a, rfl⟩
      rw [mem_henselization_adjoin_iff_pow (p := p) n] at ha
      show ι (a ^ p ^ n) ∈ H'
      rw [map_pow]
      exact hhle ha
    · rintro _ ⟨i, rfl⟩
      exact (isHenselizationIn_henselization W.valuation _).le
        (subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  refine ⟨fun i => mem_map_algebraMap_iff.2 (mem_towerField n i),
    mem_map_algebraMap_iff.2 (powField_le_towerField n (pow_mem_powField n t)), hy.ne_zero,
    hy.hasFreeValues, ?_⟩
  intro a ha
  obtain ⟨c, hc, rfl⟩ := Subfield.mem_map.1 ha
  exact hle hc

end Link

end T3FrobeniusLink

end Singularity
