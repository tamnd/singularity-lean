/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-!
# The key polynomials of the test valuations and the reduction identity

This file is part of the Lean work on Target T0 (milestone S17, issue #702). It formalizes the definition and the algebraic facts of the key polynomials `Q_n` of Volume 9, Proposition 14.23.1 of the handbook, and the reduction identity of Lemma 14.24.1. It does not use Hahn fields or valuations. It does not prove local uniformization of the test valuations, the kernels K3, G or P, or Target T0.

## The definition

Let `ℓ` and `n` be natural numbers and put `N = ℓ ^ n`. The handbook defines
`Q_n(X) = ∏_{ζ ∈ μ_N} (X - P_n(ζ t))` with `t = u^{1/N}` and `P_n(T) = ∑_{i=1}^n T^{ℓ^n - ℓ^{n-i}}`.
The Lean definition does not use roots of unity. Let `C_a` be the matrix of the multiplication by `T` on `A[T]/(T^N - a)` in the basis `1, T, …, T^{N-1}` (`shiftMatrix`). Then `keyPoly R ℓ n` is the characteristic polynomial of the matrix `P_n(C_u)` over `R[u]` (`keyMatrix`). This is the norm form of the handbook: `Q_n` is the norm of `X - P_n(T)` from `R[u][T]/(T^N - u)` to `R[u]`. The outer variable of `R[X][X]` is `X`, and the inner variable is `u`.

## Main results

* `keyPoly_monic`, `keyPoly_natDegree`: `Q_n` is monic of degree `ℓ ^ n` (Proposition 14.23.1, part 1).
* `keyPoly_map`: the definition commutes with each ring map of coefficients. So `Q_n` over `k` is the image of `Q_n` over `ℤ`.
* `keyPoly_map_eq_prod`, `keyPoly_map_eq_prod_nthRoots`: the product formula of Proposition 14.23.1. Let `B` be a domain, let `ζ ∈ B` be a primitive `ℓ ^ n`-th root of unity and let `t ∈ B` be nonzero. Then the substitution `u = t ^ (ℓ ^ n)` turns `Q_n` into `∏_{ζ' ∈ μ_{ℓ^n}} (X - P_n(ζ' t))`. The proof is the Vandermonde matrix of the elements `ζ ^ j t`, which conjugates `C_{t^N}` to a diagonal matrix.
* `keyPoly_zero`, `keyPoly_one`: `Q_0 = X` and `Q_1 = X ^ ℓ - u ^ (ℓ - 1)` (Proposition 14.23.1, part 1).
* `keyPoly_two_two`: for `ℓ = 2`, `Q_2 = X ^ 4 - 2 u X ^ 2 - 4 u ^ 2 X + u ^ 2 - u ^ 3`, as in the handbook after Proposition 14.23.1.
* `exists_reduction_identity`: Lemma 14.24.1 over each commutative ring `R`. For `ℓ ≥ 2` and `n ≥ 1` there is `E_n ∈ R[U][X₁]` with `Q_n(U ^ ℓ; U ^ (ℓ - 1) (1 + X₁)) = U ^ ((ℓ - 1) ℓ ^ n) Q_{n-1}(U; X₁) E_n` and `E_n(0, 0) = ℓ ^ (ℓ ^ (n - 1))`.
* `exists_reduction_int`: the same identity over `ℤ`, from which `exists_reduction_identity` follows.
* `exists_reduction_identity_isUnit`, `isUnit_natCast_of_charP`: if `ℓ` is a unit of `R`, then `E_n(0, 0)` is a unit of `R`, and `ℓ` is a unit if `R` has prime characteristic `p` and `ℓ ≠ p` is a prime. This gives the claim "`E_n(0, 0) ≠ 0` in `k`" of Lemma 14.24.1, in the stronger form that `E_n(0, 0)` is a unit.
* `reduction_two_one`, `reduction_two_two`: the two identities of Remark 14.24.2 for `ℓ = 2`, with `E_1 = 2 + X₁` and `E_2 = (X₁ + 2) ^ 2 + U`.

## Differences from the handbook

* The handbook works over `k = F̄_p` with `ℓ ≠ p` a prime. The Lean definition and the identities hold over each commutative ring. The identity of Lemma 14.24.1 holds for each `ℓ ≥ 2`, and also for `ℓ = p`. Only the unit claim needs `ℓ ≠ p`, as Remark 14.24.2 explains. The Lean proof of Lemma 14.24.1 is the proof of the handbook over `ℂ`, with a primitive `ℓ ^ n`-th root of unity. It then transfers the identity to `ℤ` by division by the monic polynomial `Q_{n-1}` and by the injectivity of `ℤ[U] → ℂ[t]`, `U ↦ t ^ (ℓ ^ (n - 1))`, and from `ℤ` to `R`. So the Lean proof does not need the invariance argument of the handbook for `E_n ∈ k[U, X₁]`.
* The product formula is stated for a domain `B` with a primitive root of unity and a nonzero `t`, with `u = t ^ (ℓ ^ n)`. In the handbook `B` is the Hahn field `H_G` and `t = u ^ (ℓ ^ (-n))`, or `B = k[t]` in the proof of Lemma 14.24.1.
* In `R[X][X]` the substitution `u = U ^ ℓ` is the map of coefficients `expand R ℓ`, and the substitution `X = U ^ (ℓ - 1) (1 + X₁)` is the composition with `C (X ^ (ℓ - 1)) * (1 + X)`. The value `E(0, 0)` is `(E.eval 0).eval 0`.
* The claim of Proposition 14.23.1, part 1, that `Q_n` is the minimal polynomial of `s_n` over `K`, parts 2 to 5 of Proposition 14.23.1, and the use of the identity in Proposition 14.24.8 are not in Lean. They need Hahn fields, the valuation `ν` and Proposition 14.14.11.
* The handbook proves `E_n ∈ k[U, X₁]` by the invariance of `E_n(t, X₁)` under `t ↦ ξ t`. The Lean proof gets `E_n` over `ℤ` as the quotient of a division by the monic `Q_{n-1}`, and it gets the factor `U ^ ((ℓ - 1) ℓ ^ n)` from the coefficients of the image in `ℂ[t][X₁]`.

## References

* Volume 9, Proposition 14.23.1, Lemma 14.24.1 and Remark 14.24.2 of the handbook.
-/

open Polynomial Matrix Finset

namespace Singularity.T0KummerKeyPolynomials

/-! ### The definition -/

section Definition

variable (R : Type*) [CommRing R]

/-- The matrix of the multiplication by `T` on `R[T]/(T ^ N - a)` in the basis `1, T, …, T ^ (N - 1)`: the entry in row `j + 1` and column `j` is `1`, the entry in row `0` and column `N - 1` is `a`, and the other entries are `0`. -/
def shiftMatrix (N : ℕ) (a : R) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j =>
    if (i : ℕ) = (j : ℕ) + 1 then 1 else if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = N then a else 0

/-- The exponent `ℓ ^ n - ℓ ^ (n - (i + 1))` of the term of index `i + 1` of `P_n`. -/
def keyExp (ℓ n i : ℕ) : ℕ :=
  ℓ ^ n - ℓ ^ (n - 1 - i)

/-- The polynomial `P_n(T) = ∑_{i=1}^n T ^ (ℓ ^ n - ℓ ^ (n - i))` of Proposition 14.23.1. The sum runs over `i ∈ range n` in place of `1 ≤ i ≤ n`. -/
noncomputable def truncPoly (ℓ n : ℕ) : R[X] :=
  ∑ i ∈ range n, X ^ keyExp ℓ n i

/-- The matrix `P_n(C_a)` for the matrix `C_a = shiftMatrix R (ℓ ^ n) a`. -/
def keyMatrix (ℓ n : ℕ) (a : R) : Matrix (Fin (ℓ ^ n)) (Fin (ℓ ^ n)) R :=
  ∑ i ∈ range n, shiftMatrix R (ℓ ^ n) a ^ keyExp ℓ n i

/-- The key polynomial `Q_n ∈ R[u][X]` of Proposition 14.23.1: the characteristic polynomial of `P_n(C_u)` over `R[u]`, that is, the norm of `X - P_n(T)` from `R[u][T]/(T ^ (ℓ ^ n) - u)` to `R[u]`. The outer variable is `X` and the inner variable is `u`. `keyPoly_map_eq_prod` gives the product formula of the handbook. -/
noncomputable def keyPoly (ℓ n : ℕ) : R[X][X] :=
  (keyMatrix R[X] ℓ n X).charpoly

end Definition

/-! ### Change of coefficients, degree and the first cases -/

section Basic

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The matrix `C_a` commutes with each ring map of the entries. -/
theorem shiftMatrix_map (f : R →+* S) (N : ℕ) (a : R) :
    (shiftMatrix R N a).map f = shiftMatrix S N (f a) := by
  ext i j
  simp only [shiftMatrix, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- The matrix `P_n(C_a)` commutes with each ring map of the entries. -/
theorem keyMatrix_map (f : R →+* S) (ℓ n : ℕ) (a : R) :
    (keyMatrix R ℓ n a).map f = keyMatrix S ℓ n (f a) := by
  change f.mapMatrix (keyMatrix R ℓ n a) = _
  simp only [keyMatrix, map_sum, map_pow, RingHom.mapMatrix_apply, shiftMatrix_map]

/-- A ring map `f : R[u] → S` turns `Q_n` into the characteristic polynomial of `P_n(C_{f(u)})`. -/
theorem keyPoly_map_charpoly (f : R[X] →+* S) (ℓ n : ℕ) :
    (keyPoly R ℓ n).map f = (keyMatrix S ℓ n (f X)).charpoly := by
  rw [keyPoly, ← charpoly_map, keyMatrix_map]

/-- The key polynomials commute with each ring map of the coefficients. -/
theorem keyPoly_map (f : R →+* S) (ℓ n : ℕ) :
    (keyPoly R ℓ n).map (mapRingHom f) = keyPoly S ℓ n := by
  rw [keyPoly_map_charpoly, keyPoly, coe_mapRingHom, Polynomial.map_X]

/-- Proposition 14.23.1, part 1: `Q_n` is monic. -/
theorem keyPoly_monic (ℓ n : ℕ) : (keyPoly R ℓ n).Monic :=
  charpoly_monic _

/-- Proposition 14.23.1, part 1: `Q_n` has degree `ℓ ^ n`. -/
theorem keyPoly_natDegree [Nontrivial R] (ℓ n : ℕ) : (keyPoly R ℓ n).natDegree = ℓ ^ n := by
  rw [keyPoly, charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- Proposition 14.23.1, part 1: `Q_0 = X`. -/
theorem keyPoly_zero (ℓ : ℕ) : keyPoly R ℓ 0 = X := by
  rw [keyPoly, keyMatrix, Finset.range_zero, Finset.sum_empty, Matrix.charpoly_zero,
    Fintype.card_fin, pow_zero, pow_one]

end Basic

/-! ### The product formula -/

section Product

variable {B : Type*} [CommRing B]

/-- If `v i ^ N = a` for each `i`, then the Vandermonde matrix `V` of `v` satisfies `V C_a = diag(v) V`. -/
theorem vandermonde_mul_shiftMatrix {N : ℕ} (v : Fin N → B) {a : B} (hv : ∀ i, v i ^ N = a) :
    vandermonde v * shiftMatrix B N a = diagonal v * vandermonde v := by
  ext i j
  rw [diagonal_mul, mul_apply, vandermonde_apply, ← pow_succ']
  have hj := j.isLt
  by_cases hjN : (j : ℕ) + 1 = N
  · rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · have hN0' : (0 : ℕ) ≠ N := by omega
      simp [shiftMatrix, hjN, hv, hN0']
    · intro k _ hk
      have hk0 : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
      have hk1 : (k : ℕ) ≠ (j : ℕ) + 1 := by have := k.isLt; omega
      simp [shiftMatrix, hk0, hk1]
    · simp
  · rw [Finset.sum_eq_single ⟨(j : ℕ) + 1, by omega⟩]
    · simp [shiftMatrix, vandermonde_apply]
    · intro k _ hk
      have hk' : (k : ℕ) ≠ (j : ℕ) + 1 := fun h => hk (Fin.ext h)
      simp [shiftMatrix, hk', hjN]
    · simp

/-- If `v i ^ (ℓ ^ n) = a` for each `i`, then the Vandermonde matrix `V` of `v` satisfies `V P_n(C_a) = diag(P_n(v)) V`. -/
theorem vandermonde_mul_keyMatrix {ℓ n : ℕ} (v : Fin (ℓ ^ n) → B) {a : B}
    (hv : ∀ i, v i ^ ℓ ^ n = a) :
    vandermonde v * keyMatrix B ℓ n a =
      diagonal (fun i => (truncPoly B ℓ n).eval (v i)) * vandermonde v := by
  have hs : ∀ k : ℕ, vandermonde v * shiftMatrix B (ℓ ^ n) a ^ k =
      diagonal v ^ k * vandermonde v := fun k =>
    SemiconjBy.pow_right (vandermonde_mul_shiftMatrix v hv) k
  simp only [keyMatrix, Finset.mul_sum, hs, ← Finset.sum_mul, diagonal_pow]
  congr 1
  ext i j
  by_cases h : i = j
  · subst h
    simp [Matrix.sum_apply, truncPoly, eval_finsetSum]
  · simp [Matrix.sum_apply, h]

/-- Two matrices `M` and `M'` with `V M = M' V` for a matrix `V` with `det V ≠ 0` over a domain have the same characteristic polynomial. -/
theorem charpoly_eq_of_mul_eq [IsDomain B] {N : ℕ} {V M M' : Matrix (Fin N) (Fin N) B}
    (hV : V.det ≠ 0) (h : V * M = M' * V) : M.charpoly = M'.charpoly := by
  have key : V.map C * charmatrix M = charmatrix M' * V.map C := by
    have hc : V.map C * Matrix.scalar (Fin N) (X : B[X]) =
        Matrix.scalar (Fin N) (X : B[X]) * V.map C :=
      (scalar_commute (X : B[X]) (fun _ => Commute.all _ _) (V.map C)).eq.symm
    simp only [charmatrix, Matrix.mul_sub, Matrix.sub_mul, RingHom.mapMatrix_apply, hc,
      ← Matrix.map_mul, h]
  have hdet := congrArg det key
  rw [det_mul, det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hdet
  have h0 : (C V.det : B[X]) ≠ 0 := C_ne_zero.2 hV
  unfold Matrix.charpoly
  rw [mul_comm (det (charmatrix M'))] at hdet
  exact mul_left_cancel₀ h0 hdet

/-- The product formula over a domain: for a primitive `ℓ ^ n`-th root of unity `ζ` and `t ≠ 0`, the characteristic polynomial of `P_n(C_{t ^ (ℓ ^ n)})` is `∏_{j < ℓ ^ n} (X - P_n(ζ ^ j t))`. -/
theorem charpoly_keyMatrix_eq_prod [IsDomain B] {ℓ n : ℕ} {ζ t : B}
    (hζ : IsPrimitiveRoot ζ (ℓ ^ n)) (ht : t ≠ 0) :
    (keyMatrix B ℓ n (t ^ ℓ ^ n)).charpoly =
      ∏ j ∈ range (ℓ ^ n), (X - C ((truncPoly B ℓ n).eval (ζ ^ j * t))) := by
  set v : Fin (ℓ ^ n) → B := fun j => ζ ^ (j : ℕ) * t with hvdef
  have hv : ∀ j, v j ^ ℓ ^ n = t ^ ℓ ^ n := by
    intro j
    show (ζ ^ (j : ℕ) * t) ^ ℓ ^ n = t ^ ℓ ^ n
    rw [mul_pow, ← pow_mul, mul_comm (j : ℕ) (ℓ ^ n), pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have hinj : Function.Injective v := by
    intro i j hij
    have h1 : ζ ^ (i : ℕ) = ζ ^ (j : ℕ) := mul_right_cancel₀ ht hij
    exact Fin.ext (hζ.pow_inj i.isLt j.isLt h1)
  rw [charpoly_eq_of_mul_eq (det_vandermonde_ne_zero_iff.2 hinj) (vandermonde_mul_keyMatrix v hv),
    charpoly_diagonal]
  exact Fin.prod_univ_eq_prod_range (fun j => X - C ((truncPoly B ℓ n).eval (ζ ^ j * t))) _

/-- Proposition 14.23.1, the product formula: under `u ↦ t ^ (ℓ ^ n)`, with `t ≠ 0` in a domain `B` that contains a primitive `ℓ ^ n`-th root of unity `ζ`, `Q_n = ∏_{j < ℓ ^ n} (X - P_n(ζ ^ j t))`. -/
theorem keyPoly_map_eq_prod {R : Type*} [CommRing R] [IsDomain B] (f : R →+* B) {ℓ n : ℕ}
    {ζ t : B} (hζ : IsPrimitiveRoot ζ (ℓ ^ n)) (ht : t ≠ 0) :
    (keyPoly R ℓ n).map (eval₂RingHom f (t ^ ℓ ^ n)) =
      ∏ j ∈ range (ℓ ^ n), (X - C ((truncPoly B ℓ n).eval (ζ ^ j * t))) := by
  rw [keyPoly_map_charpoly, coe_eval₂RingHom, eval₂_X, charpoly_keyMatrix_eq_prod hζ ht]

/-- Proposition 14.23.1, the product formula in the form of the handbook: a product over the group `μ_{ℓ ^ n}` of the `ℓ ^ n`-th roots of unity. The hypothesis `0 < ℓ` holds for the prime `ℓ` of the handbook. -/
theorem keyPoly_map_eq_prod_nthRoots {R : Type*} [CommRing R] [IsDomain B] (f : R →+* B)
    {ℓ n : ℕ} (hℓ : 0 < ℓ) {ζ t : B} (hζ : IsPrimitiveRoot ζ (ℓ ^ n)) (ht : t ≠ 0) :
    (keyPoly R ℓ n).map (eval₂RingHom f (t ^ ℓ ^ n)) =
      ∏ z ∈ nthRootsFinset (ℓ ^ n) (1 : B), (X - C ((truncPoly B ℓ n).eval (z * t))) := by
  classical
  rw [keyPoly_map_eq_prod f hζ ht]
  have hpos : 0 < ℓ ^ n := pow_pos hℓ n
  have hinj : Set.InjOn (fun j : ℕ => ζ ^ j) (range (ℓ ^ n) : Set ℕ) := by
    intro i hi j hj h
    exact hζ.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h
  have himage : (range (ℓ ^ n)).image (fun j : ℕ => ζ ^ j) = nthRootsFinset (ℓ ^ n) (1 : B) := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
      rw [mem_nthRootsFinset hpos, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    · rw [hζ.card_nthRootsFinset, Finset.card_image_of_injOn hinj, Finset.card_range]
  rw [← himage, Finset.prod_image hinj]

end Product

/-! ### Transfer from `ℂ` to `ℤ` -/

section Transfer

/-- The ring map `ℤ[u] → ℂ[t]`, `u ↦ t ^ N`. -/
noncomputable def toComplex (N : ℕ) : ℤ[X] →+* ℂ[X] :=
  eval₂RingHom (C.comp (Int.castRingHom ℂ)) (X ^ N)

/-- `toComplex N` is the change of coefficients `ℤ → ℂ` followed by `u ↦ t ^ N`. -/
theorem toComplex_eq (N : ℕ) (p : ℤ[X]) :
    toComplex N p = expand ℂ N (p.map (Int.castRingHom ℂ)) := by
  rw [toComplex, coe_eval₂RingHom, coe_expand, eval₂_map]

/-- For `N > 0` the map `u ↦ t ^ N` from `ℤ[u]` to `ℂ[t]` is injective. -/
theorem toComplex_injective {N : ℕ} (hN : 0 < N) : Function.Injective (toComplex N) := by
  intro p q h
  rw [toComplex_eq, toComplex_eq] at h
  exact Polynomial.map_injective _ Int.cast_injective (expand_injective hN h)

/-- The coefficient of `t ^ (N d)` in the image of `p` is the coefficient of `u ^ d` in `p`. -/
theorem toComplex_coeff (N : ℕ) (hN : 0 < N) (p : ℤ[X]) (d : ℕ) :
    (toComplex N p).coeff (N * d) = (p.coeff d : ℂ) := by
  rw [toComplex_eq, coeff_expand_mul' hN, coeff_map, eq_intCast]

/-- For `N > 0` the map `ℤ[u][X] → ℂ[t][X]` of coefficients is injective. -/
theorem map_toComplex_injective {N : ℕ} (hN : 0 < N) :
    Function.Injective (Polynomial.map (toComplex N)) :=
  Polynomial.map_injective _ (toComplex_injective hN)

/-- The substitution `u = U ^ ℓ` followed by `U ↦ t ^ M` is `u ↦ t ^ (M ℓ)`. -/
theorem toComplex_comp_expand (M ℓ : ℕ) :
    (toComplex M).comp (expand ℤ ℓ).toRingHom = toComplex (M * ℓ) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [toComplex]
  · simp [toComplex, ← pow_mul]

/-- For `N > 0` the ring `ℂ[t]` contains a primitive `N`-th root of unity. -/
theorem exists_primitiveRoot_complex {N : ℕ} (hN : 0 < N) : ∃ ζ : ℂ[X], IsPrimitiveRoot ζ N :=
  ⟨C (Complex.exp (2 * Real.pi * Complex.I / N)),
    (Complex.isPrimitiveRoot_exp N hN.ne').map_of_injective C_injective⟩

end Transfer

/-! ### The first key polynomials -/

section FirstCases

variable {R : Type*} [CommRing R]

/-- Proposition 14.23.1, part 1, over `ℤ`: `Q_1 = X ^ ℓ - u ^ (ℓ - 1)`. -/
theorem keyPoly_one_int {ℓ : ℕ} (hℓ : 0 < ℓ) :
    keyPoly ℤ ℓ 1 = X ^ ℓ - C (X ^ (ℓ - 1)) := by
  apply map_toComplex_injective (N := ℓ ^ 1) (by positivity)
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_complex (N := ℓ ^ 1) (by positivity)
  rw [toComplex, keyPoly_map_eq_prod _ hζ X_ne_zero]
  rw [pow_one] at hζ
  have hζ' : IsPrimitiveRoot (ζ ^ (ℓ - 1)) ℓ := by
    refine hζ.pow_of_coprime _ ?_
    obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    simp
  have h := X_pow_sub_C_eq_prod hζ' hℓ (α := X ^ (ℓ - 1)) (a := (X ^ ℓ) ^ (ℓ - 1))
    (by rw [← pow_mul, ← pow_mul, mul_comm])
  simp only [pow_one, truncPoly, keyExp, Finset.range_one, Finset.sum_singleton, Nat.sub_self,
    pow_zero]
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    coe_eval₂RingHom, eval₂_X_pow, eval_pow, eval_X]
  rw [h]
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 2
  ring

/-- Proposition 14.23.1, part 1: `Q_1 = X ^ ℓ - u ^ (ℓ - 1)`. -/
theorem keyPoly_one {ℓ : ℕ} (hℓ : 0 < ℓ) : keyPoly R ℓ 1 = X ^ ℓ - C (X ^ (ℓ - 1)) := by
  rw [← keyPoly_map (Int.castRingHom R), keyPoly_one_int hℓ]
  simp

/-- The formula for `Q_2` with `ℓ = 2`, over `ℤ`. -/
theorem keyPoly_two_two_int :
    keyPoly ℤ 2 2 = X ^ 4 - C (2 * X) * X ^ 2 - C (4 * X ^ 2) * X + C (X ^ 2 - X ^ 3) := by
  apply map_toComplex_injective (N := 2 ^ 2) (by positivity)
  have hζ : IsPrimitiveRoot (C Complex.I : ℂ[X]) (2 ^ 2) :=
    Complex.isPrimitiveRoot_I.map_of_injective C_injective
  rw [toComplex, keyPoly_map_eq_prod _ hζ X_ne_zero]
  have h2 : (C Complex.I : ℂ[X]) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have h3 : (C Complex.I : ℂ[X]) ^ 3 = -C Complex.I := by
    rw [pow_succ, h2, neg_one_mul]
  have hs : (C (C Complex.I) : ℂ[X][X]) ^ 2 = -1 := by
    rw [← map_pow, h2, map_neg, map_one]
  simp only [truncPoly, keyExp, show (2 : ℕ) ^ 2 = 4 by norm_num, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, Finset.prod_range_succ]
  norm_num [h2, h3]
  simp only [map_ofNat]
  linear_combination (-(C X : ℂ[X][X]) ^ 6 * (X - C X ^ 2 - C X ^ 3) * (X - C X ^ 2 + C X ^ 3) +
    (3 * X ^ 2 * C X ^ 4 - 2 * X ^ 3 * C X ^ 2 + C X ^ 10 - C X ^ 8 + 2 * X * C X ^ 8) +
    (-2 * X * C X ^ 6 + X ^ 2 * C X ^ 4 + C X ^ 8 - 2 * X * C X ^ 8 + X ^ 2 * C X ^ 6 -
      C X ^ 12) * C (C Complex.I) ^ 2 +
    (2 * X * C X ^ 8 - X ^ 2 * C X ^ 6 - C X ^ 10 + C X ^ 12) * C (C Complex.I) ^ 4) * hs

/-- The handbook after Proposition 14.23.1: for `ℓ = 2`, `Q_2 = X ^ 4 - 2 u X ^ 2 - 4 u ^ 2 X + u ^ 2 - u ^ 3`. -/
theorem keyPoly_two_two :
    keyPoly R 2 2 = X ^ 4 - C (2 * X) * X ^ 2 - C (4 * X ^ 2) * X + C (X ^ 2 - X ^ 3) := by
  rw [← keyPoly_map (Int.castRingHom R), keyPoly_two_two_int]
  simp

/-- Remark 14.24.2, the first identity: `Q_1(U ^ 2; U (1 + X₁)) = U ^ 2 Q_0(U; X₁) (2 + X₁)`, with `Q_0 = X₁`. So `E_1 = 2 + X₁` and `E_1(0, 0) = 2`. -/
theorem reduction_two_one :
    ((keyPoly R 2 1).map (expand R 2).toRingHom).comp (C X * (1 + X)) =
      C (X ^ 2) * keyPoly R 2 0 * (2 + X) := by
  rw [keyPoly_one (by norm_num), keyPoly_zero]
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, expand_X, sub_comp, pow_comp, X_comp, C_comp,
    map_pow]
  ring

/-- Remark 14.24.2, the second identity: `Q_2(U ^ 2; U (1 + X₁)) = U ^ 4 Q_1(U; X₁) ((X₁ + 2) ^ 2 + U)`. So `E_2 = (X₁ + 2) ^ 2 + U` and `E_2(0, 0) = 4`. -/
theorem reduction_two_two :
    ((keyPoly R 2 2).map (expand R 2).toRingHom).comp (C X * (1 + X)) =
      C (X ^ 4) * keyPoly R 2 1 * ((X + 2) ^ 2 + C X) := by
  rw [keyPoly_two_two, keyPoly_one (by norm_num)]
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul,
    map_sub, map_pow, map_ofNat, expand_X, sub_comp, add_comp, mul_comp, pow_comp, X_comp,
    C_comp, Polynomial.map_ofNat, ofNat_comp]
  ring

/-- Remark 14.24.2: the constant terms of `E_1 = 2 + X₁` and `E_2 = (X₁ + 2) ^ 2 + U` are `2` and `4`. -/
theorem reduction_two_eval :
    (((2 + X : R[X][X])).eval 0).eval 0 = 2 ∧ ((((X + 2) ^ 2 + C X : R[X][X])).eval 0).eval 0 = 4 := by
  constructor <;> norm_num

end FirstCases

/-! ### Lemma 14.24.1: the reduction identity -/

section Reduction


/-- `P_{m+1}(T) = T ^ (ℓ ^ (m + 1) - ℓ ^ m) (1 + P_m(T))`, the factorization `P_n = T ^ D R(T)` with `R = 1 + P_{n-1}` in the proof of Lemma 14.24.1. -/
theorem truncPoly_succ_eval {B : Type*} [CommRing B] {ℓ : ℕ} (hℓ : 0 < ℓ) (m : ℕ) (s : B) :
    (truncPoly B ℓ (m + 1)).eval s =
      s ^ (ℓ ^ (m + 1) - ℓ ^ m) * (1 + (truncPoly B ℓ m).eval s) := by
  simp only [truncPoly, eval_finsetSum, eval_pow, eval_X]
  rw [Finset.sum_range_succ', mul_add, mul_one, Finset.mul_sum,
    add_comm (s ^ (ℓ ^ (m + 1) - ℓ ^ m))]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [← pow_add]
    congr 1
    have hi' := Finset.mem_range.1 hi
    have h1 : ℓ ^ m ≤ ℓ ^ (m + 1) := Nat.pow_le_pow_right hℓ (Nat.le_succ m)
    have h2 : ℓ ^ (m - 1 - i) ≤ ℓ ^ m := Nat.pow_le_pow_right hℓ (by omega)
    have h3 : m + 1 - 1 - (i + 1) = m - 1 - i := by omega
    simp only [keyExp]
    rw [h3]
    omega

/-- For `ℓ ≥ 2` the polynomial `P_m(z X)` has constant term `0`. -/
theorem truncPoly_eval_mul_X_eval_zero {B : Type*} [CommRing B] {ℓ : ℕ} (hℓ : 1 < ℓ) (m : ℕ)
    (z : B[X]) : ((truncPoly B[X] ℓ m).eval (z * X)).eval 0 = 0 := by
  simp only [truncPoly, eval_finsetSum, eval_pow, eval_X, eval_mul, mul_zero]
  refine Finset.sum_eq_zero fun i hi => zero_pow ?_
  have hi' := Finset.mem_range.1 hi
  have : ℓ ^ (m - 1 - i) < ℓ ^ m := Nat.pow_lt_pow_right hℓ (by omega)
  simp only [keyExp]
  omega

/-- A product over `j < b c` is the double product over `j = b i + a` with `i < c` and `a < b`. -/
theorem prod_range_mul_eq {M : Type*} [CommMonoid M] (f : ℕ → M) (b c : ℕ) :
    ∏ j ∈ range (b * c), f j = ∏ i ∈ range c, ∏ a ∈ range b, f (b * i + a) := by
  induction c with
  | zero => simp
  | succ c ih => rw [Nat.mul_succ, prod_range_add, ih, prod_range_succ]

/-- Lemma 14.24.1 over `ℤ`, with `n = m + 1` and `ℓ = ℓ' + 1`. The proof maps the identity to `ℂ[t]` by `U ↦ t ^ (ℓ ^ m)`, where the product formula gives the factorization of the handbook. -/
theorem exists_reduction_int (ℓ' m : ℕ) (hℓ : 1 ≤ ℓ') :
    ∃ E : ℤ[X][X],
      ((keyPoly ℤ (ℓ' + 1) (m + 1)).map (expand ℤ (ℓ' + 1)).toRingHom).comp
          (C (X ^ ℓ') * (1 + X)) =
        C (X ^ (ℓ' * (ℓ' + 1) ^ (m + 1))) * keyPoly ℤ (ℓ' + 1) m * E ∧
      (E.eval 0).eval 0 = ((ℓ' + 1 : ℕ) : ℤ) ^ (ℓ' + 1) ^ m := by
  set ℓ := ℓ' + 1 with hℓdef
  set M := ℓ ^ m with hMdef
  set N := ℓ ^ (m + 1) with hNdef
  set D := M * ℓ' with hDdef
  set G := keyPoly ℤ ℓ m with hGdef
  set L := ((keyPoly ℤ ℓ (m + 1)).map (expand ℤ ℓ).toRingHom).comp (C (X ^ ℓ') * (1 + X))
    with hLdef
  clear_value L G D N M ℓ
  have hℓpos : 0 < ℓ := by omega
  have hℓ1 : 1 < ℓ := by omega
  have hM : 0 < M := by rw [hMdef]; exact pow_pos hℓpos m
  have hNM : N = ℓ * M := by rw [hNdef, hMdef, pow_succ']
  have hNM' : N = M * ℓ := by rw [hNdef, hMdef, pow_succ]
  have hN : 0 < N := by rw [hNM]; exact Nat.mul_pos hℓpos hM
  have hDexp : ℓ ^ (m + 1) - ℓ ^ m = D := by
    have h1 : ℓ ^ (m + 1) = ℓ ^ m * ℓ' + ℓ ^ m := by rw [pow_succ, hℓdef]; ring
    rw [h1, Nat.add_sub_cancel, hDdef, hMdef]
  have hcop : Nat.Coprime ℓ' ℓ := by rw [hℓdef]; simp
  -- a primitive `N`-th root of unity in `ℂ`
  have hzN : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / N)) N :=
    Complex.isPrimitiveRoot_exp N hN.ne'
  set z := Complex.exp (2 * Real.pi * Complex.I / N) with hzdef
  clear_value z
  have hζN : IsPrimitiveRoot (C z : ℂ[X]) (ℓ ^ (m + 1)) := by
    rw [← hNdef]; exact hzN.map_of_injective C_injective
  have hω : IsPrimitiveRoot (C z ^ ℓ : ℂ[X]) (ℓ ^ m) := by
    have := hzN.pow_of_dvd (p := ℓ) hℓpos.ne' ⟨M, hNM⟩
    rw [hNM, Nat.mul_div_cancel_left _ hℓpos, hMdef] at this
    rw [← map_pow]; exact this.map_of_injective C_injective
  have hzM : IsPrimitiveRoot (z ^ M) ℓ := by
    have := hzN.pow_of_dvd (p := M) hM.ne' ⟨ℓ, hNM'⟩
    rwa [hNM', Nat.mul_div_cancel_left _ hM] at this
  have hzD : IsPrimitiveRoot (z ^ D) ℓ := by
    rw [hDdef, pow_mul]; exact hzM.pow_of_coprime ℓ' hcop
  have hzD' : IsPrimitiveRoot (z ^ D) (ℓ' + 1) := by rw [← hℓdef]; exact hzD
  -- the factors of the image of `Q_n(U ^ ℓ; U ^ (ℓ - 1) (1 + X₁))` in `ℂ[t][X₁]`
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℂ[X][X], ∀ j, g j =
      1 + X - C (C z ^ (j * D) * (1 + (truncPoly ℂ[X] ℓ m).eval (C z ^ j * X))) :=
    ⟨_, fun j => rfl⟩
  obtain ⟨Et, hEt⟩ : ∃ Et : ℂ[X][X], Et = ∏ i ∈ range M, ∏ a ∈ range ℓ', g (ℓ * i + (a + 1)) :=
    ⟨_, rfl⟩
  have hGt : G.map (toComplex M) =
      ∏ i ∈ range M, (X - C ((truncPoly ℂ[X] ℓ m).eval ((C z ^ ℓ) ^ i * X))) := by
    rw [hGdef, hMdef, toComplex, keyPoly_map_eq_prod _ hω X_ne_zero]
  have h0 : ∀ i, g (ℓ * i) = X - C ((truncPoly ℂ[X] ℓ m).eval ((C z ^ ℓ) ^ i * X)) := by
    intro i
    have h1 : (C z : ℂ[X]) ^ (ℓ * i * D) = 1 := by
      rw [show ℓ * i * D = N * (i * ℓ') by rw [hNM, hDdef]; ring, pow_mul, ← map_pow,
        hzN.pow_eq_one, map_one, one_pow]
    rw [hg, h1, one_mul, ← pow_mul, map_add, map_one]
    ring
  have hin : ∀ i, ∏ a ∈ range ℓ, g (ℓ * i + a) = (∏ a ∈ range ℓ', g (ℓ * i + (a + 1))) *
      (X - C ((truncPoly ℂ[X] ℓ m).eval ((C z ^ ℓ) ^ i * X))) := by
    intro i
    rw [hℓdef, Finset.prod_range_succ', ← hℓdef, add_zero, h0 i]
  have hj : ∀ j, (X - C ((truncPoly ℂ[X] ℓ (m + 1)).eval (C z ^ j * X))).comp
      (C (X ^ D) * (1 + X)) = C (X ^ D) * g j := by
    intro j
    rw [truncPoly_succ_eval hℓpos, hDexp, hg]
    simp only [sub_comp, X_comp, C_comp, mul_comp, add_comp, one_comp, mul_pow, ← pow_mul, map_mul, map_add,
      map_one]
    ring
  have hLt : L.map (toComplex M) = C (X ^ D) ^ N * G.map (toComplex M) * Et := by
    have hsub : (C (X ^ ℓ') * (1 + X) : ℤ[X][X]).map (toComplex M) = C (X ^ D) * (1 + X) := by
      simp [toComplex, hDdef, pow_mul]
    have hcomp : (toComplex M).comp (expand ℤ ℓ).toRingHom =
        eval₂RingHom (C.comp (Int.castRingHom ℂ)) (X ^ ℓ ^ (m + 1)) := by
      rw [toComplex_comp_expand, hMdef, ← pow_succ, toComplex]
    rw [hLdef, Polynomial.map_comp, Polynomial.map_map, hcomp, hsub,
      keyPoly_map_eq_prod _ hζN X_ne_zero, Polynomial.prod_comp,
      Finset.prod_congr rfl fun j _ => hj j, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, ← hNdef, hNM, prod_range_mul_eq g ℓ M,
      Finset.prod_congr rfl fun i _ => hin i, Finset.prod_mul_distrib, hGt, hEt]
    ring
  -- division by the monic polynomial `Q_m` over `ℤ`
  have hGm : G.Monic := by rw [hGdef]; exact keyPoly_monic ℓ m
  have hr : L %ₘ G = 0 := by
    apply map_toComplex_injective hM
    rw [Polynomial.map_modByMonic _ hGm, Polynomial.map_zero,
      modByMonic_eq_zero_iff_dvd (hGm.map _), hLt]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hq : (L /ₘ G).map (toComplex M) = C (X ^ D) ^ N * Et := by
    rw [Polynomial.map_divByMonic _ hGm, hLt, mul_comm (C (X ^ D) ^ N : ℂ[X][X]), mul_assoc,
      mul_divByMonic_cancel_left _ (hGm.map _)]
  have hdvd : C (X ^ (ℓ' * N)) ∣ L /ₘ G := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [X_pow_dvd_iff]
    intro d hd
    have hlt : ¬ D * N ≤ M * d := by rw [hDdef]; nlinarith
    have h1 := congrArg (fun p : ℂ[X][X] => (p.coeff i).coeff (M * d)) hq
    simp only [coeff_map] at h1
    rw [toComplex_coeff M hM, ← map_pow, ← pow_mul, coeff_C_mul, coeff_X_pow_mul'] at h1
    simpa [hlt] using h1
  obtain ⟨E, hE⟩ := hdvd
  have hc : (C (toComplex M (X ^ (ℓ' * N))) : ℂ[X][X]) = C (X ^ D) ^ N := by
    rw [← map_pow]
    congr 1
    simp only [toComplex, coe_eval₂RingHom, eval₂_X_pow]
    rw [hDdef, ← pow_mul, ← pow_mul, mul_assoc]
  have hEm : E.map (toComplex M) = Et := by
    have h2 : C (X ^ D) ^ N * E.map (toComplex M) = C (X ^ D) ^ N * Et := by
      rw [← hq, hE, Polynomial.map_mul, Polynomial.map_C, hc]
    exact mul_left_cancel₀ (pow_ne_zero _ (C_ne_zero.2 (pow_ne_zero _ X_ne_zero))) h2
  refine ⟨E, ?_, ?_⟩
  · have h := modByMonic_add_div L G
    rw [hr, zero_add, hE] at h
    rw [← h]
    ring
  · have hpow : ∀ i a : ℕ, z ^ ((ℓ * i + (a + 1)) * D) = (z ^ D) ^ (a + 1) := by
      intro i a
      rw [mul_comm _ D, pow_mul, pow_add, pow_mul (z ^ D) ℓ i, hzD.pow_eq_one, one_pow, one_mul]
    have hin' : ∀ i, ∏ a ∈ range ℓ', (1 - z ^ ((ℓ * i + (a + 1)) * D)) = ((ℓ : ℕ) : ℂ) := by
      intro i
      simp only [hpow i]
      rw [hzD'.prod_one_sub_pow_eq_order, hℓdef, Nat.cast_add, Nat.cast_one]
    have h3 : (((E.eval 0).eval 0 : ℤ) : ℂ) = (Et.eval 0).eval 0 := by
      have h0c := toComplex_coeff M hM (E.coeff 0) 0
      rw [mul_zero] at h0c
      rw [← hEm]
      simp only [← coeff_zero_eq_eval_zero]
      rw [coeff_map, h0c]
    have h4 : (Et.eval 0).eval 0 = ((ℓ : ℕ) : ℂ) ^ M := by
      simp only [hEt, eval_prod, hg, eval_sub, eval_add, eval_one, eval_X, eval_C, eval_mul,
        eval_pow, truncPoly_eval_mul_X_eval_zero hℓ1, add_zero, mul_one]
      rw [Finset.prod_congr rfl fun i _ => hin' i, Finset.prod_const, Finset.card_range]
    exact_mod_cast h3.trans h4

/-- Lemma 14.24.1 over each commutative ring `R`, for `ℓ ≥ 2` and `n ≥ 1`: there is `E_n ∈ R[U][X₁]` with `Q_n(U ^ ℓ; U ^ (ℓ - 1) (1 + X₁)) = U ^ ((ℓ - 1) ℓ ^ n) Q_{n-1}(U; X₁) E_n` and `E_n(0, 0) = ℓ ^ (ℓ ^ (n - 1))`. The handbook states the lemma over `k = F̄_p` for a prime `ℓ ≠ p`. Here `ℓ` need not be prime and `R` is arbitrary. The substitution `u = U ^ ℓ` is `expand R ℓ` on the coefficients, and `E(0, 0)` is `(E.eval 0).eval 0`. -/
theorem exists_reduction_identity (R : Type*) [CommRing R] {ℓ n : ℕ} (hℓ : 1 < ℓ)
    (hn : 1 ≤ n) :
    ∃ E : R[X][X],
      ((keyPoly R ℓ n).map (expand R ℓ).toRingHom).comp (C (X ^ (ℓ - 1)) * (1 + X)) =
        C (X ^ ((ℓ - 1) * ℓ ^ n)) * keyPoly R ℓ (n - 1) * E ∧
      (E.eval 0).eval 0 = (ℓ : R) ^ ℓ ^ (n - 1) := by
  obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨E, hE, hE0⟩ := exists_reduction_int ℓ' m (by omega)
  have hcomm : (mapRingHom (Int.castRingHom R)).comp (expand ℤ (ℓ' + 1)).toRingHom =
      (expand R (ℓ' + 1)).toRingHom.comp (mapRingHom (Int.castRingHom R)) :=
    RingHom.ext fun c => by simp [Polynomial.map_expand]
  refine ⟨E.map (mapRingHom (Int.castRingHom R)), ?_, ?_⟩
  · have h := congrArg (Polynomial.map (mapRingHom (Int.castRingHom R))) hE
    rw [Polynomial.map_comp, Polynomial.map_map, hcomm, ← Polynomial.map_map, keyPoly_map] at h
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X,
      Polynomial.map_C, coe_mapRingHom, Polynomial.map_pow, keyPoly_map] at h
    simpa only [Nat.add_sub_cancel] using h
  · rw [eval_zero_map, coe_mapRingHom, eval_zero_map, hE0]
    simp

/-- If `R` has prime characteristic `p` and `ℓ ≠ p` is a prime, then `ℓ` is a unit of `R`. -/
theorem isUnit_natCast_of_charP (R : Type*) [CommRing R] {p ℓ : ℕ} [CharP R p]
    (hp : p.Prime) (hℓ : ℓ.Prime) (hne : ℓ ≠ p) : IsUnit (ℓ : R) := by
  have hcop : Nat.Coprime ℓ p := (Nat.coprime_primes hℓ hp).2 hne
  have hu : IsUnit (ℓ : ZMod p) := by
    rw [← ZMod.coe_unitOfCoprime ℓ hcop]
    exact Units.isUnit _
  simpa using hu.map (ZMod.castHom (dvd_refl p) R)

/-- Lemma 14.24.1 with the unit claim: if `ℓ` is a unit of `R`, then `E_n(0, 0) = ℓ ^ (ℓ ^ (n - 1))` is a unit of `R`. With `isUnit_natCast_of_charP` this covers `k = F̄_p` and a prime `ℓ ≠ p`, as in the handbook, where the claim is `E_n(0, 0) ≠ 0` in `k`. -/
theorem exists_reduction_identity_isUnit (R : Type*) [CommRing R] {ℓ n : ℕ} (hℓ : 1 < ℓ)
    (hn : 1 ≤ n) (hu : IsUnit (ℓ : R)) :
    ∃ E : R[X][X],
      ((keyPoly R ℓ n).map (expand R ℓ).toRingHom).comp (C (X ^ (ℓ - 1)) * (1 + X)) =
        C (X ^ ((ℓ - 1) * ℓ ^ n)) * keyPoly R ℓ (n - 1) * E ∧
      IsUnit ((E.eval 0).eval 0) := by
  obtain ⟨E, h1, h2⟩ := exists_reduction_identity R hℓ hn
  exact ⟨E, h1, by rw [h2]; exact hu.pow _⟩

end Reduction

end Singularity.T0KummerKeyPolynomials
