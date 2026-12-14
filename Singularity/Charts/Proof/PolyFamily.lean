/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.FiniteType

/-!
# Polynomial families and their vanishing ideals

Item P3 of Lemma AB (Statement C, Section 21.3 of Volume 10) studies words in finitely many polynomial families of letters. This file sets up the objects of that argument.

* `Coords`: coordinates on a monoid `T` with values in a field `κ` over `K₀`, indexed by `ℕ × ι`, with a polynomial multiplication law over `K₀`. For square matrices over twisted polynomials, `coord x (j, i)` is entry `i` of the coefficient of `τ^j`.
* `IsPolyFamily`: a family `(σ → κ) → T` whose coordinates are fixed polynomials over `K₀` in the parameters, with bounded degree.
* `wordFamily`: the family of a word in the letters, with one block of parameters for each position, and `blockWord n m`, the word `(0, 1, …, n − 1)^m`.
* `vanishingIdeal` and `polyRank`: the polynomials in the coordinates that vanish on every value of a family, and the transcendence degree of the quotient.

The main results: words of polynomial letters are polynomial families; over an infinite `κ` the vanishing ideal of a polynomial family is prime; with finitely many coordinates in each degree the quotient is of finite type; and when every letter takes the value `1` at the parameter `0`, the vanishing ideal of a word contains that of any longer word that has it as a sublist, so every word of length `ℓ` has a vanishing ideal containing that of `blockWord n ℓ`, and the block ideals decrease.
-/

namespace Singularity.Charts.AbsorbingWord

open MvPolynomial

/-- Coordinates on a monoid: `coord x (j, i)` is entry `i` of the coefficient of `τ^j`. The
coordinates of a product are fixed polynomials over `K₀` in those of the factors, and the
coordinates of `1` lie in `K₀` and vanish in positive degree. -/
structure Coords (K₀ κ T ι : Type*) [Field K₀] [Field κ] [Algebra K₀ κ] [Monoid T] where
  /-- The coordinates. -/
  coord : T → ℕ × ι → κ
  coord_injective : Function.Injective coord
  /-- The multiplication law: coordinate `c` of `x * y` in terms of the coordinates of `x`
  (left summand) and of `y` (right summand). -/
  mulPoly : ℕ × ι → MvPolynomial ((ℕ × ι) ⊕ (ℕ × ι)) K₀
  coord_mul : ∀ x y c, coord (x * y) c = aeval (Sum.elim (coord x) (coord y)) (mulPoly c)
  /-- The coordinates of `1`. -/
  one : ℕ × ι → K₀
  coord_one : ∀ c, coord 1 c = algebraMap K₀ κ (one c)
  coord_one_of_pos : ∀ c : ℕ × ι, 0 < c.1 → coord 1 c = 0

variable {K₀ κ T ι : Type*} [Field K₀] [Field κ] [Algebra K₀ κ] [Monoid T] (C : Coords K₀ κ T ι)

/-- `x` has τ-degree at most `D`. -/
def Coords.DegLE (x : T) (D : ℕ) : Prop := ∀ c : ℕ × ι, D < c.1 → C.coord x c = 0

/-- The degree is subadditive. -/
def Coords.DegMul : Prop := ∀ x y D D', C.DegLE x D → C.DegLE y D' → C.DegLE (x * y) (D + D')

theorem Coords.degLE_one : C.DegLE 1 0 := fun c hc => C.coord_one_of_pos c hc

theorem Coords.DegLE.mono {C : Coords K₀ κ T ι} {x : T} {D D' : ℕ} (h : C.DegLE x D)
    (hD : D ≤ D') : C.DegLE x D' := fun c hc => h c (hD.trans_lt hc)

/-- A family of bounded degree whose coordinates are fixed polynomials over `K₀`. -/
def IsPolyFamily {σ : Type*} (F : (σ → κ) → T) : Prop :=
  (∃ P : ℕ × ι → MvPolynomial σ K₀, ∀ β c, C.coord (F β) c = aeval β (P c)) ∧
    ∃ D, ∀ β, C.DegLE (F β) D

variable {C}

theorem isPolyFamily_const_one {σ : Type*} : IsPolyFamily C (fun _ : σ → κ => (1 : T)) :=
  ⟨⟨fun c => MvPolynomial.C (C.one c), fun β c => by simp [C.coord_one]⟩,
    ⟨0, fun _ => C.degLE_one⟩⟩

/-- Reparametrizing a polynomial family keeps it polynomial. -/
theorem IsPolyFamily.comp {σ σ' : Type*} {F : (σ → κ) → T} (hF : IsPolyFamily C F)
    (f : σ → σ') : IsPolyFamily C (fun β : σ' → κ => F (β ∘ f)) := by
  obtain ⟨⟨P, hP⟩, D, hD⟩ := hF
  exact ⟨⟨fun c => rename f (P c), fun β c => by rw [hP, aeval_rename]⟩, D, fun β => hD _⟩

/-- The product of two polynomial families is polynomial. -/
theorem IsPolyFamily.mul (hC : C.DegMul) {σ : Type*} {F G : (σ → κ) → T}
    (hF : IsPolyFamily C F) (hG : IsPolyFamily C G) :
    IsPolyFamily C (fun β => F β * G β) := by
  obtain ⟨⟨P, hP⟩, D, hD⟩ := hF
  obtain ⟨⟨Q, hQ⟩, D', hD'⟩ := hG
  refine ⟨⟨fun c => bind₁ (Sum.elim P Q) (C.mulPoly c), fun β c => ?_⟩, D + D',
    fun β => hC _ _ _ _ (hD β) (hD' β)⟩
  rw [C.coord_mul, aeval_bind₁]
  congr 1
  ext (d | d) <;> simp [hP, hQ]

/-- The family of a word in the letters `A`, with the block of parameters `β (t, ·)` at
position `t`. -/
def wordFamily {n : ℕ} {σ : Type*} (A : Fin n → (σ → κ) → T) :
    (w : List (Fin n)) → (Fin w.length × σ → κ) → T
  | [] => fun _ => 1
  | j :: w => fun β =>
      A j (fun s => β (⟨0, Nat.succ_pos _⟩, s)) * wordFamily A w (fun p => β (p.1.succ, p.2))

/-- The parameters of a word `j :: w` from those of the first letter and of `w`. -/
def consParam {σ : Type*} {α : Type*} {l : List α} (a : α) (b : σ → κ)
    (γ : Fin l.length × σ → κ) : Fin (a :: l).length × σ → κ :=
  fun p => Fin.cases (motive := fun _ => κ) (b p.2) (fun t => γ (t, p.2)) p.1

omit [Field κ] in
theorem wordFamily_consParam {n : ℕ} {σ : Type*} (A : Fin n → (σ → κ) → T) (j : Fin n)
    (w : List (Fin n)) (b : σ → κ) (γ : Fin w.length × σ → κ) :
    wordFamily A (j :: w) (consParam j b γ) = A j b * wordFamily A w γ :=
  rfl

omit [Field κ] in
theorem consParam_eta {σ : Type*} {α : Type*} {a : α} {l : List α}
    (β : Fin (a :: l).length × σ → κ) :
    consParam a (fun s => β (⟨0, Nat.succ_pos _⟩, s)) (fun p => β (p.1.succ, p.2)) = β := by
  funext p
  obtain ⟨⟨k, hk⟩, s⟩ := p
  cases k <;> rfl

/-- The block word `(0, 1, …, n − 1)^m`. -/
def blockWord (n m : ℕ) : List (Fin n) := (List.replicate m (List.finRange n)).flatten

theorem blockWord_succ (n m : ℕ) : blockWord n (m + 1) = List.finRange n ++ blockWord n m := by
  simp [blockWord, List.replicate_succ]

/-- The polynomials in the coordinates that vanish on every value of a family. -/
def vanishingIdeal {σ : Type*} (C : Coords K₀ κ T ι) (F : (σ → κ) → T) :
    Ideal (MvPolynomial (ℕ × ι) K₀) where
  carrier := {f | ∀ β, aeval (C.coord (F β)) f = 0}
  add_mem' ha hb β := by simp [ha β, hb β]
  zero_mem' β := by simp
  smul_mem' c x hx β := by simp [hx β]

theorem mem_vanishingIdeal {σ : Type*} {F : (σ → κ) → T} {f : MvPolynomial (ℕ × ι) K₀} :
    f ∈ vanishingIdeal C F ↔ ∀ β, aeval (C.coord (F β)) f = 0 := Iff.rfl

/-- The rank of a family: the transcendence degree over `K₀` of the algebra of its coordinate
polynomials, that is, of the quotient by its vanishing ideal. -/
noncomputable def polyRank {σ : Type*} (C : Coords K₀ κ T ι) (F : (σ → κ) → T) :
    Cardinal :=
  Algebra.trdeg K₀ (MvPolynomial (ℕ × ι) K₀ ⧸ vanishingIdeal C F)

/-- Words of polynomial letters are polynomial families. -/
theorem isPolyFamily_wordFamily (hC : C.DegMul) {n : ℕ} {σ : Type*}
    {A : Fin n → (σ → κ) → T} (hA : ∀ j, IsPolyFamily C (A j)) :
    ∀ w : List (Fin n), IsPolyFamily C (wordFamily A w)
  | [] => isPolyFamily_const_one
  | j :: w => by
    have h0 := (hA j).comp fun s : σ => ((⟨0, Nat.succ_pos w.length⟩ : Fin (w.length + 1)), s)
    have h1 := (isPolyFamily_wordFamily hC hA w).comp
      fun p : Fin w.length × σ => ((p.1.succ : Fin (w.length + 1)), p.2)
    show IsPolyFamily C fun β => A j (fun s => β (⟨0, Nat.succ_pos _⟩, s)) *
      wordFamily A w (fun p => β (p.1.succ, p.2))
    exact h0.mul hC h1

/-- For a polynomial family over an infinite field, the vanishing ideal is the kernel of the
substitution of the coordinate polynomials. -/
theorem vanishingIdeal_eq_ker [Infinite κ] {σ : Type*} {F : (σ → κ) → T}
    {P : ℕ × ι → MvPolynomial σ K₀} (hP : ∀ β c, C.coord (F β) c = aeval β (P c)) :
    vanishingIdeal C F = RingHom.ker (bind₁ P) := by
  ext f
  rw [mem_vanishingIdeal, RingHom.mem_ker]
  have key : ∀ β, aeval (C.coord (F β)) f = aeval β (bind₁ P f) := by
    intro β
    rw [aeval_bind₁]
    have hc : C.coord (F β) = fun c => aeval β (P c) := funext (hP β)
    rw [hc]
  simp only [key]
  constructor
  · intro h
    apply map_injective (algebraMap K₀ κ) (algebraMap K₀ κ).injective
    rw [map_zero]
    apply MvPolynomial.funext
    intro β
    simpa [eval_map, aeval_def] using h β
  · intro h β
    simp [h]

/-- Over an infinite field the vanishing ideal of a polynomial family is prime. -/
theorem vanishingIdeal_isPrime [Infinite κ] {σ : Type*} {F : (σ → κ) → T}
    (hF : IsPolyFamily C F) : (vanishingIdeal C F).IsPrime := by
  obtain ⟨⟨P, hP⟩, -⟩ := hF
  rw [vanishingIdeal_eq_ker hP]
  exact RingHom.ker_isPrime _

/-- With finitely many coordinates in each degree, the coordinate algebra of a family of
bounded degree is of finite type: it is generated by the coordinates up to the degree bound. -/
theorem finiteType_quotient_vanishingIdeal [Finite ι] {σ : Type*} {F : (σ → κ) → T}
    {D : ℕ} (hD : ∀ β, C.DegLE (F β) D) :
    Algebra.FiniteType K₀ (MvPolynomial (ℕ × ι) K₀ ⧸ vanishingIdeal C F) := by
  classical
  let S := {c : ℕ × ι // c.1 ≤ D}
  have : Finite S := by
    have : Finite (Fin (D + 1) × ι) := inferInstance
    refine Finite.of_injective (fun c : S => ((⟨c.1.1, Nat.lt_succ_of_le c.2⟩ : Fin (D + 1)),
      c.1.2)) ?_
    rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨b, i'⟩, hb⟩ h
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  let mk := Ideal.Quotient.mkₐ K₀ (vanishingIdeal C F)
  let g : MvPolynomial S K₀ →ₐ[K₀] _ := aeval fun c : S => mk (X c.1)
  let φ : MvPolynomial (ℕ × ι) K₀ →ₐ[K₀] MvPolynomial S K₀ :=
    aeval fun c => if h : c.1 ≤ D then X ⟨c, h⟩ else 0
  have hφ : g.comp φ = mk := by
    apply algHom_ext
    intro c
    simp only [AlgHom.comp_apply, φ, aeval_X]
    split_ifs with h
    · simp [g]
    · rw [map_zero, eq_comm]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      intro β
      simpa using hD β c (not_le.mp h)
  refine Algebra.FiniteType.of_surjective g fun q => ?_
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective K₀ _ q
  exact ⟨φ f, by rw [← AlgHom.comp_apply, hφ]⟩

/-- If every letter is `1` at the parameter `0`, each value of a word is a value of any word
that contains it as a sublist, with the other slots at `0`. -/
theorem exists_wordFamily_eq_of_sublist {n : ℕ} {σ : Type*} {A : Fin n → (σ → κ) → T}
    (h0 : ∀ j, A j 0 = 1) {w v : List (Fin n)} (hwv : w.Sublist v) :
    ∀ β, ∃ β', wordFamily A v β' = wordFamily A w β := by
  induction hwv with
  | slnil => exact fun β => ⟨β, rfl⟩
  | @cons l₁ l₂ a _ ih =>
    intro β
    obtain ⟨γ, hγ⟩ := ih β
    exact ⟨consParam a 0 γ, by rw [wordFamily_consParam, h0, one_mul, hγ]⟩
  | @cons_cons l₁ l₂ a _ ih =>
    intro β
    obtain ⟨γ, hγ⟩ := ih (fun p => β (p.1.succ, p.2))
    exact ⟨consParam a (fun s => β (⟨0, Nat.succ_pos _⟩, s)) γ,
      by rw [wordFamily_consParam, hγ]; rfl⟩

/-- The vanishing ideal of a word contains that of any word containing it as a sublist. -/
theorem vanishingIdeal_le_of_sublist {n : ℕ} {σ : Type*} {A : Fin n → (σ → κ) → T}
    (h0 : ∀ j, A j 0 = 1) {w v : List (Fin n)} (hwv : w.Sublist v) :
    vanishingIdeal C (wordFamily A v) ≤ vanishingIdeal C (wordFamily A w) := by
  intro f hf β
  obtain ⟨β', hβ'⟩ := exists_wordFamily_eq_of_sublist h0 hwv β
  rw [← hβ']
  exact hf β'

theorem sublist_blockWord {n : ℕ} : ∀ w : List (Fin n), w.Sublist (blockWord n w.length)
  | [] => List.nil_sublist _
  | j :: w => by
    rw [List.length_cons, blockWord_succ]
    exact (List.singleton_sublist.mpr (List.mem_finRange j)).append (sublist_blockWord w)

/-- A word is a block word with the unused slots at `0`, so the block ideal is contained in
the ideal of the word. -/
theorem vanishingIdeal_blockWord_le {n : ℕ} {σ : Type*} {A : Fin n → (σ → κ) → T}
    (h0 : ∀ j, A j 0 = 1) (w : List (Fin n)) :
    vanishingIdeal C (wordFamily A (blockWord n w.length)) ≤ vanishingIdeal C (wordFamily A w) :=
  vanishingIdeal_le_of_sublist h0 (sublist_blockWord w)

/-- The block ideals decrease. -/
theorem vanishingIdeal_blockWord_succ_le {n : ℕ} {σ : Type*} {A : Fin n → (σ → κ) → T}
    (h0 : ∀ j, A j 0 = 1) (m : ℕ) :
    vanishingIdeal C (wordFamily A (blockWord n (m + 1))) ≤
      vanishingIdeal C (wordFamily A (blockWord n m)) := by
  apply vanishingIdeal_le_of_sublist h0
  rw [blockWord_succ]
  exact List.sublist_append_right _ _

/-- A larger vanishing ideal gives a smaller rank. -/
theorem polyRank_le_of_le {σ σ' : Type*} {F : (σ → κ) → T} {G : (σ' → κ) → T}
    (h : vanishingIdeal C F ≤ vanishingIdeal C G) : polyRank C G ≤ polyRank C F :=
  trdeg_le_of_surjective (Ideal.Quotient.factorₐ K₀ h) (Ideal.Quotient.factor_surjective h)

end Singularity.Charts.AbsorbingWord
