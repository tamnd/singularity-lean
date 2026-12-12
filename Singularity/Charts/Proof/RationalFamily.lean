/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.AbsorbingWord

/-!
# Rational families of letters

Item P3 of Lemma AB (Statement C, Section 21.3 of Volume 10) is stated on main for polynomial families of letters. The untwisted letters of Lemma AB are rational: the torus flows of Definition 20.2.7 act on the graded lines by `1 + a` and its inverse, so their coordinates have powers of a polynomial `h` with `h(0) = 1` as denominators. Over an algebraically closed field a polynomial family of units is constant, so this case does not reduce to the polynomial one. Clearing denominators letter by letter does not work either, since scalars do not commute with `τ`.

This file sets up rational families.

* `IsRatFamily C h F`: where `h` does not vanish, the coordinates of `F` are fixed polynomials over `K₀` divided by powers of `h`. Every value of `F` is taken at such a point, and the degree is bounded. The vanishing ideal and the rank are those of main.
* `IsPolyFamily` is the case `h = 1` (`isRatFamily_one_iff`).
* Density (`eq_zero_of_aeval_eq_zero_of_ne`): over an infinite field, a polynomial that vanishes wherever `h ≠ 0` is zero. So the vanishing ideal of a rational family is prime, and restricting a polynomial family to the points where `h ≠ 0` changes neither its vanishing ideal nor its rank.
* Words in rational letters are rational, with the product of the denominators of the letters as denominator.
* `patch h β₀ F` replaces the values of a family where `h` vanishes by its value at `β₀`. This turns letters given only where `h ≠ 0` into rational families without changing their words there.
-/

namespace Singularity.Charts.AbsorbingWord

open MvPolynomial

variable {K₀ κ T ι : Type*} [Field K₀] [Field κ] [Algebra K₀ κ] [Monoid T] {C : Coords K₀ κ T ι}

/-- Density over `κ`: a polynomial that vanishes wherever `h ≠ 0` is zero. -/
theorem eq_zero_of_eval_eq_zero_of_ne [Infinite κ] {σ : Type*} {f h : MvPolynomial σ κ}
    (hh : h ≠ 0) (hf : ∀ β, eval β h ≠ 0 → eval β f = 0) : f = 0 := by
  have hfh : f * h = 0 := MvPolynomial.funext fun β => by
    rw [map_mul, map_zero]
    by_cases hβ : eval β h = 0
    · rw [hβ, mul_zero]
    · rw [hf β hβ, zero_mul]
  exact (mul_eq_zero.mp hfh).resolve_right hh

theorem eval_map_algebraMap {σ : Type*} (β : σ → κ) (p : MvPolynomial σ K₀) :
    eval β (map (algebraMap K₀ κ) p) = aeval β p := by
  rw [eval_map, aeval_def]

theorem map_algebraMap_ne_zero {σ : Type*} {h : MvPolynomial σ K₀} (hh : h ≠ 0) :
    map (algebraMap K₀ κ) h ≠ 0 := fun h0 =>
  hh (map_injective _ (algebraMap K₀ κ).injective (by rw [h0, map_zero]))

/-- Density over `K₀`: a polynomial that vanishes at every point of `κ` where `h ≠ 0` is zero. -/
theorem eq_zero_of_aeval_eq_zero_of_ne [Infinite κ] {σ : Type*} {f h : MvPolynomial σ K₀}
    (hh : h ≠ 0) (hf : ∀ β : σ → κ, aeval β h ≠ 0 → aeval β f = 0) : f = 0 := by
  apply map_injective (algebraMap K₀ κ) (algebraMap K₀ κ).injective
  rw [map_zero]
  refine eq_zero_of_eval_eq_zero_of_ne (map_algebraMap_ne_zero hh) fun β hβ => ?_
  rw [eval_map_algebraMap] at hβ ⊢
  exact hf β hβ

/-- Clearing denominators: if `x i * h(β) ^ k i = P i (β)` for every `i`, then for each
polynomial `Φ` over `K₀` some power of `h(β)` times `Φ(x)` is a fixed polynomial in `β`. -/
theorem exists_mul_pow_eq_aeval {σ I : Type*} (h : MvPolynomial σ K₀)
    (P : I → MvPolynomial σ K₀) (k : I → ℕ) (Φ : MvPolynomial I K₀) :
    ∃ (m : ℕ) (Ψ : MvPolynomial σ K₀), ∀ (β : σ → κ) (x : I → κ),
      (∀ i, x i * aeval β h ^ k i = aeval β (P i)) → aeval x Φ * aeval β h ^ m = aeval β Ψ := by
  induction Φ using MvPolynomial.induction_on with
  | C a => exact ⟨0, MvPolynomial.C a, fun β x _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨m, Ψ, hΨ⟩ := hp
    obtain ⟨m', Ψ', hΨ'⟩ := hq
    refine ⟨m + m', Ψ * h ^ m' + Ψ' * h ^ m, fun β x hx => ?_⟩
    rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, ← hΨ β x hx, ← hΨ' β x hx]
    ring
  | mul_X p i hp =>
    obtain ⟨m, Ψ, hΨ⟩ := hp
    refine ⟨m + k i, Ψ * P i, fun β x hx => ?_⟩
    rw [map_mul, map_mul, aeval_X, ← hΨ β x hx, ← hx i]
    ring

/-- A rational family: where `h ≠ 0` its coordinates are fixed polynomials over `K₀` divided by
powers of `h`; its degree is bounded; and each of its values is taken at a point where `h ≠ 0`. -/
def IsRatFamily {σ : Type*} (C : Coords K₀ κ T ι) (h : MvPolynomial σ K₀)
    (F : (σ → κ) → T) : Prop :=
  (∃ (P : ℕ × ι → MvPolynomial σ K₀) (k : ℕ × ι → ℕ), ∀ β c, aeval β h ≠ 0 →
      C.coord (F β) c * aeval β h ^ k c = aeval β (P c)) ∧
    (∃ D, ∀ β, C.DegLE (F β) D) ∧ ∀ β, ∃ β', aeval β' h ≠ 0 ∧ F β' = F β

theorem IsPolyFamily.isRatFamily {σ : Type*} {F : (σ → κ) → T} (hF : IsPolyFamily C F) :
    IsRatFamily C (1 : MvPolynomial σ K₀) F := by
  obtain ⟨⟨P, hP⟩, hD⟩ := hF
  exact ⟨⟨P, fun _ => 0, fun β c _ => by rw [pow_zero, mul_one, hP]⟩, hD,
    fun β => ⟨β, by simp, rfl⟩⟩

/-- The polynomial families are the rational families with denominator `1`. -/
theorem isRatFamily_one_iff {σ : Type*} {F : (σ → κ) → T} :
    IsRatFamily C (1 : MvPolynomial σ K₀) F ↔ IsPolyFamily C F :=
  ⟨fun ⟨⟨P, _, hP⟩, hD, _⟩ => ⟨⟨P, fun β c => by simpa using hP β c (by simp)⟩, hD⟩,
    IsPolyFamily.isRatFamily⟩

/-- Membership in the vanishing ideal of a rational family, after clearing denominators. -/
theorem mem_vanishingIdeal_iff_of_isRatFamily [Infinite κ] {σ : Type*} {h : MvPolynomial σ K₀}
    (hh : h ≠ 0) {F : (σ → κ) → T} (hgood : ∀ β, ∃ β', aeval β' h ≠ 0 ∧ F β' = F β)
    {P : ℕ × ι → MvPolynomial σ K₀} {k : ℕ × ι → ℕ}
    (hP : ∀ β c, aeval β h ≠ 0 → C.coord (F β) c * aeval β h ^ k c = aeval β (P c))
    {f : MvPolynomial (ℕ × ι) K₀} {m : ℕ} {Ψ : MvPolynomial σ K₀}
    (hΨ : ∀ (β : σ → κ) (x : ℕ × ι → κ), (∀ c, x c * aeval β h ^ k c = aeval β (P c)) →
      aeval x f * aeval β h ^ m = aeval β Ψ) :
    f ∈ vanishingIdeal C F ↔ Ψ = 0 := by
  refine ⟨fun hf => eq_zero_of_aeval_eq_zero_of_ne (κ := κ) hh fun β hβ => ?_, fun hΨ0 β => ?_⟩
  · rw [← hΨ β _ (hP β · hβ), hf β, zero_mul]
  · obtain ⟨β', hβ', he⟩ := hgood β
    rw [← he]
    have := hΨ β' _ (hP β' · hβ')
    rw [hΨ0, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ hβ')

/-- Over an infinite field the vanishing ideal of a rational family is prime. -/
theorem vanishingIdeal_isPrime_of_isRatFamily [Infinite κ] {σ : Type*}
    {h : MvPolynomial σ K₀} (hh : h ≠ 0) {F : (σ → κ) → T} (hF : IsRatFamily C h F) :
    (vanishingIdeal C F).IsPrime := by
  obtain ⟨⟨P, k, hP⟩, -, hgood⟩ := hF
  refine ⟨fun h1 => ?_, fun {f g} hfg => ?_⟩
  · have := mem_vanishingIdeal.mp ((Ideal.eq_top_iff_one _).mp h1) 0
    simp at this
  obtain ⟨m, Ψ, hΨ⟩ := exists_mul_pow_eq_aeval (κ := κ) h P k f
  obtain ⟨m', Ψ', hΨ'⟩ := exists_mul_pow_eq_aeval (κ := κ) h P k g
  have hmul : ∀ (β : σ → κ) (x : ℕ × ι → κ), (∀ c, x c * aeval β h ^ k c = aeval β (P c)) →
      aeval x (f * g) * aeval β h ^ (m + m') = aeval β (Ψ * Ψ') := by
    intro β x hx
    rw [map_mul, map_mul, ← hΨ β x hx, ← hΨ' β x hx]
    ring
  rw [mem_vanishingIdeal_iff_of_isRatFamily hh hgood hP hmul] at hfg
  rw [mem_vanishingIdeal_iff_of_isRatFamily hh hgood hP hΨ,
    mem_vanishingIdeal_iff_of_isRatFamily hh hgood hP hΨ']
  exact mul_eq_zero.mp hfg

/-- Density for polynomial families: the values where `h ≠ 0` have the same vanishing ideal as all
values. -/
theorem vanishingIdeal_le_of_isPolyFamily [Infinite κ] {σ : Type*} {F : (σ → κ) → T}
    (hF : IsPolyFamily C F) {h : MvPolynomial σ K₀} (hh : h ≠ 0) {f : MvPolynomial (ℕ × ι) K₀}
    (hf : ∀ β, aeval β h ≠ 0 → aeval (C.coord (F β)) f = 0) : f ∈ vanishingIdeal C F := by
  obtain ⟨⟨P, hP⟩, -⟩ := hF
  rw [vanishingIdeal_eq_ker hP, RingHom.mem_ker]
  refine eq_zero_of_aeval_eq_zero_of_ne (κ := κ) hh fun β hβ => ?_
  rw [aeval_bind₁]
  exact (congrArg (aeval · f) (funext fun c => (hP β c).symm)).trans (hf β hβ)

/-- The denominator of a word of length `n`: the product of `h` at each position. -/
noncomputable def wordDen {σ : Type*} (h : MvPolynomial σ K₀) :
    (n : ℕ) → MvPolynomial (Fin n × σ) K₀
  | 0 => 1
  | n + 1 => rename (fun s => ((⟨0, Nat.succ_pos n⟩ : Fin (n + 1)), s)) h *
      rename (fun p : Fin n × σ => (p.1.succ, p.2)) (wordDen h n)

theorem aeval_wordDen_succ {σ : Type*} (h : MvPolynomial σ K₀) (n : ℕ)
    (β : Fin (n + 1) × σ → κ) :
    aeval β (wordDen h (n + 1)) =
      aeval (fun s => β (⟨0, Nat.succ_pos n⟩, s)) h *
        aeval (fun p : Fin n × σ => β (p.1.succ, p.2)) (wordDen h n) := by
  rw [wordDen, map_mul, aeval_rename, aeval_rename]
  rfl

theorem wordDen_ne_zero {σ : Type*} {h : MvPolynomial σ K₀} (hh : h ≠ 0) :
    ∀ n, wordDen h n ≠ 0
  | 0 => one_ne_zero
  | n + 1 => mul_ne_zero
      ((map_ne_zero_iff _ (rename_injective _ fun _ _ e => (Prod.mk.inj e).2)).mpr hh)
      ((map_ne_zero_iff _ (rename_injective _ fun _ _ e => Prod.ext
        (Fin.succ_injective _ (Prod.mk.inj e).1) (Prod.mk.inj e).2)).mpr (wordDen_ne_zero hh n))

/-- Words in rational letters are rational, with denominator `wordDen h`. -/
theorem isRatFamily_wordFamily (hC : C.DegMul) {n : ℕ} {σ : Type*} {h : MvPolynomial σ K₀}
    {A : Fin n → (σ → κ) → T} (hA : ∀ j, IsRatFamily C h (A j)) (w : List (Fin n)) :
    IsRatFamily C (wordDen h w.length) (wordFamily A w) := by
  choose P k hP using fun j => (hA j).1
  choose D hD using fun j => (hA j).2.1
  choose g hg hgA using fun j => (hA j).2.2
  refine ⟨?_, ⟨w.length * Finset.univ.sup D, degLE_wordFamily hC
    (fun j β => (hD j β).mono (Finset.le_sup (Finset.mem_univ j))) w⟩, ?_⟩
  · induction w with
    | nil => exact ⟨fun c => MvPolynomial.C (C.one c), fun _ => 0,
        fun β c _ => by simp [wordFamily, C.coord_one]⟩
    | cons j w ih =>
      obtain ⟨Q, l, hQ⟩ := ih
      choose m Ψ hΨ using fun c => exists_mul_pow_eq_aeval (κ := κ) (wordDen h (w.length + 1))
        (Sum.elim (fun d => rename (fun s => ((⟨0, Nat.succ_pos _⟩ : Fin (w.length + 1)), s))
            (P j d) * rename (fun p : Fin w.length × σ => (p.1.succ, p.2)) (wordDen h _) ^ k j d)
          (fun d => rename (fun p : Fin w.length × σ => (p.1.succ, p.2)) (Q d) *
            rename (fun s => ((⟨0, Nat.succ_pos _⟩ : Fin (w.length + 1)), s)) h ^ l d))
        (Sum.elim (k j) l) (C.mulPoly c)
      refine ⟨Ψ, m, fun β c hβ => ?_⟩
      have hβ' : aeval β (wordDen h (w.length + 1)) ≠ 0 := hβ
      rw [aeval_wordDen_succ] at hβ'
      show C.coord (A j (fun s => β (⟨0, Nat.succ_pos _⟩, s)) *
        wordFamily A w (fun p => β (p.1.succ, p.2))) c *
          aeval β (wordDen h (w.length + 1)) ^ m c = _
      rw [C.coord_mul]
      refine hΨ c β _ fun i => ?_
      rw [aeval_wordDen_succ]
      rcases i with d | d
      · simp only [Sum.elim_inl, map_mul, map_pow, aeval_rename]
        rw [mul_pow, ← mul_assoc, hP j _ d (left_ne_zero_of_mul hβ')]
        rfl
      · simp only [Sum.elim_inr, map_mul, map_pow, aeval_rename]
        rw [mul_pow, mul_comm (_ ^ l d), ← mul_assoc, hQ _ d (right_ne_zero_of_mul hβ')]
        rfl
  · induction w with
    | nil => exact fun β => ⟨β, by simp [wordDen], rfl⟩
    | cons j w ih =>
      intro β
      obtain ⟨γ, hγ, hγw⟩ := ih fun p => β (p.1.succ, p.2)
      refine ⟨consParam j (g j fun s => β (⟨0, Nat.succ_pos _⟩, s)) γ, ?_, ?_⟩
      · show aeval _ (wordDen h (w.length + 1)) ≠ 0
        rw [aeval_wordDen_succ]
        exact mul_ne_zero (hg j _) hγ
      · rw [wordFamily_consParam, hγw, hgA]
        rfl

open Classical in
/-- The family that agrees with `F` where `h ≠ 0` and takes the value `F β₀` elsewhere. -/
noncomputable def patch {σ : Type*} (h : MvPolynomial σ K₀) (β₀ : σ → κ) (F : (σ → κ) → T) :
    (σ → κ) → T :=
  fun β => if aeval β h ≠ 0 then F β else F β₀

omit [Monoid T] in
theorem patch_of_ne {σ : Type*} {h : MvPolynomial σ K₀} {β₀ : σ → κ} {F : (σ → κ) → T}
    {β : σ → κ} (hβ : aeval β h ≠ 0) : patch h β₀ F β = F β := by
  simp [patch, hβ]

omit [Monoid T] in
theorem patch_of_eq {σ : Type*} {h : MvPolynomial σ K₀} {β₀ : σ → κ} {F : (σ → κ) → T}
    {β : σ → κ} (hβ : aeval β h = 0) : patch h β₀ F β = F β₀ := by
  simp [patch, hβ]

/-- Letters given where `h ≠ 0`, with rational coordinates and bounded degree there, become
rational families after patching at a point `β₀` with `h(β₀) ≠ 0`. -/
theorem isRatFamily_patch {σ : Type*} {h : MvPolynomial σ K₀} {β₀ : σ → κ}
    (h₀ : aeval β₀ h ≠ 0) {F : (σ → κ) → T} {P : ℕ × ι → MvPolynomial σ K₀} {k : ℕ × ι → ℕ}
    (hP : ∀ β c, aeval β h ≠ 0 → C.coord (F β) c * aeval β h ^ k c = aeval β (P c)) {D : ℕ}
    (hD : ∀ β, aeval β h ≠ 0 → C.DegLE (F β) D) : IsRatFamily C h (patch h β₀ F) := by
  have hval : ∀ β, ∃ β', aeval β' h ≠ 0 ∧ patch h β₀ F β = F β' := fun β => by
    by_cases hβ : aeval β h = 0
    · exact ⟨β₀, h₀, patch_of_eq hβ⟩
    · exact ⟨β, hβ, patch_of_ne hβ⟩
  refine ⟨⟨P, k, fun β c hβ => by rw [patch_of_ne hβ]; exact hP β c hβ⟩,
    ⟨D, fun β => ?_⟩, fun β => ?_⟩
  · obtain ⟨β', hβ', he⟩ := hval β
    rw [he]
    exact hD β' hβ'
  · obtain ⟨β', hβ', he⟩ := hval β
    exact ⟨β', hβ', (patch_of_ne hβ').trans he.symm⟩

/-- Density: restricting a polynomial family to the points where `h ≠ 0` does not change its
vanishing ideal, hence not its rank. -/
theorem vanishingIdeal_patch_of_isPolyFamily [Infinite κ] {σ : Type*} {F : (σ → κ) → T}
    (hF : IsPolyFamily C F) {h : MvPolynomial σ K₀} (hh : h ≠ 0) (β₀ : σ → κ) :
    vanishingIdeal C (patch h β₀ F) = vanishingIdeal C F := by
  refine le_antisymm (fun f hf => vanishingIdeal_le_of_isPolyFamily hF hh fun β hβ => ?_)
    (vanishingIdeal_le_of_forall_exists fun β => ?_)
  · rw [← patch_of_ne (β₀ := β₀) (F := F) hβ]
    exact hf β
  · by_cases hβ : aeval β h = 0
    · exact ⟨β₀, (patch_of_eq hβ).symm⟩
    · exact ⟨β, (patch_of_ne hβ).symm⟩

theorem polyRank_patch_of_isPolyFamily [Infinite κ] {σ : Type*} {F : (σ → κ) → T}
    (hF : IsPolyFamily C F) {h : MvPolynomial σ K₀} (hh : h ≠ 0) (β₀ : σ → κ) :
    polyRank C (patch h β₀ F) = polyRank C F := by
  rw [polyRank, polyRank, vanishingIdeal_patch_of_isPolyFamily hF hh β₀]

/-- Patching the letters does not change a word where its denominator does not vanish. -/
theorem wordFamily_patch {n : ℕ} {σ : Type*} {h : MvPolynomial σ K₀} {β₀ : σ → κ}
    (A : Fin n → (σ → κ) → T) :
    ∀ (w : List (Fin n)) (β : Fin w.length × σ → κ), aeval β (wordDen h w.length) ≠ 0 →
      wordFamily (fun j => patch h β₀ (A j)) w β = wordFamily A w β
  | [], _, _ => rfl
  | j :: w, β, hβ => by
    have hβ' : aeval β (wordDen h (w.length + 1)) ≠ 0 := hβ
    rw [aeval_wordDen_succ] at hβ'
    show patch h β₀ (A j) _ * _ = A j _ * _
    rw [patch_of_ne (left_ne_zero_of_mul hβ'), wordFamily_patch A w _ (right_ne_zero_of_mul hβ')]

end Singularity.Charts.AbsorbingWord
