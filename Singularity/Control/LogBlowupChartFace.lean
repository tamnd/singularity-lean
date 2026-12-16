/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.LogBlowupChartTensor
import Singularity.Scheme.ToricLogChart

/-!
# The face of a chart of the log blowup at a prime

Let `R` be a local ring with a log chart `C`, a toric monoid `Q ⊆ ℤ^r` and monomials `e^a`, and let `B_j = R[e^c : c ∈ P_j]` be a chart of the normalized log blowup of `R` along `(e^{q_1}, …, e^{q_n})` (`LogBlowup.chartAlg`). Fix a prime `𝔮` of `B_j`. This file builds the monoid and the monomials of the log chart of `(B_j)_𝔮`, as in the proof of Proposition 9.1.2(c) of Volume 10 of the handbook (Kato [Kat94, (10.3)], Nizioł [Niz06, 4.3]).

* The monomials of `P_j` outside `𝔮` form a face `F` of `P_j` (`LogBlowup.face`), since `𝔮` is prime. Let `L = F - F` (`LogBlowup.faceLattice`). Then `P_j ∩ L = F`, and `L` is saturated in `ℤ^r` because `P_j` is.
* So `ℤ^r = L ⊕ ℤ^d` (`Singularity.Toric.exists_splitting`): there are `φ : ℤ^r → ℤ^d` with kernel `L` and a section `s` of `φ`. The monoid of the chart is `Q' = φ(P_j)` (`LogBlowup.chartAtMonoid`), a toric monoid of rank `d`.
* The localization of `B_j` at the monomials of `F` is `B' = R[e^c : c ∈ P_j + L]` (`LogBlowup.faceLocAlg`), and `(B_j)_𝔮` is a localization of `B'` at a prime. The monomial of `a ∈ Q'` is the image of `e^{s(a)} ∈ B'` (`LogBlowup.chartAtMono`). For `a ≠ 0` it is not a unit: `s(a) = c + l` with `c ∈ P_j \ F` and `l ∈ L`, so `e^{s(a)}` is `e^c ∈ 𝔮` times a unit.
* For `a₀` in the interior of `Q`, `φ(a₀)` lies in the interior of `Q'`, and `e^{a₀}` is `e^{s(φ(a₀))}` times a unit, since `a₀ - s(φ(a₀)) ∈ L`.

## Main definitions

* `LogBlowup.face C q j 𝔮`: the face `F = {c ∈ P_j : e^c ∉ 𝔮}`.
* `LogBlowup.faceLattice C q j 𝔮`: the lattice `L = F - F`.
* `LogBlowup.faceLocMonoid C q j 𝔮` and `LogBlowup.faceLocAlg C q j 𝔮`: the monoid `P_j + L` and the ring `B' = R[e^c : c ∈ P_j + L]`.
* `LogBlowup.chartAtMonoid C q j 𝔮` and `LogBlowup.chartAtMono C q j 𝔮`: the monoid `Q' = φ(P_j)` and its monomials in `(B_j)_𝔮`.

## Main results

* `LogBlowup.isToricMonoid_chartAtMonoid`: `Q'` is a toric monoid.
* `LogBlowup.isLocalization_faceLocAlg`: `B'` is the localization of `B_j` at the monomials of `F`.
* `LogBlowup.not_isUnit_chartAtMono` and `LogBlowup.chartAtMono_mem_nonZeroDivisors`: the monomials of `Q' \ 0` are non-units, and all monomials are non-zero-divisors when `R` is a domain.
* `LogBlowup.radical_map_eq_span_chartAtMono`: `√(P (B_j)_𝔮) = √(e^{φ(a₀)})` for an interior element `φ(a₀)` of `Q'`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity

namespace LogBlowup

open LogChart IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R] {P : Ideal R} (C : LogChart R P) {n : ℕ}
  (q : Fin n → C.monoid) (j : Fin n)

/-- The monomial `e^c` of `B_j`, for `c ∈ P_j`. -/
noncomputable def chartMono {c : Fin C.rank → ℤ} (hc : c ∈ chartMonoid C q j) : chartAlg C q j :=
  ⟨C.locMono c, locMono_mem_monoAlg hc⟩

variable {C q j} in
theorem chartMono_add {c d : Fin C.rank → ℤ} (hc : c ∈ chartMonoid C q j)
    (hd : d ∈ chartMonoid C q j) :
    chartMono C q j (add_mem hc hd) = chartMono C q j hc * chartMono C q j hd :=
  Subtype.ext (C.locMono_add c d)

theorem coe_chartMono {c : Fin C.rank → ℤ} (hc : c ∈ chartMonoid C q j) :
    (chartMono C q j hc : Localization C.monoSubmonoid) = C.locMono c :=
  rfl

theorem chartMono_zero : chartMono C q j (zero_mem _) = 1 :=
  Subtype.ext C.locMono_zero

/-- On `Q`, `e^a` is the image of the monomial of `R`. -/
theorem chartMono_coe (a : C.monoid) :
    chartMono C q j (monoid_le_chartMonoid C q j a.2) = algebraMap R (chartAlg C q j) (C.mono a) :=
  Subtype.ext (C.locMono_coe a)

variable (𝔮 : Ideal (chartAlg C q j)) [𝔮.IsPrime]

/-- The face `F = {c ∈ P_j : e^c ∉ 𝔮}` of `P_j` at the prime `𝔮` of `B_j`. -/
def face : AddSubmonoid (Fin C.rank → ℤ) where
  carrier := {c | ∃ hc : c ∈ chartMonoid C q j, chartMono C q j hc ∉ 𝔮}
  zero_mem' := ⟨zero_mem _, by
    rw [chartMono_zero]
    exact fun h => ‹𝔮.IsPrime›.ne_top ((Ideal.eq_top_iff_one _).2 h)⟩
  add_mem' := by
    rintro c d ⟨hc, hc'⟩ ⟨hd, hd'⟩
    refine ⟨add_mem hc hd, ?_⟩
    rw [chartMono_add hc hd]
    exact fun h => (‹𝔮.IsPrime›.mem_or_mem h).elim hc' hd'

variable {C q j 𝔮}

theorem mem_face {c : Fin C.rank → ℤ} :
    c ∈ face C q j 𝔮 ↔ ∃ hc : c ∈ chartMonoid C q j, chartMono C q j hc ∉ 𝔮 :=
  Iff.rfl

theorem face_le : face C q j 𝔮 ≤ chartMonoid C q j :=
  fun _ h => (mem_face.1 h).1

/-- `F` is a face of `P_j`: if `c, d ∈ P_j` and `c + d ∈ F`, then `c ∈ F`. -/
theorem mem_face_of_add_mem {c d : Fin C.rank → ℤ} (hc : c ∈ chartMonoid C q j)
    (hd : d ∈ chartMonoid C q j) (h : c + d ∈ face C q j 𝔮) : c ∈ face C q j 𝔮 := by
  obtain ⟨hcd, hcd'⟩ := mem_face.1 h
  refine ⟨hc, fun h' => hcd' ?_⟩
  have e : chartMono C q j hcd = chartMono C q j hc * chartMono C q j hd := chartMono_add hc hd
  rw [e]
  exact Ideal.mul_mem_right _ _ h'

variable (C q j 𝔮)

/-- The lattice `L = F - F` of the face `F`. -/
def faceLattice : AddSubgroup (Fin C.rank → ℤ) where
  carrier := {c | ∃ f₁ ∈ face C q j 𝔮, ∃ f₂ ∈ face C q j 𝔮, f₁ - f₂ = c}
  zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, sub_zero 0⟩
  add_mem' := by
    rintro _ _ ⟨a₁, ha₁, a₂, ha₂, rfl⟩ ⟨b₁, hb₁, b₂, hb₂, rfl⟩
    exact ⟨a₁ + b₁, add_mem ha₁ hb₁, a₂ + b₂, add_mem ha₂ hb₂, by abel⟩
  neg_mem' := by
    rintro _ ⟨a₁, ha₁, a₂, ha₂, rfl⟩
    exact ⟨a₂, ha₂, a₁, ha₁, by abel⟩

variable {C q j 𝔮}

theorem mem_faceLattice {c : Fin C.rank → ℤ} :
    c ∈ faceLattice C q j 𝔮 ↔ ∃ f₁ ∈ face C q j 𝔮, ∃ f₂ ∈ face C q j 𝔮, f₁ - f₂ = c :=
  Iff.rfl

theorem face_le_faceLattice {c : Fin C.rank → ℤ} (hc : c ∈ face C q j 𝔮) :
    c ∈ faceLattice C q j 𝔮 :=
  ⟨c, hc, 0, zero_mem _, sub_zero c⟩

/-- `P_j ∩ L = F`. -/
theorem mem_face_of_mem_faceLattice {c : Fin C.rank → ℤ} (hc : c ∈ chartMonoid C q j)
    (hL : c ∈ faceLattice C q j 𝔮) : c ∈ face C q j 𝔮 := by
  obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := mem_faceLattice.1 hL
  refine mem_face_of_add_mem hc (face_le hf₂) ?_
  rwa [sub_add_cancel]

/-- `L` is saturated: if `m c ∈ L` with `m > 0`, then `c ∈ L`. Write `m c = f₁ - f₂`. Then `m (c + f₂) = f₁ + (m - 1) f₂ ∈ F`, so `c + f₂ ∈ P_j` since `P_j` is saturated, and `c + f₂ ∈ F` since `F` is a face. -/
theorem mem_faceLattice_of_nsmul_mem {m : ℕ} {c : Fin C.rank → ℤ} (hm : 0 < m)
    (h : m • c ∈ faceLattice C q j 𝔮) : c ∈ faceLattice C q j 𝔮 := by
  obtain ⟨f₁, hf₁, f₂, hf₂, he⟩ := mem_faceLattice.1 h
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have e : (k + 1) • (c + f₂) = f₁ + k • f₂ := by
    rw [smul_add, ← he, succ_nsmul]
    abel
  have hF : (k + 1) • (c + f₂) ∈ face C q j 𝔮 := by
    rw [e]
    exact add_mem hf₁ (AddSubmonoid.nsmul_mem _ hf₂ k)
  have hcP : c + f₂ ∈ chartMonoid C q j :=
    (isToricMonoid_chartMonoid C q j).saturated (k + 1) _ k.succ_pos (face_le hF)
  rw [succ_nsmul, add_comm] at hF
  have hcF := mem_face_of_add_mem hcP (AddSubmonoid.nsmul_mem _ hcP k) hF
  exact ⟨c + f₂, hcF, f₂, hf₂, add_sub_cancel_right c f₂⟩

theorem mem_faceLattice_of_smul_mem {m : ℤ} {c : Fin C.rank → ℤ} (hm : m ≠ 0)
    (h : m • c ∈ faceLattice C q j 𝔮) : c ∈ faceLattice C q j 𝔮 := by
  have hn : 0 < m.natAbs := Int.natAbs_pos.2 hm
  rcases Int.natAbs_eq m with e | e <;> rw [e] at h
  · rw [natCast_zsmul] at h
    exact mem_faceLattice_of_nsmul_mem hn h
  · rw [neg_smul, neg_mem_iff, natCast_zsmul] at h
    exact mem_faceLattice_of_nsmul_mem hn h

variable (C q j 𝔮)

/-- The monoid `P_j + L` of the localization of `P_j` at its face `F`. -/
def faceLocMonoid : AddSubmonoid (Fin C.rank → ℤ) :=
  chartMonoid C q j ⊔ (faceLattice C q j 𝔮).toAddSubmonoid

variable {C q j 𝔮}

theorem mem_faceLocMonoid {c : Fin C.rank → ℤ} :
    c ∈ faceLocMonoid C q j 𝔮 ↔
      ∃ d ∈ chartMonoid C q j, ∃ l ∈ faceLattice C q j 𝔮, d + l = c :=
  AddSubmonoid.mem_sup

theorem chartMonoid_le_faceLocMonoid : chartMonoid C q j ≤ faceLocMonoid C q j 𝔮 :=
  le_sup_left

theorem mem_faceLocMonoid_of_mem_faceLattice {c : Fin C.rank → ℤ}
    (hc : c ∈ faceLattice C q j 𝔮) : c ∈ faceLocMonoid C q j 𝔮 :=
  (le_sup_right : (faceLattice C q j 𝔮).toAddSubmonoid ≤ faceLocMonoid C q j 𝔮) hc

/-- `L` is a face of `P_j + L`: if `c, d ∈ P_j + L` and `c + d ∈ L`, then `c ∈ L`. -/
theorem mem_faceLattice_of_add_mem {c d : Fin C.rank → ℤ} (hc : c ∈ faceLocMonoid C q j 𝔮)
    (hd : d ∈ faceLocMonoid C q j 𝔮) (h : c + d ∈ faceLattice C q j 𝔮) :
    c ∈ faceLattice C q j 𝔮 := by
  obtain ⟨c₁, hc₁, l₁, hl₁, rfl⟩ := mem_faceLocMonoid.1 hc
  obtain ⟨d₁, hd₁, l₂, hl₂, rfl⟩ := mem_faceLocMonoid.1 hd
  have h' : c₁ + d₁ ∈ faceLattice C q j 𝔮 := by
    have e : c₁ + d₁ = c₁ + l₁ + (d₁ + l₂) - l₁ - l₂ := by abel
    rw [e]
    exact sub_mem (sub_mem h hl₁) hl₂
  have hF := mem_face_of_mem_faceLattice (add_mem hc₁ hd₁) h'
  exact add_mem (face_le_faceLattice (mem_face_of_add_mem hc₁ hd₁ hF)) hl₁

/-- `P_j + L` is saturated. -/
theorem mem_faceLocMonoid_of_nsmul_mem {m : ℕ} {c : Fin C.rank → ℤ} (hm : 0 < m)
    (h : m • c ∈ faceLocMonoid C q j 𝔮) : c ∈ faceLocMonoid C q j 𝔮 := by
  obtain ⟨d, hd, l, hl, he⟩ := mem_faceLocMonoid.1 h
  obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := mem_faceLattice.1 hl
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have e : (k + 1) • (c + f₂) = d + f₁ + k • f₂ := by
    rw [smul_add, ← he, succ_nsmul]
    abel
  have hcP : c + f₂ ∈ chartMonoid C q j := by
    refine (isToricMonoid_chartMonoid C q j).saturated (k + 1) _ k.succ_pos ?_
    rw [e]
    exact add_mem (add_mem hd (face_le hf₁)) (AddSubmonoid.nsmul_mem _ (face_le hf₂) k)
  refine mem_faceLocMonoid.2 ⟨c + f₂, hcP, -f₂, neg_mem (face_le_faceLattice hf₂), ?_⟩
  abel

/-- `Q ∩ F = 0` when `𝔮` lies over the maximal ideal of `R`: for `a ∈ Q \ 0`, `e^a` is a non-unit of `R`. -/
theorem eq_zero_of_mem_face (h𝔮 : 𝔮.comap (algebraMap R (chartAlg C q j)) = maximalIdeal R)
    {a : C.monoid} (ha : (a : Fin C.rank → ℤ) ∈ face C q j 𝔮) : a = 0 := by
  by_contra h0
  obtain ⟨hc, hc'⟩ := mem_face.1 ha
  apply hc'
  have e : chartMono C q j hc = algebraMap R (chartAlg C q j) (C.mono a) := chartMono_coe C q j a
  rw [e]
  change C.mono a ∈ 𝔮.comap (algebraMap R (chartAlg C q j))
  rw [h𝔮]
  exact (IsLocalRing.mem_maximalIdeal _).2 (C.not_isUnit a h0)

/-- `Q ∩ L = 0` when `𝔮` lies over the maximal ideal of `R`. -/
theorem eq_zero_of_mem_faceLattice (h𝔮 : 𝔮.comap (algebraMap R (chartAlg C q j)) = maximalIdeal R)
    {a : C.monoid} (ha : (a : Fin C.rank → ℤ) ∈ faceLattice C q j 𝔮) : a = 0 :=
  eq_zero_of_mem_face h𝔮 (mem_face_of_mem_faceLattice (monoid_le_chartMonoid C q j a.2) ha)

/-! ### The splitting `ℤ^r = L ⊕ ℤ^d` and the monoid of the chart -/

variable (C q j 𝔮)

theorem exists_splitting_faceLattice :
    ∃ (d : ℕ) (φ : (Fin C.rank → ℤ) →ₗ[ℤ] (Fin d → ℤ)) (s : (Fin d → ℤ) →ₗ[ℤ] (Fin C.rank → ℤ)),
      (∀ a, φ (s a) = a) ∧ (∀ m, φ m = 0 ↔ m ∈ faceLattice C q j 𝔮) ∧
        d + Module.finrank ℤ (faceLattice C q j 𝔮).toIntSubmodule = C.rank :=
  Toric.exists_splitting (faceLattice C q j 𝔮).toIntSubmodule fun _ _ hc h =>
    mem_faceLattice_of_smul_mem hc h

/-- The rank `d = r - rank L` of the chart at `𝔮`. -/
noncomputable def chartAtRank : ℕ :=
  (exists_splitting_faceLattice C q j 𝔮).choose

/-- The projection `φ : ℤ^r → ℤ^d` with kernel `L`. -/
noncomputable def chartAtProj : (Fin C.rank → ℤ) →ₗ[ℤ] (Fin (chartAtRank C q j 𝔮) → ℤ) :=
  (exists_splitting_faceLattice C q j 𝔮).choose_spec.choose

/-- The section `s : ℤ^d → ℤ^r` of `φ`. -/
noncomputable def chartAtSect : (Fin (chartAtRank C q j 𝔮) → ℤ) →ₗ[ℤ] (Fin C.rank → ℤ) :=
  (exists_splitting_faceLattice C q j 𝔮).choose_spec.choose_spec.choose

theorem chartAtProj_sect (a : Fin (chartAtRank C q j 𝔮) → ℤ) :
    chartAtProj C q j 𝔮 (chartAtSect C q j 𝔮 a) = a :=
  (exists_splitting_faceLattice C q j 𝔮).choose_spec.choose_spec.choose_spec.1 a

theorem chartAtProj_eq_zero_iff (m : Fin C.rank → ℤ) :
    chartAtProj C q j 𝔮 m = 0 ↔ m ∈ faceLattice C q j 𝔮 :=
  (exists_splitting_faceLattice C q j 𝔮).choose_spec.choose_spec.choose_spec.2.1 m

theorem sect_proj_sub_mem (m : Fin C.rank → ℤ) :
    chartAtSect C q j 𝔮 (chartAtProj C q j 𝔮 m) - m ∈ faceLattice C q j 𝔮 :=
  (chartAtProj_eq_zero_iff C q j 𝔮 _).1 (by rw [map_sub, chartAtProj_sect, sub_self])

variable {C q j 𝔮} in
theorem sect_proj_mem {m : Fin C.rank → ℤ} (hm : m ∈ faceLocMonoid C q j 𝔮) :
    chartAtSect C q j 𝔮 (chartAtProj C q j 𝔮 m) ∈ faceLocMonoid C q j 𝔮 := by
  rw [← sub_add_cancel (chartAtSect C q j 𝔮 (chartAtProj C q j 𝔮 m)) m]
  exact add_mem (mem_faceLocMonoid_of_mem_faceLattice (sect_proj_sub_mem C q j 𝔮 m)) hm

/-- The monoid `Q' = φ(P_j)` of the chart of `(B_j)_𝔮`. -/
noncomputable def chartAtMonoid : AddSubmonoid (Fin (chartAtRank C q j 𝔮) → ℤ) :=
  (chartMonoid C q j).map (chartAtProj C q j 𝔮).toAddMonoidHom

variable {C q j 𝔮}

/-- `a ∈ Q'` if and only if `s(a) ∈ P_j + L`. -/
theorem mem_chartAtMonoid_iff {a : Fin (chartAtRank C q j 𝔮) → ℤ} :
    a ∈ chartAtMonoid C q j 𝔮 ↔ chartAtSect C q j 𝔮 a ∈ faceLocMonoid C q j 𝔮 := by
  constructor
  · intro h
    obtain ⟨c, hc, rfl⟩ := AddSubmonoid.mem_map.1 h
    exact sect_proj_mem (chartMonoid_le_faceLocMonoid hc)
  · intro h
    obtain ⟨c, hc, l, hl, he⟩ := mem_faceLocMonoid.1 h
    refine AddSubmonoid.mem_map.2 ⟨c, hc, ?_⟩
    have e := congrArg (chartAtProj C q j 𝔮) he
    rw [map_add, chartAtProj_sect, (chartAtProj_eq_zero_iff C q j 𝔮 l).2 hl, add_zero] at e
    exact e

theorem proj_mem_chartAtMonoid {c : Fin C.rank → ℤ} (hc : c ∈ chartMonoid C q j) :
    chartAtProj C q j 𝔮 c ∈ chartAtMonoid C q j 𝔮 :=
  AddSubmonoid.mem_map.2 ⟨c, hc, rfl⟩

variable (C q j 𝔮)

/-- **`Q'` is a toric monoid.** It is finitely generated as the image of `P_j`, it generates `ℤ^d` because `P_j` generates `ℤ^r` and `φ` is onto, and it is saturated because `P_j + L` is. -/
theorem isToricMonoid_chartAtMonoid : IsToricMonoid (chartAtMonoid C q j 𝔮) := by
  have hP := isToricMonoid_chartMonoid C q j
  refine ⟨hP.fg.map _, ?_, fun m a hm ha => ?_⟩
  · rw [eq_top_iff]
    intro a _
    have h1 : chartAtSect C q j 𝔮 a ∈
        AddSubgroup.closure (chartMonoid C q j : Set (Fin C.rank → ℤ)) := by
      rw [hP.closure_eq_top]
      trivial
    have h2 : (AddSubgroup.closure (chartMonoid C q j : Set (Fin C.rank → ℤ))).map
        (chartAtProj C q j 𝔮).toAddMonoidHom ≤
          AddSubgroup.closure (chartAtMonoid C q j 𝔮 : Set (Fin (chartAtRank C q j 𝔮) → ℤ)) := by
      rw [AddMonoidHom.map_closure]
      refine AddSubgroup.closure_mono ?_
      rintro _ ⟨c, hc, rfl⟩
      exact proj_mem_chartAtMonoid hc
    exact h2 (AddSubgroup.mem_map.2 ⟨_, h1, chartAtProj_sect C q j 𝔮 a⟩)
  · rw [mem_chartAtMonoid_iff, map_nsmul] at ha
    exact mem_chartAtMonoid_iff.2 (mem_faceLocMonoid_of_nsmul_mem hm ha)

/-- **The interior element of `Q'`.** If `a₀` lies in the interior of `Q`, then `φ(a₀)` lies in the interior of `Q'`. For `c ∈ P_j`, `c + N q_j ∈ Q` for some `N`, and `k a₀ - c - N q_j ∈ Q` for some `k`. -/
theorem isInteriorElement_chartAtMonoid {a₀ : Fin C.rank → ℤ} (h : IsInteriorElement C.monoid a₀) :
    IsInteriorElement (chartAtMonoid C q j 𝔮) (chartAtProj C q j 𝔮 a₀) := by
  refine ⟨proj_mem_chartAtMonoid (monoid_le_chartMonoid C q j h.1), fun b hb => ?_⟩
  obtain ⟨c, hc, rfl⟩ := AddSubmonoid.mem_map.1 hb
  obtain ⟨N, hN⟩ := exists_add_nsmul_mem_of_mem_chartMonoid C q j hc
  obtain ⟨k, hk⟩ := h.2 _ hN
  refine ⟨k, AddSubmonoid.mem_map.2 ⟨k • a₀ - c, ?_, ?_⟩⟩
  · have e : k • a₀ - c = (k • a₀ - (c + N • (q j : Fin C.rank → ℤ))) +
        N • (q j : Fin C.rank → ℤ) := by abel
    rw [e]
    exact add_mem (monoid_le_chartMonoid C q j hk)
      (AddSubmonoid.nsmul_mem _ (monoid_le_chartMonoid C q j (q j).2) N)
  · change chartAtProj C q j 𝔮 (k • a₀ - c) = k • chartAtProj C q j 𝔮 a₀ - chartAtProj C q j 𝔮 c
    rw [map_sub, map_nsmul]

/-! ### The localization of `B_j` at the monomials of the face -/

/-- The ring `B' = R[e^c : c ∈ P_j + L]`, the localization of `B_j` at the monomials of `F`. -/
noncomputable def faceLocAlg : Subalgebra R (Localization C.monoSubmonoid) :=
  C.monoAlg (faceLocMonoid C q j 𝔮)

theorem chartAlg_le_faceLocAlg : chartAlg C q j ≤ faceLocAlg C q j 𝔮 :=
  monoAlg_mono chartMonoid_le_faceLocMonoid

noncomputable instance : Algebra (chartAlg C q j) (faceLocAlg C q j 𝔮) :=
  (Subalgebra.inclusion (chartAlg_le_faceLocAlg C q j 𝔮)).toRingHom.toAlgebra

theorem coe_algebraMap_faceLocAlg (x : chartAlg C q j) :
    (algebraMap (chartAlg C q j) (faceLocAlg C q j 𝔮) x : Localization C.monoSubmonoid) = x :=
  Subalgebra.coe_inclusion _ x

instance : IsScalarTower R (chartAlg C q j) (faceLocAlg C q j 𝔮) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The monoid of the monomials `e^f`, `f ∈ F`, of `B_j`. -/
def faceSubmonoid : Submonoid (chartAlg C q j) where
  carrier := {x | ∃ f ∈ face C q j 𝔮, (x : Localization C.monoSubmonoid) = C.locMono f}
  one_mem' := ⟨0, zero_mem _, C.locMono_zero.symm⟩
  mul_mem' := by
    rintro x y ⟨f, hf, hx⟩ ⟨g, hg, hy⟩
    refine ⟨f + g, add_mem hf hg, ?_⟩
    change (x : Localization C.monoSubmonoid) * y = _
    rw [hx, hy, locMono_add]

theorem faceSubmonoid_le_primeCompl : faceSubmonoid C q j 𝔮 ≤ 𝔮.primeCompl := by
  rintro x ⟨f, hf, hx⟩
  obtain ⟨hc, hc'⟩ := mem_face.1 hf
  have e : x = chartMono C q j hc := Subtype.ext hx
  rw [e]
  exact hc'

/-- Every element of `B'` times some `e^f`, `f ∈ F`, lies in `B_j`. -/
theorem exists_mul_locMono_mem_chartAlg {y : Localization C.monoSubmonoid}
    (hy : y ∈ faceLocAlg C q j 𝔮) :
    ∃ f ∈ face C q j 𝔮, y * C.locMono f ∈ chartAlg C q j := by
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨c, hc, rfl⟩ := hy
    obtain ⟨d, hd, l, hl, rfl⟩ := mem_faceLocMonoid.1 hc
    obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := mem_faceLattice.1 hl
    refine ⟨f₂, hf₂, ?_⟩
    rw [← locMono_add, show d + (f₁ - f₂) + f₂ = d + f₁ by abel]
    exact locMono_mem_monoAlg (add_mem hd (face_le hf₁))
  | algebraMap x =>
    refine ⟨0, zero_mem _, ?_⟩
    rw [locMono_zero, mul_one]
    exact Subalgebra.algebraMap_mem _ x
  | add y z _ _ hy hz =>
    obtain ⟨f, hf, hyf⟩ := hy
    obtain ⟨g, hg, hzg⟩ := hz
    refine ⟨f + g, add_mem hf hg, ?_⟩
    rw [locMono_add, add_mul,
      show y * (C.locMono f * C.locMono g) = y * C.locMono f * C.locMono g by ring,
      show z * (C.locMono f * C.locMono g) = z * C.locMono g * C.locMono f by ring]
    exact add_mem (mul_mem hyf (locMono_mem_monoAlg (face_le hg)))
      (mul_mem hzg (locMono_mem_monoAlg (face_le hf)))
  | mul y z _ _ hy hz =>
    obtain ⟨f, hf, hyf⟩ := hy
    obtain ⟨g, hg, hzg⟩ := hz
    refine ⟨f + g, add_mem hf hg, ?_⟩
    rw [locMono_add, show y * z * (C.locMono f * C.locMono g) =
      y * C.locMono f * (z * C.locMono g) by ring]
    exact mul_mem hyf hzg

/-- **`B'` is the localization of `B_j` at the monomials of the face `F`.** -/
instance isLocalization_faceLocAlg :
    IsLocalization (faceSubmonoid C q j 𝔮) (faceLocAlg C q j 𝔮) where
  map_units := by
    rintro ⟨y, f, hf, hy⟩
    refine isUnit_iff_exists_inv.2 ⟨⟨C.locMono (-f), locMono_mem_monoAlg
      (mem_faceLocMonoid_of_mem_faceLattice (neg_mem (face_le_faceLattice hf)))⟩, Subtype.ext ?_⟩
    simp only [MulMemClass.coe_mul, coe_algebraMap_faceLocAlg, OneMemClass.coe_one]
    rw [hy, ← locMono_add, add_neg_cancel, locMono_zero]
  surj z := by
    obtain ⟨f, hf, hz⟩ := exists_mul_locMono_mem_chartAlg C q j 𝔮 z.2
    refine ⟨⟨⟨_, hz⟩, ⟨chartMono C q j (face_le hf), f, hf, rfl⟩⟩, Subtype.ext ?_⟩
    simp only [MulMemClass.coe_mul, coe_algebraMap_faceLocAlg, coe_chartMono]
  exists_of_eq {x y} h := by
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    apply Subtype.ext
    have h' := congrArg Subtype.val h
    rwa [coe_algebraMap_faceLocAlg, coe_algebraMap_faceLocAlg] at h'

/-- The localizations of `B_j` at the monomials of the face are noetherian when `R` is. -/
instance [IsNoetherianRing R] : IsNoetherianRing (faceLocAlg C q j 𝔮) :=
  IsLocalization.isNoetherianRing (faceSubmonoid C q j 𝔮) _ inferInstance

/-- The map `B' → (B_j)_𝔮`. -/
noncomputable instance : Algebra (faceLocAlg C q j 𝔮) (Localization.AtPrime 𝔮) :=
  (IsLocalization.lift (M := faceSubmonoid C q j 𝔮) (S := faceLocAlg C q j 𝔮)
    (g := algebraMap (chartAlg C q j) (Localization.AtPrime 𝔮)) fun y =>
      (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime 𝔮) 𝔮 _).2
        (faceSubmonoid_le_primeCompl C q j 𝔮 y.2)).toAlgebra

instance : IsScalarTower (chartAlg C q j) (faceLocAlg C q j 𝔮) (Localization.AtPrime 𝔮) :=
  IsScalarTower.of_algebraMap_eq' (IsLocalization.lift_comp _).symm

instance : IsScalarTower R (faceLocAlg C q j 𝔮) (Localization.AtPrime 𝔮) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply R (chartAlg C q j) (Localization.AtPrime 𝔮),
      IsScalarTower.algebraMap_apply R (chartAlg C q j) (faceLocAlg C q j 𝔮),
      ← IsScalarTower.algebraMap_apply (chartAlg C q j) (faceLocAlg C q j 𝔮)
        (Localization.AtPrime 𝔮)]

/-- The prime `𝔮 B'` of `B'`, the preimage of the maximal ideal of `(B_j)_𝔮`. -/
noncomputable def faceLocPrime : Ideal (faceLocAlg C q j 𝔮) :=
  (maximalIdeal (Localization.AtPrime 𝔮)).comap
    (algebraMap (faceLocAlg C q j 𝔮) (Localization.AtPrime 𝔮))

instance : (faceLocPrime C q j 𝔮).IsPrime :=
  Ideal.comap_isPrime _ _

/-- **`(B_j)_𝔮` is the localization of `B'` at the prime `𝔮 B'`.** -/
instance isLocalization_atPrime_faceLocPrime :
    IsLocalization.AtPrime (Localization.AtPrime 𝔮) (faceLocPrime C q j 𝔮) := by
  have : IsLocalization (𝔮.primeCompl.map (algebraMap (chartAlg C q j) (faceLocAlg C q j 𝔮)))
      (Localization.AtPrime 𝔮) :=
    IsLocalization.isLocalization_of_submonoid_le (faceLocAlg C q j 𝔮) (Localization.AtPrime 𝔮)
      (faceSubmonoid C q j 𝔮) 𝔮.primeCompl (faceSubmonoid_le_primeCompl C q j 𝔮)
  refine IsLocalization.of_le (𝔮.primeCompl.map (algebraMap (chartAlg C q j) (faceLocAlg C q j 𝔮)))
    _ ?_ fun x hx => ?_
  · rintro _ ⟨y, hy, rfl⟩ h
    change algebraMap _ (Localization.AtPrime 𝔮)
      (algebraMap (chartAlg C q j) (faceLocAlg C q j 𝔮) y) ∈ maximalIdeal _ at h
    rw [← IsScalarTower.algebraMap_apply] at h
    exact (IsLocalRing.mem_maximalIdeal _).1 h
      ((IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime 𝔮) 𝔮 y).2 hy)
  · by_contra h
    exact hx ((IsLocalRing.mem_maximalIdeal _).2 h)

/-! ### The monomials of the chart -/

variable {C q j 𝔮} in
/-- The monomial `e^c` of `B'`, for `c ∈ P_j + L`. -/
noncomputable def faceLocMono {c : Fin C.rank → ℤ} (hc : c ∈ faceLocMonoid C q j 𝔮) :
    faceLocAlg C q j 𝔮 :=
  ⟨C.locMono c, locMono_mem_monoAlg hc⟩

variable {C q j 𝔮} in
theorem faceLocMono_add {c d : Fin C.rank → ℤ} (hc : c ∈ faceLocMonoid C q j 𝔮)
    (hd : d ∈ faceLocMonoid C q j 𝔮) :
    faceLocMono (add_mem hc hd) = faceLocMono hc * faceLocMono hd :=
  Subtype.ext (C.locMono_add c d)

variable {C q j 𝔮} in
theorem algebraMap_chartMono {c : Fin C.rank → ℤ} (hc : c ∈ chartMonoid C q j) :
    algebraMap (chartAlg C q j) (faceLocAlg C q j 𝔮) (chartMono C q j hc) =
      faceLocMono (chartMonoid_le_faceLocMonoid hc) :=
  Subtype.ext (coe_algebraMap_faceLocAlg C q j 𝔮 _)

variable {C q j 𝔮} in
/-- For `l ∈ L`, `e^l` is a unit of `B'`. -/
theorem isUnit_faceLocMono {l : Fin C.rank → ℤ} (hl : l ∈ faceLattice C q j 𝔮) :
    IsUnit (faceLocMono (mem_faceLocMonoid_of_mem_faceLattice hl)) := by
  refine isUnit_iff_exists_inv.2 ⟨faceLocMono (mem_faceLocMonoid_of_mem_faceLattice (neg_mem hl)),
    Subtype.ext ?_⟩
  change C.locMono l * C.locMono (-l) = 1
  rw [← locMono_add, add_neg_cancel, locMono_zero]

variable {C q j 𝔮} in
theorem sect_mem (a : chartAtMonoid C q j 𝔮) :
    chartAtSect C q j 𝔮 a ∈ faceLocMonoid C q j 𝔮 :=
  mem_chartAtMonoid_iff.1 a.2

/-- The monomial `e^a = e^{s(a)}` of `(B_j)_𝔮`, for `a ∈ Q'`. -/
noncomputable def chartAtMono (a : chartAtMonoid C q j 𝔮) : Localization.AtPrime 𝔮 :=
  algebraMap (faceLocAlg C q j 𝔮) (Localization.AtPrime 𝔮) (faceLocMono (sect_mem a))

theorem chartAtMono_zero : chartAtMono C q j 𝔮 0 = 1 := by
  rw [chartAtMono, ← map_one (algebraMap (faceLocAlg C q j 𝔮) (Localization.AtPrime 𝔮))]
  congr 1
  apply Subtype.ext
  change C.locMono (chartAtSect C q j 𝔮 0) = 1
  rw [map_zero, locMono_zero]

theorem chartAtMono_add (a b : chartAtMonoid C q j 𝔮) :
    chartAtMono C q j 𝔮 (a + b) = chartAtMono C q j 𝔮 a * chartAtMono C q j 𝔮 b := by
  rw [chartAtMono, chartAtMono, chartAtMono, ← map_mul]
  congr 1
  apply Subtype.ext
  change C.locMono (chartAtSect C q j 𝔮 (a + b : Fin (chartAtRank C q j 𝔮) → ℤ)) =
    C.locMono (chartAtSect C q j 𝔮 a) * C.locMono (chartAtSect C q j 𝔮 b)
  rw [map_add, locMono_add]

/-- **The monomials of `Q' \ 0` are non-units of `(B_j)_𝔮`.** Write `s(a) = c + l` with `c ∈ P_j` and `l ∈ L`. Since `φ(s(a)) = a ≠ 0`, `c ∉ L`, so `c ∉ F` and `e^c ∈ 𝔮`. -/
theorem not_isUnit_chartAtMono (a : chartAtMonoid C q j 𝔮) (ha : a ≠ 0) :
    ¬ IsUnit (chartAtMono C q j 𝔮 a) := by
  obtain ⟨c, hc, l, hl, he⟩ := mem_faceLocMonoid.1 (sect_mem a)
  have hcF : c ∉ face C q j 𝔮 := fun hF => ha (Subtype.ext (by
    have hL : chartAtSect C q j 𝔮 a ∈ faceLattice C q j 𝔮 :=
      he ▸ add_mem (face_le_faceLattice hF) hl
    rw [← chartAtProj_sect C q j 𝔮 a, (chartAtProj_eq_zero_iff C q j 𝔮 _).2 hL]
    rfl))
  have hc𝔮 : chartMono C q j hc ∈ 𝔮 := by
    by_contra h
    exact hcF ⟨hc, h⟩
  have e : faceLocMono (sect_mem a) = algebraMap (chartAlg C q j) (faceLocAlg C q j 𝔮)
      (chartMono C q j hc) * faceLocMono (mem_faceLocMonoid_of_mem_faceLattice hl) := by
    rw [algebraMap_chartMono, ← faceLocMono_add]
    exact Subtype.ext (congrArg C.locMono he.symm)
  rw [chartAtMono, e, map_mul, ← IsScalarTower.algebraMap_apply]
  intro hu
  exact (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime 𝔮) 𝔮 _).1
    (isUnit_of_mul_isUnit_left hu) hc𝔮

/-- The localization of a domain at the monomials of a chart is a domain. -/
theorem isDomain_localization_monoSubmonoid [IsDomain R] :
    IsDomain (Localization C.monoSubmonoid) :=
  IsLocalization.isDomain_localization (by
    rintro _ ⟨a, rfl⟩
    exact C.mono_mem a)

/-- **The monomials of `(B_j)_𝔮` are non-zero-divisors** when `R` is a domain: `(B_j)_𝔮` is then a domain, and `e^{s(a)}` is a unit of the localization of `R` at the monomials, so it is non-zero in `B'` and in `(B_j)_𝔮`. -/
theorem chartAtMono_mem_nonZeroDivisors [IsDomain R] (a : chartAtMonoid C q j 𝔮) :
    chartAtMono C q j 𝔮 a ∈ nonZeroDivisors (Localization.AtPrime 𝔮) := by
  have := isDomain_localization_monoSubmonoid C
  have : IsDomain (Localization.AtPrime 𝔮) :=
    IsLocalization.isDomain_localization 𝔮.primeCompl_le_nonZeroDivisors
  refine mem_nonZeroDivisors_of_ne_zero fun h => ?_
  have hinj := IsLocalization.injective (Localization.AtPrime 𝔮)
    (faceLocPrime C q j 𝔮).primeCompl_le_nonZeroDivisors
  have h0 := hinj (h.trans (map_zero _).symm)
  refine (isUnit_locMono C (chartAtSect C q j 𝔮 a)).ne_zero ?_
  rw [← ZeroMemClass.coe_zero (faceLocAlg C q j 𝔮)]
  exact congrArg Subtype.val h0

/-- **The radical of the boundary of `(B_j)_𝔮`.** If `√P = √(e^{a₀})`, then `√(P (B_j)_𝔮) = √(e^{φ(a₀)})`: `e^{a₀}` is `e^{s(φ(a₀))}` times `e^{a₀ - s(φ(a₀))}`, a unit since `a₀ - s(φ(a₀)) ∈ L`. -/
theorem radical_map_eq_span_chartAtMono {a₀ : Fin C.rank → ℤ} (h : IsInteriorElement C.monoid a₀)
    (hP : P.radical = (Ideal.span {C.mono ⟨a₀, h.1⟩}).radical) :
    (P.map (algebraMap R (Localization.AtPrime 𝔮))).radical =
      (Ideal.span {(chartAtMono C q j 𝔮
        ⟨_, (isInteriorElement_chartAtMonoid C q j 𝔮 h).1⟩)}).radical := by
  have hrad : ∀ I : Ideal R, (I.map (algebraMap R (Localization.AtPrime 𝔮))).radical =
      (I.radical.map (algebraMap R (Localization.AtPrime 𝔮))).radical := fun I =>
    le_antisymm (Ideal.radical_mono (Ideal.map_mono Ideal.le_radical))
      (by
        conv_rhs => rw [← Ideal.radical_idem]
        exact Ideal.radical_mono (Ideal.map_radical_le _))
  have ha₀ : a₀ ∈ faceLocMonoid C q j 𝔮 :=
    chartMonoid_le_faceLocMonoid (monoid_le_chartMonoid C q j h.1)
  have hl : a₀ - chartAtSect C q j 𝔮 (chartAtProj C q j 𝔮 a₀) ∈ faceLattice C q j 𝔮 := by
    rw [← neg_sub]
    exact neg_mem (sect_proj_sub_mem C q j 𝔮 a₀)
  have e : algebraMap R (Localization.AtPrime 𝔮) (C.mono ⟨a₀, h.1⟩) =
      chartAtMono C q j 𝔮 ⟨_, (isInteriorElement_chartAtMonoid C q j 𝔮 h).1⟩ *
        algebraMap (faceLocAlg C q j 𝔮) (Localization.AtPrime 𝔮)
          (faceLocMono (mem_faceLocMonoid_of_mem_faceLattice hl)) := by
    rw [chartAtMono, ← map_mul, IsScalarTower.algebraMap_apply R (faceLocAlg C q j 𝔮)]
    congr 1
    apply Subtype.ext
    change algebraMap R (Localization C.monoSubmonoid) (C.mono ⟨a₀, h.1⟩) =
      C.locMono (chartAtSect C q j 𝔮 (chartAtProj C q j 𝔮 a₀)) *
        C.locMono (a₀ - chartAtSect C q j 𝔮 (chartAtProj C q j 𝔮 a₀))
    rw [← locMono_add, add_sub_cancel, ← C.locMono_coe]
  rw [hrad, hP, ← hrad, Ideal.map_span, Set.image_singleton, e,
    Ideal.span_singleton_mul_right_unit ((isUnit_faceLocMono hl).map _)]

end LogBlowup

end Singularity
