/-
Tests for the boundary depth of a filtered complex.
-/
import Canon.Homology.SpectralSequence
import Canon.Published.Homology.BoundaryDepth
import Mathlib

/-!
# Tests for the boundary depth

* The complex `R → R` with the identity map, whose source lies in step `0` of the filtration and
  whose target lies in step `n`, has boundary depth `n`.
* The sum of these complexes over all `n` has no finite boundary depth.
* The depth is at most `0` exactly when the differential is strict.
* For a filtration of finite length the depth is at most `b` exactly when the differentials `d_r` of
  the spectral sequence vanish for all `r > b`.
* A filtration by integers is one by real numbers that jumps at integers only. The infimum over the
  real numbers `β ≥ 0` in Usher's definition gives the same depth.
-/

namespace Published.Homology

namespace BoundaryDepthSanity

open LinearMap

section Examples

variable (R : Type*) [Ring R]

/-- The differential `(a, c) ↦ (0, a)` of the complex `R → R` with the identity map. -/
def arrow : R × R →ₗ[R] R × R := inr R R R ∘ₗ fst R R R

/-- The filtration of the complex `R → R` with the first term in step `0` and the second one in
step `n`. -/
def arrowFiltration (n q : ℤ) : Submodule R (R × R) :=
  Submodule.prod (if q ≤ 0 then ⊤ else ⊥) (if q ≤ n then ⊤ else ⊥)

/-- An element `(a, c)` lies in step `q` if `a = 0` or `q ≤ 0`, and `c = 0` or `q ≤ n`. -/
theorem mem_arrowFiltration {n q : ℤ} {x : R × R} :
    x ∈ arrowFiltration R n q ↔ (0 < q → x.1 = 0) ∧ (n < q → x.2 = 0) := by
  rw [arrowFiltration, Submodule.mem_prod]
  split_ifs <;> simp_all

/-- Value. The complex `R → R` with its terms in the steps `0` and `n` has depth `n`. -/
theorem hasBoundaryDepthLE_arrow [Nontrivial R] (n b : ℤ) :
    HasBoundaryDepthLE (arrow R) (arrowFiltration R n) b ↔ n ≤ b := by
  constructor
  · intro h
    obtain ⟨x, hx, hxy⟩ := h n (x := (0, 1)) ⟨(mem_arrowFiltration R).2 (by simp), (1, 0), rfl⟩
    by_contra hb
    have h0 := ((mem_arrowFiltration R).1 hx).1 (by omega)
    have h1 : x.1 = 1 := congrArg Prod.snd hxy
    exact one_ne_zero (h1.symm.trans h0)
  · rintro h q _ ⟨hq, x, rfl⟩
    refine ⟨(x.1, 0), (mem_arrowFiltration R).2 ⟨fun hb => ?_, fun _ => rfl⟩, rfl⟩
    exact ((mem_arrowFiltration R).1 hq).2 (by omega)

/-- The filtration of the sum over all `n` of the complexes `R → R` with their terms in the steps
`0` and `n`. -/
noncomputable def sumFiltration (q : ℤ) : Submodule R (ℕ →₀ R × R) :=
  ⨅ n : ℕ, (arrowFiltration R n q).comap (Finsupp.lapply n)

/-- Non-example. The sum of complexes of every depth has no finite boundary depth. -/
theorem not_hasBoundaryDepthLE_sum [Nontrivial R] (b : ℤ) :
    ¬ HasBoundaryDepthLE (Finsupp.mapRange.linearMap (arrow R)) (sumFiltration R) b := by
  intro h
  obtain ⟨n, hn⟩ : ∃ n : ℕ, b < n := ⟨(b + 1).toNat, by omega⟩
  obtain ⟨x, hx, hxy⟩ := h n (x := Finsupp.single n (0, 1)) ⟨(Submodule.mem_iInf _).2 fun m => by
    rw [Submodule.mem_comap, Finsupp.lapply_apply, Finsupp.single_apply]
    split_ifs with hm
    · exact (mem_arrowFiltration R).2 (by simp [hm])
    · exact Submodule.zero_mem _, Finsupp.single n (1, 0), by simp [arrow]⟩
  have h0 := ((mem_arrowFiltration R).1 ((Submodule.mem_iInf _).1 hx n)).1 (by omega)
  have h1 : (x n).1 = 1 := by simpa [arrow] using congrArg Prod.snd (DFunLike.congr_fun hxy n)
  exact one_ne_zero (h1.symm.trans h0)

end Examples

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {d : M →ₗ[R] M}
  {F : ℤ → Submodule R M}

/-- Property. A bound for the depth may be enlarged. -/
theorem mono (hF : Antitone F) {b c : ℤ} (hbc : b ≤ c) (h : HasBoundaryDepthLE d F b) :
    HasBoundaryDepthLE d F c :=
  fun q => (h q).trans (Submodule.map_mono (hF (by omega)))

/-- Degenerate case. The zero differential has depth `0`. -/
theorem hasBoundaryDepthLE_zero : HasBoundaryDepthLE (0 : M →ₗ[R] M) F 0 := by
  rintro q _ ⟨-, x, rfl⟩
  exact Submodule.zero_mem _

/-- Property. The depth is at most `0` exactly when the differential is strict: the boundaries in
a step of the filtration are the boundaries of the step. -/
theorem hasBoundaryDepthLE_zero_iff (hd : ∀ q, F q ≤ (F q).comap d) :
    HasBoundaryDepthLE d F 0 ↔ ∀ q, (F q).map d = F q ⊓ range d := by
  refine ⟨fun h q => le_antisymm ?_ (by simpa using h q), fun h q => by simp [h]⟩
  exact le_inf (Submodule.map_le_iff_le_comap.2 (hd q)) (map_le_range)

/-- The differential `d_r` starting in step `p` vanishes exactly when the boundary of every element
of step `p` that lies in step `p + r` is zero in the target of `d_r`. -/
theorem pageDifferential_eq_zero_iff (hdd : d ∘ₗ d = 0) (r p : ℤ) :
    FilteredComplex.pageDifferential d d d F F F F hdd hdd r p = 0 ↔
      ∀ z ∈ F p, d z ∈ F (p + r) → ∃ u ∈ F (p + r + 1), ∃ y ∈ F (p + 1), d y ∈ F (p + r) ∧
        d z = u + d y := by
  have e : p + r - r + 1 = p + 1 := by ring
  have e' : p + 1 + (r - 1) = p + r := by ring
  constructor
  · intro h z hz hdz
    have h1 : d z ∈ FilteredComplex.boundaries d d F F F r (p + r) :=
      (Submodule.Quotient.mk_eq_zero (x := FilteredComplex.cyclesMap d d F F F hdd r p
        ⟨z, hz, hdz⟩) _).1 (LinearMap.congr_fun h (Submodule.Quotient.mk ⟨z, hz, hdz⟩))
    obtain ⟨u, hu, _, ⟨y, hy, rfl⟩, huy⟩ := Submodule.mem_sup.1 h1
    rw [e] at hy
    exact ⟨u, hu.1, y, hy.1, e' ▸ hy.2, huy.symm⟩
  · intro h
    refine Submodule.linearMap_qext _ (LinearMap.ext fun z => (Submodule.Quotient.mk_eq_zero _).2 ?_)
    obtain ⟨u, hu, y, hy, hdy, h1⟩ := h z.1 z.2.1 z.2.2
    change d z.1 ∈ FilteredComplex.boundaries d d F F F r (p + r)
    have h2 : d u = 0 := by
      have h3 := congrArg d h1
      rw [map_add, ← comp_apply d d z.1, ← comp_apply d d y, hdd] at h3
      simpa using h3.symm
    rw [h1]
    refine Submodule.add_mem_sup ⟨hu, ?_⟩ ⟨y, ?_, rfl⟩
    · rw [SetLike.mem_coe, Submodule.mem_comap, h2]
      exact Submodule.zero_mem _
    · rw [e]
      exact ⟨hy, by rw [SetLike.mem_coe, Submodule.mem_comap, e']; exact hdy⟩

/-- Property. For a filtration of finite length the depth is at most `b` exactly when the
differentials `d_r` of the spectral sequence vanish for all `r > b`. -/
theorem hasBoundaryDepthLE_iff_pageDifferential (hdd : d ∘ₗ d = 0) (hF : Antitone F) {m n : ℤ}
    (hm : F m = ⊤) (hn : F n = ⊥) (b : ℤ) :
    HasBoundaryDepthLE d F b ↔
      ∀ r > b, ∀ p, FilteredComplex.pageDifferential d d d F F F F hdd hdd r p = 0 := by
  simp only [pageDifferential_eq_zero_iff]
  constructor
  · intro h r hr p z hz hdz
    obtain ⟨y, hy, hyz⟩ := h (p + r) ⟨hdz, z, rfl⟩
    exact ⟨0, Submodule.zero_mem _, y, hF (by omega) hy, by rwa [hyz], by rw [hyz, zero_add]⟩
  · intro h
    have key : ∀ N : ℕ, ∀ q, n - N ≤ q → F q ⊓ range d ≤ (F (q - b)).map d := by
      intro N
      induction N with
      | zero =>
        rintro q hq x ⟨hx, -⟩
        have h0 : x ∈ F n := hF (by omega) hx
        rw [hn, Submodule.mem_bot] at h0
        exact h0 ▸ Submodule.zero_mem _
      | succ N ih =>
        rintro q hq _ ⟨hx, z, rfl⟩
        have step : ∀ k : ℕ, ∀ z ∈ F (q - b - k), d z ∈ F q → d z ∈ (F (q - b)).map d := by
          intro k
          induction k with
          | zero => exact fun z hz _ => ⟨z, by simpa using hz, rfl⟩
          | succ k ihk =>
            intro z hz hdz
            have e : q - b - (k + 1 : ℕ) + (b + k + 1) = q := by push_cast; ring
            obtain ⟨u, hu, y, hy, hdy, hzu⟩ :=
              h (b + k + 1) (by omega) (q - b - (k + 1 : ℕ)) z hz (by rwa [e])
            rw [e] at hu hdy
            rw [hzu]
            refine Submodule.add_mem _ ?_ (ihk y (hF (by push_cast; omega) hy) hdy)
            refine Submodule.map_mono (hF (by omega)) (ih (q + 1) (by push_cast at hq; omega)
              ⟨hu, z - y, ?_⟩)
            rw [map_sub, hzu, add_sub_cancel_right]
        exact step (q - b - m).toNat z (hF (b := m) (by omega) (hm ▸ Submodule.mem_top)) hx
    exact fun q => key (n - q).toNat q (by omega)

/-- Property. With the increasing filtration `C^t = F (-t)`, extended to real `t` so that it jumps
at integers only, the condition of Usher for a real number `β` says that the depth is at most the
integral part of `β`. -/
theorem hasBoundaryDepthLE_floor_iff (hF : Antitone F) (β : ℝ) :
    HasBoundaryDepthLE d F ⌊β⌋ ↔
      ∀ t : ℝ, F ⌈-t⌉ ⊓ range d ≤ (F ⌈-(t + β)⌉).map d := by
  constructor
  · intro h t
    refine (h ⌈-t⌉).trans (Submodule.map_mono (hF (Int.ceil_le.2 ?_)))
    push_cast
    linarith [Int.le_ceil (-t), Int.floor_le β]
  · intro h q
    have h1 := h (-q)
    rw [neg_neg, Int.ceil_intCast] at h1
    refine h1.trans (Submodule.map_mono (hF ?_))
    have e : -(-(q : ℝ) + β) = -β + q := by ring
    rw [e, Int.ceil_add_intCast, Int.ceil_neg]
    omega

/-- Property. The least `b ≥ 0` that bounds the depth is the infimum in Usher's definition. -/
theorem sInf_eq (hF : Antitone F) {b : ℤ} (hb : IsLeast {b | 0 ≤ b ∧ HasBoundaryDepthLE d F b} b) :
    sInf {β : ℝ | 0 ≤ β ∧ ∀ t : ℝ, F ⌈-t⌉ ⊓ range d ≤ (F ⌈-(t + β)⌉).map d} = b := by
  refine IsLeast.csInf_eq ⟨⟨by exact_mod_cast hb.1.1, ?_⟩, fun β hβ => ?_⟩
  · exact (hasBoundaryDepthLE_floor_iff hF b).1 (by simpa using hb.1.2)
  · exact Int.le_floor.1 (hb.2 ⟨Int.floor_nonneg.2 hβ.1, (hasBoundaryDepthLE_floor_iff hF β).2 hβ.2⟩)

end BoundaryDepthSanity

end Published.Homology
