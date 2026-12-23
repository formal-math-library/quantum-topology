/-
Tests for `Canon.Published2.RileyGroup.Isometries`: the Kleinian group of the figure-eight knot.
-/
import Canon.Hyperbolic.PleatingLocus
import Canon.Lemmas.Hyperbolic.FibreLift
import Canon.Lemmas.Hyperbolic.ThinPart
import Canon.Published2.RileyGroup.Isometries
import Canon.Published2.RileyGroup.Sanity

/-!
# Tests for the Kleinian group of the figure-eight knot

* It is the image of Riley's group under the action of `PSL(2, ℂ)` on hyperbolic space, so it is
  isomorphic to the group of the knot (`exists_mulEquiv_kleinianGroup`).
* It is discrete: only finitely many of its elements move the point `(0, 1)` by at most a given
  distance (`finite_setOf_dist_le`).
* Its generators are parabolic: the first moves the points horizontally by `1`.
-/

namespace Published2.RileyGroup.IsometriesSanity

open Hyperbolic Matrix
open scoped MatrixGroups

/-- It is the image of Riley's group. -/
theorem map_rileyGroup (σ : ℂ) : (rileyGroup σ).map pslIsometry = kleinianGroup σ := by
  rw [rileyGroup, MonoidHom.map_closure, Set.image_pair]
  rfl

/-- The isometry of a matrix lies in the group exactly if the class of the matrix lies in Riley's
group. -/
theorem moebius_mem_iff (σ : ℂ) (g : SL(2, ℂ)) :
    moebius g ∈ kleinianGroup σ ↔ (g : PSL(2, ℂ)) ∈ rileyGroup σ := by
  rw [← map_rileyGroup]
  exact Subgroup.mem_map_iff_mem (x := (g : PSL(2, ℂ))) pslIsometry_injective_of_moebius

/-- Every element of the group is the isometry of a matrix. -/
theorem exists_moebius_eq {σ : ℂ} {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ kleinianGroup σ) :
    ∃ k : SL(2, ℂ), (k : PSL(2, ℂ)) ∈ rileyGroup σ ∧ moebius k = g := by
  rw [← map_rileyGroup] at hg
  obtain ⟨k, hk, rfl⟩ := hg
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective k
  exact ⟨k, hk, rfl⟩

/-- For a primitive cube root of unity it is isomorphic to the group of the figure-eight knot, which
has the generators `a`, `b` and the relation `y a y⁻¹ = b` with `y = a⁻¹ b a b⁻¹`. -/
theorem exists_mulEquiv_kleinianGroup {σ : ℂ} (hσ : IsPrimitiveRoot σ 3) :
    let a : FreeGroup (Fin 2) := .of 0
    let b : FreeGroup (Fin 2) := .of 1
    let y := a⁻¹ * b * a * b⁻¹
    ∃ e : PresentedGroup {y * a * y⁻¹ * b⁻¹} ≃* kleinianGroup σ,
      (e (.of 0) : UpperHalfSpace ≃ᵢ UpperHalfSpace) = moebius meridian ∧
        (e (.of 1) : UpperHalfSpace ≃ᵢ UpperHalfSpace) = moebius (secondMeridian σ) := by
  intro a b y
  obtain ⟨e, ha, hb⟩ := Sanity.exists_mulEquiv hσ
  refine ⟨(e.trans ((rileyGroup σ).equivMapOfInjective _ pslIsometry_injective_of_moebius)).trans
    (MulEquiv.subgroupCongr (map_rileyGroup σ)), ?_, ?_⟩
  · exact congrArg pslIsometry ha
  · exact congrArg pslIsometry hb

/-- The numbers `m + n σ` of bounded absolute value, for integers `m` and `n`, are finitely many. -/
theorem finite_setOf_norm_le {σ : ℂ} (hσ : IsPrimitiveRoot σ 3) (C : ℝ) :
    {z : ℂ | (∃ m n : ℤ, z = m + n * σ) ∧ ‖z‖ ≤ C}.Finite := by
  have h := (Sanity.isPrimitiveRoot_iff σ).1 hσ
  have hre : σ.re ^ 2 - σ.im ^ 2 + σ.re + 1 = 0 := by simpa [sq] using congrArg Complex.re h
  have him : σ.im * (2 * σ.re + 1) = 0 := by
    have := congrArg Complex.im h
    simp [sq] at this
    linear_combination this
  have hσ' : σ.re = -1 / 2 := by
    rcases mul_eq_zero.1 him with h0 | h0
    · rw [h0] at hre
      nlinarith
    · linarith
  have hfin := Set.finite_Icc (-⌊2 * C⌋) ⌊2 * C⌋
  refine ((hfin.prod hfin).image fun x : ℤ × ℤ => (x.1 + x.2 * σ : ℂ)).subset ?_
  rintro z ⟨⟨m, n, rfl⟩, hz⟩
  have hsq : ((m : ℝ) ^ 2 - m * n + n ^ 2) ≤ C ^ 2 := by
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (norm_nonneg _) hz 2)
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    rw [hσ'] at hre ⊢
    linear_combination (n : ℝ) ^ 2 * hre
  have hC : 0 ≤ 2 * C := by linarith [(norm_nonneg _).trans hz]
  have hm := abs_le.1 (abs_le_of_sq_le_sq (a := (m : ℝ)) (b := 2 * C)
    (by nlinarith [sq_nonneg ((m : ℝ) - 2 * n)]) hC)
  have hn := abs_le.1 (abs_le_of_sq_le_sq (a := (n : ℝ)) (b := 2 * C)
    (by nlinarith [sq_nonneg (2 * (m : ℝ) - n)]) hC)
  have key : ∀ k : ℤ, -(2 * C) ≤ k ∧ (k : ℝ) ≤ 2 * C → k ∈ Set.Icc (-⌊2 * C⌋) ⌊2 * C⌋ :=
    fun k hk => ⟨neg_le.1 (Int.le_floor.2 (by push_cast; linarith [hk.1])), Int.le_floor.2 hk.2⟩
  exact ⟨(m, n), ⟨key m hm, key n hn⟩, rfl⟩

/-- For a primitive cube root of unity the group is discrete: only finitely many elements move the
point `(0, 1)` by at most a given distance. -/
theorem finite_setOf_dist_le {σ : ℂ} (hσ : IsPrimitiveRoot σ 3) (r : ℝ) :
    {g ∈ kleinianGroup σ | dist (UpperHalfSpace.mk 0 1 one_pos)
      (g (UpperHalfSpace.mk 0 1 one_pos)) ≤ r}.Finite := by
  refine (((Set.Finite.pi' fun _ : Fin 2 => Set.Finite.pi' fun _ : Fin 2 =>
    finite_setOf_norm_le hσ (2 * Real.exp r)).preimage
      Subtype.val_injective.injOn).image moebius).subset ?_
  rintro g ⟨hg, hr⟩
  obtain ⟨k, hk, rfl⟩ := exists_moebius_eq hg
  exact ⟨k, fun i j => ⟨Sanity.entries_mem hσ hk i j, norm_entries_le_of_dist_basePoint hr i j⟩, rfl⟩

/-- The first generator is the horizontal translation by `1`. -/
theorem moebius_meridian (p : UpperHalfSpace) :
    moebius meridian p = UpperHalfSpace.mk (p.z + 1) p.t p.t_pos := by
  refine UpperHalfSpace.ext ((smul_z_eq _ p).trans ?_) ((smul_t_eq _ p).trans ?_)
  · simp [Sanity.coe_meridian]
  · simp [Sanity.coe_meridian]

end Published2.RileyGroup.IsometriesSanity
