import Mathlib
import Canon.Subfactor.RelativeCommutant
import Canon.Lemmas.Subfactor.TensorJonesTower
import Canon.Lemmas.TensorTower.Minimal

/-!
# Tests for relative commutants

* Membership, monotonicity, and the relative commutant of the scalars.
* Elements of `S' ∩ R` commute with `S`, and with the relative commutant of any algebra that
  contains `R`.
* With the whole algebra as both arguments it is Mathlib's centre, and in a full matrix algebra
  the scalars; it is all of `R` in a commutative algebra; `S` lies in its double commutant.
* The value in a tensor product: `(M_n^{⊗ i} ⊗ 1)' ∩ M_n^{⊗ j} = 1 ⊗ M_n^{⊗ (j - i)}` inside the
  infinite tensor power of `M_n(ℂ)`; for `n = 2` the matrix units of the second factor lie in
  `(M_2 ⊗ 1)' ∩ (M_2 ⊗ M_2)` and a matrix unit of the first factor does not.
-/

namespace Subfactor

namespace RelativeCommutantSanity

variable {𝕜 A : Type*} [CommSemiring 𝕜] [StarRing 𝕜] [Semiring A] [StarRing A] [Algebra 𝕜 A]
  [StarModule 𝕜 A]

/-- Membership: `x` lies in `S' ∩ R` exactly when `x` lies in `R` and commutes with `S`. -/
theorem mem_relativeCommutant_iff (S R : StarSubalgebra 𝕜 A) (x : A) :
    x ∈ relativeCommutant S R ↔ x ∈ R ∧ ∀ s ∈ S, s * x = x * s := by
  unfold relativeCommutant
  rw [StarSubalgebra.mem_inf, StarSubalgebra.mem_centralizer_iff, and_comm]
  refine and_congr_right fun _ => ⟨fun h s hs => (h s hs).1, fun h s hs => ⟨h s hs, h _ (star_mem hs)⟩⟩

/-- The relative commutant of the scalars in `R` is all of `R`. -/
theorem relativeCommutant_bot (R : StarSubalgebra 𝕜 A) : relativeCommutant ⊥ R = R := by
  ext x
  rw [mem_relativeCommutant_iff]
  refine ⟨fun h => h.1, fun h => ⟨h, fun s hs => ?_⟩⟩
  rw [StarSubalgebra.mem_bot] at hs
  obtain ⟨c, rfl⟩ := hs
  exact Algebra.commutes c x

/-- The relative commutant is contained in `R`. -/
theorem relativeCommutant_le (S R : StarSubalgebra 𝕜 A) : relativeCommutant S R ≤ R :=
  inf_le_right

/-- The relative commutant decreases when `S` grows and increases with `R`. -/
theorem relativeCommutant_mono {S S' R R' : StarSubalgebra 𝕜 A} (hS : S ≤ S') (hR : R ≤ R') :
    relativeCommutant S' R ≤ relativeCommutant S R' := by
  intro x hx
  rw [mem_relativeCommutant_iff] at hx ⊢
  exact ⟨hR hx.1, fun s hs => hx.2 s (hS hs)⟩

/-- Elements of `S' ∩ R` commute with elements of `S`. -/
theorem commute_of_mem {S R : StarSubalgebra 𝕜 A} {x s : A} (hx : x ∈ relativeCommutant S R)
    (hs : s ∈ S) : s * x = x * s :=
  ((mem_relativeCommutant_iff S R x).1 hx).2 s hs

/-- The standard condition of a tower: `(T i)' ∩ T j` commutes with `(T k)' ∩ T l` once
`T j ⊆ T k`. -/
theorem commute_relativeCommutant {S R S' R' : StarSubalgebra 𝕜 A} (h : R ≤ S') {x y : A}
    (hx : x ∈ relativeCommutant S R) (hy : y ∈ relativeCommutant S' R') : x * y = y * x :=
  commute_of_mem hy (h (relativeCommutant_le S R hx))

/-- In the algebra of `2 × 2` matrices the relative commutant of the whole algebra in itself is
the scalars: the centre of a full matrix algebra is trivial. -/
theorem relativeCommutant_top_matrix :
    relativeCommutant (⊤ : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) ⊤ = ⊥ := by
  ext x
  rw [mem_relativeCommutant_iff, StarSubalgebra.mem_bot]
  constructor
  · rintro ⟨-, h⟩
    have hx : x ∈ Set.center (Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [Semigroup.mem_center_iff]
      intro g
      exact h g trivial
    rw [Matrix.center_eq_range] at hx
    obtain ⟨c, rfl⟩ := hx
    exact ⟨c, by ext i j; simp [Matrix.algebraMap_matrix_apply, Matrix.diagonal_apply]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨trivial, fun s _ => (Algebra.commutes c s).symm⟩

/-- A matrix unit is not in the relative commutant of the full matrix algebra in itself. -/
theorem single_notMem_relativeCommutant_top :
    Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) ∉
      relativeCommutant (⊤ : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) ⊤ := by
  rw [mem_relativeCommutant_iff]
  rintro ⟨-, h⟩
  have := h (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℂ)) trivial
  have h2 := congrFun (congrFun this 0) 0
  simp [Matrix.mul_apply, Matrix.single] at h2

/-- In the whole algebra as both arguments the relative commutant is Mathlib's centre. -/
theorem mem_relativeCommutant_top_top (x : A) :
    x ∈ relativeCommutant (⊤ : StarSubalgebra 𝕜 A) ⊤ ↔ x ∈ Set.center A := by
  rw [mem_relativeCommutant_iff, Semigroup.mem_center_iff]
  exact ⟨fun h g => h.2 g trivial, fun h => ⟨trivial, fun g _ => h g⟩⟩

/-- A subalgebra of `R` lies in the relative commutant in `R` of its relative commutant in
`R`. -/
theorem le_relativeCommutant_relativeCommutant {S R : StarSubalgebra 𝕜 A} (h : S ≤ R) :
    S ≤ relativeCommutant (relativeCommutant S R) R := fun x hx =>
  (mem_relativeCommutant_iff _ _ _).2 ⟨h hx, fun _ hy => (commute_of_mem hy hx).symm⟩

/-- In a commutative algebra every relative commutant in `R` is `R`. -/
theorem relativeCommutant_of_commutative {B : Type*} [CommSemiring B] [StarRing B] [Algebra 𝕜 B]
    [StarModule 𝕜 B] (S R : StarSubalgebra 𝕜 B) : relativeCommutant S R = R :=
  le_antisymm (relativeCommutant_le S R) fun x hx =>
    (mem_relativeCommutant_iff S R x).2 ⟨hx, fun s _ => mul_comm s x⟩

/-! ### The value in a tensor product -/

/-- The relative commutant of a tensor factor. In the infinite tensor power of `M_n(ℂ)`, let
`M_n^{⊗ i} ⊗ 1` be the algebra of the sites `0, …, i - 1` and `M_n^{⊗ j}` that of the sites
`0, …, j - 1`. The relative commutant of the first in the second is the algebra
`1 ⊗ M_n^{⊗ (j - i)}` of the sites `i, …, j - 1`. -/
theorem relativeCommutant_level (n : ℕ) [NeZero n] (i j : ℕ) :
    relativeCommutant (TensorTower.level n i) (TensorTower.level n j) =
      TensorTower.interval n i j := by
  ext x
  rw [mem_relativeCommutant_iff]
  exact TensorTower.mem_interval_iff.symm

/-- `(M_2 ⊗ 1)' ∩ (M_2 ⊗ M_2)` contains the matrix units of the second factor. -/
theorem siteUnit_one_mem_relativeCommutant (k l : Fin 2) :
    TensorTower.siteUnit (n := 2) 1 k l ∈
      relativeCommutant (TensorTower.level 2 1) (TensorTower.level 2 2) := by
  rw [relativeCommutant_level]
  exact TensorTower.loc_mono (by simp) (TensorTower.siteUnit_mem_loc 1 k l)

/-- `(M_2 ⊗ 1)' ∩ (M_2 ⊗ M_2)` does not contain the matrix unit `E₀₁ ⊗ 1` of the first factor,
which lies in `M_2 ⊗ M_2`: the relative commutant is a proper subalgebra. -/
theorem siteUnit_zero_notMem_relativeCommutant :
    TensorTower.siteUnit (n := 2) 0 0 1 ∈ TensorTower.level 2 2 ∧
      TensorTower.siteUnit (n := 2) 0 0 1 ∉
        relativeCommutant (TensorTower.level 2 1) (TensorTower.level 2 2) := by
  refine ⟨TensorTower.loc_mono (by simp) (TensorTower.siteUnit_mem_loc 0 0 1), fun h => ?_⟩
  have h1 : TensorTower.siteUnit (n := 2) 0 1 0 ∈ TensorTower.level 2 1 :=
    TensorTower.loc_mono (by simp) (TensorTower.siteUnit_mem_loc 0 1 0)
  have h2 := ((mem_relativeCommutant_iff _ _ _).1 h).2 _ h1
  rw [TensorTower.siteUnit_mul_siteUnit_same, TensorTower.siteUnit_mul_siteUnit_same] at h2
  have h3 : TensorTower.siteUnit (n := 2) 0 0 0 * TensorTower.siteUnit 0 1 1 = 0 :=
    TensorTower.siteUnit_mul_siteUnit_of_ne 0 (by decide) 0 1
  rw [h2, TensorTower.siteUnit_mul_siteUnit_same] at h3
  exact TensorTower.siteUnit_ne_zero 0 0 0 h3

end RelativeCommutantSanity

end Subfactor
