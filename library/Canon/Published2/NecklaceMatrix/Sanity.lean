/-
Tests for the linking matrix of a necklace.
-/
import Canon.Knot.LinkingNumber
import Canon.Published2.FramedCable.Parallel.Sanity
import Canon.Published2.NecklaceMatrix
import Canon.Published2.TorusBundle.CyclicPlumbing
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Tests for the linking matrix of a necklace

* The matrix is symmetric, and turning the necklace renumbers it.
* Its values for two and for three components.
* Three parallels of the unknot with the framing `1` form a necklace in the 3-sphere, with this
  linking matrix.
* For three components the determinant is, up to sign, `tr A - 2` for the monodromy `A` of the torus
  bundle that the necklace describes.
-/

namespace Published2.NecklaceMatrix.Sanity

open scoped Manifold

/-- The linking matrix is symmetric. -/
theorem isSymm_linkingMatrix {n : ℕ} (a : Fin n → ℤ) (ε : Fin n → ℤˣ) :
    (linkingMatrix a ε).IsSymm := by
  ext i j
  by_cases h : i = j
  · simp [linkingMatrix, h]
  · simp [linkingMatrix, h, Ne.symm h, add_comm]

/-- The numbering may start at another component. -/
theorem linkingMatrix_comp_finRotate {n : ℕ} (a : Fin n → ℤ) (ε : Fin n → ℤˣ) :
    linkingMatrix (a ∘ finRotate n) (ε ∘ finRotate n) =
      (linkingMatrix a ε).submatrix (finRotate n) (finRotate n) := by
  ext i j
  simp [linkingMatrix]

/-- Two components have two clasps. -/
theorem linkingMatrix_two (a b : ℤ) (ε δ : ℤˣ) :
    linkingMatrix ![a, b] ![ε, δ] = !![a, ε + δ; δ + ε, b] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [linkingMatrix]

/-- Three components. -/
theorem linkingMatrix_three (a b c : ℤ) (ε δ η : ℤˣ) :
    linkingMatrix ![a, b, c] ![ε, δ, η] = !![a, ε, η; ε, b, δ; η, δ, c] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [linkingMatrix]

/-- In a chain of at least three components, the components with the numbers `0` and `2` are linked
only if there is no fourth one. -/
theorem linkingMatrix_apply_zero_two {n : ℕ} (a : Fin (n + 4) → ℤ) (ε : Fin (n + 4) → ℤˣ) :
    linkingMatrix a ε 0 2 = 0 := by
  have m₂ : 2 % (n + 4) = 2 := Nat.mod_eq_of_lt (by lia)
  have m₃ : 3 % (n + 4) = 3 := Nat.mod_eq_of_lt (by lia)
  have h₀ : (0 : Fin (n + 4)) ≠ 2 := Fin.ne_of_val_ne (by simp [m₂])
  have h₁ : (1 : Fin (n + 4)) ≠ 2 := Fin.ne_of_val_ne (by simp [m₂])
  have h₂ : (2 : Fin (n + 4)) + 1 ≠ 0 := Fin.ne_of_val_ne (by simp [Fin.val_add, m₃])
  simp [linkingMatrix, h₀, h₁, h₂]

/-- **The order of the first homology group**: for three components the determinant is the product
of the signs times `2 - tr A`, where `A` is the monodromy of the torus bundle. -/
theorem det_linkingMatrix_three (a b c : ℤ) (ε δ η : ℤˣ) :
    (linkingMatrix ![a, b, c] ![ε, δ, η]).det = (ε * δ * η : ℤˣ) *
      (2 - (TorusBundle.cyclicPlumbingMonodromy [(ε, a), (δ, b), (η, c)]).1.trace) := by
  rw [linkingMatrix_three, Matrix.det_fin_three]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or δ with rfl | rfl <;>
    rcases Int.units_eq_one_or η with rfl | rfl <;>
    simp [TorusBundle.cyclicPlumbingMonodromy, Matrix.trace_fin_two] <;> ring

/-- **A necklace in the 3-sphere**: three parallels of the unknot with the framing `1` have, with
any framings, the linking matrix of a necklace with positive clasps. -/
theorem exists_linkingMatrix_eq (a : Fin 3 → ℤ) :
    ∃ L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3,
      L.linkingMatrix a = linkingMatrix a 1 := by
  obtain ⟨K, hK, hv⟩ := Knot.FramedLink.exists_unknot_twisted (-1)
  obtain ⟨ε₀, hε₀, h₀⟩ := Knot.FramedLink.exists_pos_forall_linkingIntegral_pushoff_unknot (-1) hK hv
  obtain ⟨ε₁, hε₁, h₁⟩ := K.exists_pos_forall_link_pushoff 0 (z := 1) hε₀ (by simpa using h₀)
  obtain ⟨ε₂, hε₂, h₂⟩ := FramedCable.ParallelSanity.exists_isParallel K 3
  obtain ⟨C, hC⟩ := h₂ ε₂ hε₂ le_rfl
  refine ⟨C.toLink.toSphere, ?_⟩
  have hl {i j : Fin 3} (h : i ≠ j) : C.toLink.toSphere.sphereLinkingNumber i j = 1 := by
    rw [Knot.Link.sphereLinkingNumber_toSphere]
    exact FramedCable.ParallelSanity.linkingNumber_of_isParallel hC ⟨ε₁, hε₁, h₁⟩ h
  ext i j
  by_cases h : i = j
  · simp [Knot.Link.linkingMatrix, linkingMatrix, h]
  · simp only [Knot.Link.linkingMatrix, linkingMatrix, Matrix.of_apply, if_neg h, hl h]
    decide +revert

end Published2.NecklaceMatrix.Sanity
