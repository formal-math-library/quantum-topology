import Canon.Lemmas.Links2.GluingFlag.FlagSign
import Canon.Published2.GluingFlag.FlagSign
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Tests for the signs of flags

* The flag with the vertices in the given order has the sign of the tetrahedron, and exchanging two
  vertices changes the sign.
* The signs of the flags orient the barycentric subdivision exactly when the signs of the tetrahedra
  orient the gluing.
* They are the orientations of the small tetrahedra.
-/

namespace Published2.GluingFlag.FlagSignSanity

universe u

open Equiv GluingOrientation

variable {τ : Type u} {g : TetrahedralGluing τ} {s : τ → ℤˣ}

/-- Value. With the vertices in the given order a flag has the sign of its tetrahedron. -/
theorem flagSign_one (t : τ) : flagSign s (t, 1) = s t := one_mul (s t)

/-- Exchanging two vertices of the ordering changes the sign. -/
theorem flagSign_mul_swap (t : τ) (σ : Perm (Fin 4)) {i j : Fin 4} (h : i ≠ j) :
    flagSign s (t, σ * swap i j) = -flagSign s (t, σ) := by
  simp [flagSign, Perm.sign_swap h]

/-- The barycentric subdivision is oriented by the signs of the flags exactly when the gluing is
oriented. -/
theorem isOrientation_iff :
    IsOrientation (barycentricSubdivision g) (flagSign s) ↔ IsOrientation g s :=
  isOrientation_flagSign_iff

/-- The sign of a flag is the orientation of its small tetrahedron: for a tetrahedron of sign `1`
the barycentres of the simplices of the flag, in the order of their dimensions, have barycentric
coordinates with a determinant of that sign. -/
theorem det_barycentres (σ : Perm (Fin 4)) :
    Matrix.det (fun i j : Fin 4 => if σ⁻¹ j ≤ i then 1 / ((i : ℕ) + 1 : ℚ) else 0) =
      (flagSign (fun _ : Unit => 1) ((), σ) : ℤˣ) / 24 := by
  let L : Matrix (Fin 4) (Fin 4) ℚ := .of fun i j => if j ≤ i then 1 / ((i : ℕ) + 1) else 0
  have hL : L.det = 1 / 24 := by
    rw [Matrix.det_of_isLowerTriangular L fun i j hij => if_neg hij.not_ge]
    simp [L, Fin.prod_univ_four]
    norm_num
  refine (L.det_permute' σ⁻¹).trans ?_
  rw [hL, flagSign, mul_one, Perm.sign_inv, mul_one_div]

end Published2.GluingFlag.FlagSignSanity
