/-
Values and properties of the nullity of a framed link.
-/
import Canon.Published3.Knot.LinkingNullity
import Canon.Knot.Standard
import Canon.Lemmas.Braid.ClosureInertia
import Canon.Lemmas.Knot.LinkingInertia
import Canon.QuantumInvariant.Broda

/-!
# The nullity of a framed link: values and properties

The nullity is the dimension of the kernel of the linking matrix and an invariant of framed links
up to isotopy and handle slides.  The unknot has nullity one for the framing zero and zero
otherwise, the trivial link with framings zero has one for each component, and the Hopf link has
nullity zero for the framings zero and one for the framings one.
-/

namespace Published3.Knot.LinkingNullitySanity

open scoped Manifold Matrix
open Metric _root_.Knot _root_.Knot.IntFramedLink

variable {m n : ℕ}

/-- Property. The nullity is the dimension of the space of the rational vectors that the linking
matrix sends to zero. -/
theorem linkingNullity_eq_finrank_ker
    (L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    linkingNullity L = Module.finrank ℚ (LinearMap.ker
      ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℚ)).mulVecLin) := by
  have h := LinearMap.finrank_range_add_finrank_ker
    ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℚ)).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  unfold linkingNullity Matrix.rank
  omega

/-- The rank over the rational numbers of `M * A * Mᵀ` is that of `A` when the determinant of the
integral matrix `M` is a unit. -/
theorem rank_mul_mul_transpose (A M : Matrix (Fin n) (Fin n) ℤ) (hM : IsUnit M.det) :
    ((M * A * Mᵀ).map (Int.cast : ℤ → ℚ)).rank = (A.map (Int.cast : ℤ → ℚ)).rank := by
  have hU : IsUnit (M.map (Int.castRingHom ℚ)).det := by
    have h := (Int.castRingHom ℚ).map_det M
    rw [RingHom.mapMatrix_apply] at h
    rw [← h]
    exact hM.map _
  change ((M * A * Mᵀ).map (Int.castRingHom ℚ)).rank = (A.map (Int.castRingHom ℚ)).rank
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.rank_mul_eq_left_of_isUnit_det _ _
    (by rwa [Matrix.transpose_map, Matrix.det_transpose]),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hU]

/-- Property. Isotopic framed links, whose components may be permuted and reversed, have the same
nullity. -/
theorem linkingNullity_eq_of_isotopicB
    {L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : L.IsotopicB L') : linkingNullity L' = linkingNullity L := by
  obtain ⟨e, M, hM, hL⟩ := h.exists_linkingMatrix_eq_mul_mul_transpose
  have hmn : n = m := by simpa using Fintype.card_congr e
  unfold linkingNullity
  rw [hL, rank_mul_mul_transpose _ _ hM, ← Matrix.submatrix_map, Matrix.rank_submatrix, hmn]

/-- Property. A handle slide does not change the nullity. -/
theorem linkingNullity_eq_of_isHandleSlide
    {L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : Kirby.IsHandleSlide L L') : linkingNullity L' = linkingNullity L := by
  obtain ⟨e, M, hM, hL⟩ := h.exists_linkingMatrix_eq_mul_mul_transpose
  have hmn : m = n := by simpa using Fintype.card_congr e
  have h1 := rank_mul_mul_transpose (L.toLink.linkingMatrix L.framing) M hM
  rw [← hL, ← Matrix.submatrix_map, Matrix.rank_submatrix] at h1
  unfold linkingNullity
  omega

/-- Value. A framed knot has nullity one when its framing is zero, and zero otherwise. -/
theorem linkingNullity_knot
    (L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    linkingNullity L = if L.framing 0 = 0 then 1 else 0 := by
  have h : (L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℚ) =
      Matrix.diagonal fun _ => (L.framing 0 : ℚ) := by
    ext i j
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    simp
  unfold linkingNullity
  rw [h, Matrix.rank_diagonal]
  split_ifs with h0 <;> simp [h0]

/-- Value. The trivial link with `n` components and framings zero has nullity `n`. -/
theorem linkingNullity_unlink (n : ℕ) :
    linkingNullity (toSphere ⟨unlink n, fun _ => 0⟩) = n := by
  have h : ((toSphere ⟨unlink n, fun _ => 0⟩).toLink.linkingMatrix
      (toSphere ⟨unlink n, fun _ => 0⟩).framing).map (Int.cast : ℤ → ℚ) = 0 := by
    ext i j
    simp [toSphere, Link.linkingMatrix, Link.linkingNumber_unlink]
  unfold linkingNullity
  rw [h, Matrix.rank_zero, Nat.sub_zero]

/-- The rational linking matrix of the Hopf link with framings `a` and `b`. -/
theorem linkingMatrix_hopfLink (a b : ℤ) :
    ((toSphere ⟨hopfLink, ![a, b]⟩).toLink.linkingMatrix
        (toSphere ⟨hopfLink, ![a, b]⟩).framing).map (Int.cast : ℤ → ℚ) =
      !![(a : ℚ), -1; -1, (b : ℚ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toSphere, Link.linkingMatrix, Link.linkingNumber_hopfLink]

/-- Value. The Hopf link with both framings zero has nullity zero. -/
theorem linkingNullity_hopfLink_zero_zero :
    linkingNullity (toSphere ⟨hopfLink, ![0, 0]⟩) = 0 := by
  unfold linkingNullity
  rw [linkingMatrix_hopfLink, Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2
    (by simp [Matrix.det_fin_two_of])), Fintype.card_fin]

/-- Value. The Hopf link with both framings one has nullity one. -/
theorem linkingNullity_hopfLink_one_one :
    linkingNullity (toSphere ⟨hopfLink, ![1, 1]⟩) = 1 := by
  have h : (!![1, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, 0; -1, 1] * Matrix.diagonal ![1, 0] * !![1, 0; -1, 1]ᵀ := by decide
  have h1 : (!![((1 : ℤ) : ℚ), -1; -1, ((1 : ℤ) : ℚ)]).rank = 1 := by
    have h2 : !![((1 : ℤ) : ℚ), -1; -1, ((1 : ℤ) : ℚ)] =
        (!![1, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [h2, h, rank_mul_mul_transpose _ _ (by decide), Matrix.diagonal_map Int.cast_zero,
      Matrix.rank_diagonal]
    decide
  unfold linkingNullity
  rw [linkingMatrix_hopfLink, h1]

/-- Link. For the framed closure of a braid word the nullity is that of the linking matrix of the
word, which enters the invariant `Broda.IsInvariant` of 4-manifolds. -/
theorem linkingNullity_eq_nullity {w : List (Fin (m - 1) × Bool)}
    {L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {e : Fin n → ReshetikhinTuraev.Component w} (h : Braid.IsFramedClosure w L e) :
    linkingNullity L = Broda.IsInvariant.nullity w := by
  let e' := Equiv.ofBijective e h.bijective
  have h1 : (L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℚ) =
      ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℚ)).submatrix e' e' := by
    ext a b
    exact congrArg (Int.cast : ℤ → ℚ) (h.linkingMatrix_apply a b)
  unfold linkingNullity Broda.IsInvariant.nullity
  rw [h1, Matrix.rank_submatrix, ← Fintype.card_congr e', Fintype.card_fin]

end Published3.Knot.LinkingNullitySanity
