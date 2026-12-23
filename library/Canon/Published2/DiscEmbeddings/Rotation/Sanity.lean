/-
Tests for the rotation of embeddings of planes.
-/
import Canon.Published2.DiscEmbeddings.Rotation
import Canon.Lemmas.FactorizationHomology.MarkedTurn

/-!
# Tests for the rotation of embeddings of planes

* The angles modulo `2π` act, the identity is fixed, and a composite goes to the composite.
* A disc `p ↦ a p + b` goes to the disc of the same size whose centre is `b` turned by `θ`.
* The quarter turn moves a disc with its centre on the right to one with its centre above.
* The half-turn of the embedding of two planes as the left and the right half-plane has the first
  plane on the right; the rotations by the angles between `0` and `π` are the isotopy that gives
  the braiding.
-/

noncomputable section

namespace Published2.DiscEmbeddings.RotationSanity

open FactorizationHomology FactorizationHomology.Disk2Op PlaneMap

variable {l m n : ℕ}

/-- The maps of the rotated embedding. -/
theorem rotate_map (θ : ℝ) (f : PlanesEmbedding m n) (i : Fin m) (p : EuclideanSpace ℝ (Fin 2)) :
    (rotate θ f).map i p = rot θ (f.map i (rot (-θ) p)) :=
  rfl

/-- A plane turned back by `θ` and then by `θ` is where it was. -/
theorem rot_rot_neg (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : rot θ (rot (-θ) p) = p := by
  rw [rot_rot, add_neg_cancel, rot_zero]
  rfl

/-- **The identity is fixed.** -/
theorem rotate_refl (θ : ℝ) : rotate θ (PlanesEmbedding.refl n) = PlanesEmbedding.refl n :=
  PlanesEmbedding.ext' rfl (funext fun _ => funext fun p => rot_rot_neg θ p)

/-- The angle `0` acts trivially. -/
theorem rotate_zero (f : PlanesEmbedding m n) : rotate 0 f = f :=
  PlanesEmbedding.ext' rfl (funext fun i => funext fun p => by
    rw [rotate_map, neg_zero, rot_zero]
    rfl)

/-- **The angles act**: the sum of two angles acts as one after the other. -/
theorem rotate_add (θ φ : ℝ) (f : PlanesEmbedding m n) :
    rotate (θ + φ) f = rotate θ (rotate φ f) :=
  PlanesEmbedding.ext' rfl (funext fun i => funext fun p => by
    simp only [rotate_map, rot_rot]
    congr 3
    ring)

/-- The full turn acts trivially, so the circle acts. -/
theorem rotate_two_pi (f : PlanesEmbedding m n) : rotate (2 * Real.pi) f = f :=
  PlanesEmbedding.ext' rfl (funext fun i => funext fun p => by
    rw [rotate_map, rot_two_pi, rot_eq_self (α := -(2 * Real.pi)) (by simp) (by simp)]
    rfl)

/-- The rotation of a composite is the composite of the rotations. -/
theorem rotate_comp (θ : ℝ) (f : PlanesEmbedding l m) (g : PlanesEmbedding m n) :
    rotate θ (f.comp g) = (rotate θ f).comp (rotate θ g) :=
  PlanesEmbedding.ext' rfl (funext fun i => funext fun p => by
    change rot θ (g.map _ (f.map i (rot (-θ) p))) =
      rot θ (g.map _ (rot (-θ) (rot θ (f.map i (rot (-θ) p)))))
    rw [rot_neg_rot]
    rfl)

/-- **A disc goes to the disc with the turned centre** and the same size. -/
theorem rotate_affine (θ a : ℝ) (b : EuclideanSpace ℝ (Fin 2)) (f : PlanesEmbedding m n)
    (i : Fin m) (hf : ∀ p, f.map i p = a • p + b) (p : EuclideanSpace ℝ (Fin 2)) :
    (rotate θ f).map i p = a • p + rot θ b := by
  have h : ∀ (φ : ℝ) (v w : EuclideanSpace ℝ (Fin 2)),
      rot φ (a • v + w) = a • rot φ v + rot φ w := fun φ v w => by
    rw [rot_eq_toEuclideanCLM, map_add, map_smul]
  rw [rotate_map, hf, h, rot_rot_neg]

/-- **The quarter turn goes counterclockwise**: a disc `p ↦ a p + (1, 0)` with its centre to the
right of the origin goes to the disc of the same size with the centre `(0, 1)`, above the origin. -/
theorem rotate_quarter (a : ℝ) (f : PlanesEmbedding m n) (i : Fin m)
    (hf : ∀ p, f.map i p = a • p + !₂[1, 0]) (p : EuclideanSpace ℝ (Fin 2)) :
    (rotate (Real.pi / 2) f).map i p = a • p + !₂[0, 1] := by
  rw [rotate_affine _ a _ f i hf]
  congr 1
  refine PiLp.ext fun j => ?_
  fin_cases j <;> simp [rot]

/-- **The half-turn exchanges the two half-planes**: the first of two planes is embedded on the
left, and after the half-turn on the right. -/
theorem rotate_pi_mulMap (p : EuclideanSpace ℝ (Fin 2)) :
    mulMap.map 0 p 0 < 0 ∧ 0 < (rotate Real.pi mulMap).map 0 p 0 := by
  have h : ∀ q, mulMap.map 0 q 0 < 0 := fun q => IncreasingMap.negExp_neg (q 0)
  refine ⟨h p, ?_⟩
  have h1 : (rotate Real.pi mulMap).map 0 p 0 = -(mulMap.map 0 (rot (-Real.pi) p) 0) := by
    rw [rotate_map]
    simp [rot]
  rw [h1, neg_pos]
  exact h _

/-- The isotopy of the braiding consists of the rotations of the multiplication. -/
theorem braidIsotopy_eq_rotate (t : unitInterval) : braidIsotopy t = rotate (Real.pi * t) mulMap :=
  rfl

end Published2.DiscEmbeddings.RotationSanity

end
