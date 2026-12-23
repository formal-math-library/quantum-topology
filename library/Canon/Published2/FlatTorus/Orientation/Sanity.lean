/-
Tests for the standard orientation of the torus and for the oriented torus.
-/
import Canon.Lemmas.Bordism.FlatTorusCircleProduct
import Canon.Lemmas.Manifold.FlatTorusDiffeo
import Canon.Lemmas.Manifold.SpinHalfPlane
import Canon.Lemmas.Surface.FlatTorusClass
import Canon.Published2.FlatTorus.Orientation
import Canon.Surface.Torus

/-!
# Tests for the oriented torus

The projection from `ℝᵈ` preserves orientation and determines the orientation of the torus;
positive bases; translations and matrices of determinant one preserve the orientation, a
reflection does not; the torus of dimension two is the product of two counterclockwise circles
and has genus one.
-/

namespace Published2.FlatTorus.OrientationSanity

open scoped Manifold ContDiff
open Module Manifold

/-- Property. The projection of `ℝᵈ` onto the torus preserves orientation. -/
theorem preserves_proj (d : ℕ) :
    (Orientation.euclidean d).Preserves (orientation d)
      (Manifold.FlatTorus.proj : EuclideanSpace ℝ (Fin d) → Manifold.FlatTorus d) :=
  Manifold.FlatTorus.preserves_proj d

/-- Property. The standard orientation is the only orientation of the torus for which the
projection of `ℝᵈ` preserves orientation. -/
theorem orientation_unique (d : ℕ) (o : Manifold.Orientation (𝓡 d) (Manifold.FlatTorus d))
    (h : (Orientation.euclidean d).Preserves o
      (Manifold.FlatTorus.proj : EuclideanSpace ℝ (Fin d) → Manifold.FlatTorus d)) :
    o = orientation d :=
  h.eq_of_surjective (preserves_proj d) Manifold.FlatTorus.proj_surjective

/-- Link. It is the orientation that the lemmas of the library use. -/
theorem orientation_eq (d : ℕ) : orientation d = Manifold.FlatTorus.orientation d :=
  rfl

/-- Value. A basis of the tangent space at a point of the torus, which is `ℝᵈ`, is positive exactly
when the determinant of the matrix of its coordinates is. -/
theorem positive_iff {d : ℕ}
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin d)))) ℝ (EuclideanSpace ℝ (Fin d)))
    (q : Manifold.FlatTorus d) :
    b.orientation = (orientation d).toFun q ↔
      0 < (Matrix.of fun a c : Fin d =>
        b (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)).symm c) a).det :=
  Manifold.orientation_eq_euclidean_iff b 0

/-- Property. The translations of the torus preserve its orientation. -/
theorem preserves_translation {d : ℕ} (a : Manifold.FlatTorus d) :
    (orientation d).Preserves (orientation d) fun q => a + q :=
  Manifold.FlatTorus.preserves_addDiffeo a

/-- Property. An integer matrix of determinant one acts on the torus by a diffeomorphism that
preserves its orientation. -/
theorem preserves_matrix {d : ℕ} (A : Matrix.SpecialLinearGroup (Fin d) ℤ) :
    (orientation d).Preserves (orientation d) (Manifold.FlatTorus.matrixDiffeo A) :=
  Manifold.FlatTorus.preserves_matrixDiffeo A

/-- Non-example. The reflection `(x, y) ↦ (x, -y)` of the torus `ℝ² / ℤ²` does not preserve its
orientation. -/
theorem not_preserves_reflection :
    ¬ (orientation 2).Preserves (orientation 2) Manifold.FlatTorus.reflection :=
  Manifold.FlatTorus.not_preserves_reflection

/-- Link. The diffeomorphism `[x] ↦ (exp (2 π i x₀), exp (2 π i x₁))` from the torus `ℝ² / ℤ²` onto
the product of two unit circles preserves orientation, for the standard orientation of that
product. -/
theorem preserves_circleProd :
    (orientation 2).Preserves Surface.torusOrientation Manifold.FlatTorus.circleProd :=
  Manifold.FlatTorus.preserves_circleProd

/-- Value. The oriented torus of dimension two has genus one. -/
theorem isOfType_orientedTorus : Surface.IsOfType (orientedTorus 2).carrier 1 0 0 :=
  Surface.isOfType_of_homeomorph_standard
    (Manifold.FlatTorus.circleProd.toHomeomorph.trans Surface.torusHomeomorphStandard)

/-- Property. The oriented torus is diffeomorphic to the product of two unit circles, by a
diffeomorphism that preserves orientation. -/
theorem exists_diffeomorph_orientedTorus :
    ∃ e : (orientedTorus 2).carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ Circle × Circle,
      (orientedTorus 2).orientation.Preserves Surface.torusOrientation e :=
  ⟨Manifold.FlatTorus.circleProd, Manifold.FlatTorus.preserves_circleProd⟩

/-- Property. The projection of `ℝᵈ` onto the oriented torus preserves orientation. -/
theorem preserves_proj_orientedTorus (d : ℕ) :
    (Orientation.euclidean d).Preserves (orientedTorus d).orientation
      (Manifold.FlatTorus.proj : EuclideanSpace ℝ (Fin d) → Manifold.FlatTorus d) :=
  Manifold.FlatTorus.preserves_proj d

/-- Non-example. The torus with the opposite orientation is another oriented manifold. -/
theorem neg_orientation_ne (d : ℕ) : -orientation d ≠ orientation d := fun h =>
  Module.Ray.ne_neg_self _ (congrArg
    (fun o : Manifold.Orientation (𝓡 d) (Manifold.FlatTorus d) => o.toFun 0) h).symm

end Published2.FlatTorus.OrientationSanity
