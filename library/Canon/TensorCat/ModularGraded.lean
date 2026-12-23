import Canon.TensorCat.FusionGraded
import Canon.TensorCat.GRibbon

/-!
# Modular graded categories

* `FurtherTheory.gradedSMatrix`: the S-matrix of a family of objects of degree `1`.
* `FurtherTheory.IsModularGraded`: a `G`-ribbon `G`-fusion category is `G`-modular.
-/

universe w w' v u

namespace FurtherTheory

open CategoryTheory MonoidalCategory TensorCat

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]

/-- The S-matrix of a finite sequence of objects of degree `1`: the entry of two of them is the
trace of their double braiding, the braiding being that of the neutral component. -/
noncomputable def gradedSMatrix (S : BraidedGCrossed k G C) {n : ℕ} (I : Fin n → C)
    (hI : ∀ i, S.grading.component 1 (I i)) : Matrix (Fin n) (Fin n) k :=
  Matrix.of fun i j => PivotalCategoryB.scalarTrace k
    ((S.trivialBraiding (I i) (hI i) (I j)).hom ≫ (S.trivialBraiding (I j) (hI j) (I i)).hom)

/-- A braided `G`-crossed pivotal category over `k` is `G`-modular when it is a `G`-fusion
category, it is `G`-ribbon and its S-matrix, that of the simple objects of degree `1` in a
representative set, is invertible.

See more: turaev-virelizier-3-dimensional-homotopy p.7
Convention: the S-matrix is asked to be invertible for every representative set; all give the same matrix up to renumbering. -/
structure IsModularGraded (S : BraidedGCrossed k G C) : Prop where
  /-- The category is `G`-fusion. -/
  isFusionGraded : IsFusionGraded k S.grading
  /-- The category is `G`-ribbon. -/
  isGRibbon : S.IsGRibbon
  /-- The S-matrix is invertible. -/
  isUnit_det_sMatrix : ∀ (n : ℕ) (I : Fin n → C) (h : S.grading.IsRepresentativeSimples k 1 I),
    IsUnit (gradedSMatrix S I h.mem).det

end FurtherTheory
