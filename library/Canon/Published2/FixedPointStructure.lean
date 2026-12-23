/-
Objects with the structure of a homotopy fixed point of a group of rotations of framings.
-/
import Canon.Bordism.Higher.PointEvaluation
import Canon.HigherCat.DwyerKan
import Canon.HigherCat.SingularCompHom

/-!
# Objects with the structure of a homotopy fixed point

By the cobordism hypothesis the fully dualizable objects of a symmetric monoidal `(∞, n)`-category
are the values at the point of the framed field theories of dimension `n`.  The orthogonal group
acts on these theories by changing the framings.  A field theory for manifolds with another
structure, such as an orientation, is given by an object with the structure of a homotopy fixed
point of the structure group.

## Main definitions

* `Published2.FixedPointStructure.HasFixedPointStructure C χ x`: the object `x` has the structure
  of a homotopy fixed point of the group that acts through `χ`.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord

namespace Published2.FixedPointStructure

/-- The object `x` of the symmetric monoidal `(∞, n)`-category `C` **has the structure of a homotopy
fixed point** of the topological group `G`, which acts through a homomorphism `χ : G → O(n)` by
changing the framings: some homotopy fixed point of `G` on the space of framed field theories of
dimension `n` with values in `C` has at the point a value equivalent to `x`.

For the inclusion of the rotation group `SO(n)` in `O(n)` this is a structure for which `x` gives an
oriented field theory.

See more: dsps-dualizable-tensor-categories p.17
See more: lurie-classification-tft-cobordism-hypothesis p.46
Convention: `C` is a functor from Segal's category `Γ` to `n`-uple simplicial spaces; the group acts on the space of framed field theories, which the cobordism hypothesis identifies with that of the fully dualizable objects. -/
def HasFixedPointStructure {n : ℕ} (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) {G : Type}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) (x : (C.obj (1 : ℕ)).Obj) : Prop :=
  letI := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ
  ∃ h : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (symmMonoidalFun (PBordFrGamma n n) C).core) _⦋0⦌,
    IsEquivalentObj (C.obj (1 : ℕ))
      ((PBordFrGamma.evalPoint n C).app (op ⦋0⦌)
        ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h)) x

end Published2.FixedPointStructure
