import Canon.PrTensor.Presentation.Proofs.Model4.Small.CompactCode
import Canon.PrTensor.SubBrTens

/-!
# Small sets of transformations in BrFus

A bimodule transformation out of a finite semisimple category is determined on the compact
objects, so the transformations between two functors form a small set.

## Main result

* `BraidedDualizability.BrTensModel.Small.small_transformations`
-/

open CategoryTheory Limits

universe u

namespace BraidedDualizability.BrTensModel.Small

open PrTensor

variable {k : Type u} [Field k]

/-- The bimodule transformations between two 3-morphisms of `BrFus` form a small set. -/
theorem small_transformations (S : SubBrTens k) (hS : S.IsBrFus) {X Y : S.Obj} {C D : S.One X Y}
    {M N : S.Two C D} (f g : S.Three M N) : Small.{u} (f.1 ⟶ g.1) := by
  obtain ⟨c, j, -, -, hj⟩ := exists_linCode k (M := M.1.carrier) ((hS.2.2.2.1 M.1).1 M.2)
  let F := f.1.toHom.toBimoduleFunctor.toFunctor
  let G := g.1.toHom.toBimoduleFunctor.toFunctor
  have : PreservesColimitsOfSize.{u, u} F := f.1.toHom.preservesColimits
  have : PreservesFilteredColimitsOfSize.{u, u} F := ⟨fun J _ _ ↦ inferInstance⟩
  refine small_of_injective (f := fun η : f.1 ⟶ g.1 ↦
    (fun b : c.Obj ↦ η.1.app (j.obj b) : ∀ b : c.Obj, F.obj (j.obj b) ⟶ G.obj (j.obj b)))
    fun η θ h ↦ Subtype.ext ?_
  exact (whiskerLeft_bijective hj F G).1 (NatTrans.ext h)

end BraidedDualizability.BrTensModel.Small
