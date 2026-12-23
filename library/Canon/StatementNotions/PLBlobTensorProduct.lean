/-
The tensor product of modules of blob complexes.
-/
import Canon.StatementNotions.AInfinityTensorProduct
import Canon.StatementNotions.PLBlobCategory

/-!
# The tensor product of modules of blob complexes

Let `Y` be a part of the boundaries of `M` and of `M'`.  The blob complexes of `M` with collars
`Y × J` are a right module, and those of `M'` a left module, over the A∞ `1`-category of the blob
complexes of the cylinders `Y × J`.

## Main definitions

* `PLBlob.LocalRelations.BlobCategory.tensorProduct R L`: the tensor product of these modules.
-/

universe w

noncomputable section

namespace PLBlob.LocalRelations.BlobCategory

variable {K : Type w} [CommRing K] {n : ℕ} {S : SystemOfFields (n + 1)} {U : LocalRelations S K}
  {M M' : Manifold (n + 1)} {Y : Manifold n} {d : S.Field Y.bdry} {A : U.BlobCategory d}
  {p : BoundaryPart M Y} {r : S.Field p.rest} {p' : BoundaryPart M' Y} {r' : S.Field p'.rest}

/-- The **tensor product** of a right and a left module of blob complexes over the category of `Y`.

See more: morrison-walker-blob-complex p.98 -/
def tensorProduct (R : A.RightModule p r) (L : A.LeftModule p' r') :
    ChainComplex (ModuleCat.{w} K) ℕ :=
  AInfinityCategory.tensorProduct R.toRightModule L.toLeftModule

end PLBlob.LocalRelations.BlobCategory

end
