/-
Blob diagrams as chains of the blob complex.
-/
import Canon.Lemmas.FieldTheoryResults.BlobAction.Pairing
import Canon.StatementNotions.PLBlobComplex

/-!
# Blob diagrams as chains

A field with blobs and labels gives a chain of the blob complex.

## Main definitions

* `PLBlob.LocalRelations.chain U C B x v`: the blob diagram with field `x`, blobs `B` and labels
  `v`.
* `PLBlob.LocalRelations.ofField U C x`: a field, as a chain of degree `0`.
-/

open CategoryTheory MonoidalCategory

universe w

noncomputable section

namespace PLBlob.LocalRelations

open SignedTuples

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X : Manifold (n + 1)} {K : Type w} [CommRing K]
  (U : LocalRelations S K) (C : Set (S.Field X.boundary))

/-- The **blob diagram** with the field `x`, the blobs `B` and the labels `v` of the twigs, as a
chain of the blob complex.

See more: morrison-walker-blob-complex p.21 ; morrison-walker-blob-complex p.23
Convention: the chain is zero if the field, the blobs and the labels do not form a blob diagram. -/
def chain {m : ℕ} (B : Fin m ↪ Blob X) (x : S.Field X) (v : ∀ b : Blob X, S.Field b.ball →₀ K) :
    (U.blobComplex C).X m :=
  gen (U.labels C) B subset_rfl (U.diagram C (entries B) x v)

/-- A **field**, as a chain of degree `0` of the blob complex: the chain map that takes `1` to the
blob diagram with this field and without blobs.

See more: morrison-walker-blob-complex p.20
Convention: the chain is zero if the boundary value of the field is not in `C`. -/
def ofField (x : S.Field X) : 𝟙_ (ChainComplex (ModuleCat.{w} K) ℕ) ⟶ U.blobComplex C :=
  ChainFactorization.unitHom (U.chain C .ofIsEmpty x 0)

end PLBlob.LocalRelations

end
