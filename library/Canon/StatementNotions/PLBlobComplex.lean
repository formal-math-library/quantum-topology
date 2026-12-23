/-
The blob complex of a compact piecewise-linear manifold.
-/
import Canon.Lemmas.StatementNotions.PLBlobLabels.Commute
import Canon.StatementNotions.FinsetFunctor
import Canon.StatementNotions.SignedTuples

/-!
# The blob complex

The chains of degree `m` of the blob complex are the sums of labelled diagrams on `m` blobs, where
two orders of the blobs differ by the sign of the permutation, and the differential is the
alternating sum of forgetting a blob.

## Main definitions

* `PLBlob.LocalRelations.forget U C ha hQ`: the map that forgets a blob.
* `PLBlob.LocalRelations.labels U C`: the labelled diagrams as a functor on finite sets of blobs.
* `PLBlob.LocalRelations.blobComplex U C`: the blob complex.
-/

open CategoryTheory

universe w

noncomputable section

namespace PLBlob.LocalRelations

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X : Manifold (n + 1)} {K : Type w} [CommRing K]
  (U : LocalRelations S K) (C : Set (S.Field X.boundary))

section

variable {P Q : Finset (Blob X)} {a : Blob X} (ha : a ∉ P) (hQ : ∀ b, b ∈ Q ↔ b = a ∨ b ∈ P)

/-- The linear map that forgets the blob `a` of the diagrams on `Q`, where `P` consists of the other
blobs. -/
def forget : U.Labels C Q →ₗ[K] U.Labels C P := (exists_isForget hQ ha).choose

theorem isForget_forget : IsForget a (U.forget C ha hQ) := (exists_isForget hQ ha).choose_spec

end

/-- The labelled diagrams on the finite sets of blobs, with the maps that forget blobs. -/
def labels : (Finset (Blob X))ᵒᵖ ⥤ ModuleCat.{w} K :=
  FinsetFunctor.functor (V := fun Q => ModuleCat.of K (U.Labels C Q))
    (δ := fun _ _ _ ha hQ => ModuleCat.ofHom (U.forget C ha hQ))
    fun _ _ _ _ _ _ ha₁ h₁ hb k₁ hb₂ h₂ ha k₂ => ModuleCat.hom_ext <|
      (U.isForget_forget C ha₁ h₁).comm (U.isForget_forget C hb₂ h₂) (U.isForget_forget C hb k₁)
        (U.isForget_forget C ha k₂)

/-- The **blob complex** of the manifold `X`, with coefficients in a system of fields and local
relations, and with boundary values in the set `C`.

See more: morrison-walker-blob-complex p.23 ; morrison-walker-blob-complex p.21
Convention: the labels of the twigs are elements of a tensor product, as on p.21, and the blobs of a configuration are distinct; a boundary condition `c` is the set `C = {c}`. -/
def blobComplex : ChainComplex (ModuleCat.{w} K) ℕ := SignedTuples.complex (U.labels C)

end PLBlob.LocalRelations

end
