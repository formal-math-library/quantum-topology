/-
Homeomorphisms acting on the blob complex.
-/
import Canon.Lemmas.StatementNotions.PLBlobMaps.Functoriality
import Canon.StatementNotions.PLHomeoGroup

/-!
# Homeomorphisms act on the blob complex

The homeomorphisms of a manifold act on its blob complex.  They carry the blobs, the fields and
their labels along.  If the boundary values are restricted to a set `C`, then those homeomorphisms
act that preserve `C`.

## Main definitions

* `PLBlob.LocalRelations.homeoMap U C f`: the chain map of a homeomorphism.
* `PLBlob.LocalRelations.homeoAction U C`: the action of homeomorphisms.

## Main results

* `PLBlob.fixingSubgroup_le_stabilizer`: the homeomorphisms that fix the boundary preserve every set
  of boundary values.
-/

open CategoryTheory Pointwise

universe w

noncomputable section

namespace PLBlob

variable {n : ℕ} {X : Manifold (n + 1)} {S : SystemOfFields (n + 1)}

/-- Homeomorphisms take boundary values to boundary values. -/
instance : MulAction (PLHomeo X.carrier X.carrier) (S.Field X.boundary) where
  smul f c := S.map (Manifold.Homeo.boundary f) c
  one_smul := S.map_refl
  mul_smul f g := S.map_trans (Manifold.Homeo.boundary g) (Manifold.Homeo.boundary f)

/-- The homeomorphisms that fix the boundary preserve every set of boundary values. -/
theorem fixingSubgroup_le_stabilizer (C : Set (S.Field X.boundary)) :
    fixingSubgroup (PLHomeo X.carrier X.carrier)
      (Subtype.val ⁻¹' X.boundary.carrier : Set X.carrier) ≤
        MulAction.stabilizer (PLHomeo X.carrier X.carrier) C := fun f hf => by
  have h : Manifold.Homeo.boundary f = .refl _ :=
    PLHomeo.ext fun x => X.incl_injective (Manifold.apply_incl_of_fixes hf x)
  refine MulAction.mem_stabilizer_iff.2 ((Set.image_congr fun c _ => ?_).trans (Set.image_id C))
  change S.map (Manifold.Homeo.boundary f) c = c
  rw [h, S.map_refl]

instance (C : Set (S.Field X.boundary)) : Coe (fixingSubgroup (PLHomeo X.carrier X.carrier)
    (Subtype.val ⁻¹' X.boundary.carrier : Set X.carrier))
      (MulAction.stabilizer (PLHomeo X.carrier X.carrier) C) :=
  ⟨Subgroup.inclusion (fixingSubgroup_le_stabilizer C)⟩

namespace LocalRelations

variable {K : Type w} [CommRing K] (U : LocalRelations S K) (C : Set (S.Field X.boundary))

/-- The chain map of a homeomorphism that preserves the boundary values: it takes the blobs, the
field and the labels to their images. -/
def homeoMap (f : MulAction.stabilizer (PLHomeo X.carrier X.carrier) C) :
    U.blobComplex C ⟶ U.blobComplex C :=
  U.push (.homeo f.1) fun x hx => ⟨S.map f.1 x, S.restricts_map f.1 x,
    S.bd_map f.1 x ▸ f.2.subset (Set.smul_mem_smul_set hx)⟩

/-- The **action of homeomorphisms** on the blob complex with boundary values in `C`: the
homeomorphisms that preserve `C` carry the blobs, the fields and their labels along.

See more: morrison-walker-blob-complex p.8 ; morrison-walker-blob-complex p.24
Convention: all homeomorphisms act if `C` contains all boundary values; otherwise only those that take the boundary values in `C` to each other, among them all that are the identity on the boundary. All homeomorphisms are piecewise linear. -/
def homeoAction :
    MulAction.stabilizer (PLHomeo X.carrier X.carrier) C →* End (U.blobComplex C) where
  toFun f := U.homeoMap C f
  map_one' := push_eq_id rfl _
  map_mul' _ _ := (push_comp_push rfl _ _ _).symm

end LocalRelations

end PLBlob

end
