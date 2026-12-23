import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.Links3.FaceModel.Generator

/-!
# The braid group representations of a face model

The generators of a braided face model satisfy the relations of the Artin generators of the braid
group, so they define a unitary representation of this group on the functions on the walks.

## Main definitions

* `Published3.FaceModel.braidRep h`: the representation of the braid group on `n` strands by unitary
  matrices that are indexed by the walks of `n` steps.
-/

namespace Published3.FaceModel

variable {V : Type*} [DecidableEq V] [Fintype V] {adj : V → V → Prop} [DecidableRel adj]
  {W : V → V → V → V → ℂ} {n : ℕ} {a b : V}

/-- The unitary representation of the braid group on `n` strands that is given by a braided face
model on the functions on the walks of `n` steps from `a` to `b`: the braid group acts by unitary
matrices, and the Artin generator `σ i` by the generator number `i` of the model.

See more: standard textbooks
Convention: generators are numbered from 0; a matrix acts on a function on the walks as on a column vector. -/
def braidRep (h : IsUnitaryBraided adj W n a b) :
    Braid.BraidGroup n →* Matrix.unitaryGroup (Walk adj n a b) ℂ :=
  Braid.BraidGroup.lift (fun i => ⟨generator adj W n a b i, h.unitary i⟩)
    (fun _ _ hij => Subtype.ext (generator_comm W (Or.inl hij)))
    (fun i j hij => Subtype.ext (h.braid i j hij))

end Published3.FaceModel
