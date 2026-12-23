import Canon.Braid.BlockCrossing
import Canon.Published3.FaceModel.BraidRep

/-!
# Fusion of face models

Let `m` be a number of steps and `c` an eigenvalue of the generators of a braided face model. On the
walks of `m` steps from `a` to `b` the functions that all generators multiply by `c` are those of
`m` strands that are joined by a symmetriser. If these functions are the multiples of one function,
for all `a` and `b`, then the model can be fused: the fused model has an edge from `a` to `b` when
there is such a function other than zero, and its face is a block of `m * m` faces, in which `m`
strands cross `m` strands.

## Main definitions

* `Published3.FaceModel.FusedEdges adj W m c`: unit vectors for the edges of the fused model.
* `Published3.FaceModel.fusedWeight h E`: the Boltzmann weights of the fused model.
-/

namespace Published3.FaceModel

open Matrix

variable {V : Type*} [DecidableEq V] [Fintype V] {adj : V → V → Prop} [DecidableRel adj]
  {W : V → V → V → V → ℂ} {m : ℕ} {c : ℂ}

/-- The edges of the model that arises from a face model by fusion of `m` steps into one, for the
eigenvalue `c` of the generators: for all vertices `a` and `b` a function on the walks of `m` steps
from `a` to `b` that spans the common eigenspace of all generators for the eigenvalue `c`.  It is a
unit vector where `a` and `b` are joined by an edge of the fused model, and zero otherwise.

See more: standard notion (Tartaglia and Pearce, Fused RSOS lattice models as higher-level nonunitary minimal
cosets, arXiv:1509.07576, Section 3.2.1 (after Date, Jimbo, Miwa and Okado, 1986))
Convention: the fused model has at most one edge from `a` to `b`, so only models whose common eigenspaces have dimension at most one are fused; the functions are fixed up to phases. -/
structure FusedEdges (adj : V → V → Prop) [DecidableRel adj] (W : V → V → V → V → ℂ) (m : ℕ)
    (c : ℂ) where
  /-- The function of the edge from `a` to `b`. -/
  vec (a b : V) : Walk adj m a b → ℂ
  /-- All generators of the face model multiply it by `c`. -/
  generator_mulVec (a b : V) (i : Fin (m - 1)) : generator adj W m a b i *ᵥ vec a b = c • vec a b
  /-- It is zero or a unit vector. -/
  norm (a b : V) : vec a b = 0 ∨ star (vec a b) ⬝ᵥ vec a b = 1
  /-- Every function that all generators multiply by `c` is a multiple of it. -/
  exists_eq_smul (a b : V) (f : Walk adj m a b → ℂ)
    (hf : ∀ i, generator adj W m a b i *ᵥ f = c • f) : ∃ t : ℂ, f = t • vec a b

/-- The function on the walks of `m + m` steps from `x` to `y` that stands for the walk of two steps
with the vertices `x`, `i`, `y` in the fused model: on the walks that are at `i` after `m` steps it
is the product of the functions of the edges from `x` to `i` and from `i` to `y`, and it is zero on
the other walks. -/
def FusedEdges.join (E : FusedEdges adj W m c) (x i y : V) : Walk adj (m + m) x y → ℂ :=
  fun p => if h : p.1 ⟨m, by omega⟩ = i then
    E.vec x i ⟨fun k => p.1 ⟨k, by omega⟩, p.2.1, h, fun k => p.2.2.2 ⟨k, by omega⟩⟩ *
      E.vec i y ⟨fun k => p.1 ⟨m + k, by omega⟩, h, p.2.2.1, fun k => p.2.2.2 ⟨m + k, by omega⟩⟩
  else 0

/-- The Boltzmann weight `fusedWeight h E l d r u` of the face with the corners `l` on the left, `d`
below, `r` on the right and `u` above in the fused model: the braid in which `m` strands cross `m`
strands acts on the walks of `m + m` steps from `l` to `r`, by a block of `m * m` faces, and the
weight is its matrix entry from the vector of `l, d, r` to the vector of `l, u, r`.  With these
weights the generators of the fused model are the crossings of cables of `m` strands.

See more: standard textbooks
Convention: the functions of the edges have norm 1, which fixes them up to phases; other phases change the weights by a gauge transformation. -/
def fusedWeight (h : ∀ x y, IsUnitaryBraided adj W (m + m) x y) (E : FusedEdges adj W m c)
    (l d r u : V) : ℂ :=
  star (E.join l u r) ⬝ᵥ
    ((braidRep (h l r) (Braid.blockCrossing m m) : Matrix _ _ ℂ) *ᵥ E.join l d r)

end Published3.FaceModel
