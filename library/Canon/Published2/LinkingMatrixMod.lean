/-
The linking matrix of a framed link modulo an integer, and its kernel.
-/
import Canon.Knot.LinkingNumber

/-!
# Linking matrices modulo `d`

The linking matrix of a framed link `L` in the 3-sphere presents the first homology of the
3-manifold that surgery on `L` makes.  Over `ℤ/d` its kernel describes the first cohomology of this
manifold with coefficients in `ℤ/d`, and for `d = 2` and an even linking matrix its spin structures.

## Main definitions

* `Published2.LinkingMatrixMod.linkingMatrix d L f`: the linking matrix modulo `d` of the link `L`
  with the framings `f`.
* `Published2.LinkingMatrixMod.kernel d L f`: the kernel of this matrix.
-/

open scoped Manifold

namespace Published2.LinkingMatrixMod

variable {n : ℕ}

/-- The **linking matrix modulo `d`** of a link `L` in the 3-sphere whose `i`-th component carries
the integer framing `f i`: the framings modulo `d` on the diagonal, the linking numbers modulo `d`
off the diagonal.

See more: blanchet-hecke-algebras-modular p.22
See more: bloom-odd-khovanov-homology p.7
Convention: a framed link of the 3-sphere is given by the link `L` and the integer framings `f i` of its components; the second source has `d = 2`. -/
noncomputable def linkingMatrix (d : ℕ)
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (f : Fin n → ℤ) :
    Matrix (Fin n) (Fin n) (ZMod d) :=
  (L.linkingMatrix f).map (Int.cast : ℤ → ZMod d)

/-- The **kernel of the linking matrix modulo `d`** of a framed link in the 3-sphere: the columns
`c` of residues with `∑ j, lk(i, j) c j = 0` in `ℤ/d` for every component `i`, where `lk(i, i)` is
the framing.  They correspond to the first cohomology classes with coefficients in `ℤ/d` of the
3-manifold obtained by surgery on the link; the matrix is singular over the field `ℤ/2` exactly if
its kernel modulo `2` is not zero.

See more: blanchet-hecke-algebras-modular p.22
See more: blanchet-hecke-algebras-modular p.23
Convention: a framed link of the 3-sphere is given by the link `L` and the integer framings `f i` of its components. -/
noncomputable def kernel (d : ℕ)
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (f : Fin n → ℤ) :
    Submodule (ZMod d) (Fin n → ZMod d) :=
  LinearMap.ker (linkingMatrix d L f).mulVecLin

end Published2.LinkingMatrixMod
