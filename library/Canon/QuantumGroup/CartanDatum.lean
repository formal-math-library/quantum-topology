/-
Cartan data and lattice data for quantum groups.
-/
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Order.Ring.Int

/-!
# Cartan data and lattice data

The combinatorial input of a Drinfeld–Jimbo quantum group.

* `QuantumGroup.CartanDatum I`: a symmetrizable generalized Cartan matrix `(a i j)` indexed by
  `I`, with chosen positive symmetrizers `d i`.  This is the same thing as a Cartan datum
  `(I, ·)` in Lusztig's sense, via `i · j = d i * a i j`; see `CartanDatum.pairing`.
* `QuantumGroup.LatticeDatum C Λ`: the lattice data of a quantum group: an abelian group `Λ` that
  indexes the torus part `K_μ`, `μ : Λ`, with the elements `root i` (so that `K_i = K_(root i)`)
  and the integer pairings with the simple roots.  Root lattice, weight lattice and Lusztig's
  root data all give such data; for the root lattice see `Canon.QuantumGroup.RootLattice`.
-/

namespace QuantumGroup

/-- A Cartan datum on an index type `I`: a generalized Cartan matrix `cartan = (a i j)` with
integer entries, `a i i = 2` and `a i j ≤ 0` for `i ≠ j`, together with positive integers `d i`
(the symmetrizers) such that `d i * a i j = d j * a j i`.  The index type may be infinite.

Equivalently (Lusztig) a symmetric integer pairing `i · j = d i * a i j` with `i · i` positive
and even and `2 (i · j) / (i · i)` a nonpositive integer for `i ≠ j`.

See more: egno-tensor-categories p.120
See more: khovanov-lauda-iii p.6
Convention: the datum is the Cartan matrix `a i j = 2 (i · j) / (i · i)` with the symmetrizers `d i = (i · i) / 2` of Lusztig's pairing `i · j`; the `d i` are part of the datum and need not be relatively prime, and the index set may be infinite. -/
structure CartanDatum (I : Type*) where
  /-- The generalized Cartan matrix `a i j`. -/
  cartan : Matrix I I ℤ
  /-- The symmetrizers `d i`. -/
  d (i : I) : ℕ
  /-- The diagonal entries are `2`. -/
  cartan_diag : ∀ i, cartan i i = 2
  /-- The off-diagonal entries are nonpositive. -/
  cartan_nonpos : ∀ i j, i ≠ j → cartan i j ≤ 0
  /-- The symmetrizers are positive. -/
  d_pos : ∀ i, 0 < d i
  /-- The matrix `d i * a i j` is symmetric. -/
  symm : ∀ i j, (d i : ℤ) * cartan i j = (d j : ℤ) * cartan j i

namespace CartanDatum

variable {I : Type*} (C : CartanDatum I)

/-- The symmetric integer pairing `i · j = d i * a i j` of a Cartan datum; `i · i = 2 * d i`.

See more: khovanov-lauda-iii p.6
Convention: the symmetric bilinear form on the free abelian group on `I` is recorded by its values `i · j` on pairs of basis elements. -/
def pairing (i j : I) : ℤ :=
  (C.d i : ℤ) * C.cartan i j

/-- A Cartan datum `(I, ·)` is symmetric, in Lusztig's sense, when `i · i = 2` for all `i`,
that is when all symmetrizers `d i` are `1`.  Its form is then the Cartan matrix, which is a
symmetric generalized Cartan matrix.

See more: egno-tensor-categories p.277
See more: khovanov-lauda-iii p.6
See more: standard textbooks
Convention: the condition is on the datum, that is on the form `i · j`, as in Lusztig's definition of a symmetric Cartan datum; a datum with symmetric Cartan matrix and all `d i` equal to a number other than `1` is not symmetric in this sense. -/
def IsSymmetric : Prop :=
  ∀ i, C.d i = 1

/-- The exponent `1 - a i j` of the quantum Serre relation, as a natural number.  It is used for
`i ≠ j` only; for `i = j` the value is `0`. -/
def serreExp (i j : I) : ℕ :=
  (1 - C.cartan i j).toNat

end CartanDatum

/-- The lattice data of a quantum group for the Cartan datum `C`, with values in the abelian
group `Λ` that indexes the group-like generators `K_μ`: a family `root i` of elements of `Λ`, for
which `K_(root i)` is the group-like element in the commutator of `E_i` and `F_i`, and a family
`pairing i : Λ → ℤ` of additive maps, the pairings with the simple roots, so that
`K_μ E_i = q ^ (pairing i μ) • E_i K_μ`.  The two are tied by
`pairing j (root i) = d i * a i j`.

The root lattice with its invariant form, the weight lattice of a realization with the simple
roots, and the lattice `Y` of a root datum `(Y, X)` in Lusztig's sense with
`root i = d i • (i-th simple coroot)` all give such data; the first is `RootDatum.rootLattice`.
No perfect pairing, freeness or finite generation is asked of `Λ`. -/
abbrev LatticeDatum {I : Type*} (C : CartanDatum I) (Λ : Type*) [AddCommGroup Λ] : Type _ :=
  { p : (I → Λ) × (I → Λ →+ ℤ) // ∀ i j, p.2 j (p.1 i) = (C.d i : ℤ) * C.cartan i j }

namespace LatticeDatum

variable {I : Type*} {C : CartanDatum I} {Λ : Type*} [AddCommGroup Λ]

/-- The elements of `Λ` with `K_i = K_(root i)`. -/
def root (R : LatticeDatum C Λ) : I → Λ :=
  R.1.1

/-- The integer pairing with the `i`-th simple root. -/
def pairing (R : LatticeDatum C Λ) : I → Λ →+ ℤ :=
  R.1.2

/-- The lattice data with given elements `root i` and additive maps `pairing i`. -/
def mk (root : I → Λ) (pairing : I → Λ →+ ℤ)
    (h : ∀ i j, pairing j (root i) = (C.d i : ℤ) * C.cartan i j) : LatticeDatum C Λ :=
  ⟨(root, pairing), h⟩

/-- Compatibility: `pairing j (root i) = d i * a i j`. -/
theorem pairing_root (R : LatticeDatum C Λ) (i j : I) :
    R.pairing j (R.root i) = (C.d i : ℤ) * C.cartan i j :=
  R.2 i j

/-- The elements `root i` of the lattice data built by `LatticeDatum.mk`. -/
@[simp]
theorem root_mk (root : I → Λ) (pairing : I → Λ →+ ℤ)
    (h : ∀ i j, pairing j (root i) = (C.d i : ℤ) * C.cartan i j) :
    (mk root pairing h).root = root :=
  rfl

/-- The additive maps `pairing i` of the lattice data built by `LatticeDatum.mk`. -/
@[simp]
theorem pairing_mk (root : I → Λ) (pairing : I → Λ →+ ℤ)
    (h : ∀ i j, pairing j (root i) = (C.d i : ℤ) * C.cartan i j) :
    (mk root pairing h).pairing = pairing :=
  rfl

end LatticeDatum

end QuantumGroup
