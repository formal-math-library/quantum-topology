/-
The root datum of a connected reductive group, with its normalised Cartan datum.
-/
import Canon.QuantumGroup.CartanDatum
import Canon.RootSystem.Basic
import Canon.RootSystem.Datum
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# The root datum of a connected reductive group

A connected reductive algebraic group `G` over an algebraically closed field, with a maximal
torus and a Borel subgroup containing it, is given up to isomorphism by its based root datum:
the weight lattice `Λ` (the characters of the torus), the coweight lattice `Λ^∨ = Hom(Λ, ℤ)`,
the simple roots `α_i` in `Λ` and the simple coroots `α_i^∨` in `Λ^∨`, whose pairings
`⟨α_j, α_i^∨⟩` are the entries of a Cartan matrix of finite type.  The quantum group of `G` also
needs the symmetrised Cartan matrix `α_i · α_j = d_i a_ij`, normalised so that the short roots
of every simple factor have square length `2`.

## Main definitions

* `QuantumGroup.ReductiveDatum I Λ`: such a datum on the index set `I` of the simple roots, with
  weight lattice `Λ`.
* `QuantumGroup.ReductiveDatum.latticeDatum`: the lattice data of the quantum group of `G`, whose
  torus part `K_μ` is indexed by the coweights `μ`.
-/

namespace QuantumGroup

/-- The **root datum of a connected reductive group** `G`, with its normalised Cartan datum: on
the finite index set `I` of the simple roots and the free abelian group `Λ` of finite rank of the
weights of `G`, it consists of

* a Cartan datum of finite type `cartan`, with Cartan matrix `a` and symmetrizers `d`,
  normalised so that every connected component of the Dynkin diagram has an index with `d i = 1`;
  the integer `α_i · α_j = d i * a i j` is the entry of the symmetrised Cartan matrix of `G`;
* the simple roots `root i = α_i`, elements of `Λ`;
* the simple coroots `coroot i = α_i^∨`, additive maps from `Λ` to `ℤ`: the coweight lattice
  `Λ^∨` is the group of all additive maps `Λ → ℤ`, and the pairing `⟨x, μ⟩` of a weight `x` with
  a coweight `μ` is the value `μ x`;

such that `⟨α_j, α_i^∨⟩ = a i j`.  This is a root datum of type `cartan` in Lusztig's sense, with
`Y = Λ^∨` and `X = Λ`; the whole root system is generated from the simple roots and coroots by
the Weyl group.  For `SL₂` the lattice is `ℤ` and the simple root is `2`; for `PGL₂` the lattice
is `ℤ` and the simple root is `1`; for a torus the index set is empty.

See more: standard textbooks
Convention: the group is given by its based root datum with the coweight lattice taken as the dual `Hom(Λ, ℤ)` of the weight lattice, with which it is in perfect pairing; the symmetrizers of the Cartan matrix, normalised to `1` on the short roots of each simple factor, are part of the datum, as the quantum group needs them. -/
structure ReductiveDatum (I : Type*) [Fintype I] (Λ : Type*) [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] where
  /-- The Cartan datum: the Cartan matrix `a` of `G` and its symmetrizers `d`. -/
  cartan : CartanDatum I
  /-- The Cartan datum is of finite type. -/
  isFiniteType : cartan.IsFiniteType
  /-- The symmetrizers are normalised: `1` on the short roots of each simple factor. -/
  isNormalized : cartan.IsNormalized
  /-- The simple roots `α_i`, elements of the weight lattice. -/
  root : I → Λ
  /-- The simple coroots `α_i^∨`, as additive maps `x ↦ ⟨x, α_i^∨⟩` on the weight lattice. -/
  coroot : I → Λ →+ ℤ
  /-- The pairing of a simple root with a simple coroot is a Cartan integer:
  `⟨α_j, α_i^∨⟩ = a i j`. -/
  coroot_root : ∀ i j, coroot i (root j) = cartan.cartan i j

namespace ReductiveDatum

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ)

/-- The lattice data of the quantum group of `G`: the torus part `K_μ` is indexed by the
coweights `μ`, additive maps `Λ → ℤ`; the element `K_i = K_(d_i α_i^∨)` of the commutator of
`E_i` and `F_i` belongs to the coweight `d i • α_i^∨`, and `K_μ E_i = q ^ ⟨α_i, μ⟩ • E_i K_μ`. -/
def latticeDatum : LatticeDatum G.cartan (Λ →+ ℤ) :=
  LatticeDatum.mk (fun i => (G.cartan.d i : ℤ) • G.coroot i) (fun j => AddMonoidHom.eval (G.root j))
    (fun i j => by
      rw [AddMonoidHom.eval_apply_apply, AddMonoidHom.smul_apply, G.coroot_root, smul_eq_mul])

/-- The coweight of `K_i` in the lattice data of `G` is `d i • α_i^∨`. -/
@[simp]
theorem latticeDatum_root (i : I) :
    G.latticeDatum.root i = (G.cartan.d i : ℤ) • G.coroot i :=
  rfl

/-- The pairing of a coweight `μ` with the simple root `α_j` in the lattice data of `G` is the
value `μ α_j`. -/
@[simp]
theorem latticeDatum_pairing (j : I) (μ : Λ →+ ℤ) :
    G.latticeDatum.pairing j μ = μ (G.root j) :=
  rfl

/-- The pairing `B(x, α_i) = (α_i · α_i / 2) ⟨x, α_i^∨⟩ = d i * ⟨x, α_i^∨⟩` of a weight with a
simple root, for the invariant form normalised by the symmetrised Cartan matrix. -/
def rootPairing (i : I) : Λ →+ ℤ :=
  (G.cartan.d i : ℤ) • G.coroot i

/-- `B(α_j, α_i) = d i * a i j`, the entry `α_i · α_j` of the symmetrised Cartan matrix. -/
theorem rootPairing_root (i j : I) :
    G.rootPairing i (G.root j) = (G.cartan.d i : ℤ) * G.cartan.cartan i j := by
  rw [rootPairing, AddMonoidHom.smul_apply, G.coroot_root, smul_eq_mul]

end ReductiveDatum

end QuantumGroup
