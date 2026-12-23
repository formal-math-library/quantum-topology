import Canon.Lemmas.StringNet.GroundStates
import Canon.StringNet.TuraevViroSpace

/-!
# The Kirillov comparison maps from the ground space of the Levin–Wen model

Let `Δ` be a combinatorial map, the combinatorial form of a cell decomposition of a closed
oriented surface `Σ`, and let `C` be a spherical fusion category over a field `k` that is
algebraically closed, of characteristic zero. The Levin–Wen model on the 1-skeleton of `Δ` has
a Hilbert space with a summand for every labelling of the edges by simple objects, the tensor
product over the vertices of the spaces of morphisms at the vertices, and a projector `B_p` for
every 2-cell `p`; its Hamiltonian is the sum of the operators `1 - B_p`, and its ground space
`G_Δ` is the kernel of the Hamiltonian. A vector of the Hilbert space colours the 1-skeleton of
`Δ`, so it has a class in the string-net space of `Σ`; this gives the map `Φ_Δ` from the ground
space to the string-net space. Kirillov's theorem identifies the string-net space with the
Turaev–Viro space, and `Ψ_Δ` is `Φ_Δ` followed by this identification. The two maps `Φ_Δ` and
`Ψ_Δ` are the Kirillov comparison maps of `Δ`.

A coloured graph on the 1-skeleton of `Δ` is a coloured graph dual to the dual map of `Δ`, and
the Hilbert space is the state space of the dual map; so the definitions are written with
`Δ.dual`.

## Main definitions

* `StringNet.levinWenHamiltonian`: the Hamiltonian `H_Δ` of the Levin–Wen model on the
  1-skeleton of `Δ`.
* `StringNet.groundSpace`: the ground space `G_Δ`, the kernel of the Hamiltonian.
* `StringNet.groundSpaceToClosed`: the map `Φ_Δ` from the ground space to the string-net space
  of the closed surface.
* `StringNet.closedEquivTuraevViro`: the isomorphism `κ` of Kirillov from the string-net space
  of the closed surface to the Turaev–Viro space.
* `StringNet.kirillovComparison`: the pair of the comparison maps `Φ_Δ` and `Ψ_Δ = κ ∘ Φ_Δ`.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (Δ : CombinatorialMapB D V E F) (o : Orientation Δ.dual)
  (base : V → D)
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    r (SimpleClass.unit k C) = 1 ∧ ∀ i, r (SimpleClass.dual k i) = r i})
  (hbase : ∀ v, Δ.dual.face (base v) = v)

/-- The Hamiltonian `H_Δ` of the Levin–Wen model on the 1-skeleton of the cell decomposition
`Δ`, an operator on the Hilbert space of the model. The Hilbert space is the state space of the
dual map of `Δ`: the direct sum, over the labellings of the edges by classes of simple objects,
of the tensor products over the vertices `v` of `Δ` of the spaces of morphisms from the unit
object to the product of the labels of the edges at `v`. The vertex projectors are the identity
on this space, and `H_Δ` is the sum over the faces `p` of `Δ` of the operators `1 - B_p`. The
plaquette projector `B_p` acts on a vector through its string net on the 1-skeleton: the map
`puncturedDualGraphMap` of the dual map, which is bijective (Kirillov, Lemma 5.3), reads a
vector as a string net, and `StringNet.plaquette` adds to a string net a loop around `p`. The
dart `base v` ends at the vertex `v`: the product of the labels at `v` starts there. The category
is spherical and the characteristic of `k` is zero, so the operators `B_p` are commuting
projectors. -/
noncomputable def levinWenHamiltonian : Module.End k (stateSpace k C Δ.dual o ⟨base, hbase⟩) :=
  (LinearEquiv.ofBijective (puncturedDualGraphMap k Δ.dual o ⟨base, hbase⟩ ⟨r.1, r.2.1, r.2.2.2⟩)
    (bijective_weightedDualGraphMap k Δ.dual o base hbase r.1
      fun i => ne_zero_of_sq_smul_id_eq_dim k (r.2.1 i))).symm.conj
    (∑ᶠ p : F, (1 - plaquette k (C := C) Δ.dual o base p))

/-- The ground space `G_Δ` of the Levin–Wen model on the 1-skeleton of the cell decomposition
`Δ`, a subspace of the Hilbert space of the model: the kernel of the Hamiltonian
`StringNet.levinWenHamiltonian`, the sum of the operators `1 - B_p`. For a spherical fusion
category in characteristic zero the eigenvalues of the Hamiltonian are natural numbers, and the
ground space is the eigenspace of the lowest one, `0`. -/
noncomputable def groundSpace : Submodule k (stateSpace k C Δ.dual o ⟨base, hbase⟩) :=
  LinearMap.ker (levinWenHamiltonian k Δ o base r hbase)

/-- The comparison map `Φ_Δ : G_Δ → Z_SN(Σ)` from the ground space of the Levin–Wen model on
the 1-skeleton of the cell decomposition `Δ` to the string-net space of the closed surface `Σ`
of `Δ`: a ground state, read as a coloured graph on the 1-skeleton of `Δ`, goes to its class
modulo the local relations. Here the ground space is `StringNet.groundSpace`, a subspace of the
state space of the dual map of `Δ`; a vector of that space is read as a string net in the
closed surface by `dualGraphMap`, Kirillov's map (5.1) with the square roots `r` of the
dimensions of the labels. -/
noncomputable def groundSpaceToClosed :
    groundSpace k Δ o base r hbase →ₗ[k] closedSpace k C Δ.dual o base :=
  (dualGraphMap k Δ.dual o ⟨base, hbase⟩ ⟨r.1, r.2.1, r.2.2.2⟩).domRestrict
    (groundSpace k Δ o base r hbase)

/-- The isomorphism `κ : Z_SN(Σ) → Z_TV(Σ)` of Kirillov from the string-net space of the closed
surface `Σ` of the cell decomposition `Δ` to the Turaev–Viro space, taken on the decomposition
dual to `Δ`. It is the inverse of the map of Kirillov's Theorem 5.1 from the Turaev–Viro space
to the string-net space: a vector of the Turaev–Viro space, a subspace of the state space of
the dual map, goes to the class of its string net in the closed surface, by the map (5.1).
That this map is bijective is Kirillov's theorem
(`StringNet.bijective_domRestrict_range_cylinderStateSum`). -/
noncomputable def closedEquivTuraevViro :
    closedSpace k C Δ.dual o base ≃ₗ[k] turaevViroSpace k Δ.dual o ⟨base, hbase⟩ r :=
  (LinearEquiv.ofBijective
    ((dualGraphMap k Δ.dual o ⟨base, hbase⟩ ⟨r.1, r.2.1, r.2.2.2⟩).domRestrict
      (turaevViroSpace k Δ.dual o ⟨base, hbase⟩ r))
    (bijective_domRestrict_range_cylinderStateSum k Δ.dual o base hbase ⟨r.1, r.2.1⟩)).symm

/-- The Kirillov comparison maps of the cell decomposition `Δ` of the closed surface `Σ`: the
pair of the map `Φ_Δ : G_Δ → Z_SN(Σ)` from the ground space of the Levin–Wen model on the
1-skeleton of `Δ` to the string-net space of `Σ`, which sends a ground state, read as a
coloured graph on the 1-skeleton, to its class modulo the local relations
(`StringNet.groundSpaceToClosed`), and of the composite `Ψ_Δ = κ ∘ Φ_Δ : G_Δ → Z_TV(Σ)` with
the isomorphism `κ` of Kirillov from the string-net space to the Turaev–Viro space
(`StringNet.closedEquivTuraevViro`). The ground space `StringNet.groundSpace` is the kernel of
the Hamiltonian `StringNet.levinWenHamiltonian`; the Turaev–Viro space is taken on the
decomposition dual to `Δ`, whose state space is the Hilbert space of the model; `r i` is the
chosen square root of the dimension of the simple object `i`, equal to `1` for the unit object
and the same for dual objects, and `base v` is a dart that ends at the vertex `v`.

See more: standard textbooks
Convention: the pair `(Φ_Δ, Ψ_Δ)`; `H_Δ = ∑_p (1 - B_p)` as every `A_v` is the identity, lowest eigenvalue 0; with no ambient surface, `Z_SN(Σ)` and `Z_TV(Σ)` sit on the dual of `Δ`; states are read as graphs by Kirillov's map (5.1) with his roots `r`, which `κ` inverts; unitary is widened to spherical fusion. -/
noncomputable def kirillovComparison :
    (groundSpace k Δ o base r hbase →ₗ[k] closedSpace k C Δ.dual o base) ×
      (groundSpace k Δ o base r hbase →ₗ[k] turaevViroSpace k Δ.dual o ⟨base, hbase⟩ r) :=
  (groundSpaceToClosed k Δ o base r hbase,
    (closedEquivTuraevViro k Δ o base r hbase).toLinearMap ∘ₗ
      groundSpaceToClosed k Δ o base r hbase)

end StringNet
