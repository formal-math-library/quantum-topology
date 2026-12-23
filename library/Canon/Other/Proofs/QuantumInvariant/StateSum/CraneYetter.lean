import Canon.Other.Proofs.Category.Modular.Basic
import Canon.Other.Proofs.Category.SphericalDimension
import Canon.Other.Proofs.Lemmas.Category.Modular.Integrality
import Canon.Other.Proofs.Lemmas.Category.Ribbon.Spherical
import Canon.Other.Proofs.Manifold.Triangulation.CombinatorialManifold
import Canon.Other.Proofs.QuantumInvariant.StateSum.BarrettWestbury
import Canon.Other.Proofs.QuantumInvariant.StateSum.FusionCategory

/-!
# The state sum of Crane, Yetter and Kauffman

Colourings of the triangles and tetrahedra of an ordered oriented combinatorial 4-manifold by a
semisimple ribbon category, the functionals of the two oriented 4-simplices, and the state sum.

In a tetrahedron with vertices `a < b < c < d` the pair of faces `bcd`, `abd` is joined to the
pair `acd`, `abc`. A `+` simplex `01234` composes the maps `023 ⊗ 012 ⟶ 123 ⊗ 013`,
`034 ⊗ 013 ⟶ 134 ⊗ 014`, `134 ⊗ 123 ⟶ 234 ⊗ 124` of its even faces and then the maps in the
other direction of its odd faces, two braidings moving `123` into place.
-/

open CategoryTheory MonoidalCategory Module

namespace Canon

namespace StateSum

universe w v u t i

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C]

section FourSimplex

variable {a012 a013 a014 a023 a024 a034 a123 a124 a134 a234 : C}

/-- The scalar of the network of a positively oriented labelled 4-simplex `01234`: the trace of
the endomorphism of `034 ⊗ (023 ⊗ 012)` made of the maps `g` of the faces `0123`, `0134`, `1234`,
the maps `f` of the faces `0124`, `0234`, and two crossings.


-/
noncomputable def fifteenJPos (g0123 : a023 ⊗ a012 ⟶ a123 ⊗ a013)
    (g0134 : a034 ⊗ a013 ⟶ a134 ⊗ a014) (g1234 : a134 ⊗ a123 ⟶ a234 ⊗ a124)
    (f0124 : a124 ⊗ a014 ⟶ a024 ⊗ a012) (f0234 : a234 ⊗ a024 ⟶ a034 ⊗ a023) : k :=
  endScalar k (catTrace (a034 ◁ g0123 ≫ (α_ a034 a123 a013).inv ≫ (β_ a034 a123).hom ▷ a013 ≫
    (α_ a123 a034 a013).hom ≫ a123 ◁ g0134 ≫ (α_ a123 a134 a014).inv ≫
    (β_ a134 a123).inv ▷ a014 ≫ g1234 ▷ a014 ≫ (α_ a234 a124 a014).hom ≫
    a234 ◁ f0124 ≫ (α_ a234 a024 a012).inv ≫ f0234 ▷ a012 ≫ (α_ a034 a023 a012).hom))

/-- The scalar of the network of a negatively oriented labelled 4-simplex `01234`: the mirror
image of the positive network, with the roles of the two maps of each tetrahedron exchanged.


-/
noncomputable def fifteenJNeg (g0234 : a034 ⊗ a023 ⟶ a234 ⊗ a024)
    (g0124 : a024 ⊗ a012 ⟶ a124 ⊗ a014) (f1234 : a234 ⊗ a124 ⟶ a134 ⊗ a123)
    (f0134 : a134 ⊗ a014 ⟶ a034 ⊗ a013) (f0123 : a123 ⊗ a013 ⟶ a023 ⊗ a012) : k :=
  endScalar k (catTrace ((α_ a034 a023 a012).inv ≫ g0234 ▷ a012 ≫ (α_ a234 a024 a012).hom ≫
    a234 ◁ g0124 ≫ (α_ a234 a124 a014).inv ≫ f1234 ▷ a014 ≫ (β_ a134 a123).hom ▷ a014 ≫
    (α_ a123 a134 a014).hom ≫ a123 ◁ f0134 ≫ (α_ a123 a034 a013).inv ≫
    (β_ a034 a123).inv ▷ a013 ≫ (α_ a034 a123 a013).hom ≫ a034 ◁ f0123))

end FourSimplex

variable {ι : Type i} (J : ι → C)

/-- A choice, for all labels `a`, `b`, `c`, of a basis of the morphisms from `a ⊗ b` to `c`. -/
abbrev VertexBases : Type _ :=
  ∀ a b c : ι, Basis (Fin (finrank k (J a ⊗ J b ⟶ J c))) k (J a ⊗ J b ⟶ J c)

/-- The splitting of a basis vector of the morphisms from `a ⊗ b` to a simple `c`: the member of
the dual basis under composition, which is the trace-dual vector times the dimension of `c`.


-/
noncomputable def splitting (B : VertexBases k J) (a b c : ι)
    (n : Fin (finrank k (J a ⊗ J b ⟶ J c))) : J c ⟶ J a ⊗ J b :=
  qdim k (J c) • pairingDualBasis (homTracePairing k (J a ⊗ J b) (J c))
    (homTracePairing_flip_bijective k _ _) (B a b c) n

variable {V : Type t} [DecidableEq V] [Fintype V] (M : OrientedCombinatorialFourManifold V)

/-- A colouring of an ordered 4-manifold: labels of the triangles and tetrahedra, and for each
tetrahedron `abcd` a basis vector of the morphisms from `bcd ⊗ abd` and one of those from
`acd ⊗ abc`, both into the label of the tetrahedron.


-/
structure CSBColouring where
  /-- The label of each triangle. -/
  face : M.Simplex 2 → ι
  /-- The label of each tetrahedron. -/
  tet : M.Simplex 3 → ι
  /-- The basis vector for the faces `bcd`, `abd`. -/
  pos : ∀ τ : M.Simplex 3, Fin (finrank k
    (J (face (τ.triangle 1 2 3 (by decide))) ⊗ J (face (τ.triangle 0 1 3 (by decide))) ⟶
      J (tet τ)))
  /-- The basis vector for the faces `acd`, `abc`. -/
  neg : ∀ τ : M.Simplex 3, Fin (finrank k
    (J (face (τ.triangle 0 2 3 (by decide))) ⊗ J (face (τ.triangle 0 1 2 (by decide))) ⟶
      J (tet τ)))

open Classical in
noncomputable instance [Fintype ι] : Fintype (CSBColouring k J M) :=
  Fintype.ofEquiv (Σ f : M.Simplex 2 → ι, Σ t : M.Simplex 3 → ι,
      (∀ τ : M.Simplex 3, Fin (finrank k
        (J (f (τ.triangle 1 2 3 (by decide))) ⊗ J (f (τ.triangle 0 1 3 (by decide))) ⟶
          J (t τ)))) ×
      (∀ τ : M.Simplex 3, Fin (finrank k
        (J (f (τ.triangle 0 2 3 (by decide))) ⊗ J (f (τ.triangle 0 1 2 (by decide))) ⟶
          J (t τ)))))
    { toFun := fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
      invFun := fun c => ⟨c.face, c.tet, c.pos, c.neg⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable {k J M} (B : VertexBases k J) (l : CSBColouring k J M)

/-- The map of a tetrahedron `abcd` from `acd ⊗ abc` to `bcd ⊗ abd`: the negative colour followed
by the splitting of the positive one. -/
noncomputable def upMap (τ : M.Simplex 3) :
    J (l.face (τ.triangle 0 2 3 (by decide))) ⊗ J (l.face (τ.triangle 0 1 2 (by decide))) ⟶
      J (l.face (τ.triangle 1 2 3 (by decide))) ⊗ J (l.face (τ.triangle 0 1 3 (by decide))) :=
  B _ _ _ (l.neg τ) ≫ splitting k J B _ _ _ (l.pos τ)

/-- The map of a tetrahedron `abcd` from `bcd ⊗ abd` to `acd ⊗ abc`: the positive colour followed
by the splitting of the negative one. -/
noncomputable def downMap (τ : M.Simplex 3) :
    J (l.face (τ.triangle 1 2 3 (by decide))) ⊗ J (l.face (τ.triangle 0 1 3 (by decide))) ⟶
      J (l.face (τ.triangle 0 2 3 (by decide))) ⊗ J (l.face (τ.triangle 0 1 2 (by decide))) :=
  B _ _ _ (l.pos τ) ≫ splitting k J B _ _ _ (l.neg τ)

/-- The value of a coloured 4-simplex: the positive or the negative network, by its sign, on the
maps of its five tetrahedra. It is the factor of one simplex in the invariant below. -/
noncomputable def fourSimplexValue (ξ : M.Simplex 4) : k :=
  if M.sign ξ = 1 then
    fifteenJPos k
      (a012 := J (l.face (ξ.triangle 0 1 2 (by decide))))
      (a013 := J (l.face (ξ.triangle 0 1 3 (by decide))))
      (a014 := J (l.face (ξ.triangle 0 1 4 (by decide))))
      (a023 := J (l.face (ξ.triangle 0 2 3 (by decide))))
      (a024 := J (l.face (ξ.triangle 0 2 4 (by decide))))
      (a034 := J (l.face (ξ.triangle 0 3 4 (by decide))))
      (a123 := J (l.face (ξ.triangle 1 2 3 (by decide))))
      (a124 := J (l.face (ξ.triangle 1 2 4 (by decide))))
      (a134 := J (l.face (ξ.triangle 1 3 4 (by decide))))
      (a234 := J (l.face (ξ.triangle 2 3 4 (by decide))))
      (upMap B l (ξ.face 4)) (upMap B l (ξ.face 2)) (upMap B l (ξ.face 0))
      (downMap B l (ξ.face 3)) (downMap B l (ξ.face 1))
  else
    fifteenJNeg k
      (a012 := J (l.face (ξ.triangle 0 1 2 (by decide))))
      (a013 := J (l.face (ξ.triangle 0 1 3 (by decide))))
      (a014 := J (l.face (ξ.triangle 0 1 4 (by decide))))
      (a023 := J (l.face (ξ.triangle 0 2 3 (by decide))))
      (a024 := J (l.face (ξ.triangle 0 2 4 (by decide))))
      (a034 := J (l.face (ξ.triangle 0 3 4 (by decide))))
      (a123 := J (l.face (ξ.triangle 1 2 3 (by decide))))
      (a124 := J (l.face (ξ.triangle 1 2 4 (by decide))))
      (a134 := J (l.face (ξ.triangle 1 3 4 (by decide))))
      (a234 := J (l.face (ξ.triangle 2 3 4 (by decide))))
      (upMap B l (ξ.face 1)) (upMap B l (ξ.face 3)) (downMap B l (ξ.face 0))
      (downMap B l (ξ.face 2)) (downMap B l (ξ.face 4))

variable [Fintype ι]

/-- Every element of the vertex type is a vertex: the 0-simplices are as many as these elements. -/
theorem card_simplex_zero : Fintype.card (M.Simplex 0) = Fintype.card V :=
  Fintype.card_of_bijective (f := fun s : M.Simplex 0 => s.1 0)
    ⟨fun s t h => Subtype.ext (funext fun i => by rwa [Fin.fin_one_eq_zero i]),
      fun v => ⟨⟨fun _ => v, fun i j h => absurd h (by omega), by
        rw [Finset.image_const Finset.univ_nonempty]; exact M.singleton_mem v⟩, rfl⟩⟩

/-- The weight of a colouring: `N` to the number of vertices minus the number of edges, times the
dimensions of the triangle labels, the inverse dimensions of the tetrahedron labels and the values
of the 4-simplices, where `N` is the sum of the squares of the dimensions of the labels.

-/
noncomputable def colouringWeight : k :=
  familyDimension k J ^ ((Fintype.card (M.Simplex 0) : ℤ) - Fintype.card (M.Simplex 1)) *
    (∏ σ, qdim k (J (l.face σ))) * (∏ τ, (qdim k (J (l.tet τ)))⁻¹) *
    ∏ ξ, fourSimplexValue B l ξ

variable (k J M) in
/-- The state sum of Crane, Yetter and Kauffman: the sum of the weights of all colourings.

-/
noncomputable def craneYetterSum : k :=
  ∑ l : CSBColouring k J M, colouringWeight B l

end StateSum

section Invariant

universe w v u t

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] {V : Type t} [DecidableEq V] [Fintype V]

open StateSum in
/-- The Crane–Yetter–Kauffman invariant of an ordered oriented combinatorial 4-manifold for a
ribbon fusion category: the state sum over representatives of the simple classes and chosen bases.


-/
@[nolint unusedArguments]
noncomputable def craneYetterInvariant [Finite (SimpleClass C)] [NeZero (sphericalDim k C)]
    (M : OrientedCombinatorialFourManifold V) : k :=
  haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  craneYetterSum k (fun s : SimpleClass C => s.rep) M fun _ _ _ => Module.finBasis k _

end Invariant

end Canon
