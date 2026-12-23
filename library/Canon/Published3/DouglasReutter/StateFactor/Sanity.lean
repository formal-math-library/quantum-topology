/-
Tests for the normalised 10j action of a state in the state sum of Douglas and Reutter.
-/
import Canon.DouglasReutter.CanonicalState.Sanity
import Canon.Lemmas.Bicategory.GradedWords.TwistedOne
import Canon.Lemmas.Links3.DouglasReutter.MarkedFace
import Canon.Lemmas.Links3.DouglasReutter.NoTetrahedra
import Canon.Lemmas.Links3.DouglasReutter.PauliCircle
import Canon.Published3.DouglasReutter.StateFactor

/-!
# Tests for the normalised 10j action of a state

The state sum of Douglas and Reutter is the sum over the states of their normalised 10j actions. In
the 2-category of words of finite sets graded by a finite abelian group `G` the factors in front of
the 10j action are a power of the order of `G` times the dimensions of the lines on the triangles.
-/

namespace Published3.StateFactor.Sanity

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex GradedWords

universe w' w v u u₁

section Link

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B}
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)
  {X : Type u₁} [TopologicalSpace X] {T : TriangulationB X} (oT : T.Orientation 4)
  (hT : ∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} ≤ 2)

/-- Link. The number that is inverted for an edge `e` is the abbreviated dimension
`d(Γ(e)) = dim Γ(e) · dim End(Γ(e)) · n(Γ(e))` of its object. -/
theorem stateFactor_eq_simpleDim
    (Γ : DouglasReutter.State M T.complex.toPreAbstractSimplicialComplex) :
    stateFactor h S Γ oT hT = (Bicategory.dim B k)⁻¹ ^ T.numVertices *
      (∏ᶠ e, (h.simpleDim S ⟨Γ.obj e, Γ.isSimple_obj e⟩)⁻¹) * (∏ᶠ s, h.dim S (Γ.hom s)) *
        Γ.canonicalValue h S oT hT :=
  rfl

/-- Link. The state sum is the sum of the normalised 10j actions of the states with values in the
skeleton. -/
theorem stateSum_eq_finsum [CharZero k] (hS : S.IsSpherical) (ω : DouglasReutter.Skeleton M) :
    DouglasReutter.stateSum h S hS hT ω oT =
      ∑ᶠ Γ : {Γ : DouglasReutter.State M T.complex.toPreAbstractSimplicialComplex // Γ.IsIn ω},
        stateFactor h S Γ.1 oT hT :=
  rfl

end Link

section Words

open DouglasReutter.CanonicalStateSanity (sphere canonicalValue_const canonicalValue_eq_zero)

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

/-- Value. In the 2-category of words graded by the finite abelian group `G`, twisted by a character
`χ`, let a state have the line of `g s` on every triangle `s`. The factor of its 10j action is
`|G| ^ v * |G| ^ (-e) * ∏_s χ (g s) ^ 2`, for `v` vertices and `e` edges. -/
theorem stateFactor_lineState {G : Type} [DecidableEq G] [AddCommGroup G] [Fintype G] {k : Type}
    [Field k] [IsAlgClosed k] [CharZero k] (c : Bichar G k) (χ : AddChar G k)
    (hχ : ∀ g, χ g ^ 4 = 1) {X : Type u₁} [TopologicalSpace X] {T : TriangulationB X}
    (g : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → G) (oT : T.Orientation 4)
    (hT : ∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} ≤ 2) :
    stateFactor (isPrefusion c) (pivotalT c χ hχ) (DouglasReutter.lineState c _ g) oT hT =
      (Fintype.card G : k) ^ T.numVertices *
        (Fintype.card G : k)⁻¹ ^ Nat.card T.complex.toPreAbstractSimplicialComplex.OrdEdge *
        (∏ᶠ s, χ (g s) ^ 2) * (DouglasReutter.lineState c _ g).canonicalValue (isPrefusion c)
          (pivotalT c χ hχ) oT hT := by
  rw [stateFactor_eq_simpleDim, dim_deloop, inv_inv,
    finprod_congr fun a => by rw [simpleDimT_eq_card], CraneYetter.finprod_const_eq_pow_card,
    finprod_congr fun t => DouglasReutter.dimT_hom_lineState c χ hχ (isPrefusion c) g t]

/-- Value. For the group `ℤ/4` let the line on one face of the boundary of a tetrahedron have the
dimension `-1` and the lines on the other faces the dimension `1`. With four vertices and six edges
the normalised 10j action is `4 ^ 4 * 4 ^ (-6) * (-1) = -1 / 16`. -/
theorem stateFactor_markedFace (oT : MarkedFace.sphere.Orientation 4)
    (hT : ∀ t : MarkedFace.sphere.Simplex 3,
      Nat.card {s : MarkedFace.sphere.Simplex 4 // t.1 ⊆ s.1} ≤ 2) :
    stateFactor (isPrefusion MarkedFace.one) MarkedFace.twistedPivotal MarkedFace.state oT hT =
      -1 / 16 := by
  have hn : (4 : ℂ) ^ MarkedFace.sphere.numVertices = 4 ^ 4 := rfl
  rw [stateFactor_eq_simpleDim, MarkedFace.dim_eq, inv_inv, hn,
    finprod_congr fun e => by rw [MarkedFace.simpleDim_state], MarkedFace.finprod_edge,
    finprod_congr MarkedFace.dim_state, MarkedFace.finprod_ite,
    DouglasReutter.canonicalValue_of_card_le_three _ _ _ _ _ fun _ hs =>
      TriangulationB.simplexBoundaryB.card_le_three hs]
  norm_num

variable {G : Type} [DecidableEq G] [AddCommGroup G] [Fintype G] {k : Type} [Field k]
  [IsAlgClosed k] (c : Bichar G k) (oT : (TriangulationB.simplexBoundaryB 4).Orientation 4)
  (hT : ∀ t : (TriangulationB.simplexBoundaryB 4).Simplex 3,
    Nat.card {s : (TriangulationB.simplexBoundaryB 4).Simplex 4 // t.1 ⊆ s.1} ≤ 2)

/-- Value. On the boundary of the 5-simplex, with six vertices and fifteen edges, the state with the
lines of one degree on all triangles has the normalised 10j action `|G| ^ 6 * |G| ^ (-15)`. -/
theorem stateFactor_const (g : G) :
    stateFactor (isPrefusion c) (pivotal c) (DouglasReutter.lineState c _ fun _ => g) oT hT =
      (Fintype.card G : k) ^ 6 * (Fintype.card G : k)⁻¹ ^ 15 := by
  have hn : (Fintype.card G : k) ^ (TriangulationB.simplexBoundaryB 4).numVertices =
    (Fintype.card G : k) ^ 6 := rfl
  have he : Nat.card sphere.OrdEdge = 15 := CraneYetter.simplexBoundaryB.natCard_ordEdge
  rw [stateFactor_eq_simpleDim, canonicalValue_const, mul_one,
    dim_deloop, inv_inv, finprod_congr fun a => by rw [simpleDim_eq_card],
    finprod_congr fun t => DouglasReutter.dim_hom_lineState c (isPrefusion c) _ t, finprod_one,
    mul_one, CraneYetter.finprod_const_eq_pow_card, hn, he]

/-- Value. The normalised 10j action of the lines of a function that is no cocycle is zero. -/
theorem stateFactor_eq_zero (g : sphere.OrdTriangle → G)
    (hg : ¬ ∀ κ : sphere.OrdTetrahedron, g κ.face3 + g κ.face1 = g κ.face0 + g κ.face2) :
    stateFactor (isPrefusion c) (pivotal c) (DouglasReutter.lineState c _ g) oT hT = 0 := by
  rw [stateFactor, canonicalValue_eq_zero c _ g oT hT hg,
    mul_zero]

end Words

/-- Value. On the boundary of a triangle let every edge have a simple object of dimension `-1`, with
a category of endomorphisms of dimension `4` and two classes of simple objects in its component, in
a 2-category of dimension `1 / 2`. With three vertices and three edges the normalised 10j action is
`2 ^ 3 * (-1 * 4 * 2) ^ (-3) = -1 / 64`. -/
theorem stateFactor_pauliCircle (oT : PauliCircle.circle.Orientation 4)
    (hT : ∀ t : PauliCircle.circle.Simplex 3,
      Nat.card {s : PauliCircle.circle.Simplex 4 // t.1 ⊆ s.1} ≤ 2) :
    stateFactor (Pauli.isPrefusion PauliCircle.one) PauliCircle.pivotal PauliCircle.state oT hT =
      -1 / 64 := by
  have hn : (2 : ℂ) ^ PauliCircle.circle.numVertices = 2 ^ 3 := rfl
  rw [stateFactor, PauliCircle.dim_eq, inv_inv, hn, finprod_congr fun e => by
    rw [PauliCircle.objDim_state, PauliCircle.homDim_state, PauliCircle.num_state],
    PauliCircle.finprod_edge, finprod_of_isEmpty,
    DouglasReutter.canonicalValue_of_card_le_three _ _ _ _ _ fun _ hs =>
      (TriangulationB.simplexBoundaryB.card_le_two hs).trans (by norm_num)]
  norm_num

end Published3.StateFactor.Sanity
