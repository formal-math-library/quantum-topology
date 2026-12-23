import Canon.DouglasReutter.CanonicalState

/-!
# The normalised 10j action of a state in the state sum of Douglas and Reutter

* `Published3.stateFactor h S Γ oT hT`: the normalised 10j action `N(Γ)`, the contribution of the
  state `Γ` to the state sum.
-/

universe w' w v u u₁

open CategoryTheory Bicategory SemistrictMonoidal

namespace Published3

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B}
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)
  {X : Type u₁} [TopologicalSpace X] {T : TriangulationB X}

/-- The **normalised 10j action** `N(Γ)` of a state `Γ` of an oriented triangulation in a prefusion
2-category `C`, the contribution of `Γ` to the state sum. It is the 10j action `Z(Γ)` of the
canonical associated state of `Γ`, multiplied by a factor for every vertex, every edge and every
triangle. The factor of a vertex is `dim(C)⁻¹`. The factor of an edge `e` is the inverse of a
product of three numbers: the dimension of `Γ(e)`, the dimension of the category of endomorphisms of
`Γ(e)`, and the number of classes of simple objects in the component of `Γ(e)`. The factor of a
triangle `s` is `dim Γ(s)`.

Convention: the source works in characteristic zero with a spherical pivotal structure, where the inverted numbers are not zero; both hypotheses are dropped here, and the inverse of zero is zero.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.67
See more: douglas-reutter-fusion-2-categories-4-manifolds p.68
See more: douglas-reutter-fusion-2-categories-4-manifolds p.71 -/
noncomputable def stateFactor
    (Γ : DouglasReutter.State M T.complex.toPreAbstractSimplicialComplex) (oT : T.Orientation 4)
    (hT : ∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} ≤ 2) : k :=
  (Bicategory.dim B k)⁻¹ ^ T.numVertices *
    (∏ᶠ e, (h.objDim S (Γ.obj e) * homDim k (Γ.obj e) (Γ.obj e) *
      numSimpleClassesInComponent ⟨Γ.obj e, Γ.isSimple_obj e⟩)⁻¹) *
    (∏ᶠ s, h.dim S (Γ.hom s)) * Γ.canonicalValue h S oT hT

end Published3
