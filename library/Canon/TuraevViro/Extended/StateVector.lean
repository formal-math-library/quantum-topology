/-
The state space of a triangle inside the state space of a triangulated surface.
-/
import Canon.Lemmas.TensorCat.SemisimpleSpherical
import Canon.StateSum.Spherical
import Canon.TuraevViro.Extended.DiscClosure

/-!
# Triangles of a triangulated surface and state sum models

The state space of a triangle in the model of Barrett and Westbury is a space of morphisms
`B ⟶ A ⊗ C`, for the colours `A`, `B`, `C` of the sides opposite to its first, second and third
vertex; in the state space of a cell decomposition it is a space of morphisms from the unit
object to the product of the signed colours of the sides.  This file records the identification.

## Main definitions

* `TuraevViro.label`: the class of a simple object as a label of the model.
* `TuraevViro.modelBasis`, `TuraevViro.modelDualBasis`: a basis of the state space of the model,
  and the dual basis for the trace pairing.
* `TuraevViro.DiscClosure.triangleStateVector`, `triangleCoordinates`: the vectors of the two bases
  in the space of the triangle of a surface, and the coordinates with respect to them.
-/

universe w v u

namespace TuraevViro

open CategoryTheory MonoidalCategory Autonomous TensorCat StateSum PreAbstractSimplicialComplex
open StringNet (leg walk boundaryWord pivotalCoevaluation signed)

section Labels

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- The class of a simple object as a label of the state sum model: its chosen
representative. -/
noncomputable def label (i : SimpleClass C) : {X : C // IsSimpleObject k X} :=
  ⟨i.out, (isSimpleObject_iff_simple_of_isSemisimple k i.out).2 inferInstance⟩

instance isAdditiveSpherical : IsAdditiveSpherical k C :=
  IsAdditiveSpherical.of_isFusion k

/-- The basis of the state space of the model for a labelled triangle in which state sums are
computed. -/
noncomputable def modelBasis (a b c : {X : C // IsSimpleObject k X}) :
    Module.Basis (Fin (Module.finrank k ((categoryModel k C).H a b c))) k
      ((categoryModel k C).H a b c) :=
  Module.finBasis k ((categoryModel k C).H a b c)

/-- The family dual to `TuraevViro.modelBasis` for the trace pairing: morphisms `a ⊗ c ⟶ b`. -/
noncomputable def modelDualBasis (a b c : {X : C // IsSimpleObject k X})
    (i : Fin (Module.finrank k ((categoryModel k C).H a b c))) : a.1 ⊗ c.1 ⟶ b.1 :=
  inverseOrZero (tracePairing (sphericalTrace k) (a.1 ⊗ c.1) b.1) ((modelBasis k a b c).coord i)

end Labels

namespace DiscClosure

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {v : ι → Fin n} (S : DiscClosure K P v) (X : K.OrdEdge → C)

open Classical in
/-- The word of a positively ordered triangle. -/
theorem boundaryWord_of_mem (t : K.OrdTriangle) (h : ![t.1.1, t.1.2.1, t.1.2.2] ∈ P) :
    boundaryWord S.toMap S.orientation S.base.1 X (Sum.inl t) =
      ((X t.edge2)ᘁ ⊗ (X t.edge0)ᘁ ⊗ X t.edge1 ⊗ 𝟙_ C : C) := by
  have hxy : t.1.1 < t.1.2.1 := t.2.1
  have hyz : t.1.2.1 < t.1.2.2 := t.2.2.1
  have hxz : t.1.1 < t.1.2.2 := hxy.trans hyz
  have e0 : (t.side true 0).edge = t.edge2 := by
    simp [Dart.edge, OrdTriangle.side, hxy]; rfl
  have e1 : (t.side true 1).edge = t.edge0 := by
    simp [Dart.edge, OrdTriangle.side, hyz]; rfl
  have e2 : (t.side true 2).edge = t.edge1 := by
    simp [Dart.edge, OrdTriangle.side, Dart.swap, not_lt.2 hxz.le]; rfl
  show listObj (leg S.toMap S.orientation X) (walk S.toMap (S.base.1 (Sum.inl t))) = _
  rw [S.walk_triangle t, decide_eq_true h]
  show (leg S.toMap S.orientation X (t.side true 0) ⊗ leg S.toMap S.orientation X (t.side true 1) ⊗
    leg S.toMap S.orientation X (t.side true 2) ⊗ 𝟙_ C : C) = _
  simp only [leg, toMap, orientation, e0, e1, e2]
  simp [OrdTriangle.side, Dart.swap, signed, hxz, not_lt.2 hxy.le, not_lt.2 hyz.le]

open Classical in
/-- The word of a negatively ordered triangle. -/
theorem boundaryWord_of_notMem (t : K.OrdTriangle) (h : ![t.1.1, t.1.2.1, t.1.2.2] ∉ P) :
    boundaryWord S.toMap S.orientation S.base.1 X (Sum.inl t) =
      (X t.edge0 ⊗ X t.edge2 ⊗ (X t.edge1)ᘁ ⊗ 𝟙_ C : C) := by
  have hxy : t.1.1 < t.1.2.1 := t.2.1
  have hyz : t.1.2.1 < t.1.2.2 := t.2.2.1
  have hxz : t.1.1 < t.1.2.2 := hxy.trans hyz
  have e0 : (t.side false 0).edge = t.edge0 := by
    simp [Dart.edge, OrdTriangle.side, Dart.swap, not_lt.2 hyz.le]; rfl
  have e1 : (t.side false 1).edge = t.edge2 := by
    simp [Dart.edge, OrdTriangle.side, Dart.swap, not_lt.2 hxy.le]; rfl
  have e2 : (t.side false 2).edge = t.edge1 := by
    simp [Dart.edge, OrdTriangle.side, hxz]; rfl
  show listObj (leg S.toMap S.orientation X) (walk S.toMap (S.base.1 (Sum.inl t))) = _
  rw [S.walk_triangle t, decide_eq_false h]
  show (leg S.toMap S.orientation X (t.side false 0) ⊗
    leg S.toMap S.orientation X (t.side false 1) ⊗
    leg S.toMap S.orientation X (t.side false 2) ⊗ 𝟙_ C : C) = _
  simp only [leg, toMap, orientation, e0, e1, e2]
  simp [OrdTriangle.side, Dart.swap, signed, hyz, hxy, not_lt.2 hxz.le]

end DiscClosure

namespace DiscClosure

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {v : ι → Fin n} (S : DiscClosure K P v) (l : K.OrdEdge → SimpleClass C)

/-- The states of a labelled ordered triangle: the indices of the basis of its state space in
the model. -/
abbrev State (t : K.OrdTriangle) : Type :=
  Fin (Module.finrank k ((categoryModel k C).H (label k (l t.edge0)) (label k (l t.edge1))
    (label k (l t.edge2))))

open Classical in
/-- The vector of a state in the space of a triangle of the surface, the morphisms from the unit
object into the product of the colours of the sides, read counterclockwise; a side directed from
the larger to the smaller vertex carries the colour and the reversed side the dual.  For a
negatively ordered triangle `x < y < z` with the colours `A` of `yz`, `B` of `xz` and `C` of `xy`,
the basis vector `B ⟶ A ⊗ C` with the strand `B` turned to the end; for a positively ordered one
the dual vector `A ⊗ C ⟶ B` with the strands `A` and `C` turned to the beginning. -/
noncomputable def triangleStateVector (t : K.OrdTriangle) (i : State k l t) :
    𝟙_ C ⟶ boundaryWord S.toMap S.orientation S.base.1 (fun e => (l e).out) (Sum.inl t) :=
  let A := (l t.edge0).out
  let B := (l t.edge1).out
  let Cc := (l t.edge2).out
  if h : ![t.1.1, t.1.2.1, t.1.2.2] ∈ P then
    (pivotalCoevaluation Cc ≫ (Ccᘁ : C) ◁ ((λ_ Cc).inv ≫ pivotalCoevaluation A ▷ Cc ≫
      (α_ (Aᘁ : C) A Cc).hom ≫ (Aᘁ : C) ◁ modelDualBasis k _ _ _ i ≫
      (Aᘁ : C) ◁ (ρ_ B).inv)) ≫
      eqToHom (S.boundaryWord_of_mem (fun e => (l e).out) t h).symm
  else
    (η_ B (Bᘁ) ≫ modelBasis k _ _ _ i ▷ (Bᘁ : C) ≫ (α_ A Cc (Bᘁ : C)).hom ≫
      A ◁ Cc ◁ (ρ_ (Bᘁ : C)).inv) ≫
      eqToHom (S.boundaryWord_of_notMem (fun e => (l e).out) t h).symm

/-- The coordinates of a vector of the space of a triangle with respect to the vectors of the
states. -/
noncomputable def triangleCoordinates (t : K.OrdTriangle) :
    (𝟙_ C ⟶ boundaryWord S.toMap S.orientation S.base.1 (fun e => (l e).out) (Sum.inl t)) →ₗ[k]
      (State k l t → k) :=
  inverseOrZero (Fintype.linearCombination k (S.triangleStateVector k l t))

end DiscClosure

end TuraevViro
