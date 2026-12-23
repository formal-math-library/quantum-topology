/-
Pieces out of the empty curve as triangulated surfaces.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.BentSurface
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Union
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Value
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.CurveSurface

/-!
# Unbent pieces

A piece out of the empty curve is a triangulated surface with marked points as it stands, with
its discs named by any labels of the letters.  Its surface, bent, is the surface of the piece, so
the image of the operator of the cylinder is the space of the piece and state sums of cobordisms
are the values of their classes.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.Piece.unbent`: the surface.
* `Piece.unbentEquiv`: its image as the space of the piece.

## Main results

* `Piece.isChordFree_unbent`, `Piece.agreeOnCircles_unbent`: the surfaces.
* `Piece.unbentEquiv_rangeValue`: **state sums are the values of the classes.**
-/

universe w v u

open Function CategoryTheory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open ShortProofs.TuraevViro (bendTwo rangeValue)
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

variable {N : BordismB.ClosedOrientedManifold 1}
  {A : MarkedCurve (BordismB.ClosedOrientedManifold.empty 1)} {B : MarkedCurve N}
  {S S' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
  {ι : Type} {p : ι → N.carrier} (e : ι ≃ B.Letter) (hp : ∀ j, B.point (e j) = p j)

instance : IsEmpty A.Letter :=
  Function.isEmpty A.point

/-- The labels as the letters of the bent piece. -/
def bentLetters (A : MarkedCurve (BordismB.ClosedOrientedManifold.empty 1)) (e : ι ≃ B.Letter) :
    ι ≃ (B.sum A.reverse).Letter :=
  e.trans (Equiv.sumEmpty B.Letter A.Letter).symm

namespace Piece

include hp in
/-- A piece out of the empty curve has the triangulation of a surface with marked points. -/
theorem exists_unbent (P : Piece A B S) :
    ∃ T : SurfaceTriangulation false S p, T.triangulation = P.T :=
  Surfaces.exists_surfaceTriangulation P.toFullEndsTriangulation B.isOfClass
    (fun v => e.symm (B.letter v)) (fun j => B.mark (e j))
    (fun j => (congrArg e.symm (B.letter_mark (e j))).trans (e.symm_apply_apply j))
    (fun j => (B.simplex_mark (e j)).trans (congrArg _ (hp j)))
    (fun u x h => congrArg e.symm (B.letter_eq u x h))
    fun u x h => B.connected u x (e.symm.injective h)

/-- The surface with marked points of a piece out of the empty curve. -/
def unbent (P : Piece A B S) : SurfaceTriangulation false S p :=
  (P.exists_unbent e hp).choose

/-- It has the triangulation of the piece. -/
theorem unbent_triangulation (P : Piece A B S) : (P.unbent e hp).triangulation = P.T :=
  (P.exists_unbent e hp).choose_spec

/-- It has no chord. -/
theorem isChordFree_unbent (P : Piece A B S) : (P.unbent e hp).IsChordFree :=
  (Surfaces.endMap_of_fullEnd _ P.toFullEndsTriangulation (P.unbent_triangulation e hp)).1

/-- The surfaces of two pieces agree on the circles. -/
theorem agreeOnCircles_unbent (P : Piece A B S) (Q : Piece A B S') :
    (P.unbent e hp).AgreeOnCircles (Q.unbent e hp) := by
  obtain ⟨φ, hφ, hpt⟩ :=
    (Surfaces.endMap_of_fullEnd _ P.toFullEndsTriangulation (P.unbent_triangulation e hp)).2
  obtain ⟨φ', hφ', hpt'⟩ :=
    (Surfaces.endMap_of_fullEnd _ Q.toFullEndsTriangulation (Q.unbent_triangulation e hp)).2
  exact Surfaces.agreeOnCircles_of_curve hφ hφ' hpt hpt'

/-- The surface of the piece has the triangulation of the unbent one. -/
theorem surface_triangulation_eq_unbent (P : Piece A B S) :
    P.surface.triangulation = (P.unbent e hp).triangulation :=
  P.surface_triangulation.trans (P.unbent_triangulation e hp).symm

include hp in
/-- The marked points of the bent piece at the labels. -/
theorem point_bentLetters (j : ι) :
    (B.sum A.reverse).point (bentLetters A e j) = Sum.inl (p j) :=
  congrArg Sum.inl (hp j)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  {Y : B.Letter → Center C} {X₀ : A.Letter → Center C} {X : ι → Center C}
  (hX : ∀ j, Y (e j) = X j)

include hX in
omit [IsAlgClosed k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] in
/-- The colours of the bent piece at the labels. -/
theorem colours_bentLetters : X = Sum.elim Y X₀ ∘ bentLetters A e :=
  funext fun j => (hX j).symm

/-- **The image of the operator of the cylinder of the surface as the space of the piece.** -/
def unbentEquiv (P : Piece A B S) :
    LinearMap.range ((P.unbent e hp).closure.projector k X ⟨r.1, r.2.1⟩) ≃ₗ[k]
      P.space k ⟨r.1, r.2.1⟩ Y X₀ :=
  (rangeCast k (P.unbent e hp).closure ⟨r.1, r.2.1⟩ (colours_bentLetters e hX)).trans
    ((isRelabelling_bendIn (P.surface_triangulation_eq_unbent e hp) (bentLetters A e)
      (point_bentLetters e hp)).rangeRelabel k ⟨r.1, r.2.1⟩ (Sum.elim Y X₀))

/-- Its value. -/
theorem unbentEquiv_apply (P : Piece A B S)
    (x : LinearMap.range ((P.unbent e hp).closure.projector k X ⟨r.1, r.2.1⟩)) :
    P.unbentEquiv e hp k r hX (X₀ := X₀) x =
      (isRelabelling_bendIn (P.surface_triangulation_eq_unbent e hp) (bentLetters A e)
        (point_bentLetters e hp)).rangeRelabel k ⟨r.1, r.2.1⟩ (Sum.elim Y X₀)
        (rangeCast k (P.unbent e hp).closure ⟨r.1, r.2.1⟩ (colours_bentLetters e hX) x) :=
  rfl

variable (D : {D : k // TensorCat.IsGlobalDimension k C D}) [Fintype ι] (hD₀ : D.1 ≠ 0)

omit hp [Fintype ι] in
/-- State sums commute with reading equal colours. -/
theorem rangeValue_rangeCast {W : TwoBordism S S'} {T : SurfaceTriangulation false S p}
    {T' : SurfaceTriangulation false S' p} (K : CobordismTriangulation W T T')
    {X' : ι → Center C} (h : X = X')
    (x : LinearMap.range (T.closure.projector k X ⟨r.1, r.2.1⟩)) :
    rangeCast k T'.closure ⟨r.1, r.2.1⟩ h (rangeValue k r D K X x) =
      rangeValue k r D K X' (rangeCast k T.closure ⟨r.1, r.2.1⟩ h x) := by
  subst h
  rfl

include hD₀ in
/-- **State sums between unbent pieces are the values of the classes.** -/
theorem unbentEquiv_rangeValue (P : Piece A B S) (Q : Piece A B S') {W : TwoBordism S S'}
    (K : CobordismTriangulation W (P.unbent e hp) (Q.unbent e hp))
    (x : LinearMap.range ((P.unbent e hp).closure.projector k X ⟨r.1, r.2.1⟩)) :
    Q.unbentEquiv e hp k r hX (X₀ := X₀) (rangeValue k r D K X x) =
      P.value k r D Q Y X₀ (TwoBordism.Class.mk W) (P.unbentEquiv e hp k r hX x) := by
  let W' := (TwoBordism.Class.mk W).exists_rep.choose
  have hW : TwoBordism.Class.mk (bendTwo W') = TwoBordism.Class.mk (bendTwo W) :=
    TwoBordism.Class.mk_eq_mk_iff.2 (ShortProofs.TuraevViro.equiv_bendTwo
      (TwoBordism.Class.mk_eq_mk_iff.1 (TwoBordism.Class.mk W).exists_rep.choose_spec))
  rw [unbentEquiv_apply, unbentEquiv_apply, rangeValue_rangeCast k r D K (colours_bentLetters e hX),
    value_eq_rangeValue k r D Y X₀ hD₀ rfl hW (P.nonempty_triangulation Q _).some]
  exact rangeRelabel_rangeValue_bendTwo (P.surface_triangulation_eq_unbent e hp)
    (bentLetters A e) (point_bentLetters e hp) k r D (Sum.elim Y X₀)
    (Q.surface_triangulation_eq_unbent e hp) hD₀ K hW (P.nonempty_triangulation Q _).some
    (rangeCast k (P.unbent e hp).closure ⟨r.1, r.2.1⟩ (colours_bentLetters e hX) x)

end Piece

end ShortProofs.TuraevViroExtended.Pieces

end
