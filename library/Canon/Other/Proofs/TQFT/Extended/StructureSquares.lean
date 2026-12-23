import Canon.Other.Proofs.TQFT.Extended.SquareAlong
import Canon.Other.Proofs.TQFT.Extended.StructureCells

/-!
# Naturality squares of the structure bordisms of disjoint union

Rebracketing, exchange and dropping an empty summand relabel disjoint unions of bordisms, and so
give squares with the arcs of the associator, braiding and unitors as sides. Between marked
bordisms a square along a frame is a graph cell.

## Main definitions

* `MooreBordism.Relabelling.associator`, `braiding`, `leftUnitor`, `rightUnitor`: the relabellings.
* `BordismPoints.SquareFrame.ofArcs`: the frame of a relabelling between sides of arcs.
* `BordismPoints.relabellingSquare`: the square of a relabelling between sides of arcs.
* `BordismPoints.associatorSquare`, `leftUnitorSquare`, `rightUnitorSquare`, `braidingSquare`:
  the squares.
-/

open Set CategoryTheory Bicategory

noncomputable section

namespace Canon

open SignedSubmanifold

universe u

variable {ε : Type u} [InvolutiveNeg ε] {X X' X'' Y Y' Y'' : BordismPoints ε}

namespace MooreBordism.Relabelling

/-- A diffeomorphism which keeps time and moves every point by a bijection is a relabelling. -/
def ofPosition {M : MooreBordism X Y} {N : MooreBordism X' Y'} (φ : M.Diffeo N)
    (e : X.DiffeoRep X') (e' : Y.DiffeoRep Y') (hl : M.length = N.length)
    (h : ∀ p ∈ M.toSubmanifold.carrier, φ.toFun p = (p.1, e.toFun p.2))
    (h' : ∀ p ∈ M.toSubmanifold.carrier, φ.toFun p = (p.1, e'.toFun p.2)) : M.Relabelling N :=
  ⟨((φ.toFun, φ.invFun), e, e'),
    φ.isSignedMap_toFun,
    φ.isSignedMap_invFun,
    φ.left_inv,
    φ.right_inv,
    fun p hp => show (φ.toFun p).1 = p.1 by rw [h p hp],
    hl,
    ⟨1, one_pos, fun p hp => ⟨fun _ => h p hp, fun _ => h' p hp⟩⟩⟩

@[simp]
theorem ofPosition_toFun {M : MooreBordism X Y} {N : MooreBordism X' Y'} (φ : M.Diffeo N)
    (e : X.DiffeoRep X') (e' : Y.DiffeoRep Y') (hl : M.length = N.length)
    (h : ∀ p ∈ M.toSubmanifold.carrier, φ.toFun p = (p.1, e.toFun p.2))
    (h' : ∀ p ∈ M.toSubmanifold.carrier, φ.toFun p = (p.1, e'.toFun p.2)) :
    (ofPosition φ e e' hl h h').toFun = φ.toFun :=
  rfl

@[simp]
theorem ofPosition_invFun {M : MooreBordism X Y} {N : MooreBordism X' Y'} (φ : M.Diffeo N)
    (e : X.DiffeoRep X') (e' : Y.DiffeoRep Y') (hl : M.length = N.length)
    (h : ∀ p ∈ M.toSubmanifold.carrier, φ.toFun p = (p.1, e.toFun p.2))
    (h' : ∀ p ∈ M.toSubmanifold.carrier, φ.toFun p = (p.1, e'.toFun p.2)) :
    (ofPosition φ e e' hl h h').invFun = φ.invFun :=
  rfl

@[simp]
theorem ofPosition_source {M : MooreBordism X Y} {N : MooreBordism X' Y'} (φ : M.Diffeo N)
    (e : X.DiffeoRep X') (e' : Y.DiffeoRep Y') (hl : M.length = N.length)
    (h : ∀ p ∈ M.toSubmanifold.carrier, φ.toFun p = (p.1, e.toFun p.2))
    (h' : ∀ p ∈ M.toSubmanifold.carrier, φ.toFun p = (p.1, e'.toFun p.2)) :
    (ofPosition φ e e' hl h h').source = e :=
  rfl

@[simp]
theorem ofPosition_target {M : MooreBordism X Y} {N : MooreBordism X' Y'} (φ : M.Diffeo N)
    (e : X.DiffeoRep X') (e' : Y.DiffeoRep Y') (hl : M.length = N.length)
    (h : ∀ p ∈ M.toSubmanifold.carrier, φ.toFun p = (p.1, e.toFun p.2))
    (h' : ∀ p ∈ M.toSubmanifold.carrier, φ.toFun p = (p.1, e'.toFun p.2)) :
    (ofPosition φ e e' hl h h').target = e' :=
  rfl

variable (M : MooreBordism X Y) (M' : MooreBordism X' Y') (M'' : MooreBordism X'' Y'')

/-- Rebracketing a disjoint union of three bordisms. -/
def associator : ((M.disjUnion M').disjUnion M'').Relabelling (M.disjUnion (M'.disjUnion M'')) :=
  ofPosition (Diffeo.associator M M' M'') (.associator X X' X'') (.associator Y Y' Y'')
    (max_assoc _ _ _) (fun _ _ => rfl) fun _ _ => rfl

/-- Exchanging the summands of a disjoint union of two bordisms. -/
def braiding : (M.disjUnion M').Relabelling (M'.disjUnion M) :=
  ofPosition (Diffeo.braiding M M') (.braiding X X') (.braiding Y Y') (max_comm _ _)
    (fun _ _ => rfl) fun _ _ => rfl

/-- Dropping an empty first summand. -/
def leftUnitor :
    ((MooreBordism.id (BordismPoints.empty (ε := ε))).disjUnion M).Relabelling M :=
  ofPosition (Diffeo.leftUnitor M) (.leftUnitor X) (.leftUnitor Y) (max_eq_right M.length_nonneg)
    (fun _ _ => rfl) fun _ _ => rfl

/-- Adding an empty last summand. -/
def rightUnitor :
    M.Relabelling (M.disjUnion (MooreBordism.id (BordismPoints.empty (ε := ε)))) :=
  (ofPosition (Diffeo.rightUnitor M) (.rightUnitor X) (.rightUnitor Y)
    (max_eq_left M.length_nonneg) (fun _ _ => rfl) fun _ _ => rfl).symm

end MooreBordism.Relabelling

namespace BordismPoints

open MooreBordism TwoCell

variable {f : X ⟶ X'} {g : Y ⟶ Y'}

/-- The frame whose sides are arcs over the bijections at the ends of a relabelling. -/
@[simps left right map]
def SquareFrame.ofArcs (φ : Relabelling f g) (e : X.DiffeoRep Y) (e' : X'.DiffeoRep Y')
    (h : EqOn φ.source.toFun e.toFun X.toSubmanifold.carrier)
    (h' : EqOn φ.target.toFun e'.toFun X'.toSubmanifold.carrier) :
    SquareFrame (arcsEquivalence e).hom (arcsEquivalence e').hom f g where
  left := Relabelling.arcs e
  right := Relabelling.arcs e'
  map := φ
  left_source _ _ := rfl
  right_source _ _ := rfl
  map_source := h
  map_target := h'

/-- The square which a relabelling gives between the arcs over the bijections at its ends: the
cylinders before and after it are trivialised, and between them the relabelling carries the
sliding square. It is the square of the frame of `φ` (`relabellingSquare_eq`). -/
def relabellingSquare (φ : Relabelling f g) (e : X.DiffeoRep Y) (e' : X'.DiffeoRep Y')
    (h : EqOn φ.source.toFun e.toFun X.toSubmanifold.carrier)
    (h' : EqOn φ.target.toFun e'.toFun X'.toSubmanifold.carrier) :
    BicatSquare (arcsHom e) (arcsHom e') f g :=
  (λ_ (f ≫ arcsHom e')).symm ≪≫
    whiskerRightIso (trivialiseId X 1 zero_le_one).symm (f ≫ arcsHom e') ≪≫
    TwoCell.ofRelabelling
      ((Relabelling.arcs e).hcomp
        (φ.hcomp ((Relabelling.arcs e').symm.trans (Relabelling.ofPoints e' (1 : ℝ) zero_le_one))
          fun _ ha => h' ha)
        fun _ ha => (h ha).symm)
      (fun _ _ => rfl) (fun _ ha => e'.right_inv ha) ≪≫
    whiskerLeftIso (arcsHom e)
      (whiskerLeftIso g (trivialiseId Y' 1 zero_le_one) ≪≫ ρ_ g)

/-- The square of a relabelling is that of its frame. -/
theorem relabellingSquare_eq (φ : Relabelling f g) (e : X.DiffeoRep Y) (e' : X'.DiffeoRep Y')
    (h : EqOn φ.source.toFun e.toFun X.toSubmanifold.carrier)
    (h' : EqOn φ.target.toFun e'.toFun X'.toSubmanifold.carrier) :
    relabellingSquare φ e e' h h' = squareIso (SquareFrame.ofArcs φ e e' h h') :=
  rfl

/-- A square along a frame between marked bordisms is a graph cell. -/
theorem IsSquareAlong.isGraphCell {u : X ⟶ Y} {v : X' ⟶ Y'} {F : SquareFrame u v f g}
    {s : BicatSquare u v f g} (hs : IsSquareAlong F s) [Marking f] : IsGraphCell s.hom := by
  have : Marking (cylinderHom X (length u) (length_nonneg u)) :=
    ⟨Relabelling.refl _, fun _ _ => rfl⟩
  have : Marking (cylinderHom X' (length v) (length_nonneg v)) :=
    ⟨Relabelling.refl _, fun _ _ => rfl⟩
  have : IsGraphCell (trivialiseId X (length u) (length_nonneg u)).hom := isGraphCell_ofShapeEq _
  have : IsGraphCell (trivialiseId X' (length v) (length_nonneg v)).hom := isGraphCell_ofShapeEq _
  have hsl : IsGraphCell (BicatSquare.slide (trivialiseId X (length u) (length_nonneg u))
      (trivialiseId X' (length v) (length_nonneg v)) f).hom := by
    simp only [BicatSquare.slide, BicatSquare.id, Iso.trans_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Iso.symm_hom]
    infer_instance
  obtain ⟨μ, μ', he, hc⟩ := hsl.exists_corresponds
  -- the lengths of `cylinder ≫ f` and `u ≫ g` are equal, but not definitionally
  let r : (sourceCylinder (u ≫ g)).Relabelling
      (sourceCylinder (cylinderHom X (length u) (length_nonneg u) ≫ f)) :=
    (Relabelling.refl (sourceCylinder (cylinderHom X (length u) (length_nonneg u) ≫ f))).reshape
      rfl rfl (congrArg (length u + ·) F.map.length_eq.symm)
      (congrArg (length u + ·) F.map.length_eq).le
  have hr := Corresponds.ofShapeEq (Relabelling.refl (sourceCylinder (f ≫ v))) r rfl rfl
    fun _ _ => rfl
  refine ⟨⟨μ.toRelabelling.trans F.domain, fun a ha => ?_⟩,
    ⟨r.trans (μ'.toRelabelling.trans F.codomain), fun a ha => ?_⟩, fun a ha => ?_, ?_⟩
  · exact μ.source_eq ha
  · exact (congrArg F.left.source.toFun (μ'.source_eq ha)).trans (F.left_source ha)
  · show F.right.target.toFun (μ.toRelabelling.target.toFun a) =
      F.map.target.toFun (μ'.toRelabelling.target.toFun a)
    rw [F.map_target (μ'.toRelabelling.target.isSignedMap_toFun.1 ha)]
    exact congrArg F.right.target.toFun (he ha)
  · exact (hr.trans (hc.trans hs)).congr (fun _ _ => rfl) fun _ _ => rfl

/-- The square of a frame between marked bordisms is a graph cell. -/
instance isGraphCell_squareIso {u : X ⟶ Y} {v : X' ⟶ Y'} (F : SquareFrame u v f g) [Marking f] :
    IsGraphCell (squareIso F).hom :=
  (isSquareAlong_squareIso F).isGraphCell

variable {a a' b b' c c' : BordismPoints ε}

/-- The frame of the associator square. -/
abbrev associatorFrame (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    SquareFrame (associatorArcs a b c).hom (associatorArcs a' b' c').hom
      (sumHom (sumHom f g) h) (sumHom f (sumHom g h)) :=
  .ofArcs (Relabelling.associator f g h) _ _ (fun _ _ => rfl) fun _ _ => rfl

/-- The frame of the left unitor square. -/
abbrev leftUnitorFrame (f : a ⟶ a') :
    SquareFrame (leftUnitorArcs a).hom (leftUnitorArcs a').hom
      (sumHom (𝟙 (BordismPoints.empty (ε := ε))) f) f :=
  .ofArcs (Relabelling.leftUnitor f) _ _ (fun _ _ => rfl) fun _ _ => rfl

/-- The frame of the right unitor square. -/
abbrev rightUnitorFrame (f : a ⟶ a') :
    SquareFrame (rightUnitorArcs a).hom (rightUnitorArcs a').hom
      f (sumHom f (𝟙 (BordismPoints.empty (ε := ε)))) :=
  .ofArcs (Relabelling.rightUnitor f) _ _ (fun _ _ => rfl) fun _ _ => rfl

/-- The frame of the braiding square. -/
abbrev braidingFrame (f : a ⟶ a') (g : b ⟶ b') :
    SquareFrame (arcsEquivalence (DiffeoRep.braiding a b)).hom
      (arcsEquivalence (DiffeoRep.braiding a' b')).hom (sumHom f g) (sumHom g f) :=
  .ofArcs (Relabelling.braiding f g) _ _ (fun _ _ => rfl) fun _ _ => rfl

/-- The naturality square of the associator at three bordisms: the diffeomorphism which rebrackets
their disjoint union, promoted to a 2-morphism between composites with the arcs of the
rebracketings of points.



-/
def associatorSquare (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    BicatSquare (associatorArcs a b c).hom (associatorArcs a' b' c').hom
      (sumHom (sumHom f g) h) (sumHom f (sumHom g h)) :=
  relabellingSquare (Relabelling.associator f g h) _ _ (fun _ _ => rfl) fun _ _ => rfl

/-- The naturality square of the left unitor at a bordism: the diffeomorphism which drops an empty
first summand, promoted to a 2-morphism between composites with the arcs of the unitors.



-/
def leftUnitorSquare (f : a ⟶ a') :
    BicatSquare (leftUnitorArcs a).hom (leftUnitorArcs a').hom
      (sumHom (𝟙 (BordismPoints.empty (ε := ε))) f) f :=
  relabellingSquare (Relabelling.leftUnitor f) _ _ (fun _ _ => rfl) fun _ _ => rfl

/-- The naturality square of the right unitor at a bordism: the diffeomorphism which adds an empty
last summand, promoted to a 2-morphism between composites with the arcs of the unitors.



-/
def rightUnitorSquare (f : a ⟶ a') :
    BicatSquare (rightUnitorArcs a).hom (rightUnitorArcs a').hom
      f (sumHom f (𝟙 (BordismPoints.empty (ε := ε)))) :=
  relabellingSquare (Relabelling.rightUnitor f) _ _ (fun _ _ => rfl) fun _ _ => rfl

/-- The naturality square of the braiding at two bordisms: the diffeomorphism which exchanges the
summands of their disjoint union, promoted to a 2-morphism between composites with the arcs of the
exchanges of points.



-/
def braidingSquare (f : a ⟶ a') (g : b ⟶ b') :
    BicatSquare (braidingArcs a b) (braidingArcs a' b') (sumHom f g) (sumHom g f) :=
  relabellingSquare (Relabelling.braiding f g) _ _ (fun _ _ => rfl) fun _ _ => rfl

/-- The associator square of marked bordisms is a graph cell. -/
@[instance]
theorem isGraphCell_associatorSquare (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') [Marking f]
    [Marking g] [Marking h] : IsGraphCell (associatorSquare f g h).hom :=
  isGraphCell_squareIso (associatorFrame f g h)

/-- The left unitor square of a marked bordism is a graph cell. -/
@[instance]
theorem isGraphCell_leftUnitorSquare (f : a ⟶ a') [Marking f] :
    IsGraphCell (leftUnitorSquare f).hom :=
  isGraphCell_squareIso (leftUnitorFrame f)

/-- The right unitor square of a marked bordism is a graph cell. -/
@[instance]
theorem isGraphCell_rightUnitorSquare (f : a ⟶ a') [Marking f] :
    IsGraphCell (rightUnitorSquare f).hom :=
  isGraphCell_squareIso (rightUnitorFrame f)

/-- The braiding square of marked bordisms is a graph cell. -/
@[instance]
theorem isGraphCell_braidingSquare (f : a ⟶ a') (g : b ⟶ b') [Marking f] [Marking g] :
    IsGraphCell (braidingSquare f g).hom :=
  isGraphCell_squareIso (braidingFrame f g)

end BordismPoints

end Canon
