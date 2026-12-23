import Canon.Other.Proofs.Lemmas.Category.Bicategory.Slide
import Canon.Other.Proofs.TQFT.Extended.CorrespondsComp
import Canon.Other.Proofs.TQFT.Extended.SquareFrame

/-!
# Squares along relabellings

A relabelling `φ : f → g` of 1-morphisms and relabelled cylinders `u`, `v` at the two ends give a
square `f ≫ v ≅ u ≫ g` in the bordism bicategory: the 2-morphism which corresponds to the slide of
`f` along the cylinders.

## Main definitions

* `BordismPoints.trivialiseId`: a cylinder is isomorphic to the identity.
* `BordismPoints.IsSquareAlong F s`: `s` corresponds to the slide along `F`.
* `BordismPoints.squareIso F`: the square.
-/

open Set CategoryTheory Bicategory

noncomputable section

namespace Canon.BordismPoints

open MooreBordism

universe u

variable {ε : Type u} [InvolutiveNeg ε] {X X' X'' Y Y' Y'' : BordismPoints ε}

/-- The cylinder of length `L` as a 1-morphism. -/
abbrev cylinderHom (X : BordismPoints ε) (L : ℝ) (hL : 0 ≤ L) : X ⟶ X :=
  idOfLength X L hL

/-- A cylinder of any length is isomorphic to the identity. -/
abbrev trivialiseId (X : BordismPoints ε) (L : ℝ) (hL : 0 ≤ L) : cylinderHom X L hL ≅ 𝟙 X :=
  TwoCell.shapeIso rfl

namespace SquareFrame

variable {u : X ⟶ Y} {v : X' ⟶ Y'} {f : X ⟶ X'} {g : Y ⟶ Y'}

/-- The relabelling onto the first side `f ≫ v`. -/
abbrev domain (F : SquareFrame u v f g) :
    Relabelling (f ≫ cylinderHom X' (length v) (length_nonneg v)) (f ≫ v) :=
  (Relabelling.refl f).hcomp F.right fun _ hu => (F.right_source hu).symm

/-- The relabelling onto the second side `u ≫ g`. -/
abbrev codomain (F : SquareFrame u v f g) :
    Relabelling (cylinderHom X (length u) (length_nonneg u) ≫ f) (u ≫ g) :=
  F.left.hcomp F.map fun _ hu => (F.map_source hu).symm

end SquareFrame

variable {u : X ⟶ Y} {v : X' ⟶ Y'} {f : X ⟶ X'} {g : Y ⟶ Y'}

/-- The square `s` corresponds along the frame to the slide of `f`. -/
def IsSquareAlong (F : SquareFrame u v f g) (s : BicatSquare u v f g) : Prop :=
  TwoCell.Corresponds F.domain F.codomain
    (BicatSquare.slide (trivialiseId X (length u) (length_nonneg u))
      (trivialiseId X' (length v) (length_nonneg v)) f).hom s.hom

/-- The cylinder over the target bijection, from the cylinder `v` is relabelled from. -/
def SquareFrame.targetPoints (F : SquareFrame u v f g) :
    Relabelling (idOfLength X' (length v) (length_nonneg v))
      (idOfLength Y' (length v) (length_nonneg v)) :=
  Relabelling.ofPoints F.right.target (length v) (length_nonneg v)

/-- The relabelling in the middle of the square: `f ≫ v` after a cylinder to `u ≫ g` before
one. -/
def SquareFrame.middle (F : SquareFrame u v f g) :
    Relabelling (cylinderHom X (length u) (length_nonneg u) ≫ f ≫ v)
      (u ≫ g ≫ cylinderHom Y' (length v) (length_nonneg v)) :=
  F.left.hcomp (F.map.hcomp (F.right.symm.trans F.targetPoints) fun a ha => by
      show F.map.target.toFun a = F.right.target.toFun (F.right.source.invFun a)
      rw [TwoCell.eqOn_invFun_id F.right_source ha]
      exact F.map_target ha)
    fun _ hu => (F.map_source hu).symm

/-- The middle relabelling fixes the points of the source. -/
theorem SquareFrame.middle_source (F : SquareFrame u v f g) :
    EqOn F.middle.source.toFun _root_.id X.toSubmanifold.carrier :=
  F.left_source

/-- The middle relabelling fixes the points of the target. -/
theorem SquareFrame.middle_target (F : SquareFrame u v f g) :
    EqOn F.middle.target.toFun _root_.id Y'.toSubmanifold.carrier := fun _ ha =>
  F.right.target.right_inv ha

/-- The square of a frame. -/
def squareIso (F : SquareFrame u v f g) : BicatSquare u v f g :=
  (λ_ (f ≫ v)).symm ≪≫
    whiskerRightIso (trivialiseId X (length u) (length_nonneg u)).symm (f ≫ v) ≪≫
    TwoCell.ofRelabelling F.middle F.middle_source F.middle_target ≪≫
    whiskerLeftIso u (whiskerLeftIso g (trivialiseId Y' (length v) (length_nonneg v)) ≪≫ ρ_ g)

/-- The square of a frame corresponds to the slide. -/
theorem isSquareAlong_squareIso (F : SquareFrame u v f g) : IsSquareAlong F (squareIso F) := by
  set p := trivialiseId X (length u) (length_nonneg u)
  set q := trivialiseId X' (length v) (length_nonneg v)
  set q' := trivialiseId Y' (length v) (length_nonneg v)
  -- the first step, between two relabellings of `f ≫ v`
  set a := Relabelling.hcomp (Relabelling.refl (cylinderHom X (length u) (length_nonneg u)))
    F.domain fun _ _ => rfl
  have h₁ : TwoCell.Corresponds F.domain
      ((Relabelling.refl (𝟙 X)).hcomp F.domain fun _ _ => rfl)
      (λ_ (f ≫ cylinderHom X' (length v) (length_nonneg v))).inv (λ_ (f ≫ v)).inv :=
    TwoCell.Corresponds.eqToHom _ _ (MooreBordism.id_comp _).symm (MooreBordism.id_comp _).symm
      fun b hb => (Relabelling.eqOn_id_hcomp _ _ (fun _ _ => rfl)
        ((congrArg (fun M => b ∈ (MooreBordism.toSubmanifold M).carrier)
          (MooreBordism.id_comp (f ≫ cylinderHom X' (length v) (length_nonneg v)))).mpr hb)).symm
  have h₂ : TwoCell.Corresponds ((Relabelling.refl (𝟙 X)).hcomp F.domain fun _ _ => rfl) a
      (p.inv ▷ (f ≫ cylinderHom X' (length v) (length_nonneg v))) (p.inv ▷ (f ≫ v)) :=
    (TwoCell.Corresponds.refl p.inv).hcomp_id_right (fun _ _ => rfl) fun _ _ => rfl
  -- the middle step
  have h₃ : TwoCell.Corresponds a (a.trans F.middle) (𝟙 _)
      (TwoCell.ofRelabelling F.middle F.middle_source F.middle_target).hom :=
    ((TwoCell.Corresponds.id a).trans
      (TwoCell.corresponds_ofRelabelling F.middle F.middle_source F.middle_target)).congr
      (fun _ _ => rfl) fun _ _ => rfl
  set b := Relabelling.hcomp F.left (F.map.hcomp F.targetPoints fun _ hu => F.map_target hu)
    fun _ hu => (F.map_source hu).symm
  have hab : EqOn (a.trans F.middle).toFun b.toFun
      (cylinderHom X (length u) (length_nonneg u) ≫ f ≫
        cylinderHom X' (length v) (length_nonneg v) : X ⟶ X').toSubmanifold.carrier := by
    intro r hr
    refine (Relabelling.eqOn_hcomp_trans
      (Relabelling.refl (cylinderHom X (length u) (length_nonneg u))) F.left F.domain
      (F.map.hcomp (F.right.symm.trans F.targetPoints) _) _ _
      (fun _ hu => (F.map_source hu).symm) hr).trans
      (Relabelling.eqOn_hcomp _ _ (fun _ _ => rfl) ?_ hr)
    intro r' hr'
    refine (Relabelling.eqOn_hcomp_trans (Relabelling.refl f) F.map F.right
      (F.right.symm.trans F.targetPoints) _ _ (fun c hc => by
      show F.map.target.toFun c =
        F.right.target.toFun (F.right.source.invFun (F.right.source.toFun c))
      rw [F.right.source.left_inv hc]
      exact F.map_target hc) hr').trans
      (Relabelling.eqOn_hcomp _ _ (fun _ _ => rfl) ?_ hr')
    intro c hc
    show F.targetPoints.toFun (F.right.invFun (F.right.toFun c)) = _
    rw [F.right.left_inv hc]
  -- the last step
  let e₀ : Relabelling (MooreBordism.id X') (MooreBordism.id Y') :=
    Relabelling.ofPoints F.right.target (0 : ℝ) le_rfl
  have h₄ : TwoCell.Corresponds (F.map.hcomp F.targetPoints fun _ hu => F.map_target hu) F.map
      ((f ◁ q.hom) ≫ (ρ_ f).hom) ((g ◁ q'.hom) ≫ (ρ_ g).hom) := by
    have hq : TwoCell.Corresponds F.targetPoints e₀ q.hom q'.hom :=
      TwoCell.Corresponds.ofShapeEq F.targetPoints e₀ rfl rfl fun _ _ => rfl
    refine (hq.id_hcomp_left (φ := F.map) (fun _ hu => F.map_target hu)
      fun _ hu => F.map_target hu).comp
        (TwoCell.Corresponds.eqToHom _ _ (MooreBordism.comp_id f) (MooreBordism.comp_id g) ?_)
    exact Relabelling.eqOn_hcomp_id F.map e₀ fun _ hu => F.map_target hu
  have h₅ := h₄.id_hcomp_left (φ := F.left) (fun _ hu => (F.map_source hu).symm)
    fun _ hu => (F.map_source hu).symm
  have key := h₁.comp (h₂.comp ((h₃.congr (fun _ _ => rfl) hab).comp h₅))
  unfold IsSquareAlong
  have e : (BicatSquare.slide p q f).hom =
      (λ_ (f ≫ cylinderHom X' (length v) (length_nonneg v))).inv ≫
        p.inv ▷ (f ≫ cylinderHom X' (length v) (length_nonneg v)) ≫ 𝟙 _ ≫
          cylinderHom X (length u) (length_nonneg u) ◁ (f ◁ q.hom ≫ (ρ_ f).hom) := by
    simp only [BicatSquare.slide, BicatSquare.id, Iso.trans_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Iso.symm_hom, Category.id_comp, Category.assoc]
    rw [← whisker_exchange, leftUnitor_inv_naturality_assoc, leftUnitor_inv_naturality_assoc,
      ← whiskerLeft_comp_assoc]
  rw [e]
  exact key

end Canon.BordismPoints
