import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square
import Canon.Other.Proofs.Lemmas.TQFT.Extended.SquarePaste

/-!
# Disjoint unions of squares along relabellings

The comparison of composition with disjoint union corresponds along relabellings, and disjoint
unions of squares along frames are along the disjoint union of the frames.
-/

open Set CategoryTheory Bicategory CategoryTheory.Prod

noncomputable section

namespace Canon

open MooreBordism SignedSubmanifold

universe u

namespace BicatSquare

variable {B : Type*} [Bicategory B] {C : Type*} [Bicategory C]

/-- A pseudofunctor sends slides to slides. -/
theorem mapPseudofunctor_slide (F : B ⥤ᵖ C) {a b : B} {x : a ⟶ a} {y : b ⟶ b} (p : x ≅ 𝟙 a)
    (q : y ≅ 𝟙 b) (f : a ⟶ b) :
    mapPseudofunctor F (slide p q f) =
      slide (F.map₂Iso p ≪≫ F.mapId a) (F.map₂Iso q ≪≫ F.mapId b) (F.map f) := by
  ext
  rw [mapPseudofunctor_hom]
  simp [map₂_leftUnitor_inv, whiskerLeftIso, whiskerRightIso]

end BicatSquare

variable {ε : Type u} [InvolutiveNeg ε]

namespace BordismPoints

variable {X Y Z X' Y' Z' X₁ Y₁ Z₁ X₁' Y₁' Z₁' : BordismPoints ε}

/-- Bijections which agree on two objects agree on their disjoint union. -/
theorem eqOn_unionMap {a b a' b' : BordismAmbient → BordismAmbient}
    (h : EqOn a b X.toSubmanifold.carrier) (h' : EqOn a' b' X'.toSubmanifold.carrier) :
    EqOn (pointTags.unionMap a a') (pointTags.unionMap b b')
      (X.disjUnion X').toSubmanifold.carrier := by
  rintro w (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
  · simp [Tagging.unionMap_left, h hx]
  · simp [Tagging.unionMap_right, h' hx]

variable {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} {f₁ : X₁ ⟶ Y₁}
  {g₁ : Y₁ ⟶ Z₁} {f₁' : X₁' ⟶ Y₁'} {g₁' : Y₁' ⟶ Z₁'}

/-- The comparison of composition with disjoint union and its inverse correspond along
relabellings. -/
theorem corresponds_compDisjUnionIso (φ : Relabelling f f₁) (φ' : Relabelling f' f₁')
    (ψ : Relabelling g g₁) (ψ' : Relabelling g' g₁')
    (h : EqOn φ.target.toFun ψ.source.toFun Y.toSubmanifold.carrier)
    (h' : EqOn φ'.target.toFun ψ'.source.toFun Y'.toSubmanifold.carrier) :
    TwoCell.Corresponds ((φ.hcomp ψ h).disjUnion (φ'.hcomp ψ' h'))
      ((φ.disjUnion φ').hcomp (ψ.disjUnion ψ') (eqOn_unionMap h h'))
      (compDisjUnionIso f f' g g').hom (compDisjUnionIso f₁ f₁' g₁ g₁').hom ∧
    TwoCell.Corresponds ((φ.disjUnion φ').hcomp (ψ.disjUnion ψ') (eqOn_unionMap h h'))
      ((φ.hcomp ψ h).disjUnion (φ'.hcomp ψ' h'))
      (compDisjUnionIso f f' g g').inv (compDisjUnionIso f₁ f₁' g₁ g₁').inv := by
  have hfl := congr_arg₂ max φ.length_eq φ'.length_eq
  have hgl := congr_arg₂ max ψ.length_eq ψ'.length_eq
  let φp : Relabelling (padFst f f') (padFst f₁ f₁') :=
    φ.reshape rfl rfl hfl (le_max_left _ _)
  let φp' : Relabelling (padSnd f f') (padSnd f₁ f₁') :=
    φ'.reshape rfl rfl hfl (le_max_right _ _)
  let ψp : Relabelling (padFst g g') (padFst g₁ g₁') :=
    ψ.reshape rfl rfl hgl (le_max_left _ _)
  let ψp' : Relabelling (padSnd g g') (padSnd g₁ g₁') :=
    ψ'.reshape rfl rfl hgl (le_max_right _ _)
  have ca : TwoCell.Corresponds φ φp (padFstIso f f').hom (padFstIso f₁ f₁').hom :=
    TwoCell.Corresponds.ofShapeEq _ _ _ _ fun _ _ => rfl
  have ca' : TwoCell.Corresponds φ' φp' (padSndIso f f').hom (padSndIso f₁ f₁').hom :=
    TwoCell.Corresponds.ofShapeEq _ _ _ _ fun _ _ => rfl
  have ci : TwoCell.Corresponds φp φ (padFstIso f f').inv (padFstIso f₁ f₁').inv :=
    TwoCell.Corresponds.ofShapeEq _ _ _ _ fun _ _ => rfl
  have ci' : TwoCell.Corresponds φp' φ' (padSndIso f f').inv (padSndIso f₁ f₁').inv :=
    TwoCell.Corresponds.ofShapeEq _ _ _ _ fun _ _ => rfl
  have cb : TwoCell.Corresponds ψ ψp (padFstIso g g').hom (padFstIso g₁ g₁').hom :=
    TwoCell.Corresponds.ofShapeEq _ _ _ _ fun _ _ => rfl
  have cb' : TwoCell.Corresponds ψ' ψp' (padSndIso g g').hom (padSndIso g₁ g₁').hom :=
    TwoCell.Corresponds.ofShapeEq _ _ _ _ fun _ _ => rfl
  have cj : TwoCell.Corresponds ψp ψ (padFstIso g g').inv (padFstIso g₁ g₁').inv :=
    TwoCell.Corresponds.ofShapeEq _ _ _ _ fun _ _ => rfl
  have cj' : TwoCell.Corresponds ψp' ψ' (padSndIso g g').inv (padSndIso g₁ g₁').inv :=
    TwoCell.Corresponds.ofShapeEq _ _ _ _ fun _ _ => rfl
  have hm : TwoCell.Corresponds ((φp.hcomp ψp h).disjUnion (φp'.hcomp ψp' h'))
      ((φp.disjUnion φp').hcomp (ψp.disjUnion ψp') (eqOn_unionMap h h'))
      (compDisjUnionIso (padFst f f') (padSnd f f') (padFst g g') (padSnd g g')).hom
      (compDisjUnionIso (padFst f₁ f₁') (padSnd f₁ f₁') (padFst g₁ g₁')
        (padSnd g₁ g₁')).hom := by
    rw [compDisjUnionIso_hom_of_length_eq (length_pad f f') (length_pad g g'),
      compDisjUnionIso_hom_of_length_eq (length_pad f₁ f₁') (length_pad g₁ g₁')]
    exact TwoCell.Corresponds.eqToHom _ _ _ _ (Relabelling.eqOn_hcomp_disjUnion φp ψp φp' ψp'
      (length_pad f f') h h' (eqOn_unionMap h h')).symm
  have key := ((ca.hcomp_id_right (α := ψ) h h).disjUnion (ca'.hcomp_id_right (α := ψ') h' h')).comp
    ((((cb.id_hcomp_left (φ := φp) h h).disjUnion (cb'.id_hcomp_left (φ := φp') h' h')).comp
      (hm.comp ((cj.disjUnion cj').id_hcomp_left (φ := φp.disjUnion φp') (eqOn_unionMap h h')
        (eqOn_unionMap h h')))).comp
      ((ci.disjUnion ci').hcomp_id_right (α := ψ.disjUnion ψ') (eqOn_unionMap h h')
        (eqOn_unionMap h h')))
  have split : ∀ {A A₁ B B₁ : BordismPoints ε} {C C₁ : BordismPoints ε} (x : A ⟶ B)
      (x' : A₁ ⟶ B₁) (y : B ⟶ C) (y' : B₁ ⟶ C₁),
      (compDisjUnionIso x x' y y').hom =
        sumHom₂ ((padFstIso x x').hom ▷ y) ((padSndIso x x').hom ▷ y') ≫
          ((sumHom₂ (padFst x x' ◁ (padFstIso y y').hom) (padSnd x x' ◁ (padSndIso y y').hom) ≫
            (compDisjUnionIso (padFst x x') (padSnd x x') (padFst y y') (padSnd y y')).hom ≫
            (sumHom (padFst x x') (padSnd x x')) ◁
              (sumHom₂ (padFstIso y y').inv (padSndIso y y').inv)) ≫
            (sumHom₂ (padFstIso x x').inv (padSndIso x x').inv) ▷ (sumHom y y')) := by
    intro A A₁ B B₁ C C₁ x x' y y'
    rw [reassoc_of% (compDisjUnionIso_naturality_right (padFst x x') (padSnd x x')
        (padFstIso y y').hom (padSndIso y y').hom)]
    simp only [← whiskerLeft_comp, ← sumHom₂_comp, Iso.hom_inv_id, sumHom₂_id, whiskerLeft_id,
      Category.comp_id]
    rw [reassoc_of% (compDisjUnionIso_naturality_left (padFstIso x x').hom (padSndIso x x').hom
      y y')]
    simp only [← comp_whiskerRight, ← sumHom₂_comp, Iso.hom_inv_id, sumHom₂_id, id_whiskerRight,
      Category.comp_id]
  have hm' : TwoCell.Corresponds
      ((φp.disjUnion φp').hcomp (ψp.disjUnion ψp') (eqOn_unionMap h h'))
      ((φp.hcomp ψp h).disjUnion (φp'.hcomp ψp' h'))
      (compDisjUnionIso (padFst f f') (padSnd f f') (padFst g g') (padSnd g g')).inv
      (compDisjUnionIso (padFst f₁ f₁') (padSnd f₁ f₁') (padFst g₁ g₁')
        (padSnd g₁ g₁')).inv := by
    have hi : ∀ {A B : BordismPoints ε} {x y : A ⟶ B} (i : x ≅ y) (q : x = y),
        i.hom = eqToHom q → i.inv = eqToHom q.symm := fun i q hq => by
      rw [← cancel_epi i.hom, Iso.hom_inv_id, hq, eqToHom_trans, eqToHom_refl]
    rw [hi _ _ (compDisjUnionIso_hom_of_length_eq (length_pad f f') (length_pad g g')),
      hi _ _ (compDisjUnionIso_hom_of_length_eq (length_pad f₁ f₁') (length_pad g₁ g₁'))]
    exact TwoCell.Corresponds.eqToHom _ _ _ _ fun w hw =>
      Relabelling.eqOn_hcomp_disjUnion φp ψp φp' ψp' (length_pad f f') h h' (eqOn_unionMap h h')
        ((congrArg (fun M => w ∈ (MooreBordism.toSubmanifold M).carrier)
          (disjUnion_comp_eq _ _ _ _ (length_pad f f'))).mp hw)
  have key' := (((ca.disjUnion ca').hcomp_id_right (α := ψ.disjUnion ψ') (eqOn_unionMap h h')
      (eqOn_unionMap h h')).comp
    (((cb.disjUnion cb').id_hcomp_left (φ := φp.disjUnion φp') (eqOn_unionMap h h')
      (eqOn_unionMap h h')).comp (hm'.comp
        ((cj.id_hcomp_left (φ := φp) h h).disjUnion (cj'.id_hcomp_left (φ := φp') h' h'))))).comp
    ((ci.hcomp_id_right (α := ψ) h h).disjUnion (ci'.hcomp_id_right (α := ψ') h' h'))
  have split' : ∀ {A A₁ B B₁ : BordismPoints ε} {C C₁ : BordismPoints ε} (x : A ⟶ B)
      (x' : A₁ ⟶ B₁) (y : B ⟶ C) (y' : B₁ ⟶ C₁),
      (compDisjUnionIso x x' y y').inv =
        ((sumHom₂ (padFstIso x x').hom (padSndIso x x').hom) ▷ (sumHom y y') ≫
          ((sumHom (padFst x x') (padSnd x x')) ◁
              (sumHom₂ (padFstIso y y').hom (padSndIso y y').hom) ≫
            (compDisjUnionIso (padFst x x') (padSnd x x') (padFst y y') (padSnd y y')).inv ≫
            sumHom₂ (padFst x x' ◁ (padFstIso y y').inv) (padSnd x x' ◁ (padSndIso y y').inv))) ≫
          sumHom₂ ((padFstIso x x').inv ▷ y) ((padSndIso x x').inv ▷ y') := by
    intro A A₁ B B₁ C C₁ x x' y y'
    rw [← cancel_epi (compDisjUnionIso x x' y y').hom, Iso.hom_inv_id]
    simp only [Category.assoc]
    rw [← reassoc_of% (compDisjUnionIso_naturality_left (padFstIso x x').hom
        (padSndIso x x').hom y y'),
      ← reassoc_of% (compDisjUnionIso_naturality_right (padFst x x') (padSnd x x')
        (padFstIso y y').hom (padSndIso y y').hom), Iso.hom_inv_id_assoc]
    simp only [← sumHom₂_comp, ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id,
      Category.id_comp, ← comp_whiskerRight, id_whiskerRight, sumHom₂_id]
  rw [split f f' g g', split f₁ f₁' g₁ g₁', split' f f' g g', split' f₁ f₁' g₁ g₁']
  exact ⟨key, key'⟩

variable {X₂ X₂' Y₂ Y₂' : BordismPoints ε} {u : X ⟶ Y} {v : X' ⟶ Y'} {p : X ⟶ X'} {q : Y ⟶ Y'}
  {u' : X₂ ⟶ Y₂} {v' : X₂' ⟶ Y₂'} {p' : X₂ ⟶ X₂'} {q' : Y₂ ⟶ Y₂'}

/-- The disjoint union of two squares. -/
abbrev sumSquare (s : BicatSquare u v p q) (t : BicatSquare u' v' p' q') :
    BicatSquare (sumHom u u') (sumHom v v') (sumHom p p') (sumHom q q') :=
  (compDisjUnionIso p p' v v').symm ≪≫ sumIso s t ≪≫ compDisjUnionIso u u' q q'

/-- The disjoint union of two slides is a slide. -/
theorem sumSquare_slide {x : X ⟶ X} {y : X' ⟶ X'} {x' : X₂ ⟶ X₂} {y' : X₂' ⟶ X₂'}
    (a : x ≅ 𝟙 X) (b : y ≅ 𝟙 X') (a' : x' ≅ 𝟙 X₂) (b' : y' ≅ 𝟙 X₂') :
    sumSquare (BicatSquare.slide a b p) (BicatSquare.slide a' b' p') =
      BicatSquare.slide (sumIso a a' ≪≫ eqToIso (MooreBordism.id_disjUnion_id X X₂))
        (sumIso b b' ≪≫ eqToIso (MooreBordism.id_disjUnion_id X' X₂')) (sumHom p p') :=
  BicatSquare.mapPseudofunctor_slide (BordismPoints.tensorFunctor (ε := ε))
    (a := (X, X₂)) (b := (X', X₂')) (Iso.prod a a' : (x ×ₘ x' : (X, X₂) ⟶ (X, X₂)) ≅ _)
    (Iso.prod b b' : (y ×ₘ y' : (X', X₂') ⟶ (X', X₂')) ≅ _) (p ×ₘ p')

/-- A cylinder on a disjoint union is the union of cylinders. -/
theorem cylinder_eq_sum (X X' : BordismPoints ε) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    cylinderHom (X.disjUnion X') (max a b) (ha.trans (le_max_left a b)) =
      (sumHom (cylinderHom X a ha) (cylinderHom X' b hb)) :=
  MooreBordism.ext rfl (pointTags.cylinder_union _ _)

/-- The union of the trivialisations of two cylinders is that of their union. -/
theorem sumIso_trivialiseId (X X' : BordismPoints ε) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sumIso (trivialiseId X a ha) (trivialiseId X' b hb) ≪≫
        eqToIso (MooreBordism.id_disjUnion_id X X') =
      TwoCell.shapeIso (M := sumHom (cylinderHom X a ha) (cylinderHom X' b hb))
        (N := 𝟙 (X.disjUnion X'))
        (pointTags.cylinder_union X.toSubmanifold X'.toSubmanifold).symm := by
  refine Iso.ext ?_
  have e₁ := TwoCell.disjUnion_ofShapeEq (M := cylinderHom X a ha) (N := MooreBordism.id X)
    (M' := cylinderHom X' b hb) (N' := MooreBordism.id X') rfl rfl
  refine (congrArg₂ (· ≫ ·) e₁
    (TwoCell.eqToHom_eq_ofShapeEq (MooreBordism.id_disjUnion_id X X'))).trans ?_
  exact TwoCell.ofShapeEq_trans _ _

/-- The disjoint union of two frames. -/
@[simps left right map]
def SquareFrame.sum (F : SquareFrame u v p q) (F' : SquareFrame u' v' p' q') :
    SquareFrame (sumHom u u') (sumHom v v') (sumHom p p') (sumHom q q') where
  left := (Relabelling.ofEq (cylinder_eq_sum X X₂ (length_nonneg u) (length_nonneg u'))).trans
    (F.left.disjUnion F'.left)
  right := (Relabelling.ofEq (cylinder_eq_sum X' X₂' (length_nonneg v) (length_nonneg v'))).trans
    (F.right.disjUnion F'.right)
  map := F.map.disjUnion F'.map
  left_source := by
    rintro w (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact (Tagging.unionMap_left pointTags _ _ x).trans
        (congrArg pointTags.left.toFun (F.left_source hx))
    · exact (Tagging.unionMap_right pointTags _ _ x).trans
        (congrArg pointTags.right.toFun (F'.left_source hx))
  right_source := by
    rintro w (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact (Tagging.unionMap_left pointTags _ _ x).trans
        (congrArg pointTags.left.toFun (F.right_source hx))
    · exact (Tagging.unionMap_right pointTags _ _ x).trans
        (congrArg pointTags.right.toFun (F'.right_source hx))
  map_source := eqOn_unionMap F.map_source F'.map_source
  map_target := eqOn_unionMap F.map_target F'.map_target

/-- Disjoint unions of squares along frames are along the union of the frames. -/
theorem IsSquareAlong.sum {F : SquareFrame u v p q} {F' : SquareFrame u' v' p' q'}
    {s : BicatSquare u v p q} {t : BicatSquare u' v' p' q'} (hs : IsSquareAlong F s)
    (ht : IsSquareAlong F' t) : IsSquareAlong (F.sum F') (sumSquare s t) := by
  unfold IsSquareAlong at hs ht ⊢
  have hR := fun a (ha : a ∈ X'.toSubmanifold.carrier) => (F.right_source ha).symm
  have hR' := fun a (ha : a ∈ X₂'.toSubmanifold.carrier) => (F'.right_source ha).symm
  have hL := fun a (ha : a ∈ X.toSubmanifold.carrier) => (F.map_source ha).symm
  have hL' := fun a (ha : a ∈ X₂.toSubmanifold.carrier) => (F'.map_source ha).symm
  have key := (corresponds_compDisjUnionIso (Relabelling.refl p) (Relabelling.refl p')
    F.right F'.right hR hR').2.comp ((hs.disjUnion ht).comp
      (corresponds_compDisjUnionIso F.left F'.left F.map F'.map hL hL').1)
  have e : sumSquare
      (BicatSquare.slide (trivialiseId X (length u) (length_nonneg u))
        (trivialiseId X' (length v) (length_nonneg v)) p)
      (BicatSquare.slide (trivialiseId X₂ (length u') (length_nonneg u'))
        (trivialiseId X₂' (length v') (length_nonneg v')) p') =
      BicatSquare.slide
        (TwoCell.shapeIso (pointTags.cylinder_union X.toSubmanifold X₂.toSubmanifold).symm)
        (TwoCell.shapeIso (pointTags.cylinder_union X'.toSubmanifold X₂'.toSubmanifold).symm)
        (sumHom p p') := by
    rw [sumSquare_slide, sumIso_trivialiseId, sumIso_trivialiseId]
  have key' : TwoCell.Corresponds
      ((((Relabelling.refl p).disjUnion (Relabelling.refl p')).hcomp (F.right.disjUnion F'.right)
        (eqOn_unionMap hR hR')))
      ((F.left.disjUnion F'.left).hcomp (F.map.disjUnion F'.map) (eqOn_unionMap hL hL'))
      (BicatSquare.slide
        (TwoCell.shapeIso (pointTags.cylinder_union X.toSubmanifold X₂.toSubmanifold).symm)
        (TwoCell.shapeIso (pointTags.cylinder_union X'.toSubmanifold X₂'.toSubmanifold).symm)
        (sumHom p p')).hom (sumSquare s t).hom := by
    rw [← congrArg Iso.hom e]
    exact key
  have t₂ := corresponds_slide (Relabelling.refl (sumHom p p'))
    (Relabelling.ofEq (cylinder_eq_sum X X₂ (length_nonneg u) (length_nonneg u')))
    (Relabelling.ofEq (cylinder_eq_sum X' X₂' (length_nonneg v) (length_nonneg v'))) rfl rfl
    (pointTags.cylinder_union X.toSubmanifold X₂.toSubmanifold).symm
    (pointTags.cylinder_union X'.toSubmanifold X₂'.toSubmanifold).symm
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  refine (t₂.trans key').congr ?_ ?_
  · exact (Relabelling.eqOn_hcomp_trans (Relabelling.refl (sumHom p p'))
      ((Relabelling.refl p).disjUnion (Relabelling.refl p'))
      (Relabelling.ofEq (cylinder_eq_sum X' X₂' (length_nonneg v) (length_nonneg v')))
      (F.right.disjUnion F'.right) _ _ fun w hw => eqOn_unionMap hR hR' hw).trans
      (Relabelling.eqOn_hcomp _ _ (fun w hw => Relabelling.eqOn_disjUnion_refl p p' hw)
        fun _ _ => rfl)
  · exact (Relabelling.eqOn_hcomp_trans
      (Relabelling.ofEq (cylinder_eq_sum X X₂ (length_nonneg u) (length_nonneg u')))
      (F.left.disjUnion F'.left) (Relabelling.refl (sumHom p p')) (F.map.disjUnion F'.map) _ _
      fun w hw => eqOn_unionMap hL hL' hw).trans
      (Relabelling.eqOn_hcomp _ _ (fun _ _ => rfl) fun _ _ => rfl)

end BordismPoints

end Canon
