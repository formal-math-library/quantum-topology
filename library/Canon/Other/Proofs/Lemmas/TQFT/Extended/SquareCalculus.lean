import Canon.Other.Proofs.TQFT.Extended.SquareAlong

/-!
# The calculus of squares along relabellings

A square along a frame is determined by the maps of the frame, is natural in corresponding
2-morphisms, respects composition and identities, and is compatible with 2-morphisms between the
sides which correspond to changes of length.
-/

open Set CategoryTheory Bicategory

noncomputable section

namespace Canon.BordismPoints

open MooreBordism

universe u

variable {ε : Type u} [InvolutiveNeg ε] {X X' X'' Y Y' Y'' : BordismPoints ε}
  {u u' : X ⟶ Y} {v v' : X' ⟶ Y'} {w : X'' ⟶ Y''} {f f₁ : X ⟶ X'} {g g₁ : Y ⟶ Y'}
  {f' : X' ⟶ X''} {g' : Y' ⟶ Y''}

namespace IsSquareAlong

/-- A square along a frame is determined by the maps of the frame. -/
theorem eq {F F' : SquareFrame u v f g} {s s' : BicatSquare u v f g} (h : IsSquareAlong F s)
    (h' : IsSquareAlong F' s')
    (hl : EqOn F.left.toFun F'.left.toFun
        (cylinderHom X (length u) (length_nonneg u)).toSubmanifold.carrier)
    (hr : EqOn F.right.toFun F'.right.toFun
      (cylinderHom X' (length v) (length_nonneg v)).toSubmanifold.carrier)
    (hm : EqOn F.map.toFun F'.map.toFun f.toSubmanifold.carrier) : s = s' :=
  Iso.ext (TwoCell.Corresponds.eq_right h h'
    (Relabelling.eqOn_hcomp _ _ (fun _ _ => rfl) hr) (Relabelling.eqOn_hcomp _ _ hl hm))

/-- Squares are natural in corresponding 2-morphisms. -/
theorem natural {F : SquareFrame u v f g} {F₁ : SquareFrame u v f₁ g₁} {s : BicatSquare u v f g}
    {s₁ : BicatSquare u v f₁ g₁} (h : IsSquareAlong F s) (h₁ : IsSquareAlong F₁ s₁)
    {η : f ⟶ f₁} {θ : g ⟶ g₁} (hηθ : TwoCell.Corresponds F.map F₁.map η θ)
    (hl : EqOn F.left.toFun F₁.left.toFun
        (cylinderHom X (length u) (length_nonneg u)).toSubmanifold.carrier)
    (hr : EqOn F.right.toFun F₁.right.toFun
      (cylinderHom X' (length v) (length_nonneg v)).toSubmanifold.carrier)
    (hlt : EqOn F₁.map.source.toFun F.left.target.toFun X.toSubmanifold.carrier) :
    η ▷ v ≫ s₁.hom = s.hom ≫ u ◁ θ := by
  have e₁ := (((TwoCell.Corresponds.refl η).hcomp_id_right (α := F.right)
      (fun _ hu => (F.right_source hu).symm) fun _ hu => (F.right_source hu).symm).congr
    (fun _ _ => rfl) (ψ₁ := F₁.domain) (Relabelling.eqOn_hcomp _ _ (fun _ _ => rfl) hr)).comp h₁
  have e₂ := h.comp (hηθ.id_hcomp_left (φ := F.left) (fun _ hu => (F.map_source hu).symm)
    fun _ hu => (hlt hu).symm)
  refine TwoCell.Corresponds.eq_right e₁ ?_ (fun _ _ => rfl)
    (Relabelling.eqOn_hcomp _ (fun _ hu => (hlt hu).symm) (fun _ hx => (hl hx).symm) fun _ _ => rfl)
  have e := BicatSquare.slide_natural (trivialiseId X (length u) (length_nonneg u))
    (trivialiseId X' (length v) (length_nonneg v)) η
  exact e.symm ▸ e₂

end IsSquareAlong

namespace SquareFrame

/-- The frame of identities. -/
@[simps]
def id (f : X ⟶ X') : SquareFrame (𝟙 X) (𝟙 X') f f where
  left := Relabelling.refl (MooreBordism.id X)
  right := Relabelling.refl (MooreBordism.id X')
  map := Relabelling.refl f
  left_source _ _ := rfl
  right_source _ _ := rfl
  map_source _ _ := rfl
  map_target _ _ := rfl

/-- The frame on composites of two frames with a common middle side. -/
@[simps left right map]
def comp (F : SquareFrame u v f g) (F' : SquareFrame v w f' g')
    (h : EqOn F.right.target.toFun F'.left.target.toFun X'.toSubmanifold.carrier) :
    SquareFrame u w (f ≫ f') (g ≫ g') where
  left := F.left
  right := F'.right
  map := Relabelling.hcomp F.map F'.map fun a ha => by
    rw [F.map_target ha, h ha, F'.map_source ha]
  left_source := F.left_source
  right_source := F'.right_source
  map_source := F.map_source
  map_target := F'.map_target

end SquareFrame

namespace IsSquareAlong

/-- The identity square is along the frame of identities. -/
theorem id (f : X ⟶ X') : IsSquareAlong (SquareFrame.id f) (BicatSquare.id f) := by
  have hX : ∀ Z : BordismPoints ε, trivialiseId Z (length (𝟙 Z)) (length_nonneg (𝟙 Z)) =
      Iso.refl (𝟙 Z) := fun Z => Iso.ext (TwoCell.eqToHom_eq_ofShapeEq (Eq.refl (𝟙 Z))).symm
  unfold IsSquareAlong
  rw [hX X, hX X']
  erw [BicatSquare.slide_refl]
  exact (TwoCell.Corresponds.refl _).congr
    (fun p hp => (Relabelling.eqOn_hcomp_refl f (MooreBordism.id X') _ hp).symm)
    (fun p hp => (Relabelling.eqOn_hcomp_refl (MooreBordism.id X) f _ hp).symm)

/-- The composite of squares along frames is along the composite frame. -/
theorem comp {F : SquareFrame u v f g} {F' : SquareFrame v w f' g'} {s : BicatSquare u v f g}
    {t : BicatSquare v w f' g'} (hs : IsSquareAlong F s) (ht : IsSquareAlong F' t)
    (h : EqOn F.right.toFun F'.left.toFun
      (cylinderHom X' (length v) (length_nonneg v)).toSubmanifold.carrier)
    (h' : EqOn F.right.target.toFun F'.left.target.toFun X'.toSubmanifold.carrier) :
    IsSquareAlong (F.comp F' h') (BicatSquare.comp s t) := by
  unfold IsSquareAlong at hs ht ⊢
  rw [← BicatSquare.comp_slide (trivialiseId X (length u) (length_nonneg u))
    (trivialiseId X' (length v) (length_nonneg v)) (trivialiseId X'' (length w) (length_nonneg w))]
  have j₁ : EqOn (Relabelling.refl f).target.toFun (Relabelling.refl f').source.toFun
      X'.toSubmanifold.carrier := fun _ _ => rfl
  have jm : EqOn F.map.target.toFun F'.map.source.toFun X'.toSubmanifold.carrier :=
    fun a ha => by rw [F.map_target ha, h' ha, F'.map_source ha]
  have h₁ : TwoCell.Corresponds (F.comp F' h').domain
      ((Relabelling.refl f).hcomp F'.domain fun _ _ => rfl)
      (α_ f f' (cylinderHom X'' (length w) (length_nonneg w))).hom (α_ f f' w).hom :=
    TwoCell.Corresponds.eqToHom _ _ (MooreBordism.comp_assoc _ _ _) (MooreBordism.comp_assoc _ _ _)
      fun p hp => (Relabelling.eqOn_hcomp _ _
        (fun q hq => by exact (Relabelling.eqOn_hcomp_refl f f' j₁ hq).symm)
        (fun _ _ => rfl) hp).trans (Relabelling.eqOn_hcomp_assoc _ _ _ j₁
          (fun _ hu => (F'.right_source hu).symm) hp)
  have h₂ := ht.id_hcomp_left (φ := Relabelling.refl f) (fun _ _ => rfl)
    fun a ha => (F'.left_source ha).symm
  have h₃ : TwoCell.Corresponds
      ((Relabelling.refl f).hcomp F'.codomain fun a ha => (F'.left_source ha).symm)
      (F.domain.hcomp F'.map fun a ha => by
        show F.right.target.toFun a = _
        rw [h' ha, F'.map_source ha])
      (α_ f (cylinderHom X' (length v) (length_nonneg v)) f').inv (α_ f v g').inv :=
    TwoCell.Corresponds.eqToHom _ _ (MooreBordism.comp_assoc _ _ _).symm
      (MooreBordism.comp_assoc _ _ _).symm fun p hp => by
      have hp' := (congrArg (fun M => p ∈ (MooreBordism.toSubmanifold M).carrier)
        (MooreBordism.comp_assoc f (cylinderHom X' (length v) (length_nonneg v)) f')).mpr hp
      exact (Relabelling.eqOn_hcomp_assoc _ _ _ (fun _ hu => by exact (F'.left_source hu).symm)
        (fun _ hu => (F'.map_source hu).symm) hp').symm.trans
        (Relabelling.eqOn_hcomp _ _ (Relabelling.eqOn_hcomp _ _ (fun _ _ => rfl)
          fun q hq => (h hq).symm) (fun _ _ => rfl) hp')
  have h₄ := hs.hcomp_id_right (α := F'.map) (fun a ha => by
    show F.right.target.toFun a = _
    rw [h' ha, F'.map_source ha]) jm
  have h₅ : TwoCell.Corresponds (F.codomain.hcomp F'.map jm) (F.comp F' h').codomain
      (α_ (cylinderHom X (length u) (length_nonneg u)) f f').hom (α_ u g g').hom :=
    TwoCell.Corresponds.eqToHom _ _ (MooreBordism.comp_assoc _ _ _) (MooreBordism.comp_assoc _ _ _)
      fun p hp => Relabelling.eqOn_hcomp_assoc _ _ _ (fun _ hu => (F.map_source hu).symm) jm hp
  exact h₁.comp (h₂.comp (h₃.comp (h₄.comp h₅)))

/-- Squares with the same map are compatible with 2-morphisms between their sides which correspond
to changes of length. -/
theorem isCompatible {F : SquareFrame u v f g} {F' : SquareFrame u' v' f g}
    {s : BicatSquare u v f g} {t : BicatSquare u' v' f g} {p : u ≅ u'} {p' : v ≅ v'}
    (hs : IsSquareAlong F s) (ht : IsSquareAlong F' t)
    (hp : TwoCell.Corresponds F.left F'.left (TwoCell.ofShapeEq rfl) p.hom)
    (hp' : TwoCell.Corresponds F.right F'.right (TwoCell.ofShapeEq rfl) p'.hom)
    (hm : EqOn F.map.toFun F'.map.toFun f.toSubmanifold.carrier)
    (ht' : EqOn F.map.source.toFun F'.left.target.toFun X.toSubmanifold.carrier) :
    BicatSquare.IsCompatible s t p p' := by
  have e₁ := (hp'.id_hcomp_left (φ := Relabelling.refl f)
    (fun _ hu => (F.right_source hu).symm) fun _ hu => (F'.right_source hu).symm).comp ht
  have e₂ := TwoCell.Corresponds.comp hs
      (hp.hcomp_id_right (α := F.map) (fun _ hu => (F.map_source hu).symm)
    fun _ hu => (ht' hu).symm)
  refine TwoCell.Corresponds.eq_right e₁ ?_ (fun _ _ => rfl)
    (Relabelling.eqOn_hcomp _ (fun _ hu => (ht' hu).symm) (fun _ _ => rfl) fun x hx => (hm hx).symm)
  have hsh : ∀ (Z : BordismPoints ε) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b),
      TwoCell.shapeIso (M := cylinderHom Z a ha) (N := cylinderHom Z b hb) rfl ≪≫
        trivialiseId Z b hb = trivialiseId Z a ha := fun Z a b ha hb =>
    Iso.ext (TwoCell.ofShapeEq_trans _ _)
  have e := BicatSquare.slide_isCompatible (trivialiseId X (length u') (length_nonneg u'))
    (trivialiseId X' (length v') (length_nonneg v')) f
    (TwoCell.shapeIso (M := cylinderHom X (length u) (length_nonneg u)) rfl)
    (TwoCell.shapeIso (M := cylinderHom X' (length v) (length_nonneg v)) rfl)
  rw [hsh, hsh] at e
  exact e.symm ▸ e₂

end IsSquareAlong

end Canon.BordismPoints
