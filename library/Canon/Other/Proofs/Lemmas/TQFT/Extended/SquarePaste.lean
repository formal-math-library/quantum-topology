import Canon.Other.Proofs.Lemmas.TQFT.Extended.SquareCalculus
import Canon.Other.Proofs.TQFT.Extended.GraphCell

/-!
# Pasting squares along relabellings

Slides along cylinders correspond along relabellings, and the pasting of squares along frames is
along the pasted frame.
-/

open Set CategoryTheory Bicategory

noncomputable section

namespace Canon

open MooreBordism

universe u

variable {ε : Type u} [InvolutiveNeg ε]

namespace BordismPoints

variable {X X' X'' Y Y' Y'' : BordismPoints ε}

/-- Slides along cylinders correspond along relabellings which are the bijections at the two ends
on the cylinders. -/
theorem corresponds_slide {f : X ⟶ X'} {g : Y ⟶ Y'} (φ : Relabelling f g) {c : X ⟶ X}
    {d : X' ⟶ X'} {c' : Y ⟶ Y} {d' : Y' ⟶ Y'} (γ : Relabelling c c') (δ : Relabelling d d')
    (hc : c.toSubmanifold = (𝟙 X : X ⟶ X).toSubmanifold)
    (hd : d.toSubmanifold = (𝟙 X' : X' ⟶ X').toSubmanifold)
    (hc' : c'.toSubmanifold = (𝟙 Y : Y ⟶ Y).toSubmanifold)
    (hd' : d'.toSubmanifold = (𝟙 Y' : Y' ⟶ Y').toSubmanifold)
    (hγ : EqOn γ.toFun (Prod.map _root_.id φ.source.toFun) c.toSubmanifold.carrier)
    (hδ : EqOn δ.toFun (Prod.map _root_.id φ.target.toFun) d.toSubmanifold.carrier)
    (j : EqOn φ.target.toFun δ.source.toFun X'.toSubmanifold.carrier)
    (j' : EqOn γ.target.toFun φ.source.toFun X.toSubmanifold.carrier) :
    TwoCell.Corresponds (φ.hcomp δ j) (γ.hcomp φ j')
      (BicatSquare.slide (TwoCell.shapeIso hc) (TwoCell.shapeIso hd) f).hom
      (BicatSquare.slide (TwoCell.shapeIso hc') (TwoCell.shapeIso hd') g).hom := by
  let e₀ : Relabelling (MooreBordism.id X) (MooreBordism.id Y) :=
    Relabelling.ofPoints φ.source (0 : ℝ) le_rfl
  let e₁ : Relabelling (MooreBordism.id X') (MooreBordism.id Y') :=
    Relabelling.ofPoints φ.target (0 : ℝ) le_rfl
  have h₁ := (TwoCell.Corresponds.ofShapeEq δ e₁ hd hd' hδ).id_hcomp_left (φ := φ) j
    fun _ _ => rfl
  have h₂ : TwoCell.Corresponds (φ.hcomp e₁ fun _ _ => rfl) φ (ρ_ f).hom (ρ_ g).hom :=
    TwoCell.Corresponds.eqToHom _ _ (MooreBordism.comp_id f) (MooreBordism.comp_id g)
      (Relabelling.eqOn_hcomp_id φ e₁ fun _ _ => rfl)
  have h₃ : TwoCell.Corresponds φ (e₀.hcomp φ fun _ _ => rfl) (λ_ f).inv (λ_ g).inv :=
    TwoCell.Corresponds.eqToHom _ _ (MooreBordism.id_comp f).symm (MooreBordism.id_comp g).symm
      fun q hq => (Relabelling.eqOn_id_hcomp e₀ φ (fun _ _ => rfl)
        ((congrArg (fun M => q ∈ (MooreBordism.toSubmanifold M).carrier)
          (MooreBordism.id_comp f)).mpr hq)).symm
  have h₄ := (TwoCell.Corresponds.ofShapeEq e₀ γ hc.symm hc'.symm
    fun q hq => (hγ (hc.symm ▸ hq)).symm).hcomp_id_right (α := φ) (fun _ _ => rfl) j'
  have key := h₁.comp ((h₂.comp h₃).comp h₄)
  simpa [BicatSquare.slide, BicatSquare.id, whiskerLeftIso, whiskerRightIso] using! key

/-- Two cylinders in a row are a cylinder. -/
theorem cylinder_eq_comp (X : BordismPoints ε) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    cylinderHom X (a + b) (add_nonneg ha hb) = cylinderHom X a ha ≫ cylinderHom X b hb :=
  MooreBordism.ext rfl (MooreBordism.idOfLength_comp_toSubmanifold X ha hb).symm

/-- The trivialisation of two cylinders in a row joins those of each. -/
theorem joinTriv_trivialiseId (X : BordismPoints ε) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    BicatSquare.joinTriv (trivialiseId X a ha) (trivialiseId X b hb) =
      TwoCell.shapeIso (MooreBordism.idOfLength_comp_toSubmanifold X ha hb) := by
  refine Iso.ext ?_
  have e₁ : (trivialiseId X a ha).hom ▷ cylinderHom X b hb =
      TwoCell.ofShapeEq (M := cylinderHom X a ha ≫ cylinderHom X b hb)
        (N := 𝟙 X ≫ cylinderHom X b hb) ((idOfLength_comp_toSubmanifold X ha hb).trans
          (idOfLength_comp_toSubmanifold X le_rfl hb).symm) := by
    exact (congrArg (TwoCell.hcomp _)
      (TwoCell.eqToHom_eq_ofShapeEq (M := cylinderHom X b hb)
        (Eq.refl (cylinderHom X b hb)))).trans
      (TwoCell.hcomp_ofShapeEq_idOfLength X ha le_rfl hb hb)
  simp only [BicatSquare.joinTriv, Iso.trans_hom, whiskerRightIso_hom, e₁,
    Strict.leftUnitor_eqToIso, eqToIso.hom]
  rw [TwoCell.eqToHom_eq_ofShapeEq]
  exact (congrArg _ (TwoCell.ofShapeEq_trans _ _)).trans (TwoCell.ofShapeEq_trans _ _)

variable {u : X ⟶ Y} {u' : Y ⟶ Y''} {v : X' ⟶ Y'} {v' : Y' ⟶ X''} {f : X ⟶ X'} {g : Y ⟶ Y'}
  {h : Y'' ⟶ X''}

/-- The pasting of two frames along their common side. -/
@[simps left right map]
def SquareFrame.paste (F : SquareFrame u v f g) (F' : SquareFrame u' v' g h) :
    SquareFrame (u ≫ u') (v ≫ v') f h where
  left := (Relabelling.ofEq (cylinder_eq_comp X (length_nonneg u) (length_nonneg u'))).trans
    (Relabelling.hcomp F.left ((Relabelling.ofPoints F.left.target (length u')
      (length_nonneg u')).trans F'.left)
      fun _ ha => (F'.left_source (F.left.target.isSignedMap_toFun.1 ha)).symm)
  right := (Relabelling.ofEq (cylinder_eq_comp X' (length_nonneg v) (length_nonneg v'))).trans
    (Relabelling.hcomp F.right ((Relabelling.ofPoints F.right.target (length v')
      (length_nonneg v')).trans F'.right)
      fun _ ha => (F'.right_source (F.right.target.isSignedMap_toFun.1 ha)).symm)
  map := F.map.trans F'.map
  left_source _ ha := F.left_source ha
  right_source _ ha := F.right_source ha
  map_source a ha := by
    show F'.map.source.toFun (F.map.source.toFun a) = F'.left.target.toFun (F.left.target.toFun a)
    rw [F.map_source ha, F'.map_source (F.left.target.isSignedMap_toFun.1 ha)]
  map_target a ha := by
    show F'.map.target.toFun (F.map.target.toFun a) =
      F'.right.target.toFun (F.right.target.toFun a)
    rw [F.map_target ha, F'.map_target (F.right.target.isSignedMap_toFun.1 ha)]

/-- The pasting of squares along frames is along the pasted frame. -/
theorem IsSquareAlong.paste {F : SquareFrame u v f g} {F' : SquareFrame u' v' g h}
    {s : BicatSquare u v f g} {t : BicatSquare u' v' g h} (hs : IsSquareAlong F s)
    (ht : IsSquareAlong F' t) : IsSquareAlong (F.paste F') (BicatSquare.paste s t) := by
  unfold IsSquareAlong at hs ht ⊢
  set p := trivialiseId X (length u) (length_nonneg u)
  set q := trivialiseId X' (length v) (length_nonneg v)
  set L := (Relabelling.ofPoints F.left.target (length u') (length_nonneg u')).trans F'.left
  set R := (Relabelling.ofPoints F.right.target (length v') (length_nonneg v')).trans F'.right
  have jL : EqOn F.left.target.toFun L.source.toFun X.toSubmanifold.carrier := fun _ ha =>
    (F'.left_source (F.left.target.isSignedMap_toFun.1 ha)).symm
  have jR : EqOn F.right.target.toFun R.source.toFun X'.toSubmanifold.carrier := fun _ ha =>
    (F'.right_source (F.right.target.isSignedMap_toFun.1 ha)).symm
  have jm : EqOn L.target.toFun (F.map.trans F'.map).source.toFun X.toSubmanifold.carrier :=
    fun a ha => by
    show F'.left.target.toFun (F.left.target.toFun a) = F'.map.source.toFun (F.map.source.toFun a)
    rw [F.map_source ha, F'.map_source (F.left.target.isSignedMap_toFun.1 ha)]
  have jR' : EqOn F.map.target.toFun R.source.toFun X'.toSubmanifold.carrier := fun a ha => by
    rw [F.map_target ha]; exact jR ha
  -- the second square, moved to `f`
  have ha : EqOn F.map.target.toFun F.right.target.toFun X'.toSubmanifold.carrier := F.map_target
  have hb : EqOn F.left.target.toFun F.map.source.toFun X.toSubmanifold.carrier := fun _ hx =>
    (F.map_source hx).symm
  have t₀ := (corresponds_slide F.map
    (Relabelling.ofPoints F.left.target (length u') (length_nonneg u'))
    (Relabelling.ofPoints F.right.target (length v') (length_nonneg v')) rfl rfl rfl rfl
    (fun x hx => Prod.ext rfl (hb hx.2)) (fun x hx => Prod.ext rfl (ha hx.2).symm) ha hb).trans ht
  have t₁ : TwoCell.Corresponds (F.map.hcomp R jR') (L.hcomp (F.map.trans F'.map) jm)
      (BicatSquare.slide (trivialiseId X (length u') (length_nonneg u'))
        (trivialiseId X' (length v') (length_nonneg v')) f).hom t.hom :=
    t₀.congr ((Relabelling.eqOn_hcomp_trans F.map (Relabelling.refl g)
        (Relabelling.ofPoints F.right.target (length v') (length_nonneg v')) F'.right ha
        (fun _ hx => (F'.right_source hx).symm) jR').trans
      (Relabelling.eqOn_hcomp _ _ (fun _ _ => rfl) fun _ _ => rfl))
      (Relabelling.eqOn_hcomp_trans _ F'.left F.map F'.map hb
        (fun _ hx => (F'.map_source hx).symm) jm)
  -- the five steps
  have g₁ : TwoCell.Corresponds
      ((Relabelling.refl f).hcomp (F.right.hcomp R jR) fun _ hx => (F.right_source hx).symm)
      (F.domain.hcomp R jR) (α_ f _ _).inv (α_ f v v').inv :=
    TwoCell.Corresponds.eqToHom _ _ (MooreBordism.comp_assoc _ _ _).symm
      (MooreBordism.comp_assoc _ _ _).symm fun x hx =>
      (Relabelling.eqOn_hcomp_assoc _ _ _ (fun _ hy => by exact (F.right_source hy).symm) jR
        ((congrArg (fun M => x ∈ (MooreBordism.toSubmanifold M).carrier)
          (MooreBordism.comp_assoc f (cylinderHom X' (length v) (length_nonneg v))
            (cylinderHom X' (length v') (length_nonneg v')))).mpr hx)).symm
  have g₂ := hs.hcomp_id_right (α := R) jR jR'
  have g₃ : TwoCell.Corresponds (F.codomain.hcomp R jR') (F.left.hcomp (F.map.hcomp R jR') hb)
      (α_ _ f _).hom (α_ u g v').hom :=
    TwoCell.Corresponds.eqToHom _ _ (MooreBordism.comp_assoc _ _ _) (MooreBordism.comp_assoc _ _ _)
      fun x hx => Relabelling.eqOn_hcomp_assoc _ _ _ hb jR' hx
  have g₄ := t₁.id_hcomp_left (φ := F.left) hb jL
  have g₅ : TwoCell.Corresponds (F.left.hcomp (L.hcomp (F.map.trans F'.map) jm) jL)
      ((F.left.hcomp L jL).hcomp (F.map.trans F'.map) jm)
      (α_ (cylinderHom X (length u) (length_nonneg u))
        (cylinderHom X (length u') (length_nonneg u')) f).inv (α_ u u' h).inv :=
    TwoCell.Corresponds.eqToHom _ _ (MooreBordism.comp_assoc _ _ _).symm
      (MooreBordism.comp_assoc _ _ _).symm fun x hx =>
      (Relabelling.eqOn_hcomp_assoc _ _ _ jL jm
        ((congrArg (fun M => x ∈ (MooreBordism.toSubmanifold M).carrier)
          (MooreBordism.comp_assoc (cylinderHom X (length u) (length_nonneg u))
            (cylinderHom X (length u') (length_nonneg u')) f)).mpr hx)).symm
  have key := g₁.comp (g₂.comp (g₃.comp (g₄.comp g₅)))
  -- back to one cylinder on either side
  have e := BicatSquare.paste_slide p q (trivialiseId X (length u') (length_nonneg u'))
    (trivialiseId X' (length v') (length_nonneg v')) f
  rw [joinTriv_trivialiseId, joinTriv_trivialiseId] at e
  have key' : TwoCell.Corresponds
      ((Relabelling.refl f).hcomp (F.right.hcomp R jR) fun _ hx => (F.right_source hx).symm)
      ((F.left.hcomp L jL).hcomp (F.map.trans F'.map) jm)
      (BicatSquare.slide (TwoCell.shapeIso (idOfLength_comp_toSubmanifold X _ _))
        (TwoCell.shapeIso (idOfLength_comp_toSubmanifold X' _ _)) f).hom
      (BicatSquare.paste s t).hom := by
    rw [← congrArg Iso.hom e]
    exact key
  have t₂ := corresponds_slide (Relabelling.refl f)
    (Relabelling.ofEq (cylinder_eq_comp X (length_nonneg u) (length_nonneg u')))
    (Relabelling.ofEq (cylinder_eq_comp X' (length_nonneg v) (length_nonneg v'))) rfl rfl
    (idOfLength_comp_toSubmanifold X _ _) (idOfLength_comp_toSubmanifold X' _ _)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  exact (t₂.trans key').congr
    ((Relabelling.eqOn_hcomp_trans (Relabelling.refl f) (Relabelling.refl f)
      (Relabelling.ofEq (cylinder_eq_comp X' (length_nonneg v) (length_nonneg v')))
      (F.right.hcomp R jR) _ _ fun _ hx => ((F.paste F').right_source hx).symm).trans
      (Relabelling.eqOn_hcomp _ _ (fun _ _ => rfl) fun _ _ => rfl))
    ((Relabelling.eqOn_hcomp_trans
      (Relabelling.ofEq (cylinder_eq_comp X (length_nonneg u) (length_nonneg u')))
      (F.left.hcomp L jL) (Relabelling.refl f) (F.map.trans F'.map) _ _
      fun _ hx => ((F.paste F').map_source hx).symm).trans
      (Relabelling.eqOn_hcomp _ _ (fun _ _ => rfl) fun _ _ => rfl))

end BordismPoints

end Canon
