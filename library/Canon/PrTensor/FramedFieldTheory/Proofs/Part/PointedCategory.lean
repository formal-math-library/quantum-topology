/-
The category of pointed objects of a marked space.
-/
import Canon.Lemmas.CobordismLow.DimensionTwo.InvertibleMorphism
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.Pointing
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.Chain

/-!
# Pointed objects

The objects pointed from a fixed object of the homotopy bicategory of a marked space, with the
1-morphisms with pointings, up to invertible cells carrying one pointing to the other, form a
category. Maps of marked spaces give functors. A morphism is invertible exactly when its
1-morphism and its pointing are.

## Main definitions and results

* `BraidedDualizability.FFT.PointedObj`: the category, with `PointedObj.homMk`.
* `BraidedDualizability.FFT.mapPointed`: the functor of a map of marked spaces, strictly
  functorial (`mapPointed_id`, `mapPointed_comp`).
* `BraidedDualizability.FFT.PointedObj.isIso_homMk_iff`: the invertible morphisms.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace BraidedDualizability.FFT

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b c d : MarkedBicat h}

/-- Horizontal composites of invertible cells are invertible. -/
theorem isIso_horCell {f f' : MarkedArr h a b} {g g' : MarkedArr h b c} (φ : f.point ⟶ f'.point)
    (ψ : g.point ⟶ g'.point) [IsIso φ] [IsIso ψ] : IsIso (horCell φ ψ) :=
  ⟨horCell (inv φ) (inv ψ), by rw [horCell_comp, IsIso.hom_inv_id, IsIso.hom_inv_id, horCell_id],
    by rw [horCell_comp, IsIso.inv_hom_id, IsIso.inv_hom_id, horCell_id]⟩

/-- An object with a point out of `a`. -/
structure PointedObj (a : MarkedBicat h) where
  /-- The object. -/
  obj : MarkedBicat h
  /-- The point. -/
  point : MarkedArr h a obj

namespace PointedObj

variable {P Q R T : PointedObj a}

/-- A 1-morphism with a pointing. -/
abbrev PreHom (P Q : PointedObj a) : Type u :=
  Σ f : MarkedArr h P.obj Q.obj, Pointing P.point Q.point f

/-- An invertible cell carries one pointing to the other. -/
def Rel (x y : PreHom P Q) : Prop :=
  ∃ φ : x.1.point ≅ y.1.point, moveTo x.2 φ.hom = y.2

/-- 1-morphisms with pointings up to invertible cells. -/
instance setoid (P Q : PointedObj a) : Setoid (PreHom P Q) where
  r := Rel
  iseqv :=
    { refl := fun x => ⟨Iso.refl _, moveTo_id x.2⟩
      symm := fun {x y} ⟨φ, e⟩ => ⟨φ.symm, by
        rw [← e, moveTo_moveTo, Iso.symm_hom, φ.hom_inv_id, moveTo_id]⟩
      trans := fun {x y z} ⟨φ, e⟩ ⟨ψ, e'⟩ => ⟨φ ≪≫ ψ, by
        rw [← e', ← e, moveTo_moveTo, Iso.trans_hom]⟩ }

/-- The morphisms. -/
abbrev Hom (P Q : PointedObj a) : Type u :=
  Quotient (setoid P Q)

/-- The composite of two 1-morphisms with pointings. -/
abbrev compPre (x : PreHom P Q) (y : PreHom Q R) : PreHom P R :=
  ⟨compArr x.1 y.1, compPointing x.2 y.2⟩

/-- Composites of related 1-morphisms with pointings are related. -/
theorem rel_compPre {x x' : PreHom P Q} {y y' : PreHom Q R} (hx : Rel x x') (hy : Rel y y') :
    Rel (compPre x y) (compPre x' y') := by
  obtain ⟨φ, e⟩ := hx
  obtain ⟨ψ, e'⟩ := hy
  have := isIso_horCell φ.hom ψ.hom
  refine ⟨asIso (horCell φ.hom ψ.hom), ?_⟩
  show moveTo (compPointing x.2 y.2) (horCell φ.hom ψ.hom) = compPointing x'.2 y'.2
  rw [← e, ← e', compPointing_moveTo_left, compPointing_moveTo_right, moveTo_moveTo, horCell_comp,
    Category.id_comp, Category.comp_id]

instance category : Category.{u} (PointedObj a) where
  Hom := Hom
  id P := Quotient.mk _ ⟨idArr P.obj, idPointing P.point⟩
  comp := Quotient.lift₂ (fun x y => Quotient.mk _ (compPre x y))
    fun _ _ _ _ hx hy => Quotient.sound (rel_compPre hx hy)
  id_comp f := Quotient.inductionOn f fun x =>
    Quotient.sound ⟨leftUnitorIso x.1, compPointing_id_left x.2⟩
  comp_id f := Quotient.inductionOn f fun x =>
    Quotient.sound ⟨rightUnitorIso x.1, compPointing_id_right x.2⟩
  assoc f g k := Quotient.inductionOn₃ f g k fun x y z =>
    Quotient.sound ⟨assocIso x.1 y.1 z.1, compPointing_assoc x.2 y.2 z.2⟩

/-- The morphism of a 1-morphism with a pointing. -/
def homMk (f : MarkedArr h P.obj Q.obj) (π : Pointing P.point Q.point f) : P ⟶ Q :=
  Quotient.mk _ ⟨f, π⟩

theorem homMk_surjective (φ : P ⟶ Q) : ∃ f π, homMk (P := P) (Q := Q) f π = φ :=
  Quotient.inductionOn φ fun x => ⟨x.1, x.2, rfl⟩

/-- Equal morphisms differ by an invertible cell carrying one pointing to the other. -/
theorem homMk_eq_homMk_iff {f g : MarkedArr h P.obj Q.obj} {π : Pointing P.point Q.point f}
    {π' : Pointing P.point Q.point g} :
    homMk f π = homMk g π' ↔ ∃ φ : f.point ≅ g.point, moveTo π φ.hom = π' :=
  Quotient.eq (r := setoid P Q)

theorem homMk_comp (f : MarkedArr h P.obj Q.obj) (π : Pointing P.point Q.point f)
    (g : MarkedArr h Q.obj R.obj) (π' : Pointing Q.point R.point g) :
    homMk f π ≫ homMk g π' = homMk (compArr f g) (compPointing π π') :=
  rfl

theorem id_eq (P : PointedObj a) : 𝟙 P = homMk (idArr P.obj) (idPointing P.point) :=
  rfl

/-- An invertible 1-morphism with an invertible pointing has a right inverse of the same kind. -/
theorem exists_homMk_comp_eq_id {f : MarkedArr h P.obj Q.obj} {π : Pointing P.point Q.point f}
    (hf : IsInvertible (a := P.obj) (b := Q.obj) f) [IsIso π] :
    ∃ (g : MarkedArr h Q.obj P.obj) (π' : Pointing Q.point P.point g),
      IsInvertible (a := Q.obj) (b := P.obj) g ∧ IsIso π' ∧ homMk f π ≫ homMk g π' = 𝟙 P := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := hf
  let θ : (compArr f g).point ≅ (idArr P.obj).point := ⟨η.inv, η.hom, η.inv_hom_id, η.hom_inv_id⟩
  have := isIso_horCell π (𝟙 g.point)
  have : IsIso θ.hom := θ.isIso_hom
  have := isIso_horCell (𝟙 P.point.point) θ.hom
  have hid : IsIso (idPointing P.point) := by
    unfold idPointing
    infer_instance
  let t := horCell π (𝟙 g.point) ≫ (assocIso P.point f g).hom ≫ horCell (𝟙 P.point.point) θ.hom
  refine ⟨g, idPointing P.point ≫ inv t, ⟨f, ⟨ε.symm⟩, ⟨η.symm⟩⟩, inferInstance, ?_⟩
  rw [homMk_comp, id_eq, homMk_eq_homMk_iff]
  exact ⟨θ, by simp [moveTo, compPointing, t]⟩

/-- A morphism is invertible exactly when its 1-morphism and its pointing are. -/
theorem isIso_homMk_iff {f : MarkedArr h P.obj Q.obj} {π : Pointing P.point Q.point f} :
    IsIso (homMk f π) ↔ IsInvertible (a := P.obj) (b := Q.obj) f ∧ IsIso π := by
  constructor
  · rintro ⟨φ, e₁, e₂⟩
    obtain ⟨g, π', rfl⟩ := homMk_surjective φ
    rw [homMk_comp, id_eq, homMk_eq_homMk_iff] at e₁ e₂
    obtain ⟨θ, h₁⟩ := e₁
    obtain ⟨θ', h₂⟩ := e₂
    have key : ∀ {P Q : PointedObj a} {f : MarkedArr h P.obj Q.obj}
        {g : MarkedArr h Q.obj P.obj} {π : Pointing P.point Q.point f}
        {π' : Pointing Q.point P.point g} (θ : (compArr f g).point ≅ (idArr P.obj).point),
        moveTo (compPointing π π') θ.hom = idPointing P.point →
          IsIso (π' ≫ horCell π (𝟙 g.point)) := by
      intro P Q f g π π' θ h'
      have := isIso_horCell (𝟙 P.point.point) θ.hom
      have e : (π' ≫ horCell π (𝟙 g.point)) ≫ (assocIso P.point f g).hom ≫
          horCell (𝟙 P.point.point) θ.hom = idPointing P.point := by
        rw [← h']
        simp [moveTo, compPointing]
      have : IsIso (idPointing P.point) := by
        unfold idPointing
        infer_instance
      rw [← e] at this
      exact IsIso.of_isIso_comp_right _ ((assocIso P.point f g).hom ≫
        horCell (𝟙 P.point.point) θ.hom)
    have h₁' := key θ h₁
    have h₂' := key θ' h₂
    have : IsSplitMono π' := IsSplitMono.mk' ⟨horCell π (𝟙 g.point) ≫
      inv (π' ≫ horCell π (𝟙 g.point)), by rw [← Category.assoc, IsIso.hom_inv_id]⟩
    have : IsSplitMono (horCell π' (𝟙 f.point)) :=
      IsSplitMono.mk' ⟨horCell (retraction π') (𝟙 f.point),
        by rw [horCell_comp, IsSplitMono.id, Category.comp_id, horCell_id]⟩
    have : IsSplitEpi (horCell π' (𝟙 f.point)) := IsSplitEpi.mk'
      ⟨inv (π ≫ horCell π' (𝟙 f.point)) ≫ π, by rw [Category.assoc, IsIso.inv_hom_id]⟩
    have : IsIso (horCell π' (𝟙 f.point)) := isIso_of_epi_of_isSplitMono _
    exact ⟨⟨g, ⟨(isoOfCell θ).symm⟩, ⟨isoOfCell θ'⟩⟩,
      IsIso.of_isIso_comp_right π (horCell π' (𝟙 f.point))⟩
  · rintro ⟨hf, hπ⟩
    obtain ⟨g, π', hg, hπ', e⟩ := exists_homMk_comp_eq_id (π := π) hf
    obtain ⟨g', π'', -, -, e'⟩ := exists_homMk_comp_eq_id (π := π') hg
    have e'' : homMk f π = homMk g' π'' := by
      rw [← Category.comp_id (homMk f π), ← e', ← Category.assoc, e, Category.id_comp]
    exact ⟨homMk g π', e, by rw [e'', e']⟩

end PointedObj

section Map

variable {W' W'' : SimplicialObject (SimplicialObject SSet.{u})} {S' S'' : Type u}
  {σ' : W' _⦋0⦌ ⟶ discreteSpace S'} {h' : IsMarked σ'} {σ'' : W'' _⦋0⦌ ⟶ discreteSpace S''}
  {h'' : IsMarked σ''} {a' : MarkedBicat h'} {a'' : MarkedBicat h''}

/-- The image of a pointed object. -/
abbrev mapPointedObj (F : MarkMap h h') (ha : F.obj a = a') (P : PointedObj a) : PointedObj a' where
  obj := F.obj P.obj
  point :=
    { edge := (F.arr P.point).edge
      start_eq := (F.arr P.point).start_eq.trans (congrArg MarkedBicat.mark ha)
      end_eq := (F.arr P.point).end_eq }

/-- The image of a morphism of pointed objects. -/
def mapPointedHom (F : MarkMap h h') (ha : F.obj a = a') {P Q : PointedObj a} :
    (P ⟶ Q) → (mapPointedObj F ha P ⟶ mapPointedObj F ha Q) :=
  Quotient.lift (fun x => PointedObj.homMk (F.arr x.1) (mapPointing F x.2))
    fun x y ⟨φ, e⟩ => by
      subst ha
      have : IsIso (F.cell φ.hom) :=
        h.isPinned.isIso_mapCell h'.isPinned F.space _
      exact PointedObj.homMk_eq_homMk_iff.2 ⟨asIso (F.cell φ.hom),
        (mapPointing_moveTo F x.2 φ.hom).symm.trans (congrArg (mapPointing F) e)⟩

/-- The functor of a map of marked spaces on pointed objects. -/
def mapPointed (F : MarkMap h h') (ha : F.obj a = a') : PointedObj a ⥤ PointedObj a' where
  obj := mapPointedObj F ha
  map := mapPointedHom F ha
  map_id P := by
    subst ha
    refine PointedObj.homMk_eq_homMk_iff.2 ⟨asIso (F.idCell P.obj), ?_⟩
    rw [mapPointing_idPointing, moveTo_moveTo, asIso_hom]
    exact (congrArg (moveTo _) (IsIso.inv_hom_id _)).trans (moveTo_id _)
  map_comp {P Q R} f g := Quotient.inductionOn₂ f g fun x y => by
    subst ha
    exact PointedObj.homMk_eq_homMk_iff.2 ⟨asIso (F.compCell x.1 y.1),
      mapPointing_compPointing F x.2 y.2⟩

variable (F : MarkMap h h') (G : MarkMap h' h'')

/-- The functor of the identity is the identity. -/
theorem mapPointed_id (ha : (markMapId h).obj a = a) : mapPointed (markMapId h) ha = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun P => rfl) fun P Q f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact Quotient.inductionOn f fun x =>
    congrArg (PointedObj.homMk x.1) (mapPointing_markMapId x.2)

/-- The functor of a composite is the composite of the functors. -/
theorem mapPointed_comp (ha : F.obj a = a') (hb : G.obj a' = a'')
    (hc : (markMapComp F G).obj a = a'') :
    mapPointed (markMapComp F G) hc = mapPointed F ha ⋙ mapPointed G hb := by
  subst ha hb
  refine CategoryTheory.Functor.ext (fun P => rfl) fun P Q f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact Quotient.inductionOn f fun x =>
    congrArg (PointedObj.homMk _) (mapPointing_markMapComp F G x.2)

end Map

end BraidedDualizability.FFT
