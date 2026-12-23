/-
Adjoints of good 2-morphisms over the braided fusion categories.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.Corrector
import Canon.Lemmas.PrTensor.RigidBrTensClosure
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Pointed.Laws
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.TwoUnits
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.GoodPairSpans
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.PointedValues

/-!
# Adjoints of good 2-morphisms over `BrFus`

Let an arrow between arrows be given in frames by a label of `BrFus`. The label has both adjoints
among labels of `BrFus`, with units and counits whose cells have adjoints. So their classes form
good pairs, and composing along the frames gives good pairs between the arrows, the other members
of which are good.

* `BraidedDualizability.FFT.isGoodPair_twoClass_of_adjunction`: adjunctions of labels.
* `BraidedDualizability.FFT.isGoodPair_of_frames`: good pairs between equivalences.
* `BraidedDualizability.FFT.exists_isGood_adjoints_of_isBrFus`: adjoints of good 2-morphisms.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorems 5.16 and 5.21.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace PrTensor
open scoped CategoryTheory.Prod

namespace BraidedDualizability.FFT

open Reading LevelOne RigidField FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A}

/-- An arrow of classes of arrows of a 3-fold space with an adjointable lift of its cell. -/
abbrev HasMarkedLift {H : NUpleSimplicialSpace.{v} 3} (hH : IsCompleteNFoldSegal H) {x y : H.Obj}
    {a b : (H.homSpace x y).Obj} (φ : hoCat.mk a ⟶ hoCat.mk b) : Prop :=
  HasAdjointCellLift (underlyingCell ((markedHom (n := 1) hH x y).map φ))

/-- The class of an arrow with adjoint cells has an adjointable lift of its cell. -/
theorem hasMarkedLift_homMk {H : NUpleSimplicialSpace.{v} 3} (hH : IsCompleteNFoldSegal H)
    {x y : H.Obj} {a b : (H.homSpace x y).Obj} {φ : hoCat.mk a ⟶ hoCat.mk b}
    (u : ((H.homSpace x y).homSpace a b).Obj) (e : hoCat.homMk u = φ)
    (h : HasAdjointCells ((H.homSpace x y).cells 1) (cellOfArrowTwo u)) : HasMarkedLift hH φ := by
  subst e
  exact (hasAdjointCellLift_markedHom_iff hH u).2 h

/-- The cell of a class of 3-morphisms with adjoint cells has an adjointable lift. -/
theorem hasAdjointCellLift_threeClass {X Y : (⊤ : SubBrTens k).Obj}
    {C D : (⊤ : SubBrTens k).One X Y} {M N : (⊤ : SubBrTens k).Two C D}
    {χ : hoCat.mk (P.two M) ⟶ hoCat.mk (P.two N)}
    (h : ∀ F, threeClass P F = χ → HasAdjointCells _ (threeCell P F)) :
    HasMarkedLift (isComplete_oneHom P X Y) χ :=
  (exists_threeClass_eq P χ).elim fun F hF =>
    hasMarkedLift_homMk (H := (A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y))
      (isComplete_oneHom P X Y) (P.three F) hF (h F hF)

/-- An adjunction of labels whose unit and counit have adjoint cells gives a good pair of the
classes of the labels. -/
theorem isGoodPair_twoClass_of_adjunction {X Y : (⊤ : SubBrTens k).Obj}
    {i j : (twoLabels P X Y).Bicat (twoComparison P X Y)} {f : i ⟶ j} {g : j ⟶ i} (adj : f ⊣ g)
    (hη : HasAdjointLabels adj.unit) (hε : HasAdjointLabels adj.counit) :
    IsGoodPair (isComplete_oneHom P X Y) (twoClass P (twoOf P (twoComparison P X Y) f))
      (twoClass P (twoOf P (twoComparison P X Y) g)) := by
  let D := (twoLabels P X Y).transportData (twoComparison P X Y)
  let L := twoLabels P X Y
  let K := twoComparison P X Y
  have hη' := hasAdjointCellLift_threeClass (P := P) (χ := L.cellHom K adj.unit)
    fun F e => hη F (L.cellHom_injective K e)
  have hε' := hasAdjointCellLift_threeClass (P := P) (χ := L.cellHom K adj.counit)
    fun F e => hε F (L.cellHom_injective K e)
  exact isGoodPair_of_iso (D.mapAdjunction adj) (Iso.refl _) (Iso.refl _)
    ((hasAdjointCellLift_conj_iff (isComplete_oneHom P X Y) (D.mapId i).symm
      ((D.map i i).map adj.unit) (D.mapComp f g)).2 hη')
    ((hasAdjointCellLift_conj_iff (isComplete_oneHom P X Y) (D.mapComp g f).symm
      ((D.map j j).map adj.counit) (D.mapId j)).2 hε')

section Frames

variable {V : NUpleSimplicialSpace.{v} 4} {hV : IsCompleteNFoldSegal V} {B : Type u'}
  [Bicategory.{w, w'} B] (C : Comparison (n := 2) hV B) [∀ x y, (C.hom x y).EssSurj]

/-- Classes that are conjugates of a good pair whiskered by equivalences are a good pair. -/
theorem isGoodPair_of_frames {x y x' y' : V.Obj} {g₁ g₂ : (V.homSpace x y).Obj}
    {g₁' g₂' : (V.homSpace x' y').Obj} (u : Bicategory.Equivalence (C.obj x') (C.obj x))
    (v : Bicategory.Equivalence (C.obj y') (C.obj y))
    (e₁ : (C.hom x y).obj (hoCat.mk g₁) ≅ u.inv ≫ (C.hom x' y').obj (hoCat.mk g₁') ≫ v.hom)
    (e₂ : (C.hom x y).obj (hoCat.mk g₂) ≅ u.inv ≫ (C.hom x' y').obj (hoCat.mk g₂') ≫ v.hom)
    {φ : hoCat.mk g₁ ⟶ hoCat.mk g₂} {ψ : hoCat.mk g₂ ⟶ hoCat.mk g₁}
    {φ' : hoCat.mk g₁' ⟶ hoCat.mk g₂'} {ψ' : hoCat.mk g₂' ⟶ hoCat.mk g₁'}
    (hφ : (C.hom x y).map φ = e₁.hom ≫ u.inv ◁ ((C.hom x' y').map φ' ▷ v.hom) ≫ e₂.inv)
    (hψ : (C.hom x y).map ψ = e₂.hom ≫ u.inv ◁ ((C.hom x' y').map ψ' ▷ v.hom) ≫ e₁.inv)
    (h : IsGoodPair (isCompleteNFoldSegal_homSpace hV x' y') φ' ψ') :
    IsGoodPair (isCompleteNFoldSegal_homSpace hV x y) φ ψ := by
  obtain ⟨-, a, _, ⟨ia⟩⟩ := exists_isIso_arrow C u
  obtain ⟨⟨b, _, ⟨ib⟩⟩, -⟩ := exists_isIso_arrow C v
  have := C.full
  have := C.faithful
  let K := compFunctor hV x x' y
  let K' := compFunctor hV x' y' y
  obtain ⟨c₁, hc₁⟩ := hoCat.mk_bijective.2 (K'.obj (hoCat.mk g₁', hoCat.mk b))
  obtain ⟨c₂, hc₂⟩ := hoCat.mk_bijective.2 (K'.obj (hoCat.mk g₂', hoCat.mk b))
  let j₁ := eqToIso hc₁
  let j₂ := eqToIso hc₂
  let f : ∀ {g : (V.homSpace x y).Obj} {g' : (V.homSpace x' y').Obj} {c : (V.homSpace x' y).Obj}
      (_ : (C.hom x y).obj (hoCat.mk g) ≅ u.inv ≫ (C.hom x' y').obj (hoCat.mk g') ≫ v.hom)
      (_ : (hoCat.mk c : hoCat (V.homSpace x' y)) ≅ K'.obj (hoCat.mk g', hoCat.mk b)),
      (C.hom x y).obj (hoCat.mk g) ≅ (C.hom x y).obj (K.obj (hoCat.mk a, hoCat.mk c)) :=
    fun e j => e ≪≫ whiskerRightIso ia.symm _ ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ ib.symm ≪≫ (C.compIso _ _).symm ≪≫
        (C.hom x' y).mapIso j.symm) ≪≫ (C.compIso _ _).symm
  let k₁ := (C.hom x y).preimageIso (f e₁ j₁)
  let k₂ := (C.hom x y).preimageIso (f e₂ j₂)
  have step : ∀ {g g'' : (V.homSpace x y).Obj} {p p'' : (V.homSpace x' y').Obj}
      {c c'' : (V.homSpace x' y).Obj}
      (e : (C.hom x y).obj (hoCat.mk g) ≅ u.inv ≫ (C.hom x' y').obj (hoCat.mk p) ≫ v.hom)
      (e'' : (C.hom x y).obj (hoCat.mk g'') ≅ u.inv ≫ (C.hom x' y').obj (hoCat.mk p'') ≫ v.hom)
      (j : (hoCat.mk c : hoCat (V.homSpace x' y)) ≅ K'.obj (hoCat.mk p, hoCat.mk b))
      (j'' : (hoCat.mk c'' : hoCat (V.homSpace x' y)) ≅ K'.obj (hoCat.mk p'', hoCat.mk b))
      (χ : hoCat.mk g ⟶ hoCat.mk g'') (χ' : hoCat.mk p ⟶ hoCat.mk p''),
      (C.hom x y).map χ = e.hom ≫ u.inv ◁ ((C.hom x' y').map χ' ▷ v.hom) ≫ e''.inv →
      χ = ((C.hom x y).preimageIso (f e j)).hom ≫ K.map (Prod.mkHom (𝟙 (hoCat.mk a))
          (j.hom ≫ K'.map (Prod.mkHom χ' (𝟙 (hoCat.mk b))) ≫ j''.inv)) ≫
        ((C.hom x y).preimageIso (f e'' j'')).inv := by
    intro g g'' p p'' c c'' e e'' j j'' χ χ' hχ
    apply (C.hom x y).map_injective
    have n₁ := C.compIso_natural (𝟙 (hoCat.mk a))
      (j.hom ≫ K'.map (Prod.mkHom χ' (𝟙 (hoCat.mk b))) ≫ j''.inv)
    have n₂ := C.compIso_natural χ' (𝟙 (hoCat.mk b))
    rw [← Iso.eq_comp_inv] at n₁ n₂
    simp only [Functor.map_comp, Functor.preimageIso_hom, Functor.preimageIso_inv,
      Functor.map_preimage]
    rw [hχ, whiskerLeft_whiskerRight_conj ia ((C.hom x' y').map χ') ib, n₁]
    simp only [Functor.map_comp]
    rw [n₂]
    simp [f]
  have hH : ∀ {p q : V.Obj} (c : (V.homSpace p q).Obj),
      IsGoodPair (isCompleteNFoldSegal_homSpace hV p q) (𝟙 (hoCat.mk c)) (𝟙 (hoCat.mk c)) :=
    fun c => isGoodPair_congr rfl IsIso.inv_id.symm (isGoodPair_of_isIso _ (𝟙 (hoCat.mk c)))
  exact isGoodPair_congr (step e₁ e₂ j₁ j₂ φ φ' hφ) (step e₂ e₁ j₂ j₁ ψ ψ' hψ)
    (IsGoodPair.compFunctor hV k₁.symm k₂.symm (hH a)
      (IsGoodPair.compFunctor hV j₁.symm j₂.symm h (hH b)))

end Frames

variable {R : SubBrTens k} {x y : (A.obj (1 : ℕ)).Obj}
  {q : labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) ⟶
    (markedComparison P.complete).obj x}
  {r : labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) ⟶
    (markedComparison P.complete).obj y}
  {b : PointFrame P (markedComparison P.complete) R q}
  {b' : PointFrame P (markedComparison P.complete) R r}
  {f g : ((A.obj (1 : ℕ)).homSpace x y).Obj}
  {σ : r ⟶ q ≫ ((markedComparison P.complete).hom x y).obj (hoCat.mk f)}
  {σ' : r ⟶ q ≫ ((markedComparison P.complete).hom x y).obj (hoCat.mk g)}

/-- **Good 2-morphisms over `BrFus` have good adjoints.** An arrow between arrows given in frames
by a label of `BrFus` is in good pairs on both sides with good ones. -/
theorem exists_isGood_adjoints_of_isBrFus (hR : R.IsBrFus) (c : LabelledPointing b b' σ)
    (c' : LabelledPointing b b' σ') (φ : hoCat.mk f ⟶ hoCat.mk g) {θ : c.one ⟶ c'.one}
    (hθ : IsTwoIn P (markedComparison P.complete) R θ)
    (h : c.iso.hom ≫ b.equiv.hom ◁ ((markedComparison P.complete).hom x y).map φ =
      labelCell P (markedComparison P.complete) θ ▷ b'.equiv.hom ≫ c'.iso.hom) :
    (∃ ψ, IsGood P (markedComparison P.complete) R σ' σ
        (q ◁ ((markedComparison P.complete).hom x y).map ψ) ∧
      IsGoodPair (isCompleteNFoldSegal_homSpace P.complete x y) φ ψ) ∧
    ∃ ψ, IsGood P (markedComparison P.complete) R σ' σ
        (q ◁ ((markedComparison P.complete).hom x y).map ψ) ∧
      IsGoodPair (isCompleteNFoldSegal_homSpace P.complete x y) ψ φ := by
  let C₀ := markedComparison P.complete
  have hE : ∀ p p', (C₀.hom p p').EssSurj := fun p p' => essSurj_markedHom P.complete p p'
  have : CharZero k := hR.1
  obtain ⟨M, rfl, hM⟩ := hθ
  obtain ⟨⟨N, a, hN, hη, hε⟩, N', a', hN', hη', hε'⟩ := exists_adjunctions_two_units_of_isBrFus P
    (PrTensorLemmas.isRigidBrTens_rigidBrTens k) hR (twoComparison P b.obj.val b'.obj.val)
    (twoHom M) hM
  have key : ∀ L : (⊤ : SubBrTens k).Two (X := b.obj.val) (Y := b'.obj.val)
      ((oneLabels P).label C₀ c'.one) ((oneLabels P).label C₀ c.one), R.two L.1 →
      ∃ ψ : hoCat.mk g ⟶ hoCat.mk f, IsGood P C₀ R σ' σ (q ◁ (C₀.hom x y).map ψ) ∧
        (C₀.hom x y).map ψ = (frameIso b.equiv c'.iso).hom ≫
          b.equiv.inv ◁ (labelCell P C₀ (twoMor P C₀ L) ▷ b'.equiv.hom) ≫
            (frameIso b.equiv c.iso).inv := fun L hL => by
    obtain ⟨ν, hν⟩ := (b.equiv.precompEquivalence (C₀.obj y)).functor.map_surjective
      (c'.iso.inv ≫ labelCell P C₀ (twoMor P C₀ L) ▷ b'.equiv.hom ≫ c.iso.hom)
    obtain ⟨ψ, rfl⟩ := (C₀.full x y).map_surjective ν
    have hψ : c'.iso.hom ≫ b.equiv.hom ◁ (C₀.hom x y).map ψ =
        labelCell P C₀ (twoMor P C₀ L) ▷ b'.equiv.hom ≫ c.iso.hom :=
      (congrArg (c'.iso.hom ≫ ·) hν).trans (Iso.hom_inv_id_assoc _ _)
    exact ⟨ψ, isGood_of_isTwoIn c' c (isOneIn_pointLabel hR _ b.mem) ⟨L, rfl, hL⟩ hψ,
      frameIso_naturality b.equiv c'.iso c.iso _ _ hψ⟩
  obtain ⟨ψ, hψG, hψ⟩ := key N hN
  obtain ⟨ψ', hψG', hψ'⟩ := key N' hN'
  have hφ := frameIso_naturality b.equiv c.iso c'.iso _ _ h
  let L : (⊤ : SubBrTens k).Two (X := b.obj.val) (Y := b'.obj.val)
      ((oneLabels P).label C₀ c'.one) ((oneLabels P).label C₀ c.one) := N
  let L' : (⊤ : SubBrTens k).Two (X := b.obj.val) (Y := b'.obj.val)
      ((oneLabels P).label C₀ c'.one) ((oneLabels P).label C₀ c.one) := N'
  have hG := isGoodPair_twoClass_of_adjunction a hη hε
  have hG' := isGoodPair_twoClass_of_adjunction a' hη' hε'
  refine ⟨⟨ψ, hψG, ?_⟩, ψ', hψG', ?_⟩
  · exact isGoodPair_of_frames C₀ b.equiv b'.equiv (frameIso b.equiv c.iso)
      (frameIso b.equiv c'.iso) (φ' := twoClass P M) (ψ' := twoClass P L) hφ hψ hG
  · exact isGoodPair_of_frames C₀ b.equiv b'.equiv (frameIso b.equiv c'.iso)
      (frameIso b.equiv c.iso) (φ' := twoClass P L') (ψ' := twoClass P M) hψ' hφ hG'

end BraidedDualizability.FFT

end
