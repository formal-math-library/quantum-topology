/-
Values of cells between arrows from conjugate ends.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.WhiskerTransfer
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.PointedValues

/-!
# Values of cells between arrows

A cell between two arrows between arrows, whose ends are conjugates of whiskered ones, lies in the
component of a cell between the latter. So a cell whose ends are good between pointed arrows lies
in the component of a label between labels of `R`.

* `BraidedDualizability.FFT.exists_cell_of_conj`: cells moved to the conjugate ends.
* `BraidedDualizability.FFT.exists_arrow_of_faces`: points between two objects as arrows.
* `BraidedDualizability.RigidField.Closed.exists_value_three`: the values.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Simplicial Opposite Bicategory HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace
open TensorCat.TCPresentation (homSpaceArrow)
open PrTensor.BrTensPresentation (arrowsOver)

namespace BraidedDualizability.FFT

open Reading

section Unframe

variable {B : Type u'} [Bicategory.{w, w'} B] {a d x y : B} (u : Bicategory.Equivalence a x)
  (v : Bicategory.Equivalence d y)

/-- Whiskering between two equivalences, then between their inverses, gives the 1-morphism back. -/
def unframeIso (L : a ⟶ d) : u.hom ≫ (u.inv ≫ L ≫ v.hom) ≫ v.inv ≅ L :=
  whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _
      (α_ _ _ _ ≪≫ whiskerLeftIso L v.unit.symm ≪≫ ρ_ L)) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso u.unit.symm L ≪≫ λ_ L

/-- It is natural. -/
theorem unframeIso_naturality {L L' : a ⟶ d} (μ : L ⟶ L') :
    u.hom ◁ ((u.inv ◁ (μ ▷ v.hom)) ▷ v.inv) ≫ (unframeIso u v L').hom =
      (unframeIso u v L).hom ≫ μ := by
  simp only [unframeIso, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    Category.assoc, Bicategory.whiskerLeft_comp]
  rw [← Bicategory.whiskerLeft_comp_assoc u.hom ((u.inv ◁ μ ▷ v.hom) ▷ v.inv),
    associator_naturality_middle]
  simp only [Bicategory.whiskerLeft_comp, Category.assoc]
  rw [← Bicategory.whiskerLeft_comp_assoc u.hom (u.inv ◁ μ ▷ v.hom ▷ v.inv),
    ← Bicategory.whiskerLeft_comp u.inv (μ ▷ v.hom ▷ v.inv), associator_naturality_left]
  simp only [Bicategory.whiskerLeft_comp, Category.assoc]
  rw [← Bicategory.whiskerLeft_comp_assoc u.hom (u.inv ◁ μ ▷ (v.hom ≫ v.inv)),
    ← Bicategory.whiskerLeft_comp u.inv (μ ▷ (v.hom ≫ v.inv)), ← whisker_exchange]
  simp only [Bicategory.whiskerLeft_comp, Category.assoc]
  rw [← Bicategory.whiskerLeft_comp_assoc u.hom (u.inv ◁ μ ▷ 𝟙 d),
    ← Bicategory.whiskerLeft_comp u.inv (μ ▷ 𝟙 d), rightUnitor_naturality]
  simp only [Bicategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]

end Unframe

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 2)} {hX : IsCompleteNFoldSegal X}
  {B : Type u'} [Bicategory.{w, w'} B] (C : Comparison hX B)
  [∀ x y, (C.hom x y).EssSurj]

/-- **A cell between arrows with conjugate ends.** If `g₁` and `g₂` are conjugates of `g₁'` and
`g₂'`, a cell between the former lies in the component of one between the latter, whose faces
that are arrows between arrows have the classes of which those of the given cell are conjugates. -/
theorem exists_cell_of_conj {x y x' y' : X.Obj} {g₁ g₂ : (X.homSpace x y).Obj}
    (g₁' g₂' : (X.homSpace x' y').Obj) (u : Bicategory.Equivalence (C.obj x') (C.obj x))
    (v : Bicategory.Equivalence (C.obj y') (C.obj y))
    (e₁ : (C.hom x y).obj (hoCat.mk g₁) ≅ u.inv ≫ (C.hom x' y').obj (hoCat.mk g₁') ≫ v.hom)
    (e₂ : (C.hom x y).obj (hoCat.mk g₂) ≅ u.inv ≫ (C.hom x' y').obj (hoCat.mk g₂') ≫ v.hom)
    {K : (Fin n → SimplexCategory)ᵒᵖ} (z : (((X.homSpace x y).homSpace g₁ g₂).obj K) _⦋0⦌) :
    ∃ z' : (((X.homSpace x' y').homSpace g₁' g₂').obj K) _⦋0⦌,
      SSet.π₀.mk (((arrowsOver (homSpaceArrow X x' y') g₁' g₂').app K).app (op ⦋0⦌) z') =
        SSet.π₀.mk (((arrowsOver (homSpaceArrow X x y) g₁ g₂).app K).app (op ⦋0⦌) z) ∧
      ∀ (φ : K ⟶ op (zeroIndex n))
        (μ : (hoCat.mk g₁' : hoCat (X.homSpace x' y')) ⟶ hoCat.mk g₂'),
        (C.hom x y).map (faceClass (X.homSpace x y) φ z) =
            e₁.hom ≫ u.inv ◁ ((C.hom x' y').map μ ▷ v.hom) ≫ e₂.inv →
          faceClass (X.homSpace x' y') φ z' = μ := by
  have := C.full
  have := C.faithful
  obtain ⟨⟨a, _, ⟨ia⟩⟩, -⟩ := exists_isIso_arrow C u
  obtain ⟨-, r, _, ⟨ir⟩⟩ := exists_isIso_arrow C v
  obtain ⟨d₁, d₁', w₁, γ₁, δ₁, hw₁, c₁⟩ := exists_whiskerRight hX z r
  obtain ⟨d₂, d₂', w₂, γ₂, δ₂, hw₂, c₂⟩ := exists_whiskerLeft hX a w₁
  let T : ∀ {g : (X.homSpace x y).Obj} {c : (X.homSpace x y').Obj}
      {e : (X.homSpace x' y').Obj} {G : C.obj x' ⟶ C.obj y'}
      (_ : (C.hom x y).obj (hoCat.mk g) ≅ u.inv ≫ G ≫ v.hom)
      (_ : (compFunctor hX x y y').obj (hoCat.mk g, hoCat.mk r) ≅
        (hoCat.mk c : hoCat (X.homSpace x y')))
      (_ : (compFunctor hX x' x y').obj (hoCat.mk a, hoCat.mk c) ≅
        (hoCat.mk e : hoCat (X.homSpace x' y'))),
      (C.hom x' y').obj (hoCat.mk e) ≅ u.hom ≫ (u.inv ≫ G ≫ v.hom) ≫ v.inv :=
    fun i γ γ' => (C.hom x' y').mapIso γ'.symm ≪≫ C.compIso _ _ ≪≫ whiskerRightIso ia _ ≪≫
      whiskerLeftIso _ ((C.hom x y').mapIso γ.symm ≪≫ C.compIso _ _ ≪≫
        whiskerLeftIso _ ir ≪≫ whiskerRightIso i _)
  let T₁ := T e₁ γ₁ γ₂
  let T₂ := T e₂ δ₁ δ₂
  obtain ⟨z', hz', c'⟩ := exists_conj (isCompleteNFoldSegal_homSpace hX x' y')
    ((C.hom x' y').preimageIso ((unframeIso u v _).symm ≪≫ T₁.symm)) w₂
    ((C.hom x' y').preimageIso (T₂ ≪≫ unframeIso u v _))
  refine ⟨z', ?_, fun φ μ hμ => (C.hom x' y').map_injective ?_⟩
  · refine Eq.trans ?_ (hw₂.trans hw₁)
    exact (SSet.mapπ₀_mk (((curryMap (homSpaceArrow X x' y')).app (op ⦋1⦌)).app K) _).symm.trans
      ((congrArg (SSet.mapπ₀ _) hz').trans (SSet.mapπ₀_mk _ _))
  · have n₁ := C.compIso_natural (faceClass (X.homSpace x y) φ z)
      (𝟙 (hoCat.mk (X := X.homSpace y y') r))
    have n₂ := C.compIso_natural (𝟙 (hoCat.mk (X := X.homSpace x' x) a))
      (faceClass (X.homSpace x y') φ w₁)
    rw [CategoryTheory.Functor.map_id, Bicategory.whiskerLeft_id, Category.comp_id] at n₁
    rw [CategoryTheory.Functor.map_id, id_whiskerRight, Category.id_comp] at n₂
    rw [← Iso.eq_comp_inv, Category.assoc] at n₁ n₂
    have k₁ : (C.hom x y').map (faceClass (X.homSpace x y') φ w₁) =
        (C.hom x y').map γ₁.inv ≫ ((C.compIso _ _).hom ≫
          (C.hom x y).map (faceClass (X.homSpace x y) φ z) ▷ _ ≫ (C.compIso _ _).inv) ≫
            (C.hom x y').map δ₁.hom := by
      rw [← n₁, ← Functor.map_comp, ← Functor.map_comp, ← c₁ φ, γ₁.inv_hom_id_assoc]
    have k₂ : (C.hom x' y').map (faceClass (X.homSpace x' y') φ w₂) =
        (C.hom x' y').map γ₂.inv ≫ ((C.compIso _ _).hom ≫
          _ ◁ (C.hom x y').map (faceClass (X.homSpace x y') φ w₁) ≫ (C.compIso _ _).inv) ≫
            (C.hom x' y').map δ₂.hom := by
      rw [← n₂, ← Functor.map_comp, ← Functor.map_comp, ← c₂ φ, γ₂.inv_hom_id_assoc]
    have k : (C.hom x' y').map (faceClass (X.homSpace x' y') φ w₂) =
        T₁.hom ≫ u.hom ◁ ((u.inv ◁ ((C.hom x' y').map μ ▷ v.hom)) ▷ v.inv) ≫ T₂.inv := by
      have hr : ∀ {G G' : C.obj x ⟶ C.obj y} (p : G ⟶ G'),
          p ▷ (C.hom y y').obj (hoCat.mk r) = G ◁ ir.hom ≫ p ▷ v.inv ≫ G' ◁ ir.inv := fun p => by
        rw [whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp, ir.hom_inv_id,
          Bicategory.whiskerLeft_id, Category.comp_id]
      have ha : ∀ {H H' : C.obj x ⟶ C.obj y'} (q : H ⟶ H'),
          (C.hom x' x).obj (hoCat.mk a) ◁ q = ia.hom ▷ H ≫ u.hom ◁ q ≫ ia.inv ▷ H' := fun q => by
        rw [← whisker_exchange_assoc, ← comp_whiskerRight, ia.hom_inv_id, id_whiskerRight,
          Category.comp_id]
      rw [k₂, k₁, hr, ha, hμ]
      simp only [T₁, T₂, T, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv,
        Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
        whiskerRightIso_inv, Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [show faceClass (X.homSpace x' y') φ z' = _ from c' φ]
    simp only [Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom,
      Iso.symm_hom, Category.assoc]
    change (unframeIso u v _).inv ≫ T₁.inv ≫
      (C.hom x' y').map (faceClass (X.homSpace x' y') φ w₂) ≫ T₂.hom ≫ _ = (C.hom x' y').map μ
    rw [k]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [unframeIso_naturality, Iso.inv_hom_id_assoc]

/-- The index map to an end of an arrow. -/
abbrev endHom (m : ℕ) (j : Fin 2) : zeroIndex (m + 1) ⟶ (consFunctor m).obj (⦋1⦌, zeroIndex m) :=
  fun i => Fin.cases (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) (fun _ => 𝟙 _) i

open MonoidalCategory CartesianMonoidalCategory in
/-- A point between two objects, up to paths, is an arrow between them. -/
theorem exists_arrow_of_faces {m : ℕ} {Z : NUpleSimplicialSpace.{v} (m + 1)}
    (hZ : IsCompleteNFoldSegal Z)
    (p : (Z.obj (op ((consFunctor m).obj (⦋1⦌, zeroIndex m)))) _⦋0⦌) {a b : Z.Obj}
    (ha : SSet.π₀.mk ((Z.map (endHom m 0).op).app (op ⦋0⦌) p) = SSet.π₀.mk a)
    (hb : SSet.π₀.mk ((Z.map (endHom m 1).op).app (op ⦋0⦌) p) = SSet.π₀.mk b) :
    ∃ f : (Z.homSpace a b).Obj, objMap (homSpaceArrow Z a b) f = p := by
  let O := (Z.curry _⦋0⦌).obj (op (zeroIndex m))
  have : SSet.KanComplex O := hZ.2.1 _
  have : SSet.KanComplex ((Z.curry _⦋0⦌ ⊗ Z.curry _⦋0⦌).obj (op (zeroIndex m))) :=
    kanComplex_tensor O O
  have point : ∀ w : Z.Obj,
      ((Z.objPoint w).app (op (zeroIndex m))).app (op ⦋0⦌)
          (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{v}))) =
        (Z.map (toZero ((consFunctor m).obj (⦋0⦌, zeroIndex m))).op).app (op ⦋0⦌) w := fun w =>
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (Category.id_comp _)).trans (SSet.yonedaEquiv_const _))
  have side : ∀ {c : Z.Obj} (j : Fin 2),
      SSet.π₀.mk ((Z.map (endHom m j).op).app (op ⦋0⦌) p) = SSet.π₀.mk c →
      SSet.π₀.mk (((Z.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app
          (op (zeroIndex m))).app (op ⦋0⦌) p) =
        SSet.π₀.mk (((Z.objPoint c).app (op (zeroIndex m))).app (op ⦋0⦌)
          (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{v})))) := fun {c} j h => by
    rw [point]
    refine Eq.trans (congrArg SSet.π₀.mk ?_) ((SSet.mapπ₀_mk
      (Z.map (toZero ((consFunctor m).obj (⦋0⦌, zeroIndex m))).op) _).symm.trans
        ((congrArg (SSet.mapπ₀ _) h).trans (SSet.mapπ₀_mk _ _)))
    rw [← NatTrans.comp_app_apply, ← Z.map_comp, ← op_comp]
    refine congrArg (fun t => (Z.map (Quiver.Hom.op t)).app (op ⦋0⦌) p) (funext fun i => ?_)
    refine Fin.cases ?_ (fun i => ?_) i
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))
    · exact SimplexCategory.isTerminalZero.hom_ext _ _
  obtain ⟨f, hf⟩ := exists_hoPullback_point
    ((lift (Z.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (Z.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex m)))
    ((lift (Z.objPoint a) (Z.objPoint b)).app (op (zeroIndex m)))
    (a := p) (b := SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{v})))
    (π₀_mk_prod_eq (A := O) (B := O) (side 0 ha) (side 1 hb))
  exact ⟨f, hf⟩

/-- A cell whose ends have the classes of two arrows is, up to a path, an arrow between them,
and lies with every arrow equivalent to that under one component. -/
theorem exists_arrow_of_faceClasses {m : ℕ} {Y : NUpleSimplicialSpace.{v} (m + 2)}
    {Z : NUpleSimplicialSpace.{v} (m + 1)}
    (hY : IsCompleteNFoldSegal Y) {a b : Y.Obj} (ψ : Y.homSpace a b ⟶ Z)
    {p q : (Y.homSpace a b).Obj}
    (z : ((Y.homSpace a b).obj (op ((consFunctor m).obj (⦋1⦌, zeroIndex m)))) _⦋0⦌)
    (hp : faceClass Y (endHom m 0).op z = hoCat.homMk p)
    (hq : faceClass Y (endHom m 1).op z = hoCat.homMk q) :
    ∃ f₀ : ((Y.homSpace a b).homSpace p q).Obj, ∀ f, IsEquivalentObj _ f f₀ →
      SSet.π₀.mk (objMap (arrowsOver ψ p q) f) =
        SSet.π₀.mk ((ψ.app (op ((consFunctor m).obj (⦋1⦌, zeroIndex m)))).app (op ⦋0⦌) z) := by
  have hH := isCompleteNFoldSegal_homSpace hY a b
  have side : ∀ {c c' : (Y.homSpace a b).Obj}, hoCat.homMk c = hoCat.homMk c' →
      SSet.π₀.mk c = SSet.π₀.mk c' := fun h =>
    (isEquivalentObj_iff_of_isCompleteNFoldSegal hH _ _).1
      (isEquivalentObj_of_hoCat_iso hH (Reading.nonempty_iso_of_homMk_eq hY h).some)
  obtain ⟨f₀, rfl⟩ := exists_arrow_of_faces hH z (side hp) (side hq)
  exact ⟨f₀, fun f e => (SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ _)
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hH p q) _ _).1
      e)).trans (SSet.mapπ₀_mk _ _))⟩

/-- The arrows of cells with given classes of ends, at three indices. -/
theorem exists_arrow_of_faceClasses_three {H : NUpleSimplicialSpace.{v} 3}
    {Z : NUpleSimplicialSpace.{v} 2} (hH : IsCompleteNFoldSegal H) {a b : H.Obj}
    (ψ : H.homSpace a b ⟶ Z) {p q : (H.homSpace a b).Obj}
    (z : ((H.homSpace a b).obj (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))) _⦋0⦌)
    (hp : faceClass H (endHom 1 0).op z = hoCat.homMk p)
    (hq : faceClass H (endHom 1 1).op z = hoCat.homMk q) :
    ∃ f₀ : ((H.homSpace a b).homSpace p q).Obj, ∀ f, IsEquivalentObj _ f f₀ →
      SSet.π₀.mk (objMap (arrowsOver ψ p q) f) =
        SSet.π₀.mk ((ψ.app (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌) z) :=
  exists_arrow_of_faceClasses (m := 1) hH ψ z hp hq

end BraidedDualizability.FFT

namespace BraidedDualizability.RigidField

open PrTensor Reading LevelOne

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B} {R : SubBrTens k} [∀ x y, (C₀.hom x y).EssSurj]
  {x y : (A.obj (1 : ℕ)).Obj} {g g' : ((A.obj (1 : ℕ)).homSpace x y).Obj}
  {q : labelObj P C₀ (vectObj P C₀) ⟶ C₀.obj x} {r : labelObj P C₀ (vectObj P C₀) ⟶ C₀.obj y}
  {σ : r ⟶ q ≫ (C₀.hom x y).obj (hoCat.mk g)} {σ' : r ⟶ q ≫ (C₀.hom x y).obj (hoCat.mk g')}

omit [∀ x y, (C₀.hom x y).EssSurj] in
/-- Pointed arrows are conjugates of labels of `R`, and good classes between them of the classes
of labels of `R`. -/
theorem Closed.exists_label_conj (hC : Closed P C₀ R) (hq : IsPoint P C₀ R q)
    (hσ : IsValid P C₀ R σ) (hσ' : IsValid P C₀ R σ') :
    ∃ (X Y : (⊤ : SubBrTens k).Obj) (C C' : (⊤ : SubBrTens k).One X Y)
      (u : Bicategory.Equivalence (C₀.obj (P.obj X)) (C₀.obj x))
      (v : Bicategory.Equivalence (C₀.obj (P.obj Y)) (C₀.obj y))
      (e₁ : (C₀.hom x y).obj (hoCat.mk g) ≅
        u.inv ≫ (C₀.hom (P.obj X) (P.obj Y)).obj (hoCat.mk (P.one C)) ≫ v.hom)
      (e₂ : (C₀.hom x y).obj (hoCat.mk g') ≅
        u.inv ≫ (C₀.hom (P.obj X) (P.obj Y)).obj (hoCat.mk (P.one C')) ≫ v.hom),
      R.obj X.1 ∧ R.obj Y.1 ∧ R.one C.1 ∧ R.one C'.1 ∧
      ∀ φ : (hoCat.mk g : hoCat ((A.obj (1 : ℕ)).homSpace x y)) ⟶ hoCat.mk g',
        IsGood P C₀ R σ σ' (q ◁ (C₀.hom x y).map φ) →
          ∃ M : (⊤ : SubBrTens k).Two C C', R.two M.1 ∧ (C₀.hom x y).map φ =
            e₁.hom ≫ u.inv ◁ ((C₀.hom (P.obj X) (P.obj Y)).map (twoClass P M) ▷ v.hom) ≫
              e₂.inv := by
  obtain ⟨b⟩ := hq
  obtain ⟨b'⟩ := hσ.isPoint
  obtain ⟨c⟩ := hC.labelled hσ b b'
  obtain ⟨c'⟩ := hC.labelled hσ' b b'
  refine ⟨b.obj.val, b'.obj.val, (oneLabels P).label C₀ c.one, (oneLabels P).label C₀ c'.one,
    b.equiv, b'.equiv, frameIso b.equiv c.iso, frameIso b.equiv c'.iso, b.mem, b'.mem, c.mem,
    c'.mem, fun φ h => ?_⟩
  obtain ⟨θ, ⟨M, rfl, hM⟩, e⟩ := hC.exists_isTwoIn_label h c c'
  exact ⟨M, hM, frameIso_naturality b.equiv c.iso c'.iso _ _ e⟩

/-- A cell between good arrows between arrows with pointed sides lies in the component of a cell
between labels of 1-morphisms of `R`, whose ends are labels of 2-morphisms of `R`. -/
theorem Closed.exists_labelled_cell (hC : Closed P C₀ R) (hq : IsPoint P C₀ R q)
    {K : (Fin 2 → SimplexCategory)ᵒᵖ} (ψ : Fin 2 → (K ⟶ op (zeroIndex 2)))
    (z : ((((A.obj (1 : ℕ)).homSpace x y).homSpace g g').obj K) _⦋0⦌)
    (h : ∀ j : Fin 2, IsGood P C₀ R σ σ' (q ◁ (C₀.hom x y).map
      (FFT.faceClass ((A.obj (1 : ℕ)).homSpace x y) (ψ j) z))) :
    ∃ (X Y : (⊤ : SubBrTens k).Obj) (C C' : (⊤ : SubBrTens k).One X Y)
      (z' : ((((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)).homSpace (P.one C)
        (P.one C')).obj K) _⦋0⦌),
      R.obj X.1 ∧ R.obj Y.1 ∧ R.one C.1 ∧ R.one C'.1 ∧
      (∀ j : Fin 2, ∃ M : (⊤ : SubBrTens k).Two C C', R.two M.1 ∧
        FFT.faceClass ((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)) (ψ j) z' =
          twoClass P M) ∧
      SSet.π₀.mk (((arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _).app K).app (op ⦋0⦌) z') =
        SSet.π₀.mk
          (((arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) x y) g g').app K).app (op ⦋0⦌) z) := by
  obtain ⟨X, Y, C, C', u, v, e₁, e₂, hX, hY, hCR, hCR', hgood⟩ :=
    hC.exists_label_conj hq (h 0).source (h 0).target
  obtain ⟨z', hz', cz⟩ := FFT.exists_cell_of_conj C₀ (P.one C) (P.one C') u v e₁ e₂ z
  refine ⟨X, Y, C, C', z', hX, hY, hCR, hCR', fun j => ?_, hz'⟩
  obtain ⟨M, hM, e⟩ := hgood _ (h j)
  exact ⟨M, hM, cz (ψ j) (twoClass P M) e⟩

/-- A cell between good arrows between arrows with pointed sides lies in the component of a label
between labels of `R`. -/
theorem Closed.exists_value_three (hC : Closed P C₀ R) (hq : IsPoint P C₀ R q)
    (z : ((((A.obj (1 : ℕ)).homSpace x y).homSpace g g').obj
      (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))) _⦋0⦌)
    (h : ∀ j : Fin 2, IsGood P C₀ R σ σ' (q ◁ (C₀.hom x y).map
      (FFT.faceClass ((A.obj (1 : ℕ)).homSpace x y) (FFT.endHom 1 j).op z))) :
    ∃ (X Y : (⊤ : SubBrTens k).Obj) (C C' : (⊤ : SubBrTens k).One X Y)
      (M N : (⊤ : SubBrTens k).Two C C') (f : (⊤ : SubBrTens k).Three M N),
      R.obj X.1 ∧ R.obj Y.1 ∧ R.one C.1 ∧ R.one C'.1 ∧ R.two M.1 ∧ R.two N.1 ∧
      SSet.π₀.mk (objMap (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _)
          (P.three f)) =
        SSet.π₀.mk (((arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) x y) g g').app
          (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌) z) := by
  obtain ⟨X, Y, C, C', z', hX, hY, hCR, hCR', hface, hz'⟩ := hC.exists_labelled_cell hq
    (fun j => (FFT.endHom 1 j).op) z h
  obtain ⟨M, hM, hM'⟩ := hface 0
  obtain ⟨N, hN, hN'⟩ := hface 1
  obtain ⟨f₀, hf₀⟩ := FFT.exists_arrow_of_faceClasses_three
    (H := (A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y))
    (isCompleteNFoldSegal_homSpace P.complete _ _)
    (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) (P.one C) (P.one C')) z' hM' hN'
  obtain ⟨f, hf⟩ := P.three_essSurj f₀
  exact ⟨X, Y, C, C', M, N, f, hX, hY, hCR, hCR', hM, hN, (hf₀ _ hf).trans hz'⟩

end BraidedDualizability.RigidField

end
