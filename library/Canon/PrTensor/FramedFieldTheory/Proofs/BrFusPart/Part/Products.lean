/-
Valid 1-cells and good 2-cells are tested at the Segal maps.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.Predicates
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RepointedNaturality
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.Products

/-!
# Valid 1-cells and good 2-cells are tested at the Segal maps

A 1-cell of the pointed space at `⟨m⟩` is a 1-morphism of the homotopy bicategory of `A⟨m⟩`
between the ends of two 1-morphisms out of the unit, and its image at `⟨1⟩` along a map is the
image of these data. At `⟨0⟩` these data are trivial, and at `⟨2⟩` the fold of valid ones, or of
good 2-morphisms between them, is valid or good as the closure laws hold. So both are tested at
the Segal maps.

* `BraidedDualizability.RigidField.isValidImage_fold`, `isGoodImage_fold`: products of images.
* `BraidedDualizability.RigidField.isValidCellAt_of_segal`, `isGoodCellAt_of_segal`: the tests.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe u

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart
open TensorCat (foldMorphism)

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  (P : BrTensPresentation (⊤ : SubBrTens k) A) {e : (A.obj (0 : ℕ)).Obj}
  (hP : BrTensPresentation.IsStrictAtUnitTwo P e) (R : SubBrTens k)

section Images

variable {m : SegalGamma} (φ : m ⟶ (1 : ℕ)) {a b : gammaBicat P.symmetricMonoidal m}

/-- The images of the 1-morphisms between two objects. -/
abbrev cellImage : (a ⟶ b) ⥤ ((gammaMarkMap P.symmetricMonoidal φ).obj a ⟶
    (gammaMarkMap P.symmetricMonoidal φ).obj b) :=
  imageHom (gammaMarkMap P.symmetricMonoidal φ) rfl rfl

/-- The image of a 1-morphism has a valid pointing between the images of two 1-morphisms out of
the unit. -/
def IsValidImage (p : baseObj P e m ⟶ a) (q : baseObj P e m ⟶ b) (f : a ⟶ b) : Prop :=
  ∃ π : (baseImage P hP φ rfl).obj q ⟶ (baseImage P hP φ rfl).obj p ≫ (cellImage P φ).obj f,
    IsValid P (markedComparison P.complete) R π

/-- The image of a 2-morphism is good for some pointings of the images of its sides. -/
def IsGoodImage (p : baseObj P e m ⟶ a) (q : baseObj P e m ⟶ b) {f f' : a ⟶ b} (μ : f ⟶ f') :
    Prop :=
  ∃ (π : (baseImage P hP φ rfl).obj q ⟶ (baseImage P hP φ rfl).obj p ≫ (cellImage P φ).obj f)
    (σ : (baseImage P hP φ rfl).obj q ⟶ (baseImage P hP φ rfl).obj p ≫ (cellImage P φ).obj f'),
    IsGood P (markedComparison P.complete) R π σ
      ((baseImage P hP φ rfl).obj p ◁ (cellImage P φ).map μ)

variable {P hP R φ}

/-- Valid images do not depend on the names of the ends. -/
theorem isValidImage_iff {a' b' : gammaBicat P.symmetricMonoidal (1 : ℕ)}
    (ha : (gammaMarkMap P.symmetricMonoidal φ).obj a = a')
    (hb : (gammaMarkMap P.symmetricMonoidal φ).obj b = b') {p : baseObj P e m ⟶ a}
    {q : baseObj P e m ⟶ b} {f : a ⟶ b} {p' : unitObject P ⟶ a'} {q' : unitObject P ⟶ b'}
    {f' : a' ⟶ b'} (hp : (baseImage P hP φ ha).obj p = p')
    (hq : (baseImage P hP φ hb).obj q = q')
    (hf : (imageHom (gammaMarkMap P.symmetricMonoidal φ) ha hb).obj f = f') :
    IsValidImage P hP R φ p q f ↔
      ∃ π : q' ⟶ p' ≫ f', IsValid P (markedComparison P.complete) R π := by
  subst ha hb hp hq hf
  rfl

/-- Good images do not depend on the names of the ends. -/
theorem isGoodImage_iff {a' b' : gammaBicat P.symmetricMonoidal (1 : ℕ)}
    (ha : (gammaMarkMap P.symmetricMonoidal φ).obj a = a')
    (hb : (gammaMarkMap P.symmetricMonoidal φ).obj b = b') {p : baseObj P e m ⟶ a}
    {q : baseObj P e m ⟶ b} {f g : a ⟶ b} {μ : f ⟶ g} {p' : unitObject P ⟶ a'}
    {q' : unitObject P ⟶ b'} {f' g' : a' ⟶ b'} {μ' : f' ⟶ g'}
    (hp : (baseImage P hP φ ha).obj p = p') (hq : (baseImage P hP φ hb).obj q = q')
    (hf : (imageHom (gammaMarkMap P.symmetricMonoidal φ) ha hb).obj f = f')
    (hg : (imageHom (gammaMarkMap P.symmetricMonoidal φ) ha hb).obj g = g')
    (hμ : HoPoint.arrow μ' =
      HoPoint.arrow ((imageHom (gammaMarkMap P.symmetricMonoidal φ) ha hb).map μ)) :
    IsGoodImage P hP R φ p q μ ↔ ∃ (π : q' ⟶ p' ≫ f') (σ : q' ⟶ p' ≫ g'),
      IsGood P (markedComparison P.complete) R π σ (p' ◁ μ') := by
  subst ha hb hp hq hf hg
  obtain rfl := HoPoint.arrow_injective hμ
  rfl

/-- At `⟨0⟩` every image is valid, and good for some pointings. -/
theorem isGoodImage_zero (hC : Closed P (markedComparison P.complete) R)
    {a b : gammaBicat P.symmetricMonoidal (0 : ℕ)} (p : baseObj P e (0 : ℕ) ⟶ a)
    (q : baseObj P e (0 : ℕ) ⟶ b) {f f' : a ⟶ b} (μ : f ⟶ f') :
    IsGoodImage P hP R gammaFromZero p q μ := by
  let hA := P.symmetricMonoidal
  obtain ⟨η⟩ := (exists_unique_cell_zero hA q (p ≫ f)).1
  obtain ⟨N, n, -⟩ := exists_mapPointing_iso (gammaMarkMap hA gammaFromZero)
    (obj_baseObj_one P hP gammaFromZero) rfl (rfl : (gammaMarkMap hA gammaFromZero).obj b = _) p q
  have : IsIso μ := by
    obtain ⟨⟨i⟩, h⟩ := exists_unique_cell_zero hA f f'
    exact h μ i.hom ▸ inferInstance
  obtain ⟨u, hu⟩ := exists_invertible_zero hA (baseObj P e (0 : ℕ)) b
  have hq : IsPoint P (markedComparison P.complete) R
      ((baseImage P hP gammaFromZero rfl).obj q) :=
    isPoint_of_isInvertible (isInvertible_imageHom _ _ _
      (hu.of_iso (exists_unique_cell_zero hA u q).1.some))
  have hπ := (hq.isValid_id fun i hi => hC.point i hi).comp_iso
    ((baseImage P hP gammaFromZero rfl).mapIso η ≪≫ N f)
  rw [Category.id_comp] at hπ
  have hg := hπ.isGood_id.comp_iso (whiskerLeftIso ((baseImage P hP gammaFromZero rfl).obj p)
    ((cellImage P gammaFromZero).mapIso (asIso μ)))
  rw [Category.id_comp] at hg
  exact ⟨_, _, hg⟩

/-- At `⟨0⟩` every image is valid. -/
theorem isValidImage_zero (hC : Closed P (markedComparison P.complete) R)
    {a b : gammaBicat P.symmetricMonoidal (0 : ℕ)} (p : baseObj P e (0 : ℕ) ⟶ a)
    (q : baseObj P e (0 : ℕ) ⟶ b) (f : a ⟶ b) : IsValidImage P hP R gammaFromZero p q f :=
  let ⟨π, _, h⟩ := isGoodImage_zero hC p q (𝟙 f)
  ⟨π, h.source⟩

variable {a b : gammaBicat P.symmetricMonoidal (2 : ℕ)} {p : baseObj P e (2 : ℕ) ⟶ a}
  {q : baseObj P e (2 : ℕ) ⟶ b}

/-- **Products of valid images are valid.** -/
theorem isValidImage_fold (hC : Closed P (markedComparison P.complete) R) {f : a ⟶ b}
    (h : ∀ i, IsValidImage P hP R (SegalGamma.segalMorphism 2 i) p q f) :
    IsValidImage P hP R foldMorphism p q f := by
  let hA := P.symmetricMonoidal
  have ho := obj_insertion P hP
  have : ((factorHom P ho b 0).prod' (factorHom P ho b 1)).IsEquivalence :=
    isEquivalence_imageHom_pair _ _ _ _ _ _ (isEquivalence_segalPair hA _ b)
  obtain ⟨x₀, h₀⟩ := h 0
  obtain ⟨x₁, h₁⟩ := h 1
  obtain ⟨N₀, n₀, -⟩ := exists_mapPointing_iso (gammaMarkMap hA (SegalGamma.segalMorphism 2 0))
    (obj_baseObj_one P hP _) rfl
    (rfl : (gammaMarkMap hA (SegalGamma.segalMorphism 2 0)).obj b = _) p q
  obtain ⟨N₁, n₁, -⟩ := exists_mapPointing_iso (gammaMarkMap hA (SegalGamma.segalMorphism 2 1))
    (obj_baseObj_one P hP _) rfl
    (rfl : (gammaMarkMap hA (SegalGamma.segalMorphism 2 1)).obj b = _) p q
  obtain ⟨N, n, -⟩ := exists_mapPointing_iso (gammaMarkMap hA foldMorphism)
    (obj_baseObj_one P hP _) rfl (rfl : (gammaMarkMap hA foldMorphism).obj b = _) p q
  obtain ⟨π, hπ₀, hπ₁⟩ := exists_pairLift (p₁ := factorHom P ho b 0) (p₂ := factorHom P ho b 1)
    (w := q) (w' := p ≫ f) (x₀ ≫ (N₀ f).inv) (x₁ ≫ (N₁ f).inv)
  have hf : IsValid P (markedComparison P.complete) R ((foldHom P ho b).map π) :=
    isValid_fold hC (by rw [hπ₀]; exact h₀.comp_iso (N₀ f).symm)
      (by rw [hπ₁]; exact h₁.comp_iso (N₁ f).symm)
  exact ⟨_, hf.comp_iso (N f)⟩

/-- **Products of good images are good.** -/
theorem isGoodImage_fold (hC : Closed P (markedComparison P.complete) R) {f f' : a ⟶ b}
    {μ : f ⟶ f'} (h : ∀ i, IsGoodImage P hP R (SegalGamma.segalMorphism 2 i) p q μ) :
    IsGoodImage P hP R foldMorphism p q μ := by
  let hA := P.symmetricMonoidal
  have ho := obj_insertion P hP
  have : ((factorHom P ho b 0).prod' (factorHom P ho b 1)).IsEquivalence :=
    isEquivalence_imageHom_pair _ _ _ _ _ _ (isEquivalence_segalPair hA _ b)
  obtain ⟨x₀, y₀, h₀⟩ := h 0
  obtain ⟨x₁, y₁, h₁⟩ := h 1
  obtain ⟨N₀, n₀, -⟩ := exists_mapPointing_iso (gammaMarkMap hA (SegalGamma.segalMorphism 2 0))
    (obj_baseObj_one P hP _) rfl
    (rfl : (gammaMarkMap hA (SegalGamma.segalMorphism 2 0)).obj b = _) p q
  obtain ⟨N₁, n₁, -⟩ := exists_mapPointing_iso (gammaMarkMap hA (SegalGamma.segalMorphism 2 1))
    (obj_baseObj_one P hP _) rfl
    (rfl : (gammaMarkMap hA (SegalGamma.segalMorphism 2 1)).obj b = _) p q
  obtain ⟨N, n, -⟩ := exists_mapPointing_iso (gammaMarkMap hA foldMorphism)
    (obj_baseObj_one P hP _) rfl (rfl : (gammaMarkMap hA foldMorphism).obj b = _) p q
  obtain ⟨π, hπ₀, hπ₁⟩ := exists_pairLift (p₁ := factorHom P ho b 0) (p₂ := factorHom P ho b 1)
    (w := q) (w' := p ≫ f) (x₀ ≫ (N₀ f).inv) (x₁ ≫ (N₁ f).inv)
  obtain ⟨σ, hσ₀, hσ₁⟩ := exists_pairLift (p₁ := factorHom P ho b 0) (p₂ := factorHom P ho b 1)
    (w := q) (w' := p ≫ f') (y₀ ≫ (N₀ f').inv) (y₁ ≫ (N₁ f').inv)
  have inv {i : Fin 2} (M : ∀ g : a ⟶ b, (factorHom P ho b i).obj (p ≫ g) ≅
      (baseImage P hP (SegalGamma.segalMorphism 2 i) rfl).obj p ≫
        (cellImage P (SegalGamma.segalMorphism 2 i)).obj g)
      (m : (factorHom P ho b i).map (p ◁ μ) ≫ (M f').hom = (M f).hom ≫
        (baseImage P hP (SegalGamma.segalMorphism 2 i) rfl).obj p ◁
          (cellImage P (SegalGamma.segalMorphism 2 i)).map μ) :
      (M f).inv ≫ (factorHom P ho b i).map (p ◁ μ) =
        (baseImage P hP (SegalGamma.segalMorphism 2 i) rfl).obj p ◁
          (cellImage P (SegalGamma.segalMorphism 2 i)).map μ ≫ (M f').inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← m, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine ⟨_, _, isGood_of_iso (i := N f) (i' := N f')
    (isGood_fold (ho := ho) hC (π := π) (π' := σ) (μ := p ◁ μ) ?_ ?_) (n μ).symm⟩
  · rw [hπ₀, hσ₀]
    exact isGood_of_iso h₀ (N₀ f).symm (N₀ f').symm (inv N₀ (n₀ μ))
  · rw [hπ₁, hσ₁]
    exact isGood_of_iso h₁ (N₁ f).symm (N₁ f').symm (inv N₁ (n₁ μ))

end Images

section Cells

/-- The point at a vertex of a cell. -/
abbrev cellPointAt {m : SegalGamma} {a b : ℕ}
    (z : (((pointed P hP R).obj m).obj (op (cellIndex 2 ⦋a⦌ ⦋b⦌))) _⦋0⦌) (v : Fin (a + 1)) :
    ((pointFibre A e).obj m) _⦋0⦌ :=
  ((pointSpaceι P hP R).app m).app (op ⦋0⦌) (repointedObject z v)

/-- The end of the point at a vertex of a cell. -/
abbrev cellEnd {m : SegalGamma} {a b : ℕ}
    (z : (((pointed P hP R).obj m).obj (op (cellIndex 2 ⦋a⦌ ⦋b⦌))) _⦋0⦌) (v : Fin (a + 1)) :
    gammaBicat P.symmetricMonoidal m :=
  ⟨pointEnd (cellPointAt P hP R z v)⟩

variable {P hP R} {m : SegalGamma}

/-- The point at a vertex of an image. -/
theorem vertexPointAt_map (φ : m ⟶ (1 : ℕ)) {a b : ℕ}
    (z : (((pointed P hP R).obj m).obj (op (cellIndex 2 ⦋a⦌ ⦋b⦌))) _⦋0⦌) (v : Fin (a + 1)) :
    vertexPointAt P hP R (imagePoint φ z) v =
      ((pointFibre A e).map φ).app (op ⦋0⦌) (cellPointAt P hP R z v) := by
  rw [vertexPointAt, repointedObject_imagePoint]
  exact congrArg (fun t => t.app (op ⦋0⦌) (repointedObject z v))
    ((pointSpaceι P hP R).naturality φ)

/-- The end of the point at a vertex goes to that of the image. -/
theorem obj_cellEnd (φ : m ⟶ (1 : ℕ)) {a b : ℕ}
    (z : (((pointed P hP R).obj m).obj (op (cellIndex 2 ⦋a⦌ ⦋b⦌))) _⦋0⦌) (v : Fin (a + 1)) :
    (gammaMarkMap P.symmetricMonoidal φ).obj (cellEnd P hP R z v) =
      vertexEnd P hP R (imagePoint φ z) v :=
  (obj_pointEnd (P := P) φ _).trans (congrArg (fun x => MarkedBicat.mk (pointEnd x))
    (vertexPointAt_map φ z v).symm)

/-- The image of the point at a vertex. -/
theorem baseImage_cellPointAt (φ : m ⟶ (1 : ℕ)) {a b : ℕ}
    (z : (((pointed P hP R).obj m).obj (op (cellIndex 2 ⦋a⦌ ⦋b⦌))) _⦋0⦌) (v : Fin (a + 1)) :
    (baseImage P hP φ (obj_cellEnd φ z v)).obj
        (pointArr (P.symmetricMonoidal.1 m).1 (cellPointAt P hP R z v)) =
      unitArr P hP (vertexPointAt P hP R (imagePoint φ z) v) :=
  FFT.markedArr_ext ((mapPoint_pointEdge φ _).trans
    (congrArg pointEdge (vertexPointAt_map φ z v).symm))

/-- The marks of the pinned cell of a 1-cell. -/
theorem marksOf_repointedPin {a : ℕ}
    (z : (((pointed P hP R).obj m).obj (op (cellIndex 2 ⦋a⦌ ⦋0⦌))) _⦋0⦌) (v : Fin (a + 1)) :
    marksOf (repointedPin z) v = pointEnd (cellPointAt P hP R z v) := by
  refine Eq.trans ?_ (objectMark_pointSpaceTarget (repointedObject z v))
  refine congrArg (fun t : Δ[0] ⟶ _ => (t ≫ vertexPower.π (op ⦋a⦌) _ v).app (op ⦋0⦌)
    (SSet.yonedaEquiv (𝟙 Δ[0]))) (hoPullback.mk_snd _ _ _ _ _) |>.trans ?_
  exact congrArg (fun t : Δ[0] ⟶ _ => t.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0])))
    (vertexPower.lift_π (a := op ⦋a⦌) _ v)

/-- The 1-morphism of a 1-cell. -/
def cellArr (z : (((pointed P hP R).obj m).obj (op arrShape)) _⦋0⦌) :
    cellEnd P hP R z 0 ⟶ cellEnd P hP R z 1 where
  edge := repointedPin z
  start_eq := (marksOf_levelMap (SimplexCategory.δ (1 : Fin 2)) (repointedPin z) 0).trans
    (marksOf_repointedPin z 0)
  end_eq := (marksOf_levelMap (SimplexCategory.δ (0 : Fin 2)) (repointedPin z) 0).trans
    (marksOf_repointedPin z 1)

/-- The side of a 2-cell. -/
def squareSide (z : (((pointed P hP R).obj m).obj (op squareShape)) _⦋0⦌) (j : Fin 2) :
    cellEnd P hP R z 0 ⟶ cellEnd P hP R z 1 where
  edge := repointedPin (restrictPoint (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) z)
  start_eq := (cellArr (restrictPoint (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) z)).start_eq.trans
    (congrArg (fun x => pointEnd (((pointSpaceι P hP R).app m).app (op ⦋0⦌) x))
      (repointedObject_restrictPoint _ _ z 0))
  end_eq := (cellArr (restrictPoint (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) z)).end_eq.trans
    (congrArg (fun x => pointEnd (((pointSpaceι P hP R).app m).app (op ⦋0⦌) x))
      (repointedObject_restrictPoint _ _ z 1))

/-- A side is an end of the pinned cell. -/
theorem squareSide_edge (z : (((pointed P hP R).obj m).obj (op squareShape)) _⦋0⦌) (j : Fin 2) :
    (squareSide z j).edge = ((((pinned ((A.obj m).cells 1)).obj (op ⦋1⦌)).map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌)) (repointedPin z) := by
  show repointedPin _ = _
  rw [repointedPin_restrictPoint]
  simp

/-- The 2-morphism of a 2-cell. -/
theorem exists_squareCell (z : (((pointed P hP R).obj m).obj (op squareShape)) _⦋0⦌) :
    ∃ μ : squareSide z 0 ⟶ squareSide z 1,
      HoPoint.arrow μ = HoArrow.ofEdge (repointedPin z) :=
  HoPoint.exists_arrow_eq _ (squareSide_edge z 0).symm (squareSide_edge z 1).symm

/-- An image of a 1-cell is valid exactly when the image of its data is. -/
theorem isValidCell_map_iff (φ : m ⟶ (1 : ℕ))
    (z : (((pointed P hP R).obj m).obj (op arrShape)) _⦋0⦌) :
    IsValidCell P hP R (imagePoint φ z) ↔
      IsValidImage P hP R φ (pointArr (P.symmetricMonoidal.1 m).1 (cellPointAt P hP R z 0))
        (pointArr (P.symmetricMonoidal.1 m).1 (cellPointAt P hP R z 1)) (cellArr z) := by
  have he : ((imageHom (gammaMarkMap P.symmetricMonoidal φ) (obj_cellEnd φ z 0)
      (obj_cellEnd φ z 1)).obj (cellArr z)).edge = repointedPin (imagePoint φ z) :=
    (repointedPin_imagePoint φ z).symm
  rw [isValidImage_iff (obj_cellEnd φ z 0) (obj_cellEnd φ z 1) (baseImage_cellPointAt φ z 0)
    (baseImage_cellPointAt φ z 1) rfl]
  refine ⟨fun ⟨f, hf, h⟩ => ?_, fun h => ⟨_, he, h⟩⟩
  obtain rfl := FFT.markedArr_ext (hf.trans he.symm)
  exact h

/-- An image of a 2-cell is good exactly when the image of its data is. -/
theorem isGoodCell_map_iff (φ : m ⟶ (1 : ℕ))
    (z : (((pointed P hP R).obj m).obj (op squareShape)) _⦋0⦌) {μ : squareSide z 0 ⟶ squareSide z 1}
    (hμ : HoPoint.arrow μ = HoArrow.ofEdge (repointedPin z)) :
    IsGoodCell P hP R (imagePoint φ z) ↔
      IsGoodImage P hP R φ (pointArr (P.symmetricMonoidal.1 m).1 (cellPointAt P hP R z 0))
        (pointArr (P.symmetricMonoidal.1 m).1 (cellPointAt P hP R z 1)) μ := by
  let I := imageHom (gammaMarkMap P.symmetricMonoidal φ) (obj_cellEnd φ z 0) (obj_cellEnd φ z 1)
  have he : HoPoint.arrow (I.map μ) = HoArrow.ofEdge (repointedPin (imagePoint φ z)) := by
    rw [repointedPin_imagePoint]
    refine Eq.trans ?_ (HoArrow.map_ofEdge _ _)
    rw [← hμ]
    show HoPoint.arrow ((gammaMarkMap P.symmetricMonoidal φ).cell μ) = _
    erw [IsPinned.arrow_mapCell]
    rfl
  rw [isGoodImage_iff (obj_cellEnd φ z 0) (obj_cellEnd φ z 1) (baseImage_cellPointAt φ z 0)
    (baseImage_cellPointAt φ z 1) rfl rfl rfl]
  refine ⟨fun ⟨f, f', ν, π, σ, hν, h⟩ => ?_, fun ⟨π, σ, h⟩ => ⟨_, _, _, π, σ, he, h⟩⟩
  have hν' := hν.trans he.symm
  obtain rfl : f = I.obj (squareSide z 0) := FFT.markedArr_ext (congrArg HoArrow.src hν')
  obtain rfl : f' = I.obj (squareSide z 1) := FFT.markedArr_ext (congrArg HoArrow.tgt hν')
  obtain rfl := HoPoint.arrow_injective hν'
  exact ⟨π, σ, h⟩

/-- Images of images are images along composites. -/
theorem imagePoint_imagePoint {m' m'' : SegalGamma} {a b : ℕ} (ψ : m ⟶ m') (φ : m' ⟶ m'')
    (z : (((pointed P hP R).obj m).obj (op (cellIndex 2 ⦋a⦌ ⦋b⦌))) _⦋0⦌) :
    imagePoint φ (imagePoint ψ z) = imagePoint (ψ ≫ φ) z := by
  rw [imagePoint, imagePoint, imagePoint, Functor.map_comp, NatTrans.comp_app,
    NatTrans.comp_app_apply]

/-- **A 1-cell whose Segal images are valid is valid.** -/
theorem isValidCellAt_of_segal (hC : Closed P (markedComparison P.complete) R) (m : ℕ)
    (z : (((pointed P hP R).obj m).obj (op arrShape)) _⦋0⦌)
    (h : ∀ β, IsValidCell P hP R ((((pointed P hP R).map (SegalGamma.segalMorphism m β)).app
      (op arrShape)).app (op ⦋0⦌) z)) : IsValidCellAt P hP R z := by
  refine TensBridge.LabelData.forall_of_projections
    (Φ := fun φ => IsValidCell P hP R (imagePoint φ z)) ?_ h fun {a b c} s ha hb => ?_
  · rw [← imagePoint_imagePoint, isValidCell_map_iff]
    exact isValidImage_zero hC _ _ _
  · rw [← s.fst_eq, ← imagePoint_imagePoint, isValidCell_map_iff] at ha
    rw [← s.snd_eq, ← imagePoint_imagePoint, isValidCell_map_iff] at hb
    rw [← s.fold_eq, gammaFold_eq_foldMorphism, ← imagePoint_imagePoint, isValidCell_map_iff]
    exact isValidImage_fold hC (Fin.forall_fin_two.2 ⟨ha, hb⟩)

/-- **A 2-cell whose Segal images are good is good.** -/
theorem isGoodCellAt_of_segal (hC : Closed P (markedComparison P.complete) R) (m : ℕ)
    (z : (((pointed P hP R).obj m).obj (op squareShape)) _⦋0⦌)
    (h : ∀ β, IsGoodCell P hP R ((((pointed P hP R).map (SegalGamma.segalMorphism m β)).app
      (op squareShape)).app (op ⦋0⦌) z)) : IsGoodCellAt P hP R z := by
  refine TensBridge.LabelData.forall_of_projections
    (Φ := fun φ => IsGoodCell P hP R (imagePoint φ z)) ?_ h fun {a b c} s ha hb => ?_
  · obtain ⟨μ, hμ⟩ := exists_squareCell (imagePoint (gammaToZero m) z)
    rw [← imagePoint_imagePoint, isGoodCell_map_iff _ _ hμ]
    exact isGoodImage_zero hC _ _ _
  · obtain ⟨μ, hμ⟩ := exists_squareCell (imagePoint s.map z)
    rw [← s.fst_eq, ← imagePoint_imagePoint, isGoodCell_map_iff _ _ hμ] at ha
    rw [← s.snd_eq, ← imagePoint_imagePoint, isGoodCell_map_iff _ _ hμ] at hb
    rw [← s.fold_eq, gammaFold_eq_foldMorphism, ← imagePoint_imagePoint,
      isGoodCell_map_iff _ _ hμ]
    exact isGoodImage_fold hC (Fin.forall_fin_two.2 ⟨ha, hb⟩)

end Cells

end BraidedDualizability.RigidField

end
