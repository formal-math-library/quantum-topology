/-
The markings of the simplices of a change of objects form the marked part.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.CellBijection
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.Reading

/-!
# Markings of a change of objects

The markings of the chains of the simplices of a change of objects are transported by operators,
unique over objects, split along spines and decompose along the Segal maps. So the marked part
they define is symmetric monoidal.

## Main results

* `BraidedDualizability.FramedPart.isTransported_readingMarks`.
* `BraidedDualizability.FramedPart.isSymmetricMonoidal_markedPart_readingMarks`.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace BraidedDualizability.FFT.PointedChain

open ChainData

variable {P Q : PointedChain.{u}}

/-- A transport of markings along an equality of chains is a bijection. -/
theorem bijective_transportMarking {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {n : ℕ} {C C' : ChainData h n} (e : C = C') :
    Function.Bijective (transportMarking e) := by
  subst e
  exact Function.bijective_id

/-- A map of chains is bijective on markings when taking images along it is. -/
theorem bijective_marking_map (f : P ⟶ Q)
    (h : Function.Bijective fun y : P.data.Marking => y.image f.map f.index) :
    Function.Bijective (marking.map f) :=
  (bijective_transportMarking f.image_eq).comp h

/-- Along a map over the identity of indices the markings are the images. -/
theorem exists_bijective_eq_image (f : P ⟶ Q) (hl : Q.length = P.length)
    (hi : ∀ i : Fin (Q.length + 1), (f.index i).1 = i.1) :
    ∃ β : (P.data.image f.map OrderHom.id).Marking → Q.data.Marking, Function.Bijective β ∧
      ∀ y, marking.map f y = β (y.image f.map OrderHom.id) := by
  obtain ⟨W', S', σ', h', l, C'⟩ := Q
  obtain rfl : l = P.length := hl
  obtain ⟨F, θ, e⟩ := f
  obtain rfl : θ = OrderHom.id := OrderHom.ext _ _ (funext fun i => Fin.ext (hi i))
  exact ⟨transportMarking e, bijective_transportMarking e, fun y => rfl⟩

/-- A map of chains over the identity of indices and bijective on cells is bijective on
markings. -/
theorem bijective_marking_map_of_index (f : P ⟶ Q) (hl : Q.length = P.length)
    (hi : ∀ i : Fin (Q.length + 1), (f.index i).1 = i.1)
    (hF : ∀ {a b : MarkedBicat P.isMarked} (x y : MarkedArr P.isMarked a b),
      Function.Bijective fun α : x.point ⟶ y.point => f.map.cell α) :
    Function.Bijective (marking.map f) := by
  obtain ⟨β, hβ, he⟩ := exists_bijective_eq_image f hl hi
  have key : ⇑(ConcreteCategory.hom (marking.map f)) =
      β ∘ fun y => y.image f.map OrderHom.id := funext he
  rw [key]
  exact hβ.comp (bijective_image f.map hF P.data)

/-- Maps of chains over the identity of indices, jointly bijective on cells, are jointly bijective
on markings. -/
theorem bijective_marking_map_family {ι : Type} {R : ι → PointedChain.{u}} (f : ∀ t, P ⟶ R t)
    (hl : ∀ t, (R t).length = P.length)
    (hi : ∀ t (i : Fin ((R t).length + 1)), ((f t).index i).1 = i.1)
    (hF : ∀ {a b : MarkedBicat P.isMarked} (x y : MarkedArr P.isMarked a b),
      Function.Bijective fun (α : x.point ⟶ y.point) t => (f t).map.cell α) :
    Function.Bijective fun (y : P.data.Marking) t => marking.map (f t) y := by
  choose β hβ he using fun t => exists_bijective_eq_image (f t) (hl t) (hi t)
  refine (congrArg Function.Bijective (funext fun y => funext fun t => (he t y).symm)).mp
    ((Function.Bijective.piMap hβ).comp (bijective_image_family (fun t => (f t).map) hF P.data))

/-- A chain given by its data. -/
abbrev ofData {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {n : ℕ} (C : ChainData h n) :
    PointedChain.{u} :=
  ⟨W, S, σ, h, n, C⟩

variable {W W' W'' : SimplicialObject (SimplicialObject SSet.{u})} {S S' S'' : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'}
  {σ'' : W'' _⦋0⦌ ⟶ discreteSpace S''} {h : IsMarked σ} {h' : IsMarked σ'} {h'' : IsMarked σ''}
  {n l : ℕ}

/-- The part of a chain at some indices. -/
def restrictIndex (C : ChainData h n) (θ : Fin (l + 1) →o Fin (n + 1)) :
    ofData C ⟶ ofData (C.image (markMapId h) θ) :=
  ⟨markMapId h, θ, rfl⟩

/-- A map of chains through the part at its indices. -/
theorem exists_restrictIndex_comp {C : ChainData h n} {C' : ChainData h' l}
    (f : ofData C ⟶ ofData C') :
    ∃ g : ofData (C.image (markMapId h) f.index) ⟶ ofData C',
      g.map = f.map ∧ g.index = OrderHom.id ∧ restrictIndex C f.index ≫ g = f := by
  have e : markMapComp (markMapId h) f.map = f.map :=
    FamilyObj.markMap_ext (Category.id_comp _) rfl
  have hg : (C.image (markMapId h) f.index).image f.map OrderHom.id = C' := by
    rw [image_image]
    exact (congrArg (fun F => C.image F f.index) e).trans f.image_eq
  exact ⟨⟨f.map, OrderHom.id, hg⟩, rfl, rfl, Hom.ext e rfl⟩

/-- The markings of a part of a chain are the images. -/
theorem marking_map_restrictIndex_comp (C : ChainData h n) (θ : Fin (l + 1) →o Fin (n + 1))
    {Q : PointedChain.{u}} (g : ofData (C.image (markMapId h) θ) ⟶ Q) (y : C.Marking) :
    marking.map (restrictIndex C θ ≫ g) y = marking.map g (y.image (markMapId h) θ) :=
  ConcreteCategory.congr_hom (marking.map_comp (restrictIndex C θ) g) y

/-- Maps of a chain to its parts up to and from an index, bijective on cells, are jointly
bijective on markings. -/
theorem bijective_marking_map_front_back {p q : ℕ} {C : ChainData h (p + q)} (hC : C.IsCoherent)
    {C' : ChainData h' p} {C'' : ChainData h'' q} (f : ofData C ⟶ ofData C')
    (g : ofData C ⟶ ofData C'') (hf : f.index = frontIndex p q) (hg : g.index = backIndex p q)
    (hF : ∀ {a b : MarkedBicat h} (x y : MarkedArr h a b),
      Function.Bijective fun α : x.point ⟶ y.point => f.map.cell α)
    (hG : ∀ {a b : MarkedBicat h} (x y : MarkedArr h a b),
      Function.Bijective fun α : x.point ⟶ y.point => g.map.cell α) :
    Function.Bijective fun y : C.Marking => (marking.map f y, marking.map g y) := by
  obtain ⟨f', hf₁, hf₂, ef⟩ := exists_restrictIndex_comp f
  obtain ⟨g', hg₁, hg₂, eg⟩ := exists_restrictIndex_comp g
  have bf : Function.Bijective (marking.map f') := bijective_marking_map f' (by
    rw [hf₁, hf₂]
    exact bijective_image f.map hF _)
  have bg : Function.Bijective (marking.map g') := bijective_marking_map g' (by
    rw [hg₁, hg₂]
    exact bijective_image g.map hG _)
  have hb : Function.Bijective fun y : C.Marking =>
      (y.image (markMapId h) f.index, y.image (markMapId h) g.index) := by
    rw [hf, hg]
    exact bijective_front_back hC
  have key : (fun y : C.Marking => (marking.map f y, marking.map g y)) =
      Prod.map (marking.map f') (marking.map g') ∘ fun y : C.Marking =>
        (y.image (markMapId h) f.index, y.image (markMapId h) g.index) :=
    funext fun y => Prod.ext
      ((congrArg (fun t : ofData C ⟶ ofData C' => marking.map t y) ef.symm).trans
        (marking_map_restrictIndex_comp C _ f' y))
      ((congrArg (fun t : ofData C ⟶ ofData C'' => marking.map t y) eg.symm).trans
        (marking_map_restrictIndex_comp C _ g' y))
  rw [key]
  exact (bf.prodMap bg).comp hb

end BraidedDualizability.FFT.PointedChain

namespace BraidedDualizability.FramedPart

open FFT (PointedChain)

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {e : (A.obj (0 : ℕ)).Obj}
  {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e} (hA : ∀ m, IsNUpleSegal (A.obj m))

/-- The map of powers of cells along an identity and a map of simplices is an equivalence. -/
theorem isWeakEquivalence_spaceMap_cellsMap_id (hA : ∀ m, IsNUpleSegal (A.obj m)) {j : SegalGamma}
    {f : j ⟶ j} (hf : f = 𝟙 j) {d d' : SimplexCategory} (θ : d' ⟶ d) (a b : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (((FFT.SimplexFamily.spaceMap (cellsMap 1 (A.map f))
      (SSet.stdSimplex.map θ)).app a).app b) := by
  subst hf
  refine (FFT.isWeakEquivalence_powerRestrict_app
    (FFT.isWeakEquivalence_stdSimplex_map _)
    (fun c => (hA j).isSegalSpace_cells_row (by omega) c) a b).comp ?_
  have : IsIso (((cellsMap 1 (A.map (𝟙 j))).app a).app b) :=
    inferInstanceAs (IsIso ((A.map (𝟙 j)).app (op ((cellIndexFunctor 1 (n + 2)).obj
      (a.unop, b.unop)))))
  exact @isWeakEquivalence_of_isIso _ _ _
    (inferInstanceAs (IsIso ((ihom _).map (((cellsMap 1 (A.map (𝟙 j))).app a).app b))))

/-- A map of families over an equivalence at the levels `(0, b)` and `(1, b)` is bijective on
cells. -/
theorem bijective_cell_toChain_map {P R : FFT.FamilyObj.{u}} (f : P ⟶ R)
    (h₀ : ∀ b, IsWeakEquivalence
      (((FFT.SimplexFamily.spaceMap f.space f.param).app (op ⦋0⦌)).app b))
    (h₁ : ∀ b, IsWeakEquivalence
      (((FFT.SimplexFamily.spaceMap f.space f.param).app (op ⦋1⦌)).app b))
    {a b : MarkedBicat (isMarked_pinned P.row P.column)}
    (x y : MarkedArr (isMarked_pinned P.row P.column) a b) :
    Function.Bijective fun α : x.point ⟶ y.point =>
      (FFT.FamilyObj.toChain.map f).map.cell α :=
  bijective_cell_pinnedMarkMap (hY := P.row) (hc := P.column) _ R.row R.column h₀ h₁ x y

/-- Maps of families to the parts up to and from an index over equivalences are jointly bijective
on markings. -/
theorem bijective_marking_front_back {P R₁ R₂ : FFT.FamilyObj.{u}} (p q : ℕ) (f₁ : P ⟶ R₁)
    (f₂ : P ⟶ R₂) (hl : P.length = p + q) (hl₁ : R₁.length = p) (hl₂ : R₂.length = q)
    (hf₁ : ∀ i, (f₁.index.toOrderHom i).1 = i.1) (hf₂ : ∀ i, (f₂.index.toOrderHom i).1 = p + i.1)
    (h₁ : ∀ a b, IsWeakEquivalence
      (((FFT.SimplexFamily.spaceMap f₁.space f₁.param).app a).app b))
    (h₂ : ∀ a b, IsWeakEquivalence
      (((FFT.SimplexFamily.spaceMap f₂.space f₂.param).app a).app b)) :
    Function.Bijective fun y => ((FFT.FamilyObj.toChain ⋙ PointedChain.marking).map f₁ y,
      (FFT.FamilyObj.toChain ⋙ PointedChain.marking).map f₂ y) := by
  obtain ⟨Y, b, K, r, c, l, S⟩ := P
  obtain ⟨Y₁, b₁, K₁, r₁, c₁, l₁, S₁⟩ := R₁
  obtain ⟨Y₂, b₂, K₂, r₂, c₂, l₂, S₂⟩ := R₂
  subst hl hl₁ hl₂
  exact PointedChain.bijective_marking_map_front_back (FFT.PointedSimplex.isCoherent_chain _)
    (FFT.FamilyObj.toChain.map f₁) (FFT.FamilyObj.toChain.map f₂)
    (OrderHom.ext _ _ (funext fun i => Fin.ext (hf₁ i)))
    (OrderHom.ext _ _ (funext fun i => Fin.ext (hf₂ i)))
    (fun x y => bijective_cell_toChain_map f₁ (h₁ _) (h₁ _) x y)
    (fun x y => bijective_cell_toChain_map f₂ (h₂ _) (h₂ _) x y)

/-- A finite family of maps of families at the same indices into which the levels `(0, b)` and
`(1, b)` are the product is jointly bijective on markings. -/
theorem bijective_marking_family {m : ℕ} {P : FFT.FamilyObj.{u}}
    {R : Fin m → FFT.FamilyObj.{u}} (f : ∀ t, P ⟶ R t) (hl : ∀ t, (R t).length = P.length)
    (hi : ∀ t i, ((f t).index.toOrderHom i).1 = i.1)
    (h : ∀ a b, IsWeakEquivalence (Limits.Pi.lift fun t =>
      ((FFT.SimplexFamily.spaceMap (f t).space (f t).param).app a).app b)) :
    Function.Bijective fun y t => (FFT.FamilyObj.toChain ⋙ PointedChain.marking).map (f t) y := by
  exact PointedChain.bijective_marking_map_family (fun t => FFT.FamilyObj.toChain.map (f t)) hl hi
    (fun x y => bijective_cell_pinnedMarkMap_family (hY := P.row) (hc := P.column)
      (fun t => FFT.SimplexFamily.spaceMap (f t).space (f t).param) (fun t => (R t).row)
      (fun t => (R t).column) (h _) (h _) x y)

/-- Markings moved along two maps, for markings read through a functor. -/
theorem bijective_moveMark_pair {J : Type*} [Category J] {Z : J ⥤ SSet.{u}} {C : Type*}
    [Category C] (R : (simplices Z).Elements ⥤ C) (G : C ⥤ Type u) {x y y' : J × SimplexCategoryᵒᵖ}
    (φ : x ⟶ y) (ψ : x ⟶ y') (z : (simplices Z).obj x)
    (h : Function.Bijective fun u =>
      (G.map (R.map (CategoryOfElements.homMk ⟨x, z⟩ ⟨y, (simplices Z).map φ z⟩ φ rfl)) u,
        G.map (R.map (CategoryOfElements.homMk ⟨x, z⟩ ⟨y', (simplices Z).map ψ z⟩ ψ rfl)) u)) :
    Function.Bijective fun u : Marks Z (R ⋙ G) x z =>
      (moveMark (R ⋙ G) φ rfl u, moveMark (R ⋙ G) ψ rfl u) :=
  h

/-- A marking moved along a map, for markings read through a functor. -/
theorem bijective_moveMark {J : Type*} [Category J] {Z : J ⥤ SSet.{u}} {C : Type*} [Category C]
    (R : (simplices Z).Elements ⥤ C) (G : C ⥤ Type u) {x y : J × SimplexCategoryᵒᵖ} (φ : x ⟶ y)
    (z : (simplices Z).obj x)
    (h : Function.Bijective
      (G.map (R.map (CategoryOfElements.homMk ⟨x, z⟩ ⟨y, (simplices Z).map φ z⟩ φ rfl)))) :
    Function.Bijective (moveMark (R ⋙ G) φ (z := z) rfl) :=
  h

/-- A map of families at the same indices over equivalences of levels is bijective on
markings. -/
theorem bijective_marking_of_index {P R : FFT.FamilyObj.{u}} (f : P ⟶ R)
    (hl : R.length = P.length) (hi : ∀ i, (f.index.toOrderHom i).1 = i.1)
    (h : ∀ a b, IsWeakEquivalence
      (((FFT.SimplexFamily.spaceMap f.space f.param).app a).app b)) :
    Function.Bijective ((FFT.FamilyObj.toChain ⋙ PointedChain.marking).map f) :=
  PointedChain.bijective_marking_map_of_index (FFT.FamilyObj.toChain.map f) hl hi
    (fun x y => bijective_cell_toChain_map f (h _) (h _) x y)

/-- Operators carry markings bijectively. -/
theorem isTransported_readingMarks : IsTransported (readingMarks (τ := τ) hA) := by
  intro j d d' θ z
  refine bijective_moveMark (readingFamilies (τ := τ) hA)
    (FFT.FamilyObj.toChain ⋙ PointedChain.marking) (Prod.mkHom (𝟙 j) θ) z ?_
  refine bijective_marking_of_index _ rfl (fun i => rfl) ?_
  exact fun a b => isWeakEquivalence_spaceMap_cellsMap_id hA rfl θ.unop a b

/-- Markings over objects are unique. -/
theorem nonempty_unique_readingMarks (j : SegalGamma) (z) :
    Nonempty (Unique (Marks (rowObjects (repointed A (pointingTarget τ)))
      (readingMarks (τ := τ) hA) ((j, op ⦋0⦌), op ⦋0⦌) z)) := by
  obtain ⟨y, -, hy⟩ := FFT.ChainData.existsUnique_marking_zero (FFT.PointedSimplex.isCoherent_chain
    (((readingFamilies (τ := τ) hA).obj ⟨((j, op ⦋0⦌), op ⦋0⦌), z⟩).family.pointed
      (isMarked_pinned ((readingFamilies (τ := τ) hA).obj ⟨((j, op ⦋0⦌), op ⦋0⦌), z⟩).row
        ((readingFamilies (τ := τ) hA).obj ⟨((j, op ⦋0⦌), op ⦋0⦌), z⟩).column)))
  exact ⟨⟨⟨y⟩, fun y' => hy y' trivial⟩⟩

/-- Markings split along spines. -/
theorem bijective_readingMarks_spine (j : SegalGamma) (m k : ℕ) (z) :
    Function.Bijective fun u : Marks (rowObjects (repointed A (pointingTarget τ)))
        (readingMarks (τ := τ) hA) ((j, op ⦋m + k⦌), op ⦋0⦌) z =>
      (moveMark (readingMarks hA) (Prod.mkHom (Prod.mkHom (𝟙 j)
          (SimplexCategory.subinterval (n := m + k) 0 m (by omega)).op) (𝟙 (op ⦋0⦌))) rfl u,
        moveMark (readingMarks hA) (Prod.mkHom (Prod.mkHom (𝟙 j)
          (SimplexCategory.subinterval (n := m + k) m k le_rfl).op) (𝟙 (op ⦋0⦌))) rfl u) := by
  let φ₁ : ((j, op ⦋m + k⦌), op ⦋0⦌) ⟶ ((j, op ⦋m⦌), op ⦋0⦌) :=
    Prod.mkHom (Prod.mkHom (𝟙 j)
      (SimplexCategory.subinterval (n := m + k) 0 m (by omega)).op) (𝟙 (op ⦋0⦌))
  let φ₂ : ((j, op ⦋m + k⦌), op ⦋0⦌) ⟶ ((j, op ⦋k⦌), op ⦋0⦌) :=
    Prod.mkHom (Prod.mkHom (𝟙 j)
      (SimplexCategory.subinterval (n := m + k) m k le_rfl).op) (𝟙 (op ⦋0⦌))
  refine bijective_moveMark_pair (readingFamilies (τ := τ) hA)
    (FFT.FamilyObj.toChain ⋙ PointedChain.marking) φ₁ φ₂ z ?_
  refine bijective_marking_front_back m k _ _ rfl rfl rfl (fun i => rfl)
    (fun i => Nat.add_comm _ _) ?_ ?_
  all_goals exact fun a b => isWeakEquivalence_spaceMap_cellsMap_id hA rfl (𝟙 ⦋0⦌) a b

/-- Markings moved along a family of maps, for markings read through a functor. -/
theorem bijective_moveMark_family {J : Type*} [Category J] {Z : J ⥤ SSet.{u}} {C : Type*}
    [Category C] (R : (simplices Z).Elements ⥤ C) (G : C ⥤ Type u) {ι : Type}
    {x : J × SimplexCategoryᵒᵖ} {y : ι → J × SimplexCategoryᵒᵖ} (φ : ∀ t, x ⟶ y t)
    (z : (simplices Z).obj x)
    (h : Function.Bijective fun u t =>
      G.map (R.map (CategoryOfElements.homMk ⟨x, z⟩ ⟨y t, (simplices Z).map (φ t) z⟩ (φ t) rfl))
        u) :
    Function.Bijective fun (u : Marks Z (R ⋙ G) x z) t => moveMark (R ⋙ G) (φ t) rfl u :=
  h

/-- Markings decompose along the Segal maps. -/
theorem bijective_readingMarks_segal (hS : IsSymmetricMonoidal A) (m : ℕ) (a : SimplexCategoryᵒᵖ)
    (z) : Function.Bijective fun (u : Marks (rowObjects (repointed A (pointingTarget τ)))
        (readingMarks (τ := τ) hA) (((m : SegalGamma), a), op ⦋0⦌) z) β =>
      moveMark (readingMarks hA) (Prod.mkHom (Prod.mkHom (SegalGamma.segalMorphism m β) (𝟙 a))
        (𝟙 (op ⦋0⦌))) rfl u := by
  refine bijective_moveMark_family (readingFamilies (τ := τ) hA)
    (FFT.FamilyObj.toChain ⋙ PointedChain.marking)
    (fun β => Prod.mkHom
      (Prod.mkHom (C := SegalGamma) (SegalGamma.segalMorphism m β) (𝟙 a)) (𝟙 (op ⦋0⦌))) z ?_
  refine bijective_marking_family _ (fun _ => rfl) (fun _ _ => rfl) ?_
  intro c d
  have kA : ∀ (j : SegalGamma) K, SSet.KanComplex ((A.obj j).obj K) := fun j K =>
    (hS.1 j).1.kanComplex_obj 0 K.unop
  let K := op ((cellIndexFunctor 1 (n + 2)).obj (c.unop, d.unop))
  have := kA (m : SegalGamma) K
  have := fun _ : Fin m => kA ((1 : ℕ) : SegalGamma) K
  refine (congrArg IsWeakEquivalence (congrArg Limits.Pi.lift (funext fun β => ?_))).mp
    (FFT.isWeakEquivalence_lift_power 0 (fun β => (A.map (SegalGamma.segalMorphism m β)).app K)
      (hS.2 m K))
  show (ihom _).map _ = (MonoidalClosed.pre (SSet.stdSimplex.map (𝟙 ⦋0⦌))).app _ ≫ (ihom _).map _
  refine ((Category.id_comp _).symm.trans (congrArg (· ≫ _) ?_))
  exact ((congrArg (fun t => (MonoidalClosed.pre t).app _) (SSet.stdSimplex.map_id ⦋0⦌)).trans
    (congrArg (fun t : ihom Δ[0] ⟶ ihom Δ[0] => t.app _) (MonoidalClosed.pre_id _))).symm

/-- **The marked part of the markings of a change of objects is symmetric monoidal.** -/
theorem isSymmetricMonoidal_markedPart_readingMarks (hS : IsSymmetricMonoidal A)
    (hB : IsSymmetricMonoidal (repointed A (pointingTarget τ))) :
    IsSymmetricMonoidal (markedPart (repointed A (pointingTarget τ))
      (markingsProj (readingMarks (τ := τ) fun m => (hS.1 m).1))) :=
  isSymmetricMonoidal_markedPart_markings hB (isTransported_readingMarks _)
    (nonempty_unique_readingMarks _) (bijective_readingMarks_spine _)
    (bijective_readingMarks_segal _ hS)

end BraidedDualizability.FramedPart

end
