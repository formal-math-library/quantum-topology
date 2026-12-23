import Canon.Lemmas.CobordismProgram.HalfDualizable.OrderedAdjointOnlyIf
import Canon.Lemmas.StandardForms.AnySize.OnObjectsLevels
import Canon.Lemmas.StandardForms.AnySize.OnObjectsMap

/-!
# Tests for the full sub-(∞,2)-category on a family of objects

* On two objects of a small 2-uple simplicial space it is the full sub-(∞,2)-category of
  `CobordismProgram.twoObjects`, with the same labelled arrows.
* Its objects are the labels, with no loops, and its spaces of arrows, with their 2-morphisms, are
  those of the ambient space between the labelled objects.
* In the nerve of a category with ordered hom-sets the 2-morphisms between labelled arrows are the
  inequalities.
* Over a 2-uple Segal space it satisfies both Segal conditions.
* Forgetting the labels takes a labelled arrow to the arrow, and is an isomorphism when the labels are
  all the objects and these have only constant paths.
* Two labels of one object stay two objects: labelled arrows with different labels are different.
* A map of 2-uple simplicial spaces and a map of indices induce a map, which takes labelled arrows to
  labelled arrows and is a weak equivalence if the first is one and the second is a bijection.
-/

namespace StandardForms.AnySize.OnObjectsSanity

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat
open HigherCat.NUpleSimplicialSpace (truncation objMap homSpaceMapOfEq)
open CobordismProgram.HalfDualizableTarget

universe w

/-- On two objects of a small 2-uple simplicial space this is the small notion. -/
theorem onObjects_eq_twoObjects (X : NUpleSimplicialSpace.{0} 2) (x : Fin 2 → X.Obj) :
    onObjects X x = CobordismProgram.twoObjects X x :=
  rfl

/-- Between two objects of a small 2-uple simplicial space labelled arrows are the small ones. -/
theorem labelledArrow_eq_small (X : NUpleSimplicialSpace.{0} 2)
    (x : Fin 2 → ((truncation 1 1).obj X).Obj) (i j : Fin 2)
    (f : (((truncation 1 1).obj X).homSpace (x i) (x j)).Obj) :
    labelledArrow X x i j f = CobordismProgram.labelledArrow X x i j f :=
  rfl

/-- The full sub-(∞,2)-category on two objects of the nerve of a category with ordered hom-sets. -/
noncomputable abbrev orderedPair {C : OrderedCat} (a b : C) :
    SimplicialObject (SimplicialObject SSet.{0}) :=
  onObjects (orderedNerve.obj C) fun p => ofTruncObj _ (![truncPoint a, truncPoint b] p)

/-- The 2-morphisms are those of the ambient space: in the nerve of a category with ordered hom-sets
there is one from a labelled arrow to another exactly when the first morphism is at most the
second. -/
theorem exists_twoMorphism_iff_le {C : OrderedCat} {a b : C} (l l' : a ⟶ b) :
    (∃ z : (((orderedPair a b) _⦋1⦌) _⦋1⦌) _⦋0⦌,
      (((orderedPair a b) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) z =
          labelledArrow _ ![truncPoint a, truncPoint b] 0 1 (truncArrow l) ∧
        (((orderedPair a b) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) z =
          labelledArrow _ ![truncPoint a, truncPoint b] 0 1 (truncArrow l')) ↔ l ≤ l' := by
  constructor
  · rintro ⟨z, h₀, h₁⟩
    have hs : ∀ (m : a ⟶ b) (t : Fin 2),
        (((orderedPair a b) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ t).op).app (op ⦋0⦌) z =
          labelledArrow _ ![truncPoint a, truncPoint b] 0 1 (truncArrow m) →
        strictForm (labelPoints_isAt a b) (a := ⦋1⦌) (b := ⦋1⦌) z ⋙
            ChainCat.restrict (labelCat C ![a, b]) (SimplexCategory.const ⦋0⦌ ⦋1⦌ t) =
          chainEdge (D := labelCat C ![a, b]) (x := (0 : Fin 2)) (y := (1 : Fin 2))
            (InducedCategory.homMk m) := fun m t h =>
      (strictForm_obj_map (labelPoints_isAt a b) _ z).symm.trans ((congrArg (strictForm _) h).trans
        (strictForm_eq _ (congrArg SSet.π₀.mk (labelledArrow_truncArrow_zero_one m).symm)))
    exact le_of_restrict_eq (D := labelCat C ![a, b]) (X := (0 : Fin 2)) (Y := (1 : Fin 2))
      (hs l 0 h₀) (hs l' 1 h₁)
  · intro h
    let L := (labelledChains _ ![a, b] _ (labelPoints_isAt a b)).app (op ⦋1⦌)
    let c : (((doubleNerve (labelCat C ![a, b])) _⦋1⦌) _⦋1⦌) _⦋0⦌ := ComposableArrows.mk₁
      (stepChainHom (D := labelCat C ![a, b]) (x := (0 : Fin 2)) (y := (1 : Fin 2))
        (f := InducedCategory.homMk l) (g := InducedCategory.homMk l') h)
    have hc : ∀ (m : a ⟶ b) (t : Fin 2), ![l, l'] t = m →
        (((orderedPair a b) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ t).op).app (op ⦋0⦌)
            ((L.app (op ⦋1⦌)).app (op ⦋0⦌) c) =
          labelledArrow _ ![truncPoint a, truncPoint b] 0 1 (truncArrow m) := by
      rintro m t rfl
      refine Eq.trans ?_ (labelledArrow_truncArrow_zero_one _).symm
      refine (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) c)
        (L.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ t).op)).symm.trans
          (congrArg ((L.app (op ⦋0⦌)).app (op ⦋0⦌)) ?_)
      refine ComposableArrows.ext₁ rfl rfl (Eq.trans ?_
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
      refine ChainCat.hom_ext fun _ => ?_
      revert t
      exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
    exact ⟨_, hc l 0 rfl, hc l' 1 rfl⟩

variable (X : NUpleSimplicialSpace.{w} 2) {ι : Type w} (x : ι → X.Obj)

/-- The objects are the labels, with no loops: at every level with first index `0` forgetting the
point and the path is a weak equivalence onto the discrete space of labels. -/
theorem isWeakEquivalence_labels (b : SimplexCategory) :
    IsWeakEquivalence (onObjectsLabel X x b) :=
  isWeakEquivalence_onObjects_labels X x b

/-- The spaces of arrows are those of the ambient space: the arrows with the labels `i` and `j` at
their ends are the fibre over that pair of labels, and in every degree `b` of the second direction
this fibre is the space of arrows from `x i` to `x j`, by the map that keeps the arrow and its two
paths. -/
theorem isPullback_onObjectsHom (i j : ι) (b : SimplexCategory) :
    IsPullback (onObjectsHom X x i j b) (hoPullback.snd _ _) (onObjectsLabels X x b)
        (labelPair i j) ∧
      onObjectsHom X x i j b ≫ ((onObjects.forget X x).app (op ⦋1⦌)).app (op b) =
        hoPullback.fst _ _ ∧
      ∀ {b' : SimplexCategory} (θ : b' ⟶ b),
        onObjectsHom X x i j b ≫ ((onObjects X x) _⦋1⦌).map θ.op =
          (X.homSpace (x i) (x j)).map (Quiver.Hom.op fun _ : Fin 1 => θ) ≫
            onObjectsHom X x i j b' := by
  refine ⟨AnySize.isPullback_onObjectsHom X x i j b, ?_,
    fun θ => onObjectsHom_naturality X x i j θ⟩
  rw [onObjects.forget_app_app]
  exact (hoPullback.map_fst _ _ _ _ _).trans (Category.comp_id _)

/-- Over a 2-uple Segal space the Segal condition holds in both directions. -/
theorem isSegalSpace_onObjects (hX : IsNUpleSegal X) :
    (∀ a, IsSegalSpace ((onObjects X x).obj a)) ∧ ∀ b, IsSegalSpace ((onObjects X x).flip.obj b) :=
  ⟨isSegalSpace_onObjects_obj x hX, isSegalSpace_onObjects_flip_obj x hX⟩

/-- Forgetting the labels takes a labelled arrow to the arrow. -/
theorem forget_labelledArrow (x : ι → ((truncation 1 1).obj X).Obj) (i j : ι)
    (f : (((truncation 1 1).obj X).homSpace (x i) (x j)).Obj) :
    (((onObjects.forget X fun p => ofTruncObj X (x p)).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        (labelledArrow X x i j f) =
      (X.map (CobordismProgram.levelRelabel ⦋1⦌).op).app (op ⦋0⦌)
        ((hoPullback.fst _ _).app (op ⦋0⦌) f) :=
  onObjects.forget_labelledArrow X x i j f

/-- When the labels are all the objects, and these have only constant paths, the full
sub-(∞,2)-category on the labels is everything. -/
theorem isIso_forget (h₀ : ∀ k, HasConstantPaths ((((splitFirst 1).obj X).obj (op ⦋0⦌)).obj k))
    (hb : ∀ k, IsIso ((labelPoints X x).app k)) : IsIso (onObjects.forget X x) :=
  onObjects.isIso_forget X x h₀ hb

/-- Two labels of one object stay two objects: changing the label at one end of an arrow changes
it. -/
theorem labelledArrow_ne (x : ((truncation 1 1).obj X).Obj)
    (f : (((truncation 1 1).obj X).homSpace x x).Obj) {i j : ι} (hij : i ≠ j) :
    labelledArrow X (fun _ : ι => x) i j f ≠ labelledArrow X (fun _ : ι => x) j j f := fun h =>
  hij (labels_eq_of_labelledArrow_eq X h).1

/-- The map induced by a map of 2-uple simplicial spaces and a map of the indices takes a labelled
arrow to its image, with the images of the labels. -/
theorem map_labelledArrow {Y : NUpleSimplicialSpace.{w} 2} (f : X ⟶ Y) {κ : Type w} (σ : ι → κ)
    {x : ι → ((truncation 1 1).obj X).Obj} {y : κ → ((truncation 1 1).obj Y).Obj}
    (h : ∀ i, objMap ((truncation 1 1).map f) (x i) = y (σ i)) (i j : ι)
    (u : (((truncation 1 1).obj X).homSpace (x i) (x j)).Obj) :
    (((onObjects.map f σ (a := fun i => ofTruncObj X (x i)) (b := fun i => ofTruncObj Y (y i))
        fun i => (objMap_ofTruncObj f (x i)).trans (congrArg _ (h i))).app (op ⦋1⦌)).app
          (op ⦋0⦌)).app (op ⦋0⦌) (labelledArrow X x i j u) =
      labelledArrow Y y (σ i) (σ j)
        (objMap (homSpaceMapOfEq ((truncation 1 1).map f) (h i) (h j)) u) :=
  onObjects.map_labelledArrow f σ h i j u

/-- A levelwise weak equivalence of 2-uple simplicial spaces with Kan complexes as levels induces a
levelwise weak equivalence of the full sub-(∞,2)-categories on a family and on its images. -/
theorem isWeakEquivalence_map {Y : NUpleSimplicialSpace.{w} 2} (f : X ⟶ Y)
    (kX : ∀ M, SSet.KanComplex (X.obj M)) (kY : ∀ M, SSet.KanComplex (Y.obj M))
    (hf : ∀ M, IsWeakEquivalence (f.app M)) (i j : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (((onObjects.map f id (a := x) (b := fun p => objMap f (x p))
      fun _ => rfl).app i).app j) :=
  onObjects.isWeakEquivalence_map f id _ kX kY hf Function.bijective_id i j

end StandardForms.AnySize.OnObjectsSanity
