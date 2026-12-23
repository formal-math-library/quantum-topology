import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.TwoStages
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.ClassifyEnds

/-!
# Iterated morphisms of a space after classifying along the third direction

In an injectively fibrant 4-uple space of Segal lines along the third direction, the classified
1- and 2-morphisms and the 3- and 4-morphisms are weakly equivalent to the iterated morphisms of
any injectively fibrant space weakly equivalent to the classification along that direction.

## Main definitions and results

* `BraidedDualizability.BrTensModel.classifiedOne`, `classifiedTwo`, `classifiedThree`: the maps;
* `classifiedOne_app_zero`, `classifiedTwo_app_zero`, `classifiedThree_app_zero`: their vertices;
* `isLevelwiseWeakEquivalence_classifiedOne`, `isLevelwiseWeakEquivalence_classifiedTwo`,
  `isLevelwiseWeakEquivalence_classifiedThree`, `isLevelwiseWeakEquivalence_classifiedFour`.
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace BraidedDualizability.BrTensModel

open Canon Canon.MultiSimplicialSpace

local instance {X : MultiSimplicialSpace.{u} 4}
    [h : ∀ l, SSet.Quasicategory ((directionVertices 2 X).obj l)] :
    ∀ l, SSet.Quasicategory ((directionVertices (1 : Fin 3).succ X).obj l) :=
  h

local instance {X : MultiSimplicialSpace.{u} 3}
    [h : ∀ l, SSet.Quasicategory ((directionVertices 1 X).obj l)] :
    ∀ l, SSet.Quasicategory ((directionVertices (0 : Fin 2).succ X).obj l) :=
  h

/-- A weak equivalence of Kan complexes carries a contractible component to one. -/
theorem isWeakEquivalence_terminal_componentsSubcomplex {S T : SSet.{u}} [SSet.KanComplex S]
    [SSet.KanComplex T] {Φ : S ⟶ T} (hΦ : Canon.IsWeakEquivalence Φ) (x : S _⦋0⦌)
    (h : Canon.IsWeakEquivalence
      (terminal.from (componentsSubcomplex S {SSet.π₀.mk x} : SSet))) :
    Canon.IsWeakEquivalence
      (terminal.from (componentsSubcomplex T {SSet.π₀.mk (Φ.app (op ⦋0⦌) x)} : SSet)) := by
  have hs : SSet.mapπ₀ Φ (SSet.π₀.mk x) = SSet.π₀.mk (Φ.app (op ⦋0⦌) x) := SSet.mapπ₀_mk Φ x
  let a : (componentsSubcomplex S {SSet.π₀.mk x} : SSet) ⟶
      (componentsSubcomplex T {SSet.π₀.mk (Φ.app (op ⦋0⦌) x)} : SSet) :=
    componentsLift _ ((componentsSubcomplex S {SSet.π₀.mk x}).ι ≫ Φ) fun y ↦
      ((SSet.mapπ₀_mk Φ _).symm.trans ((congrArg (SSet.mapπ₀ Φ)
        (π₀_mk_mem_of_componentsSubcomplex {SSet.π₀.mk x} y)).trans hs) :)
  have ha : Canon.IsWeakEquivalence a :=
    isWeakEquivalence_componentsLift hΦ (S := {SSet.π₀.mk x})
      (T := {SSet.π₀.mk (Φ.app (op ⦋0⦌) x)})
      (fun c ↦ ⟨fun hc ↦ (congrArg (SSet.mapπ₀ Φ) hc).trans hs,
        fun hc ↦ hΦ.bijective_mapπ₀.1 (hc.trans hs.symm)⟩) (componentsLift_ι _ _ _)
  refine (IsWeakEquivalence.comp_iff_right ha).1 ?_
  rw [terminal.comp_from]
  exact h

/-- A composite of levelwise weak equivalences is one. -/
theorem isLevelwiseWeakEquivalence_comp {n : ℕ} {A B C : MultiSimplicialSpace.{u} n} {φ : A ⟶ B}
    {ψ : B ⟶ C} (hφ : IsLevelwiseWeakEquivalence φ) (hψ : IsLevelwiseWeakEquivalence ψ) :
    IsLevelwiseWeakEquivalence (φ ≫ ψ) := fun l ↦ (hφ l).comp (hψ l)

/-- An isomorphism is a levelwise weak equivalence. -/
theorem isLevelwiseWeakEquivalence_of_isIso {n : ℕ} {A B : MultiSimplicialSpace.{u} n} (φ : A ⟶ B)
    [IsIso φ] :
    IsLevelwiseWeakEquivalence φ := fun l ↦ IsWeakEquivalence.of_isIso (φ.app l)

/-- To prove a property of the value of a composite with a map of morphisms at dimension one, prove
it of the value of the map. The dimensions are numerals, so that the applications below agree with
their statements argument by argument. -/
theorem of_comp_mapHom_one {A : MultiSimplicialSpace.{u} 1}
    {Z Y : MultiSimplicialSpace.{u} 2} (F : Z ⟶ Y) {a b : Z.Object} (φ : A ⟶ Hom a b)
    {ψ : A ⟶ Hom (a.map F) (b.map F)} (h : ψ = φ ≫ mapHom (n := 1) F a b)
    {k : MultiSimplex 1} {l : SimplexCategoryᵒᵖ} (e : (A.obj (op k)).obj l)
    {P : (Y.obj (op ((MultiSimplex.cons 1).obj (⦋1⦌, k)))).obj l → Prop}
    (hP : ∀ z : (Z.obj (op ((MultiSimplex.cons 1).obj (⦋1⦌, k)))).obj l,
      z = ((φ.app (op k)).app l e).1 →
      P ((F.app (op ((MultiSimplex.cons 1).obj (⦋1⦌, k)))).app l z)) :
    P ((ψ.app (op k)).app l e).1 := by
  subst h
  exact hP _ rfl

/-- To prove a property of the value of a composite with a map of morphisms at dimension two, prove
it of the value of the map. -/
theorem of_comp_mapHom_two {A : MultiSimplicialSpace.{u} 2}
    {Z Y : MultiSimplicialSpace.{u} 3} (F : Z ⟶ Y) {a b : Z.Object} (φ : A ⟶ Hom a b)
    {ψ : A ⟶ Hom (a.map F) (b.map F)} (h : ψ = φ ≫ mapHom (n := 2) F a b)
    {k : MultiSimplex 2} {l : SimplexCategoryᵒᵖ} (e : (A.obj (op k)).obj l)
    {P : (Y.obj (op ((MultiSimplex.cons 2).obj (⦋1⦌, k)))).obj l → Prop}
    (hP : ∀ z : (Z.obj (op ((MultiSimplex.cons 2).obj (⦋1⦌, k)))).obj l,
      z = ((φ.app (op k)).app l e).1 →
      P ((F.app (op ((MultiSimplex.cons 2).obj (⦋1⦌, k)))).app l z)) :
    P ((ψ.app (op k)).app l e).1 := by
  subst h
  exact hP _ rfl

section

variable {X W : MultiSimplicialSpace.{u} 4}
  [∀ l, SSet.Quasicategory ((directionVertices 2 X).obj l)]
  (v : classify 2 X ⟶ W) (x y : X.Object)

/-- The classified 1-morphisms, into the morphisms of the space after classifying. -/
noncomputable def classifiedOne : classify 1 (Hom x y) ⟶
    Hom ((classifyObject 2 x).map v) ((classifyObject 2 y).map v) :=
  classifyHom (1 : Fin 3) x y ≫ mapHom v _ _

variable [∀ (a b : X.Object) l, SSet.Quasicategory ((directionVertices 1 (Hom a b)).obj l)]
  (M N : (Hom x y).Object)

/-- The classified 2-morphisms, into those of the space after classifying. -/
noncomputable def classifiedTwo : classify 0 (Hom M N) ⟶
    Hom ((classifyObject 1 M).map (classifiedOne v x y))
      ((classifyObject 1 N).map (classifiedOne v x y)) :=
  classifyHom (0 : Fin 2) M N ≫ mapHom (classifiedOne v x y) _ _

variable [∀ (a b : X.Object) (f g : (Hom a b).Object) l,
    SSet.Quasicategory ((directionVertices 0 (Hom f g)).obj l)]
  (hX : IsInjectivelyFibrant X) (f g : (Hom M N).Object)

/-- The 3-morphisms, into those of the space after classifying. -/
noncomputable def classifiedThree : Hom f g ⟶
    Hom ((classifyObject 0 f).map (classifiedTwo v x y M N))
      ((classifyObject 0 g).map (classifiedTwo v x y M N)) :=
  homToClassify f g (isInjectivelyFibrant_hom M N (isInjectivelyFibrant_hom x y hX)) ≫
    mapHom (classifiedTwo v x y M N) _ _

omit [∀ (a b : X.Object) (f g : (Hom a b).Object) l,
    SSet.Quasicategory ((directionVertices 0 (Hom f g)).obj l)] in
/-- The classified morphism of a vertex goes to the vertex it gives in the space. -/
theorem classifiedOne_app_zero {k : MultiSimplex 3}
    (z : ((classify 1 (Hom x y)).obj (op k)) _⦋0⦌) (e : ((Hom x y).obj (op k)) _⦋0⦌)
    (hz : z.1 = ihomVertex (selfSimplex 1 e))
    (w : ((classify 2 X).obj (op ((MultiSimplex.cons 3).obj (⦋1⦌, k)))) _⦋0⦌)
    (hw : w.1 = ihomVertex (selfSimplex 2 (k := (MultiSimplex.cons 3).obj (⦋1⦌, k)) e.1)) :
    (((classifiedOne v x y).app (op k)).app (op ⦋0⦌) z).1 =
      (v.app (op ((MultiSimplex.cons 3).obj (⦋1⦌, k)))).app (op ⦋0⦌) w :=
  congrArg ((v.app _).app (op ⦋0⦌))
    (Subtype.ext ((classifyHom_app_vertex (1 : Fin 3) x y z e hz).trans hw.symm))

/-- The classified 2-morphism of a vertex goes to the vertex it gives in the space. -/
theorem classifiedTwo_app_zero {k : MultiSimplex 2}
    (z : ((classify 0 (Hom M N)).obj (op k)) _⦋0⦌) (e : ((Hom M N).obj (op k)) _⦋0⦌)
    (hz : z.1 = ihomVertex (selfSimplex 0 e))
    (w : ((classify 2 X).obj (op ((MultiSimplex.cons 3).obj
      (⦋1⦌, (MultiSimplex.cons 2).obj (⦋1⦌, k))))) _⦋0⦌)
    (hw : w.1 = ihomVertex (selfSimplex 2
      (k := (MultiSimplex.cons 3).obj (⦋1⦌, (MultiSimplex.cons 2).obj (⦋1⦌, k))) e.1.1)) :
    (((classifiedTwo v x y M N).app (op k)).app (op ⦋0⦌) z).1.1 =
      (v.app (op ((MultiSimplex.cons 3).obj (⦋1⦌, (MultiSimplex.cons 2).obj (⦋1⦌, k))))).app
        (op ⦋0⦌) w :=
  of_comp_mapHom_two (Z := classify (n := 3) 1 (Hom x y)) (classifiedOne v x y)
    (classifyHom (0 : Fin 2) M N) (ψ := classifiedTwo v x y M N) rfl z
    (P := fun t ↦ t.1 = (v.app (op ((MultiSimplex.cons 3).obj (⦋1⦌,
      (MultiSimplex.cons 2).obj (⦋1⦌, k))))).app (op ⦋0⦌) w)
    fun z' hz' ↦ classifiedOne_app_zero v x y z' e.1
      ((congrArg Subtype.val hz').trans (classifyHom_app_vertex (0 : Fin 2) M N z e hz)) w hw

/-- A 3-morphism goes to the vertex it gives in the space. -/
theorem classifiedThree_app_zero {k : MultiSimplex 1} (e : ((Hom f g).obj (op k)) _⦋0⦌)
    (w : ((classify 2 X).obj (op ((MultiSimplex.cons 3).obj (⦋1⦌,
      (MultiSimplex.cons 2).obj (⦋1⦌, (MultiSimplex.cons 1).obj (⦋1⦌, k)))))) _⦋0⦌)
    (hw : w.1 = ihomVertex (selfSimplex 2 (k := (MultiSimplex.cons 3).obj (⦋1⦌,
      (MultiSimplex.cons 2).obj (⦋1⦌, (MultiSimplex.cons 1).obj (⦋1⦌, k)))) e.1.1.1)) :
    (((classifiedThree v x y M N hX f g).app (op k)).app (op ⦋0⦌) e).1.1.1 =
      (v.app (op ((MultiSimplex.cons 3).obj (⦋1⦌, (MultiSimplex.cons 2).obj
        (⦋1⦌, (MultiSimplex.cons 1).obj (⦋1⦌, k)))))).app (op ⦋0⦌) w :=
  of_comp_mapHom_one (Z := classify (n := 2) (0 : Fin 2) (Hom (n := 2) M N))
    (classifiedTwo v x y M N)
    (homToClassify f g (isInjectivelyFibrant_hom M N (isInjectivelyFibrant_hom x y hX)))
    (ψ := classifiedThree v x y M N hX f g) rfl e
    (P := fun t ↦ t.1.1 = (v.app (op ((MultiSimplex.cons 3).obj (⦋1⦌, (MultiSimplex.cons 2).obj
      (⦋1⦌, (MultiSimplex.cons 1).obj (⦋1⦌, k)))))).app (op ⦋0⦌) w)
    fun z hz ↦ classifiedTwo_app_zero v x y M N z e.1 ((congrArg Subtype.val hz).trans
      ((homToClassify_app_zero f g
        (isInjectivelyFibrant_hom M N (isInjectivelyFibrant_hom x y hX)) (op k) e).trans
        (congrArg ihomVertex (yonedaEquiv_symm_sliceVerticesIso _ (op k) e.1)))) w hw

variable (hv : IsLevelwiseWeakEquivalence v) (hW : IsInjectivelyFibrant W)
  (hS : IsSegalAlong 2 X) (hE : HasFibrantEnds (classify 2 X))

omit [∀ (a b : X.Object) l, SSet.Quasicategory ((directionVertices 1 (Hom a b)).obj l)]
  [∀ (a b : X.Object) (f g : (Hom a b).Object) l,
    SSet.Quasicategory ((directionVertices 0 (Hom f g)).obj l)] in
include hX hv hW hS hE in
/-- The classified 1-morphisms are weakly equivalent to those of the space after classifying. -/
theorem isLevelwiseWeakEquivalence_classifiedOne :
    IsLevelwiseWeakEquivalence (classifiedOne v x y) :=
  -- The source is spelled as in `hE`, so that the hypotheses agree argument by argument.
  isLevelwiseWeakEquivalence_comp (@isLevelwiseWeakEquivalence_of_isIso _ _ _ _
      (isIso_classifyHom (i := (1 : Fin 3)) (x := x) (y := y) hX hS))
    (isLevelwiseWeakEquivalence_mapHom_of_fibrant (n := 3) (Z := classify (n := 3 + 1) 2 X) hv
      (kanComplex_classify hS) hE hW _ _)

variable (hE₁ : HasFibrantEnds (classify 1 (Hom x y)))

omit [∀ (a b : X.Object) (f g : (Hom a b).Object) l,
    SSet.Quasicategory ((directionVertices 0 (Hom f g)).obj l)] in
include hX hv hW hS hE hE₁ in
/-- The classified 2-morphisms are weakly equivalent to those of the space after classifying. -/
theorem isLevelwiseWeakEquivalence_classifiedTwo :
    IsLevelwiseWeakEquivalence (classifiedTwo v x y M N) :=
  isLevelwiseWeakEquivalence_comp (@isLevelwiseWeakEquivalence_of_isIso _ _ _ _
      (isIso_classifyHom (i := (0 : Fin 2)) (x := M) (y := N)
        (isInjectivelyFibrant_hom x y hX) (isSegalAlong_hom hX (j := 1) hS x y)))
    (isLevelwiseWeakEquivalence_mapHom_of_fibrant (n := 2)
      (Z := classify (n := 2 + 1) 1 (Hom x y))
      (isLevelwiseWeakEquivalence_classifiedOne v x y hX hv hW hS hE)
      (kanComplex_classify (isSegalAlong_hom hX (j := 1) hS x y))
      hE₁ (isInjectivelyFibrant_hom _ _ hW) _ _)

include hv hW hS hE hE₁ in
/-- The 3-morphisms are weakly equivalent to those of the space after classifying. -/
theorem isLevelwiseWeakEquivalence_classifiedThree :
    IsLevelwiseWeakEquivalence (classifiedThree v x y M N hX f g) :=
  have hH := isSegalAlong_hom (isInjectivelyFibrant_hom x y hX) (j := 0)
    (isSegalAlong_hom hX (j := 1) hS x y) M N
  isLevelwiseWeakEquivalence_comp
    (isLevelwiseWeakEquivalence_homToClassify f g _ hH.isSegalSpace_slice)
    (isLevelwiseWeakEquivalence_mapHom_of_fibrant (n := 1)
      (Z := classify (n := 1 + 1) 0 (Hom M N))
      (isLevelwiseWeakEquivalence_classifiedTwo v x y M N hX hv hW hS hE hE₁)
      (kanComplex_classify hH) (hasFibrantEnds_classify hH)
      (isInjectivelyFibrant_hom _ _ (isInjectivelyFibrant_hom _ _ hW)) _ _)

include hv hW hS hE hE₁ in
/-- The 4-morphisms are weakly equivalent to those of the space after classifying. -/
theorem isLevelwiseWeakEquivalence_classifiedFour (α β : (Hom f g).Object) :
    IsLevelwiseWeakEquivalence (mapHom (classifiedThree v x y M N hX f g) α β) :=
  have hF := isInjectivelyFibrant_hom f g
    (isInjectivelyFibrant_hom M N (isInjectivelyFibrant_hom x y hX))
  isLevelwiseWeakEquivalence_mapHom_of_fibrant
    (isLevelwiseWeakEquivalence_classifiedThree v x y M N hX f g hv hW hS hE hE₁)
    hF.kanComplex_obj (fun l ↦ fibration_source_target hF l.unop)
    (isInjectivelyFibrant_hom _ _ (isInjectivelyFibrant_hom _ _ (isInjectivelyFibrant_hom _ _ hW)))
    α β

end

end BraidedDualizability.BrTensModel
