/-
Tests for the symmetric monoidal higher categories presented by quasicategories.
-/
import Canon.HigherCat.GammaComplete.Sanity
import Canon.InfinityCat.GammaClassifyingDiagram.Sanity
import Canon.Lemmas.CobordismLurie.RecursiveAdjoints.BarExtension
import Canon.Lemmas.HigherCat.GammaNerve
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.InfinityCat.RelativeTensor.Invariance
import Canon.Lemmas.Links3.HigherCategory.NerveProduct
import Canon.Published3.HigherCategory.Monoidal
import Canon.Published3.SegalSpace.GammaObject.Sanity

/-!
# Tests for `Published3.MonoidalHigherCategory`

* The complete Segal space in the first direction of `C⟨1⟩`, at the index `0` in the other
  directions, is the classifying diagram of the underlying `(∞, 1)`-category.
* The classifying diagrams turn the span of the tensor product into the multiplication of the
  symmetric monoidal complete Segal space, and its first leg into a weak equivalence.
* A symmetric monoidal higher category has a unit, any two choices of a unit give equivalent units,
  and all structure maps preserve them.  The tensor product is commutative, and tensoring an object
  with a unit gives the object back.
* Example: a symmetric monoidal category in Segal's form.  Its underlying `(∞, 1)`-category is its
  nerve.
* Example: an ordered commutative monoid, written additively.  The tensor product of the objects `x`
  and `y` is `x + y`, and the unit is `0`.
* Non-example: a constant functor at a set with two elements, which would have two different units.
-/

namespace Published3.MonoidalHigherCategorySanity

universe u

open CategoryTheory Opposite Simplicial Limits HigherCat InfinityCat MonoidalHigherCategory
open InfinityCat.GammaClassifyingDiagramSanity

/-! ### The complete Segal spaces of a diagram of quasicategories -/

section Values

variable {m : ℕ} (E : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u})

/-- Property: the level at `(k₀, …, k_m)` of the simplicial space that a diagram `E` presents is the
level at `k₀` of the classifying diagram of `E(k₁, …, k_m)`. -/
theorem classifyingSpaces_obj_obj (k : Fin (m + 1) → SimplexCategory) :
    ((classifyingSpaces m).obj E).obj (op k) =
      (classifyingDiagram (E.obj (op (Fin.tail k)))).obj (op (k 0)) :=
  rfl

/-- Property: for the constant diagram at a quasicategory the simplicial space is constant in the
last direction. -/
theorem classifyingSpaces_const (m : ℕ) (X : SSet.{u}) :
    (classifyingSpaces (m + 1)).obj ((Functor.const _).obj X) =
      ((classifyingSpaces m).obj ((Functor.const _).obj X)).extension :=
  rfl

/-- Property: the nerve of a category presents a complete `(m + 1)`-fold Segal space. -/
theorem isCompleteNFoldSegal_classifyingSpaces_const (D : Type u) [SmallCategory D] (m : ℕ) :
    IsCompleteNFoldSegal ((classifyingSpaces m).obj ((Functor.const _).obj (nerve D))) := by
  induction m with
  | zero =>
    refine (classifyingSegalSpace_nerve_isCompleteNFoldSegal D).of_iso
      (NatIso.ofComponents (fun k ↦ Iso.refl _) fun f ↦ ?_)
    simp [classifyingSpaces]
  | succ m ih => exact CobordismLurie.isCompleteNFoldSegal_extension ih

end Values

/-! ### The underlying category and the tensor product -/

section Structure

variable {m : ℕ} (C : MonoidalHigherCategory.{u} m)

/-- Property: the underlying `(∞, 1)`-category of the symmetric monoidal higher category that a
functor `D` gives is the value of `D` at `⟨1⟩` and the index `0` in the other directions. -/
theorem underlying_mk (D : SegalGamma ⥤ (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u})
    (h : ∀ k l, SSet.Quasicategory ((D.obj k).obj l))
    (h' : IsSymmetricMonoidalComplete (D ⋙ classifyingSpaces m)) :
    (⟨D, h, h'⟩ : MonoidalHigherCategory.{u} m).underlying =
      (D.obj (1 : ℕ)).obj (op fun _ ↦ ⦋0⦌) :=
  rfl

/-- Property: the complete Segal space in the first direction of `C⟨1⟩` is the classifying diagram
of the underlying `(∞, 1)`-category. -/
theorem obj_one_obj_cons_zeroIndex (k : SimplexCategory) :
    ((C.diagram ⋙ classifyingSpaces m).obj (1 : ℕ)).obj (op (Fin.cons k (zeroIndex m))) =
      (classifyingDiagram C.underlying).obj (op k) :=
  rfl

/-- Property: the underlying `(∞, 1)`-category is a quasicategory. -/
theorem quasicategory_underlying : SSet.Quasicategory C.underlying :=
  C.quasicategory _ _

/-- Property: the components of the first leg of the tensor product are the maps that the Segal
morphisms induce. -/
theorem tensor_fst_comp_π (i : Fin 2) : C.tensor.map WalkingSpan.Hom.fst ≫ Pi.π _ i =
    C.diagram.map (SegalGamma.segalMorphism 2 i) :=
  Pi.lift_π _ _

/-- Property: the tensor product is commutative: the map of `C⟨2⟩` that exchanges the two factors
keeps the product. -/
theorem map_swap_comp_tensor (s : @Quiver.Hom SegalGamma _ (2 : ℕ) (2 : ℕ))
    (h₁ : s.hom.toFun (1 : Fin 3) = (2 : Fin 3)) (h₂ : s.hom.toFun (2 : Fin 3) = (1 : Fin 3)) :
    (∀ i : Fin 2, C.diagram.map s ≫ C.tensor.map WalkingSpan.Hom.fst ≫ Pi.π _ i =
      C.tensor.map WalkingSpan.Hom.fst ≫ Pi.π _ i.rev) ∧
      C.diagram.map s ≫ C.tensor.map WalkingSpan.Hom.snd = C.tensor.map WalkingSpan.Hom.snd := by
  have h (f g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ))
      (e₁ : f.hom.toFun (2 : Fin 3) = g.hom.toFun (1 : Fin 3))
      (e₂ : f.hom.toFun (1 : Fin 3) = g.hom.toFun (2 : Fin 3)) :
      C.diagram.map s ≫ C.diagram.map f = C.diagram.map g := by
    refine (C.diagram.map_comp s f).symm.trans (congrArg _ ?_)
    refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun j ↦ ?_))
    change f.hom.toFun (s.hom.toFun j) = _
    fin_cases j
    · exact (congrArg _ s.hom.map_point).trans (f.hom.map_point.trans g.hom.map_point.symm)
    · exact (congrArg _ h₁).trans e₁
    · exact (congrArg _ h₂).trans e₂
  refine ⟨fun i ↦ ?_, h _ _ rfl rfl⟩
  refine (congrArg (C.diagram.map s ≫ ·) (tensor_fst_comp_π C i)).trans
    ((h _ _ ?_ ?_).trans (tensor_fst_comp_π C i.rev).symm) <;> fin_cases i <;> rfl

/-- The classifying diagrams of a diagram of quasicategories keep its products. -/
theorem isIso_piComparison_classifyingSpaces (E : Fin 2 → (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) :
    IsIso (piComparison (classifyingSpaces m) E) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro K
  let V := (evaluation (Fin (m + 1) → SimplexCategory)ᵒᵖ SSet.{u}).obj K
  let W := (evaluation (Fin m → SimplexCategory)ᵒᵖ SSet.{u}).obj (op (Fin.tail K.unop))
  let ψ := Pi.lift fun i ↦ (classifyingSegalSpace.map
    (Pi.π (fun i ↦ W.obj (E i)) i)).app (op fun _ ↦ K.unop 0)
  have hψ : IsIso ψ := FurtherTheory.isIso_piComparison_classifyingSegalSpace _ _
  have h₁ (i : Fin 2) : (V.map (piComparison (classifyingSpaces m) E) ≫
      piComparison V (fun i ↦ (classifyingSpaces m).obj (E i))) ≫ Pi.π _ i =
        V.map ((classifyingSpaces m).map (Pi.π E i)) := by
    rw [Category.assoc, piComparison_comp_π, ← V.map_comp, piComparison_comp_π]
  have h₂ (i : Fin 2) : ((classifyingSegalSpace.map (piComparison W E)).app
      (op fun _ ↦ K.unop 0) ≫ ψ) ≫ Pi.π _ i =
        (classifyingSegalSpace.map (W.map (Pi.π E i))).app (op fun _ ↦ K.unop 0) := by
    rw [Category.assoc, Pi.lift_π, ← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp,
      piComparison_comp_π]
  have h : IsIso ((classifyingSegalSpace.map (piComparison W E)).app (op fun _ ↦ K.unop 0) ≫ ψ) :=
    inferInstance
  have e : V.map (piComparison (classifyingSpaces m) E) ≫
      piComparison V (fun i ↦ (classifyingSpaces m).obj (E i)) =
        (classifyingSegalSpace.map (piComparison W E)).app (op fun _ ↦ K.unop 0) ≫ ψ :=
    Pi.hom_ext _ _ fun i ↦ (h₁ i).trans (h₂ i).symm
  have h' : IsIso (V.map (piComparison (classifyingSpaces m) E) ≫
      piComparison V (fun i ↦ (classifyingSpaces m).obj (E i))) := e ▸ h
  exact IsIso.of_isIso_comp_right (V.map (piComparison (classifyingSpaces m) E))
    (piComparison V fun i ↦ (classifyingSpaces m).obj (E i))

/-- Property: the classifying diagrams turn the tensor product into the multiplication of the
symmetric monoidal complete Segal space that they form. -/
theorem mul_comp_classifyingSpaces :
    (GammaObject.mul (C.diagram ⋙ classifyingSpaces m)).map WalkingSpan.Hom.fst =
        (classifyingSpaces m).map (C.tensor.map WalkingSpan.Hom.fst) ≫
          piComparison (classifyingSpaces m) (fun _ ↦ C.diagram.obj (1 : ℕ)) ∧
      (GammaObject.mul (C.diagram ⋙ classifyingSpaces m)).map WalkingSpan.Hom.snd =
        (classifyingSpaces m).map (C.tensor.map WalkingSpan.Hom.snd) := by
  refine ⟨Pi.hom_ext _ _ fun i ↦ (Pi.lift_π _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm),
    rfl⟩
  refine (congrArg (classifyingSpaces m).map (tensor_fst_comp_π C i)).symm.trans
    (((classifyingSpaces m).map_comp _ _).trans (congrArg _ ?_))
  exact (piComparison_comp_π (classifyingSpaces m) (fun _ ↦ C.diagram.obj (1 : ℕ)) i).symm

/-- Property: the first leg of the tensor product is an equivalence: its classifying diagrams are
levelwise weak equivalences. -/
theorem isWeakEquivalence_tensor_fst (K : (Fin (m + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence
      (((classifyingSpaces m).map (C.tensor.map WalkingSpan.Hom.fst)).app K) := by
  have := isIso_piComparison_classifyingSpaces fun _ : Fin 2 ↦ C.diagram.obj (1 : ℕ)
  have h := GammaObjectSanity.isWeakEquivalence_mul_fst _ C.isSymmetricMonoidalComplete.1 K
  rw [(mul_comp_classifyingSpaces C).1] at h
  exact (isWeakEquivalence_of_isIso ((piComparison (classifyingSpaces m)
    fun _ : Fin 2 ↦ C.diagram.obj (1 : ℕ)).app K)).of_comp_right h

end Structure

/-! ### Units -/

section Units

variable {m : ℕ} (C : MonoidalHigherCategory.{u} m)

/-- Property: the maps that maps of pointed sets induce preserve the units. -/
theorem map_app_unit (e : C.UnitPoint) {k k' : SegalGamma} (f : k ⟶ k')
    (l : (Fin m → SimplexCategory)ᵒᵖ) :
    ((C.diagram.map f).app l).app _ (C.unit e k l) = C.unit e k' l := by
  have h : SegalGamma.unitHom k ≫ f = SegalGamma.unitHom k' := SegalGamma.hom_zero_ext _ _
  rw [unit, unit, ← h, C.diagram.map_comp]
  rfl

/-- Property: the structure maps of the diagrams of quasicategories preserve the units. -/
theorem obj_map_unit (e : C.UnitPoint) (k : SegalGamma) {l l' : (Fin m → SimplexCategory)ᵒᵖ}
    (θ : l ⟶ l') : ((C.diagram.obj k).map θ).app _ (C.unit e k l) = C.unit e k l' := by
  have h : (toZero l.unop).op ≫ θ = (toZero l'.unop).op :=
    Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)
  rw [unit, unit, ← h, CategoryTheory.Functor.map_comp]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((C.diagram.map (SegalGamma.unitHom k)).naturality θ) (op ⦋0⦌)) _).symm

/-- Property: at the multi-index `(0, …, 0)` the unit is the image of the choice in `C⟨0⟩`. -/
theorem unit_zeroIndex (e : C.UnitPoint) (k : SegalGamma) :
    C.unit e k (op (zeroIndex m)) =
      ((C.diagram.map (SegalGamma.unitHom k)).app (op (zeroIndex m))).app (op ⦋0⦌) e := by
  have h : toZero (zeroIndex m) = 𝟙 _ := hom_zeroIndex_ext _ _
  rw [unit]
  change _ = ((C.diagram.map (SegalGamma.unitHom k)).app (op (zeroIndex m))).app (op ⦋0⦌)
    (((𝟙 ((C.diagram.obj (0 : ℕ)).obj (op (zeroIndex m))) :)).app (op ⦋0⦌) e)
  rw [← CategoryTheory.Functor.map_id, ← op_id, ← h]

/-- Property: the core of the quasicategory `C⟨0⟩` is connected: it has exactly one component. -/
theorem bijective_mapπ₀_core :
    ∃ f : (core ((C.diagram.obj (0 : ℕ)).obj (op (zeroIndex m))) : SSet.{u}) ⟶ Δ[0],
      Function.Bijective (SSet.mapπ₀ f) := by
  let X := (C.diagram.obj (0 : ℕ)).obj (op (zeroIndex m))
  have h := GammaCompleteSanity.isWeakEquivalence_obj_zero_to_stdSimplex_zero
    C.isSymmetricMonoidalComplete (op (zeroIndex (m + 1))) (SSet.stdSimplex.isTerminalObj₀.from _)
  exact ⟨_, ((isWeakEquivalence_of_isIso
    (ClassifyingDiagramSanity.objZeroIso X).inv).comp h).bijective_mapπ₀⟩

/-- Property: a symmetric monoidal higher category has a unit. -/
theorem nonempty_unitPoint : Nonempty C.UnitPoint := by
  obtain ⟨f, hf⟩ := bijective_mapπ₀_core C
  obtain ⟨c, -⟩ := hf.2 (SSet.π₀.mk (SSet.stdSimplex.obj₀Equiv.symm 0))
  obtain ⟨x, -⟩ := SSet.π₀.mk_surjective c
  exact ⟨x.1⟩

/-- Property: any two choices of a unit give equivalent units. -/
theorem exists_isInvertibleEdge_unit (e e' : C.UnitPoint) (k : SegalGamma)
    (l : (Fin m → SimplexCategory)ᵒᵖ) :
    ∃ s : SSet.Edge (C.unit e k l) (C.unit e' k l), IsInvertibleEdge s := by
  let X := (C.diagram.obj (0 : ℕ)).obj (op (zeroIndex m))
  have : SSet.Quasicategory X := C.quasicategory _ _
  have := kanComplex_core_of_innerHorns X
  have hX (x : X _⦋0⦌) : x ∈ (core X).obj (op ⦋0⦌) :=
    ClassifyingDiagramSanity.core_obj_zero X ▸ Set.mem_univ x
  obtain ⟨f, hf⟩ := bijective_mapπ₀_core C
  obtain ⟨s⟩ := nonempty_edge_of_π₀_mk_eq (core X : SSet.{u}) (x := ⟨e, hX e⟩) (y := ⟨e', hX e'⟩)
    (hf.1 (congrArg SSet.π₀.mk 
      (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))))
  have hs : IsInvertibleEdge (s.map (core X).ι) :=
    EquivalenceSanity.isInvertibleEdge_of_edge_eq (SSet.Edge.mk'_edge _)
      ((ClassifyingDiagramSanity.mem_core_obj_one_iff X s.edge.1).1 s.edge.2)
  exact ⟨_, hs.map ((C.diagram.obj (0 : ℕ)).map (toZero l.unop).op ≫
    (C.diagram.map (SegalGamma.unitHom k)).app l)⟩

/-- Property: tensoring with a unit gives the object back.  For every object `x` of `C` there are a
choice `e` of a unit and an object of `C⟨2⟩` whose two components are the unit of `e` and `x`, and
whose tensor product is `x`. -/
theorem exists_tensor_unit_eq (x : C.underlying _⦋0⦌) :
    ∃ (e : C.UnitPoint) (y : ((C.diagram.obj (2 : ℕ)).obj (op (zeroIndex m))) _⦋0⦌),
      ((C.tensor.map WalkingSpan.Hom.fst ≫ Pi.π _ 0).app _).app _ y = C.unit e (1 : ℕ) _ ∧
      ((C.tensor.map WalkingSpan.Hom.fst ≫ Pi.π _ 1).app _).app _ y = x ∧
      ((C.tensor.map WalkingSpan.Hom.snd).app _).app _ y = x := by
  let i : SegalGamma.ofNat 1 ⟶ SegalGamma.ofNat 2 :=
    (SegalGamma.homEquiv 1 2).symm ⟨![0, 2], rfl⟩
  let p : SegalGamma.ofNat 1 ⟶ SegalGamma.ofNat 0 := (SegalGamma.homEquiv 1 0).symm ⟨0, rfl⟩
  have h₀ : i ≫ SegalGamma.segalMorphism 2 0 = p ≫ SegalGamma.unitHom (1 : ℕ) := by
    refine (SegalGamma.homEquiv 1 1).injective (Subtype.ext (funext fun j ↦ ?_))
    fin_cases j <;> rfl
  have h₁ : i ≫ SegalGamma.segalMorphism 2 1 = 𝟙 _ := by
    refine (SegalGamma.homEquiv 1 1).injective (Subtype.ext (funext fun j ↦ ?_))
    fin_cases j <;> rfl
  have h₂ : i ≫ SegalGamma.foldMorphism 2 = 𝟙 _ := by
    refine (SegalGamma.homEquiv 1 1).injective (Subtype.ext (funext fun j ↦ ?_))
    fin_cases j <;> rfl
  have h {k : SegalGamma} (f : SegalGamma.ofNat 2 ⟶ k) (g : SegalGamma.ofNat 1 ⟶ k)
      (hfg : i ≫ f = g) :
      ((C.diagram.map f).app (op (zeroIndex m))).app (op ⦋0⦌) (((C.diagram.map i).app _).app _ x) =
        ((C.diagram.map g).app (op (zeroIndex m))).app (op ⦋0⦌) x := by
    rw [← hfg, C.diagram.map_comp]
    rfl
  have h₃ : ((C.diagram.map (𝟙 (SegalGamma.ofNat 1))).app (op (zeroIndex m))).app (op ⦋0⦌) x = x :=
    congrArg (fun φ : C.diagram.obj (SegalGamma.ofNat 1) ⟶ _ ↦
      (φ.app (op (zeroIndex m))).app (op ⦋0⦌) x) (C.diagram.map_id _)
  have h₄ (j : Fin 2) (y) : ((C.tensor.map WalkingSpan.Hom.fst ≫ Pi.π _ j).app
      (op (zeroIndex m))).app (op ⦋0⦌) y =
        ((C.diagram.map (SegalGamma.segalMorphism 2 j)).app _).app _ y :=
    congrArg (fun φ : C.diagram.obj (2 : ℕ) ⟶ C.diagram.obj (1 : ℕ) ↦
      (φ.app (op (zeroIndex m))).app (op ⦋0⦌) y) (tensor_fst_comp_π C j)
  refine ⟨((C.diagram.map p).app _).app _ x, ((C.diagram.map i).app _).app _ x,
    (h₄ 0 _).trans ((h _ _ h₀).trans (Eq.trans ?_ (unit_zeroIndex C _ _).symm)),
    (h₄ 1 _).trans ((h _ _ h₁).trans h₃), (h _ _ h₂).trans h₃⟩
  exact congrArg (fun φ : C.diagram.obj (SegalGamma.ofNat 1) ⟶ _ ↦
    (φ.app (op (zeroIndex m))).app (op ⦋0⦌) x) (C.diagram.map_comp p (SegalGamma.unitHom (1 : ℕ)))

end Units

/-! ### Symmetric monoidal categories -/

section Categories

variable (G : SegalGamma ⥤ Cat.{u, u})

/-- Example: a symmetric monoidal category in Segal's form, which is a functor `G` from Segal's
category to categories whose Segal functors are equivalences, is a symmetric monoidal
`(∞, m + 1)`-category for every `m`. -/
noncomputable def ofCategories (m : ℕ)
    (h : ∀ k : ℕ, (Functor.pi' fun β : Fin k ↦
      (G.map (SegalGamma.segalMorphism k β)).toFunctor).IsEquivalence) :
    MonoidalHigherCategory.{u} m where
  diagram := G ⋙ nerveFunctor ⋙ Functor.const _
  quasicategory k _ := inferInstanceAs (SSet.Quasicategory (nerve (G.obj k)))
  isSymmetricMonoidalComplete := by
    have hc (k : SegalGamma) : IsCompleteNFoldSegal
        (((G ⋙ nerveFunctor ⋙ Functor.const _) ⋙ classifyingSpaces m).obj k) :=
      isCompleteNFoldSegal_classifyingSpaces_const (G.obj k) m
    refine ⟨⟨fun k ↦ (hc k).1, fun k l ↦ ?_⟩, hc⟩
    exact FurtherTheory.isWeakEquivalence_piLift_classifyingSegalSpace _
      (isEquivalence_lift_nerveMap _ (h k)) (op fun _ ↦ l.unop 0)

/-- Property: the underlying `(∞, 1)`-category of a symmetric monoidal category is its nerve. -/
theorem underlying_ofCategories (m : ℕ)
    (h : ∀ k : ℕ, (Functor.pi' fun β : Fin k ↦
      (G.map (SegalGamma.segalMorphism k β)).toFunctor).IsEquivalence) :
    (ofCategories G m h).underlying = nerve (G.obj (1 : ℕ)) :=
  rfl

end Categories

/-! ### Ordered monoids -/

section Ordered

variable (M : Type u) [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]

/-- The map of powers of an ordered monoid `M` that a map of pointed sets gives by addition. -/
def pushforward {k l : SegalGamma} (f : k ⟶ l) : (Fin k → M) →o (Fin l → M) where
  toFun := (gammaOfMonoid M).map f
  monotone' x y hxy j := by
    change (∑ i : Fin k, if f.hom.toFun i.succ = j.succ then x i else 0) ≤
      ∑ i : Fin k, if f.hom.toFun i.succ = j.succ then y i else 0
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs
    exacts [hxy i, le_rfl]

/-- The powers of an ordered commutative monoid `M`, as partially ordered sets, with the maps that
addition gives. -/
def orderedPowers : SegalGamma ⥤ Preord.{u} where
  obj k := Preord.of (Fin k → M)
  map f := Preord.ofHom (pushforward M f)
  map_id k := by
    refine Preord.ext fun x ↦ ?_
    exact congrArg (fun g ↦ g x) ((gammaOfMonoid M).map_id k)
  map_comp f g := by
    refine Preord.ext fun x ↦ ?_
    exact congrArg (fun h ↦ h x) ((gammaOfMonoid M).map_comp f g)

/-- Monotone maps that together are an isomorphism to a product of preordered sets are together an
equivalence of categories. -/
theorem isEquivalence_pi_monotone {ι : Type} {A : Type u} [Preorder A] {H : ι → Type u}
    [∀ i, Preorder (H i)] (f : ∀ i, A →o H i) (hle : ∀ x y, (∀ i, f i x ≤ f i y) → x ≤ y)
    (hf : ∀ z : ∀ i, H i, ∃ x, ∀ i, f i x = z i) :
    (Functor.pi' fun i ↦ (f i).monotone.functor).IsEquivalence where
  faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
  full := ⟨fun {x y} g ↦ ⟨homOfLE (hle x y fun i ↦ leOfHom (g i)),
    funext fun _ ↦ Subsingleton.elim _ _⟩⟩
  essSurj := ⟨fun z ↦ (hf z).imp fun _ hx ↦ ⟨Pi.isoMk fun i ↦ eqToIso (hx i)⟩⟩

/-- The Segal functors of an ordered commutative monoid are equivalences. -/
theorem isEquivalence_orderedPowers (k : ℕ) :
    (Functor.pi' fun β : Fin k ↦
      ((orderedPowers M ⋙ preordToCat).map
        (SegalGamma.segalMorphism k β)).toFunctor).IsEquivalence := by
  have h (β : Fin k) (x : Fin k → M) (j : Fin 1) :
      pushforward M (SegalGamma.segalMorphism k β) x j = x β :=
    gammaOfMonoid_map_segalMorphism M k β x j
  refine isEquivalence_pi_monotone (fun β ↦ pushforward M (SegalGamma.segalMorphism k β))
    (fun x y hxy β ↦ ?_) fun z ↦ ⟨fun β ↦ z β 0, fun β ↦ funext fun j ↦ ?_⟩
  · have := hxy β 0
    rwa [h, h] at this
  · rw [h, Subsingleton.elim j 0]

/-- Example: an ordered commutative monoid `M` is a symmetric monoidal `(∞, m + 1)`-category for
every `m`: its objects are the elements of `M`, and its morphisms are the relations `x ≤ y`. -/
noncomputable def ofOrdered (m : ℕ) : MonoidalHigherCategory.{u} m :=
  ofCategories (orderedPowers M ⋙ preordToCat) m (isEquivalence_orderedPowers M)

/-- The nerve of a monotone map sends the object of `x` to the object of its image. -/
theorem nerveMap_monotone {A B : Type u} [Preorder A] [Preorder B] (f : A →o B) (x : A) :
    (nerveMap f.monotone.functor).app (op ⦋0⦌) (nerveEquiv.symm x) = nerveEquiv.symm (f x) :=
  nerveMap_app_mk₀ _ x

variable {M} in
/-- The object at `⟨k⟩` that `k` elements of an ordered commutative monoid give. -/
def tuple {m k : ℕ} (x : Fin k → M) (l : (Fin m → SimplexCategory)ᵒᵖ) :
    (((ofOrdered M m).diagram.obj k).obj l) _⦋0⦌ :=
  (@nerveEquiv (Fin k → M) (Preorder.smallCategory _)).symm x

/-- Property: the objects at `⟨k⟩` of an ordered commutative monoid are the `k`-tuples. -/
theorem bijective_tuple (m k : ℕ) (l : (Fin m → SimplexCategory)ᵒᵖ) :
    Function.Bijective fun x : Fin k → M ↦ tuple x l :=
  (@nerveEquiv (Fin k → M) (Preorder.smallCategory _)).symm.bijective

/-- Example: for an ordered commutative monoid the tensor product relates the pair of the objects
`x 0` and `x 1` to the object `x 0 + x 1`. -/
theorem tensor_ofOrdered (m : ℕ) (l : (Fin m → SimplexCategory)ᵒᵖ) (x : Fin 2 → M) :
    (∀ i, (((ofOrdered M m).tensor.map WalkingSpan.Hom.fst ≫ Pi.π _ i).app l).app _ (tuple x l) =
      tuple (fun _ ↦ x i) l) ∧
      (((ofOrdered M m).tensor.map WalkingSpan.Hom.snd).app l).app _ (tuple x l) =
        tuple (fun _ ↦ x 0 + x 1) l := by
  constructor
  · intro i
    refine (congrArg (fun φ : (ofOrdered M m).diagram.obj (2 : ℕ) ⟶
      (ofOrdered M m).diagram.obj (1 : ℕ) ↦ (φ.app l).app _ (tuple x l))
        (tensor_fst_comp_π _ i)).trans ?_
    exact (nerveMap_monotone (pushforward M (SegalGamma.segalMorphism 2 i)) _).trans
      (congrArg (fun z ↦ tuple z l) (funext fun j ↦ gammaOfMonoid_map_segalMorphism M 2 i x j))
  · refine (nerveMap_monotone (pushforward M (SegalGamma.foldMorphism 2)) _).trans
      (congrArg (fun z ↦ tuple z l) (funext fun j ↦ ?_))
    refine gammaOfMonoid_map_fold M (SegalGamma.foldMorphism 2) (fun i ↦ ?_) x j
    fin_cases i <;> rfl

/-- Example: every choice of a unit gives the object `0` of an ordered commutative monoid. -/
theorem unit_ofOrdered (m k : ℕ) (e : (ofOrdered M m).UnitPoint)
    (l : (Fin m → SimplexCategory)ᵒᵖ) : (ofOrdered M m).unit e k l = tuple 0 l := by
  obtain ⟨x, rfl⟩ := (bijective_tuple M m 0 _).2 e
  refine (nerveMap_monotone (pushforward M (SegalGamma.unitHom k)) _).trans
    (congrArg (fun z ↦ tuple z l) (funext fun j ↦ ?_))
  change (∑ i : Fin 0, if (0 : Fin (k + 1)) = j.succ then x i else 0) = 0
  exact Finset.sum_of_isEmpty _

end Ordered

/-! ### A constant functor -/

/-- Non-example: the constant functor at a set with two elements is not a symmetric monoidal higher
category. -/
theorem not_exists_diagram_eq_const (m : ℕ) :
    ¬ ∃ C : MonoidalHigherCategory.{0} m, C.diagram =
      (Functor.const _).obj ((Functor.const _).obj (nerve (Discrete Bool))) := by
  rintro ⟨⟨D, h, h'⟩, rfl⟩
  obtain ⟨s, -⟩ := exists_isInvertibleEdge_unit ⟨_, h, h'⟩
    (nerveEquiv.symm (⟨false⟩ : Discrete Bool) : (nerve (Discrete Bool)) _⦋0⦌)
    (nerveEquiv.symm (⟨true⟩ : Discrete Bool) : (nerve (Discrete Bool)) _⦋0⦌) (0 : ℕ)
    (op (zeroIndex m))
  exact Bool.false_ne_true (Discrete.eq_of_hom (nerve.homEquiv s))

end Published3.MonoidalHigherCategorySanity
