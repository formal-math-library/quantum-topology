import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Adjointable
import Canon.CobordismLow.Powers.Proofs.Completeness
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.Components
import Canon.TangleGeneral.Values.Proofs.Adjoin.Absorbing
import Canon.TangleGeneral.Values.Proofs.Bridge.Summand

/-!
# An `n`-fold Segal space as a summand of the model of its `Γ`-object

The value at `⟨1⟩` of the injective replacement of the `Γ`-object with unit and sink adjoined
receives the given diagram.  At every level it does so by a weak equivalence onto the components
of the simplices that are neither the unit nor the sink; every structure map keeps and reflects
these components.  In two directions adjointable morphisms correspond.

## Main definitions

* `TangleGeneral.Values.adjoinedModel`, `adjoinedModelMap`: the value and the map.
* `TangleGeneral.Values.ownClasses`: the components met by the map.

## Main results

* `TangleGeneral.Values.isWeakEquivalence_componentsLift_adjoinedModelMap`
* `TangleGeneral.Values.mapπ₀_mem_ownClasses_iff`
* `TangleGeneral.Values.isAdjointable_adjoinedModelMap_iff`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart (IsAdjointable)
open Canon (componentsSubcomplex componentsLift)

noncomputable section

namespace TangleGeneral.Values

variable {N : ℕ} (Y : NUpleSimplicialSpace.{0} N)

/-- The value at `⟨1⟩` of the model of the `Γ`-object. -/
abbrev adjoinedModel : NUpleSimplicialSpace.{0} N :=
  (Functor.curry.obj (CobordismLow.Local.model (adjoined Y))).obj (1 : ℕ)

/-- The replacement map at `⟨1⟩`. -/
def adjoinedModelUnit : (adjoined Y).obj (1 : ℕ) ⟶ adjoinedModel Y :=
  (Functor.currying.unitIso.hom.app (adjoined Y) ≫
    Functor.curry.map (Canon.InjectiveReplacement.unit (Functor.uncurry.obj (adjoined Y)))).app
      (1 : ℕ)

/-- The map of the diagram into the model. -/
def adjoinedModelMap : Y ⟶ adjoinedModel Y :=
  adjoinedIn Y ≫ adjoinedModelUnit Y

/-- The replacement map of a `Γ`-diagram is a weak equivalence at every label and level. -/
theorem isWeakEquivalence_modelUnit (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N) (m : SegalGamma)
    (k : (Fin N → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (((Functor.currying.unitIso.hom.app C ≫
      Functor.curry.map (Canon.InjectiveReplacement.unit (Functor.uncurry.obj C))).app m).app k) :=
  (isWeakEquivalence_of_isIso _).comp ((Bridge.isWeakEquivalence_iff _).1
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ (m, k)))

/-- The replacement map is a weak equivalence at every level. -/
theorem isWeakEquivalence_adjoinedModelUnit (k : (Fin N → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((adjoinedModelUnit Y).app k) :=
  isWeakEquivalence_modelUnit (adjoined Y) (1 : ℕ) k

/-- The kind of a simplex of the value at `⟨1⟩`. -/
def adjoinedKind (k : (Fin N → SimplexCategory)ᵒᵖ) :
    ((adjoined Y).obj (1 : ℕ)).obj k ⟶ discrete.obj (Adjoined PUnit.{1}) where
  app l := ↾fun a : Fin 1 → Adjoined _ => Adjoined.shape (a 0)
  naturality l l' θ := by
    ext a
    exact Adjoined.shape_map _ _

/-- The components of the simplices that come from the diagram. -/
def summandClasses (k : (Fin N → SimplexCategory)ᵒᵖ) :
    Set (SSet.π₀ (((adjoined Y).obj (1 : ℕ)).obj k)) :=
  {c | discreteHomEquiv (adjoinedKind Y k) c = Adjoined.of PUnit.unit}

/-- The components met by the map into the model. -/
def ownClasses (k : (Fin N → SimplexCategory)ᵒᵖ) : Set (SSet.π₀ ((adjoinedModel Y).obj k)) :=
  Set.range (SSet.mapπ₀ ((adjoinedModelMap Y).app k))

/-- The diagram goes into the summand. -/
theorem mk_adjoinedIn_mem_summandClasses (k : (Fin N → SimplexCategory)ᵒᵖ)
    (y : (Y.obj k) _⦋0⦌) :
    SSet.π₀.mk (((adjoinedIn Y).app k).app (op ⦋0⦌) y) ∈ summandClasses Y k :=
  rfl

/-- The diagram is the union of the components of the summand. -/
theorem isIso_componentsLift_adjoinedIn (k : (Fin N → SimplexCategory)ᵒᵖ) :
    IsIso (componentsLift (summandClasses Y k) ((adjoinedIn Y).app k)
      (mk_adjoinedIn_mem_summandClasses Y k)) := by
  have : ∀ l, IsIso ((componentsLift (summandClasses Y k) ((adjoinedIn Y).app k)
      (mk_adjoinedIn_mem_summandClasses Y k)).app l) := fun l => by
    refine (isIso_iff_bijective _).2 ⟨fun a b e => ?_, fun a => ?_⟩
    · exact Adjoined.of.inj (congrFun (congrArg Subtype.val e :) 0)
    · obtain ⟨a, ha⟩ := a
      have h₀ : Adjoined.shape ((a : Fin 1 → Adjoined _) 0) = Adjoined.of PUnit.unit :=
        (discrete_app_map (adjoinedKind Y k) (SimplexCategory.const ⦋0⦌ l.unop 0).op a).symm.trans
          (ha 0)
      generalize hb : (a : Fin 1 → Adjoined _) 0 = b at h₀
      cases b with
      | of y =>
        exact ⟨y, Subtype.ext (funext fun i => by rw [Subsingleton.elim i 0]; exact hb.symm)⟩
      | unit => exact absurd h₀ (by simp [Adjoined.shape, Adjoined.map])
      | sink => exact absurd h₀ (by simp [Adjoined.shape, Adjoined.map])
  exact NatIso.isIso_of_isIso_app _

variable {Y}

/-- The levels of the value at `⟨1⟩` and of the model are Kan complexes. -/
theorem kanComplex_adjoined (hY : IsCompleteNFoldSegal Y) (x : Y.Obj)
    (k : (Fin N → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex (((adjoined Y).obj (1 : ℕ)).obj k) ∧
      SSet.KanComplex ((adjoinedModel Y).obj k) :=
  ⟨(isCompleteNFoldSegal_adjoined hY x 1).2.1 k.unop,
    ((CobordismLow.Local.isSymmetricMonoidalComplete_curry_model
      (isSymmetricMonoidalComplete_adjoined hY x)).2 (1 : ℕ)).2.1 k.unop⟩

/-- At every level the map into the model is a weak equivalence onto the components it meets. -/
theorem isWeakEquivalence_componentsLift_adjoinedModelMap (hY : IsCompleteNFoldSegal Y)
    (x : Y.Obj) (k : (Fin N → SimplexCategory)ᵒᵖ) :
    Canon.IsWeakEquivalence (componentsLift (ownClasses Y k) ((adjoinedModelMap Y).app k)
      (Canon.mapπ₀_mem_range _)) := by
  have := (kanComplex_adjoined hY x k).1
  have := (kanComplex_adjoined hY x k).2
  have := isIso_componentsLift_adjoinedIn Y k
  refine Canon.isWeakEquivalence_componentsLift_range (α := 𝟙 (Y.obj k))
    (Canon.IsWeakEquivalence.of_isIso (componentsLift (summandClasses Y k) ((adjoinedIn Y).app k)
      (mk_adjoinedIn_mem_summandClasses Y k))) (Canon.IsWeakEquivalence.of_isIso _)
    (β := (adjoinedModelUnit Y).app k)
    ((Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_adjoinedModelUnit Y k)) ?_
  rw [Category.id_comp, ← Category.assoc, Canon.componentsLift_ι]
  rfl

/-- A component of the value at `⟨1⟩` goes to the components met exactly when it is in the
summand. -/
theorem mapπ₀_adjoinedModelUnit_mem_iff (k : (Fin N → SimplexCategory)ᵒᵖ)
    (c : SSet.π₀ (((adjoined Y).obj (1 : ℕ)).obj k)) :
    SSet.mapπ₀ ((adjoinedModelUnit Y).app k) c ∈ ownClasses Y k ↔ c ∈ summandClasses Y k := by
  have e : ∀ d, SSet.mapπ₀ ((adjoinedModelMap Y).app k) d =
      SSet.mapπ₀ ((adjoinedModelUnit Y).app k) (SSet.mapπ₀ ((adjoinedIn Y).app k) d) := fun d => by
    obtain ⟨d, rfl⟩ := SSet.π₀.mk_surjective d
    rfl
  constructor
  · rintro ⟨d, hd⟩
    rw [e] at hd
    obtain rfl := (isWeakEquivalence_adjoinedModelUnit Y k).bijective_mapπ₀.1 hd
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective d
    exact mk_adjoinedIn_mem_summandClasses Y k y
  · intro hc
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective c
    change Adjoined.shape ((a : Fin 1 → Adjoined _) 0) = Adjoined.of PUnit.unit at hc
    generalize hb : (a : Fin 1 → Adjoined _) 0 = b at hc
    cases b with
    | of y =>
      refine ⟨SSet.π₀.mk y, (e _).trans (congrArg _ (congrArg SSet.π₀.mk ?_))⟩
      exact funext fun i => by rw [Subsingleton.elim i 0]; exact hb.symm
    | unit => exact absurd hc (by simp [Adjoined.shape, Adjoined.map])
    | sink => exact absurd hc (by simp [Adjoined.shape, Adjoined.map])

/-- A map of diagrams of spaces commutes with the structure maps on components. -/
theorem mapπ₀_map_app {A B : NUpleSimplicialSpace.{0} N} (η : A ⟶ B)
    {k k' : (Fin N → SimplexCategory)ᵒᵖ} (g : k ⟶ k') (c : SSet.π₀ (A.obj k)) :
    SSet.mapπ₀ (B.map g) (SSet.mapπ₀ (η.app k) c) =
      SSet.mapπ₀ (η.app k') (SSet.mapπ₀ (A.map g) c) := by
  rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, η.naturality]

/-- The structure maps keep and reflect the components met. -/
theorem mapπ₀_mem_ownClasses_iff {k k' : (Fin N → SimplexCategory)ᵒᵖ} (g : k ⟶ k')
    (c : SSet.π₀ ((adjoinedModel Y).obj k)) :
    SSet.mapπ₀ ((adjoinedModel Y).map g) c ∈ ownClasses Y k' ↔ c ∈ ownClasses Y k := by
  obtain ⟨d, rfl⟩ := (isWeakEquivalence_adjoinedModelUnit Y k).bijective_mapπ₀.2 c
  rw [mapπ₀_map_app (adjoinedModelUnit Y) g d, mapπ₀_adjoinedModelUnit_mem_iff,
    mapπ₀_adjoinedModelUnit_mem_iff]
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective d
  refine Eq.congr_left ?_
  exact Adjoined.shape_map ((Y.map g).app (op ⦋0⦌)) ((a : Fin 1 → Adjoined _) 0)

/-- The components met are stable. -/
theorem isStableComponents_ownClasses : IsStableComponents (ownClasses Y) :=
  fun _ _ g c hc => (mapπ₀_mem_ownClasses_iff g c).2 hc

section Adjointable

variable {Y : NUpleSimplicialSpace.{0} 2}

/-- Adjointable morphisms correspond along the map into the model. -/
theorem isAdjointable_adjoinedModelMap_iff (hY : IsCompleteNFoldSegal Y) (x : Y.Obj)
    (f : levelPoint (Y.cells 1) 1) :
    IsAdjointable ((adjoinedModel Y).cells 1) (mapPoint (cellsMap 1 (adjoinedModelMap Y)) f) ↔
      IsAdjointable (Y.cells 1) f := by
  refine ⟨fun h => ?_, fun h => h.map _⟩
  have h₁ : IsAdjointable ((NUpleSimplicialSpace.cells 1) ((adjoined Y).obj (1 : ℕ)))
      (mapPoint (cellsMap 1 (adjoinedIn Y)) f) :=
    IsAdjointable.of_map (cellsMap 1 (adjoinedModelUnit Y))
      (fun a b => (kanComplex_adjoined hY x _).1) (fun a b => (kanComplex_adjoined hY x _).2)
      (fun a b => isWeakEquivalence_adjoinedModelUnit Y _) h
  have h₂ := h₁.map (cellsMap 1 (adjoinedOut x))
  exact h₂

end Adjointable

end TangleGeneral.Values
