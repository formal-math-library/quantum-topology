import Canon.Lemmas.Bordism.Higher.Outside
import Canon.TangleGeneral.DimensionOne.Proofs.PairsOverPoint
import Canon.TangleGeneral.Labels.Proofs.PointFamily

/-!
# Values in two colours

The singular extended simplices of two points are two points, so the families of values that they
parametrise are the pairs of values.  Restriction of the maps constant at an object on a base
along cells is a fibration when base and cells together are a part of the diagram.

## Main results

* `TangleGeneral.DimensionOne.isIso_boolValues`: families over two colours are pairs.
* `TangleGeneral.DimensionOne.fibration_constFibreMap_of_mono`: the fibration.
* `TangleGeneral.DimensionOne.rlp_twoValues`: the two values are a trivial fibration when the
  families of values are a weak equivalence.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits HomotopicalAlgebra HigherBord
open SSet.modelCategoryQuillen
open Canon (mapSpace)
open TangleGeneral.Pointed (constPoint)

noncomputable section

namespace TangleGeneral.DimensionOne

/-- The singular extended simplices of two points. -/
abbrev boolSing : SSet.{0} := ContinuousMap.yonedaPresheaf HigherCat.extSimplexTop Bool

/-- A colour as a vertex. -/
abbrev boolVertex (b : Bool) : boolSing _⦋0⦌ :=
  (HigherCat.extSing.vertexEquiv Bool).symm b

/-- A map of an extended simplex to two points is constant. -/
theorem extSimplex_bool_apply {l : ℕ} (u : C(ExtSimplex l, Bool)) (s : ExtSimplex l) :
    u s = u (ExtSimplex.vertex 0) := by
  have h := PreconnectedSpace.constant (inferInstanceAs (PreconnectedSpace ℝ))
    (u.continuous.comp (ExtSimplex.continuous_lineTo (ExtSimplex.vertex 0) s)) (x := 1) (y := 0)
  simpa [ExtSimplex.lineTo_zero, ExtSimplex.lineTo_one] using h

/-- A simplex of two points is a degenerate vertex. -/
theorem boolSing_eq_const {l : SimplexCategoryᵒᵖ} (u : boolSing.obj l) :
    u = (SSet.const (boolVertex ((show C(ExtSimplex l.unop.len, Bool) from u)
      (ExtSimplex.vertex 0))) : boolSing ⟶ boolSing).app l u :=
  ContinuousMap.ext fun s ↦ extSimplex_bool_apply _ s

variable (E : SSet.{0})

/-- The pairs of values, read as families over two colours. -/
def boolFamily : E ⊗ E ⟶ (ihom boolSing).obj E :=
  curry
    { app := fun l ↦ ↾fun z ↦
        bif (show C(ExtSimplex l.unop.len, Bool) from z.1) (ExtSimplex.vertex 0) then z.2.1
          else z.2.2
      naturality := fun l l' f ↦ by
        refine ConcreteCategory.hom_ext _ _ fun ⟨u, a, b⟩ ↦ ?_
        have e := extSimplex_bool_apply (show C(ExtSimplex l.unop.len, Bool) from u)
          (ExtSimplex.map f.unop.toOrderHom (ExtSimplex.vertex 0))
        change (bif _ then E.map f a else E.map f b) = E.map f (bif _ then a else b)
        refine (congrArg (fun c ↦ bif c then E.map f a else E.map f b) e).trans ?_
        cases (show C(ExtSimplex l.unop.len, Bool) from u) (ExtSimplex.vertex 0) <;> rfl }

/-- **Families over two colours are pairs of values.** -/
theorem isIso_boolValues :
    IsIso (lift (Local.evVertex (boolVertex true) E) (Local.evVertex (boolVertex false) E)) := by
  refine ⟨boolFamily E, ?_, ?_⟩
  · refine uncurry_injective ?_
    rw [boolFamily, ← curry_natural_left, uncurry_curry]
    refine NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun ⟨u, φ⟩ ↦ ?_)
    have e := congrArg (fun v ↦ (uncurry (𝟙 ((ihom boolSing).obj E))).app l (v, φ))
      (boolSing_eq_const u).symm
    cases h : (show C(ExtSimplex l.unop.len, Bool) from u) (ExtSimplex.vertex 0)
    all_goals
      rw [h] at e
      refine Eq.trans ?_ e
      change (bif (show C(ExtSimplex l.unop.len, Bool) from u) (ExtSimplex.vertex 0) then _
        else _) = _
      rw [h]
      rfl
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    all_goals
      rw [Category.assoc, Category.id_comp, boolFamily]
      simp only [lift_fst, lift_snd, Local.comp_evVertex, uncurry_curry]
      refine NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
      rfl

variable {N : ℕ} {A₀ A Q₀ Q : Local.Diagram N} {C : HigherCat.NUpleSimplicialSpace.{0} N}
  {g : A₀ ⟶ A} {g' : Q₀ ⟶ Q} (a : Q₀ ⟶ A₀) (f : Q ⟶ A) (w : g' ≫ f = a ≫ g)

/-- **Restriction along cells is a fibration** when the base and the cells are a part. -/
theorem fibration_constFibreMap_of_mono [Mono (pushout.desc g f w.symm)]
    (hC : ∀ d, SSet.KanComplex (C.obj d)) (x : C.Obj) :
    Fibration (constFibreMap a f w x) := by
  have := Canon.mapSpace.fibration_precomp (pushout.desc g f w.symm)
    (Canon.InjectiveReplacement.isInjectivelyFibrant hC)
  have sq := (IsPullback.of_hasPullback (mapSpace.precomp (pushout.inl a g')
      (Canon.InjectiveReplacement.obj C)) (constPoint A₀ C x)).flip.paste_vert
    (Canon.mapSpace.isPullback_precomp (IsPushout.of_hasPushout a g')
      (Canon.InjectiveReplacement.obj C))
  rw [constPoint_precomp] at sq
  let m : constFibre g x ⟶ pullback (mapSpace.precomp (pushout.inl a g')
      (Canon.InjectiveReplacement.obj C)) (constPoint A₀ C x) :=
    pullback.map _ _ _ _ (mapSpace.precomp (pushout.desc g f w.symm) _) (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, ← Canon.mapSpace.precomp_comp, pushout.inl_desc]) (by simp)
  have top : IsPullback (constFibreι g x) m
      (mapSpace.precomp (pushout.desc g f w.symm) (Canon.InjectiveReplacement.obj C))
      (pullback.fst _ _) := by
    refine IsPullback.of_bot (v₂₁ := pullback.snd _ _)
      (v₂₂ := mapSpace.precomp (pushout.inl a g') _) ?_ (pullback.lift_fst _ _ _).symm
      (IsPullback.of_hasPullback _ _)
    rw [show m ≫ pullback.snd _ _ = pullback.snd _ _ by simp [m, pullback.lift_snd],
      ← Canon.mapSpace.precomp_comp, pushout.inl_desc]
    exact IsPullback.of_hasPullback _ _
  have : Fibration m := HigherCat.fibration_of_isPullback top
  have e : constFibreMap a f w x = m ≫ sq.flip.isoPullback.hom := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp [m, pullback.lift_fst_assoc, ← Canon.mapSpace.precomp_comp, pushout.inr_desc]
  rw [e]
  infer_instance

variable {h : Q₀ ⋙ tensorRight boolSing ⟶ A₀} {v : Q ⋙ tensorRight boolSing ⟶ A}
  (w' : Functor.whiskerRight g' (tensorRight boolSing) ≫ v = h ≫ g) (x : C.Obj)

/-- The value in one colour of a map constant at an object on the base. -/
abbrev colourValue (b : Bool) : constFibre g x ⟶ constFibre g' x :=
  boundaryFamilies h v w' x ≫ Local.evVertex (boolVertex b) _

/-- **The values in two colours are a trivial fibration** when restriction to the cells with both
colours is a weak equivalence and these cells with the base are a part. -/
theorem rlp_twoValues [Mono g'] [Mono (pushout.desc g v w'.symm)]
    (hC : ∀ d, SSet.KanComplex (C.obj d))
    (he : Canon.IsWeakEquivalence (boundaryFamilies h v w' x)) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      (lift (colourValue w' x true) (colourValue w' x false)) := by
  have := fibration_constFibreMap_of_mono h v w' hC x
  have := isIso_boolValues (constFibre g' x)
  have : Fibration (boundaryFamilies h v w' x) :=
    inferInstanceAs (Fibration (constFibreMap h v w' x ≫ (constFamiliesIso boolSing g' x).hom))
  have := kanComplex_constFibre x hC g'
  have := HigherCat.kanComplex_tensor (constFibre g' x) (constFibre g' x)
  rw [← comp_lift]
  exact (he.comp (Canon.IsWeakEquivalence.of_isIso _)).rlp_of_fibration

end TangleGeneral.DimensionOne
