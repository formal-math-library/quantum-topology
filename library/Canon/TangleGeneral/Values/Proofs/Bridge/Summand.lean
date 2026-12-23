import Canon.TangleGeneral.Descent.Proofs.MapSpaceCommute
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Classes
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Postcomp
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InvertibleSimplices
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Invariance
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.ComponentFibres

/-!
# Mapping spaces into summands

An injectively fibrant diagram of spaces restricts to an injectively fibrant diagram on any
choice of components kept by the maps.  Hence, if a fibrant diagram maps by weak equivalences
onto chosen components of another, maps into it are the maps all of whose values lie in those
components.

## Main definitions

* `TangleGeneral.Values.componentsDiagram`: the subdiagram on chosen components.
* `TangleGeneral.Values.valuesClasses`: the components of maps with values in chosen components.

## Main results

* `TangleGeneral.Values.isWeakEquivalence_postcomp_summand`
* `TangleGeneral.Values.isWeakEquivalence_gap_summand`: the square of restrictions is homotopy
  cartesian when the smaller source already decides where the values lie.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open CategoryTheory.Limits HomotopicalAlgebra SSet.modelCategoryQuillen
open Canon (mapSpace componentsSubcomplex componentsLift)

noncomputable section

namespace TangleGeneral.Values

variable {J : Type} [SmallCategory J] {W : J ⥤ SSet.{0}} (S : ∀ j, Set (SSet.π₀ (W.obj j)))

/-- The maps of a diagram keep the chosen components. -/
def IsStableComponents : Prop :=
  ∀ ⦃i j : J⦄ (a : i ⟶ j), ∀ c ∈ S i, SSet.mapπ₀ (W.map a) c ∈ S j

variable {S} (hS : IsStableComponents S)

include hS in
/-- The maps send chosen components into chosen components. -/
theorem mem_components_map {i j : J} (a : i ⟶ j)
    (x : (componentsSubcomplex (W.obj i) (S i) : SSet.{0}) _⦋0⦌) :
    SSet.π₀.mk (((componentsSubcomplex (W.obj i) (S i)).ι ≫ W.map a).app (op ⦋0⦌) x) ∈ S j := by
  rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk]
  exact hS a _ (Canon.π₀_mk_mem_of_componentsSubcomplex (S i) x)

/-- The subdiagram on chosen components. -/
def componentsDiagram : J ⥤ SSet.{0} where
  obj j := componentsSubcomplex (W.obj j) (S j)
  map a := componentsLift (S _) ((componentsSubcomplex _ (S _)).ι ≫ W.map a)
    (mem_components_map hS a)
  map_id j := by
    rw [← cancel_mono (componentsSubcomplex (W.obj j) (S j)).ι, Canon.componentsLift_ι,
      W.map_id, Category.comp_id, Category.id_comp]
  map_comp a b := by
    rw [← cancel_mono (componentsSubcomplex (W.obj _) (S _)).ι, Canon.componentsLift_ι,
      W.map_comp, Category.assoc, Canon.componentsLift_ι, ← Category.assoc, ← Category.assoc,
      Canon.componentsLift_ι]

/-- The inclusion of the subdiagram. -/
def componentsDiagramι : componentsDiagram hS ⟶ W where
  app j := (componentsSubcomplex (W.obj j) (S j)).ι
  naturality _ j a := Canon.componentsLift_ι (S j) _ (mem_components_map hS a)

instance : Mono (componentsDiagramι hS) :=
  have : ∀ j, Mono ((componentsDiagramι hS).app j) := fun j =>
    inferInstanceAs (Mono (componentsSubcomplex (W.obj j) (S j)).ι)
  NatTrans.mono_of_mono_app _

/-- A map with values in the chosen components, as a map into the subdiagram. -/
def componentsDiagramLift {A : J ⥤ SSet.{0}} (u : A ⟶ W)
    (hu : ∀ j (x : (A.obj j) _⦋0⦌), SSet.π₀.mk ((u.app j).app (op ⦋0⦌) x) ∈ S j) :
    A ⟶ componentsDiagram hS where
  app j := componentsLift (S j) (u.app j) (hu j)
  naturality i j a := by
    refine (cancel_mono (componentsSubcomplex (W.obj j) (S j)).ι).1 ?_
    refine (Category.assoc _ _ _).trans ?_
    rw [Canon.componentsLift_ι]
    refine (u.naturality a).trans ?_
    change _ = (componentsLift (S i) (u.app i) (hu i) ≫
      componentsLift (S j) ((componentsSubcomplex (W.obj i) (S i)).ι ≫ W.map a)
        (mem_components_map hS a)) ≫ _
    rw [Category.assoc, Canon.componentsLift_ι, ← Category.assoc, Canon.componentsLift_ι]

/-- The lift followed by the inclusion. -/
theorem componentsDiagramLift_ι {A : J ⥤ SSet.{0}} (u : A ⟶ W)
    (hu : ∀ j (x : (A.obj j) _⦋0⦌), SSet.π₀.mk ((u.app j).app (op ⦋0⦌) x) ∈ S j) :
    componentsDiagramLift hS u hu ≫ componentsDiagramι hS = u :=
  NatTrans.ext (funext fun j => Canon.componentsLift_ι (S j) (u.app j) (hu j))

/-- The subdiagram on chosen components of an injectively fibrant diagram is injectively
fibrant. -/
theorem isInjectivelyFibrant_componentsDiagram (hW : Canon.IsInjectivelyFibrant W) :
    Canon.IsInjectivelyFibrant (componentsDiagram hS) := by
  intro A B i hi hwe u
  obtain ⟨v, hv⟩ := hW i hi hwe (u ≫ componentsDiagramι hS)
  refine ⟨componentsDiagramLift hS v fun j b => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := (hwe j).bijective_mapπ₀.2 (SSet.π₀.mk b)
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective c
    rw [SSet.mapπ₀_mk] at hc
    have e := congrArg (SSet.mapπ₀ (v.app j)) hc
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
    rw [← e, ← NatTrans.comp_app_apply, ← NatTrans.comp_app, hv]
    exact Canon.π₀_mk_mem_of_componentsSubcomplex (S j) _
  · rw [← cancel_mono (componentsDiagramι hS), Category.assoc, componentsDiagramLift_ι, hv]

variable (S) in
/-- The components of maps out of a diagram all of whose values lie in the chosen components. -/
def valuesClasses (X : J ⥤ SSet.{0}) : Set (SSet.π₀ (mapSpace X W)) :=
  {c | ∀ f : (mapSpace X W) _⦋0⦌, SSet.π₀.mk f = c → ∀ j (z : (X.obj j ⊗ Δ[0] : SSet.{0}) _⦋0⦌),
    SSet.π₀.mk ((f.app j).app (op ⦋0⦌) z) ∈ S j}

variable {X : J ⥤ SSet.{0}}

/-- Having all values in the chosen components depends on the component of the map only. -/
theorem mk_mem_valuesClasses_iff (hW : Canon.IsInjectivelyFibrant W) (f : (mapSpace X W) _⦋0⦌) :
    SSet.π₀.mk f ∈ valuesClasses S X ↔
      ∀ j (z : (X.obj j ⊗ Δ[0] : SSet.{0}) _⦋0⦌),
        SSet.π₀.mk ((f.app j).app (op ⦋0⦌) z) ∈ S j := by
  refine ⟨fun h => h f rfl, fun h g e j z => ?_⟩
  have := mapSpace.kanComplex hW (X := X)
  obtain ⟨H⟩ := Canon.nonempty_edge_of_π₀_mk_eq e
  have key : ∀ i : Fin 2, SSet.π₀.mk (((
      (mapSpace X W).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op H.edge).app j).app (op ⦋0⦌) z) =
      SSet.π₀.mk ((H.edge.app j).app (op ⦋0⦌) (z.1, SSet.stdSimplex.obj₀Equiv.symm i)) :=
    fun i => by
    refine congrArg (fun t => SSet.π₀.mk ((H.edge.app j).app (op ⦋0⦌) t)) ?_
    refine Prod.ext rfl (SSet.stdSimplex.obj₀Equiv.injective ?_)
    fin_cases i <;> simp [SSet.stdSimplex.obj₀Equiv] <;> rfl
  let u : (X.obj j ⊗ Δ[1] : SSet.{0}) _⦋1⦌ :=
    ((X.obj j).map (SimplexCategory.σ 0).op z.1, SSet.stdSimplex.objMk₁ 1)
  have pt : ∀ i : Fin 2, (X.obj j ⊗ Δ[1] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op u =
      (z.1, SSet.stdSimplex.obj₀Equiv.symm i) := fun i => by
    refine Prod.ext ?_ (SSet.stdSimplex.obj₀Equiv.injective ?_)
    · change (X.obj j).map _ ((X.obj j).map _ z.1) = z.1
      rw [← Functor.map_comp_apply, ← op_comp,
        Subsingleton.elim (_ ≫ SimplexCategory.σ 0) (𝟙 _)]
      simp
    · fin_cases i <;> rfl
  have he : SSet.π₀.mk ((H.edge.app j).app (op ⦋0⦌) (z.1, SSet.stdSimplex.obj₀Equiv.symm 0)) =
      SSet.π₀.mk ((H.edge.app j).app (op ⦋0⦌) (z.1, SSet.stdSimplex.obj₀Equiv.symm 1)) := by
    rw [← pt 0, ← pt 1]
    have nat : ∀ i : Fin 2, (H.edge.app j).app (op ⦋0⦌)
        ((X.obj j ⊗ Δ[1] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op u) =
          (W.obj j).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op ((H.edge.app j).app (op ⦋1⦌) u) :=
      fun i => ConcreteCategory.congr_hom ((H.edge.app j).naturality _) u
    exact (congrArg SSet.π₀.mk (nat 0)).trans
      (((Canon.π₀_mk_vertex _ _).trans (Canon.π₀_mk_vertex _ _).symm).trans
        (congrArg SSet.π₀.mk (nat 1)).symm)
  have h₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) = SimplexCategory.δ 1 := by decide
  have h₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2) = SimplexCategory.δ 0 := by decide
  have hg : SSet.π₀.mk ((g.app j).app (op ⦋0⦌) z) =
      SSet.π₀.mk ((f.app j).app (op ⦋0⦌) z) := by
    have eg : (mapSpace X W).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op H.edge = g := by
      rw [h₀]; exact H.src_eq
    have ef : (mapSpace X W).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op H.edge = f := by
      rw [h₁]; exact H.tgt_eq
    have k₀ := key 0
    have k₁ := key 1
    rw [eg] at k₀
    rw [ef] at k₁
    exact k₀.trans (he.trans k₁.symm)
  rw [hg]
  exact h j z

variable (X) in
/-- A map into the subdiagram has all its values in the chosen components. -/
theorem mk_mem_valuesClasses_postcomp (hW : Canon.IsInjectivelyFibrant W)
    (f : (mapSpace X (componentsDiagram hS)) _⦋0⦌) :
    SSet.π₀.mk ((mapSpace.postcomp X (componentsDiagramι hS)).app (op ⦋0⦌) f) ∈
      valuesClasses S X :=
  (mk_mem_valuesClasses_iff hW _).2 fun j z =>
    Canon.π₀_mk_mem_of_componentsSubcomplex (S j) ((f.app j).app (op ⦋0⦌) z)

variable (X) in
/-- Maps into the subdiagram are the maps with all values in the chosen components. -/
theorem isIso_componentsLift_postcomp (hW : Canon.IsInjectivelyFibrant W) :
    IsIso (componentsLift (valuesClasses S X) (mapSpace.postcomp X (componentsDiagramι hS))
      (mk_mem_valuesClasses_postcomp hS X hW)) := by
  have : ∀ l, IsIso ((componentsLift (valuesClasses S X)
      (mapSpace.postcomp X (componentsDiagramι hS))
      (mk_mem_valuesClasses_postcomp hS X hW)).app l) := fun l => by
    refine (isIso_iff_bijective _).2 ⟨fun φ ψ e => ?_, fun φ => ?_⟩
    · have e' : φ ≫ componentsDiagramι hS = ψ ≫ componentsDiagramι hS := congrArg Subtype.val e
      exact (cancel_mono (componentsDiagramι hS)).1 e'
    · refine ⟨componentsDiagramLift hS φ.1 fun j z => ?_, Subtype.ext
        (componentsDiagramLift_ι hS φ.1 _)⟩
      obtain ⟨i, hi⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective z.2
      have h := (mk_mem_valuesClasses_iff hW _).1 (φ.2 i) j
        (z.1, SSet.stdSimplex.obj₀Equiv.symm 0)
      have ez : (z.1, SSet.stdSimplex.obj₀Equiv.symm i) = z := Prod.ext rfl hi
      rw [← ez]
      have et : (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ l.unop i)).app (op ⦋0⦌)
          (SSet.stdSimplex.obj₀Equiv.symm 0) = SSet.stdSimplex.obj₀Equiv.symm i := by
        refine SSet.stdSimplex.obj₀Equiv.injective ?_
        rfl
      rw [← et]
      exact h
  exact NatIso.isIso_of_isIso_app _

variable {Y : J ⥤ SSet.{0}}

/-- **Maps into a summand.**  If an injectively fibrant diagram maps by weak equivalences onto
chosen components of another, composition with the map is a weak equivalence onto the components
of maps with all values in the chosen ones. -/
theorem isWeakEquivalence_postcomp_summand (hS : IsStableComponents S)
    (hW : Canon.IsInjectivelyFibrant W) (hY : Canon.IsInjectivelyFibrant Y) (η : Y ⟶ W)
    (hη : ∀ j (y : (Y.obj j) _⦋0⦌), SSet.π₀.mk ((η.app j).app (op ⦋0⦌) y) ∈ S j)
    (hwe : ∀ j, Canon.IsWeakEquivalence (componentsLift (S j) (η.app j) (hη j))) :
    Canon.IsWeakEquivalence (componentsLift (valuesClasses S X) (mapSpace.postcomp X η)
      fun f => (mk_mem_valuesClasses_iff hW _).2 fun j z => hη j ((f.app j).app (op ⦋0⦌) z)) := by
  have := isIso_componentsLift_postcomp hS X hW
  have h := (Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise
    (g := componentsDiagramLift hS η hη) hwe hY
    (isInjectivelyFibrant_componentsDiagram hS hW) X).comp
      (Canon.IsWeakEquivalence.of_isIso (componentsLift (valuesClasses S X)
        (mapSpace.postcomp X (componentsDiagramι hS)) (mk_mem_valuesClasses_postcomp hS X hW)))
  convert h using 1
  refine (cancel_mono (componentsSubcomplex _ (valuesClasses S X)).ι).1 ?_
  rw [Category.assoc, Canon.componentsLift_ι, Canon.componentsLift_ι,
    ← Canon.mapSpace.postcomp_comp, componentsDiagramLift_ι]

/-- **The square of restrictions of a summand.**  When having values in the chosen components is
decided on a smaller source, restriction to it is the pullback of restriction in the larger
target, up to weak equivalence. -/
theorem isWeakEquivalence_gap_summand (hS : IsStableComponents S)
    (hW : Canon.IsInjectivelyFibrant W) (hY : Canon.IsInjectivelyFibrant Y) (η : Y ⟶ W)
    (hη : ∀ j (y : (Y.obj j) _⦋0⦌), SSet.π₀.mk ((η.app j).app (op ⦋0⦌) y) ∈ S j)
    (hwe : ∀ j, Canon.IsWeakEquivalence (componentsLift (S j) (η.app j) (hη j)))
    {X' : J ⥤ SSet.{0}} (α : X ⟶ X') [Mono α]
    (hdet : ∀ c, c ∈ valuesClasses S X' ↔
      SSet.mapπ₀ (mapSpace.precomp α W) c ∈ valuesClasses S X) :
    Canon.IsWeakEquivalence (pullback.lift (mapSpace.postcomp X' η) (mapSpace.precomp α Y)
      (mapSpace_precomp_postcomp α η).symm) := by
  let TX := valuesClasses S X
  let TX' := valuesClasses S X'
  let ιX := (componentsSubcomplex (mapSpace X W) TX).ι
  let ιX' := (componentsSubcomplex (mapSpace X' W) TX').ι
  let r : (componentsSubcomplex _ TX' : SSet.{0}) ⟶ (componentsSubcomplex _ TX : SSet.{0}) :=
    componentsLift TX (ιX' ≫ mapSpace.precomp α W) fun z => by
      rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk]
      exact (hdet _).1 (Canon.π₀_mk_mem_of_componentsSubcomplex TX' z)
  have hr : r ≫ ιX = ιX' ≫ mapSpace.precomp α W := Canon.componentsLift_ι _ _ _
  have := mapSpace.fibration_precomp α hW
  have : Fibration ιX' := Canon.fibration_componentsSubcomplex_ι _ TX'
  have : Fibration (r ≫ ιX) := by rw [hr]; infer_instance
  have : Fibration r := Canon.fibration_of_comp_mono (i := ιX) ‹_›
  have sq : IsPullback ιX' r (mapSpace.precomp α W) ιX := by
    refine IsPullback.of_forall_isPullback_app fun l =>
      (Types.isPullback_iff _ _ _ _).2 ⟨congrArg (fun φ => NatTrans.app φ l) hr.symm, ?_, ?_⟩
    · rintro u v ⟨h, -⟩
      exact Subtype.ext h
    · intro v u h
      refine ⟨⟨v, fun i => (hdet _).2 ?_⟩, rfl, Subtype.ext ?_⟩
      · rw [SSet.mapπ₀_mk, NatTrans.naturality_apply]
        exact (show (mapSpace.precomp α W).app l v = u.1 from h).symm ▸ u.2 i
      · exact h
  let eX := componentsLift TX (mapSpace.postcomp X η) fun f =>
    (mk_mem_valuesClasses_iff hW _).2 fun j z => hη j ((f.app j).app (op ⦋0⦌) z)
  let eX' := componentsLift TX' (mapSpace.postcomp X' η) fun f =>
    (mk_mem_valuesClasses_iff hW _).2 fun j z => hη j ((f.app j).app (op ⦋0⦌) z)
  have := mapSpace.kanComplex hY (X := X)
  have := mapSpace.kanComplex hW (X := X)
  have : Fibration ιX := Canon.fibration_componentsSubcomplex_ι _ TX
  have : SSet.KanComplex (componentsSubcomplex _ TX : SSet.{0}) := isFibrant_of_fibration ιX
  let q := pullback.snd (mapSpace.precomp α W) (mapSpace.postcomp X η)
  have hfst : pullback.fst (mapSpace.precomp α W) (mapSpace.postcomp X η) ≫
      mapSpace.precomp α W = (q ≫ eX) ≫ ιX := by
    rw [Category.assoc, Canon.componentsLift_ι]
    exact pullback.condition
  let c := sq.lift (pullback.fst _ _) (q ≫ eX) hfst
  have out : IsPullback (c ≫ ιX') q (mapSpace.precomp α W) (eX ≫ ιX) := by
    rw [sq.lift_fst, Canon.componentsLift_ι]
    exact IsPullback.of_hasPullback _ _
  have hc : Canon.IsWeakEquivalence c :=
    Canon.IsWeakEquivalence.of_isPullback (isWeakEquivalence_postcomp_summand hS hW hY η hη hwe)
      (IsPullback.of_right out (sq.lift_snd _ _ hfst) sq)
  refine (Canon.IsWeakEquivalence.comp_iff_left hc).1 ?_
  convert isWeakEquivalence_postcomp_summand (X := X') hS hW hY η hη hwe using 1
  refine (cancel_mono ιX').1 ?_
  rw [Category.assoc, sq.lift_fst, pullback.lift_fst, Canon.componentsLift_ι]

end TangleGeneral.Values
