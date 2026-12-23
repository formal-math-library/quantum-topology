import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Canon.Lemmas.Bordism.Higher.Outside
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.TimedSlices
import Canon.TangleGeneral.Local.Proofs.Prism

/-!
# Configurations in two colours over the simplices

The labelled configurations with labels on two copies of the extended simplices, with their
intervals of time, form a cosimplicial diagram.  The configurations with labels in two points map
into it in every degree by colouring along the affine simplices.  As an extended simplex is
contractible this is local, and two faces meet in their common face, so that restriction from the
maps out of these families to those out of configurations with two colours is a trivial fibration.

## Main definitions

* `TangleGeneral.DimensionOne.configFamily k`: the cosimplicial diagram.
* `TangleGeneral.DimensionOne.configBase k`: the map of the configurations with two colours.

## Main results

* `TangleGeneral.DimensionOne.isLocal_configBase`: this map is local in every degree.
* `TangleGeneral.DimensionOne.rlp_singMap_configBase`: restriction along its graph is a trivial
  fibration.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite SimplexCategory HigherBord HigherTangle
open TangleGeneral.Local (Diagram prism prismed graph sing singMap tensorFst)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.DimensionOne

variable (k : ℕ)

/-- The one plane of dimension zero, over a space of labels. -/
abbrev basePlanes (P : Type) [TopologicalSpace P] :
    C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0)))) :=
  ContinuousMap.const P (basePoint 0 k 0)

/-- An affine map of extended simplices on two copies of them. -/
abbrev simplexMap {m n : SimplexCategory} (f : m ⟶ n) :
    C(ExtSimplex m.len × Bool, ExtSimplex n.len × Bool) :=
  (ContinuousMap.mk (ExtSimplex.map f.toOrderHom) (ExtSimplex.continuous_map _)).prodMap
    (ContinuousMap.id Bool)

/-- **The configurations with labels in two copies of the extended simplices.** -/
def configFamily : SimplexCategory ⥤ Diagram (k + (0 + 1)) where
  obj m := timedLabelled (basePlanes k (ExtSimplex m.len × Bool))
  map f := timedMap (simplexMap f) fun _ ↦ rfl
  map_id m := by
    refine diagram_hom_ext fun K L z ↦ ?_
    refine Prod.ext (Labels.LabelledSimplex.ext_label ?_ fun q _ _ ↦ ?_) rfl
    · rfl
    · exact Prod.ext (ExtSimplex.map_id _) rfl
  map_comp f g := by
    refine diagram_hom_ext fun K L z ↦ ?_
    refine Prod.ext (Labels.LabelledSimplex.ext_label ?_ fun q _ _ ↦ ?_) rfl
    · rfl
    · exact Prod.ext (ExtSimplex.map_comp f.toOrderHom g.toOrderHom _) rfl

variable {k}

/-- A configuration with two colours, coloured also by an affine simplex. -/
def addColour {J : Fin (k + 0) → ℕ} {m l : ℕ} (t : Fin (l + 1) → Fin (m + 1))
    (σ : Labels.LabelledSimplex (basePlanes k Bool) J l) :
    Labels.LabelledSimplex (basePlanes k (ExtSimplex m × Bool)) J l where
  toPBordSimplex := σ.toPBordSimplex
  isSubmanifold := σ.isSubmanifold
  label := (ContinuousMap.mk (fun q : Labels.points σ.M ↦ ExtSimplex.map t q.1.2)
    ((ExtSimplex.continuous_map t).comp (continuous_snd.comp continuous_subtype_val))).prodMk
      σ.label
  toSubmodule_label := σ.toSubmodule_label

/-- Equal labelled configurations have equal labels. -/
theorem label_eq {P : Type} [TopologicalSpace P]
    {a : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0))))}
    {J : Fin (k + 0) → ℕ} {l : ℕ} {σ τ : Labels.LabelledSimplex a J l} (h : σ = τ)
    (q : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0)) × ExtSimplex l) (hq : q.1 ∈ fibre σ.M q.2)
    (hq' : q.1 ∈ fibre τ.M q.2) : σ.label ⟨q, hq⟩ = τ.label ⟨q, hq'⟩ := by
  subst h
  rfl

variable (k) in
/-- The configurations with two colours and intervals of time, coloured along a simplex. -/
def configBaseLevel (m : SimplexCategory) (K : (Fin (k + (0 + 1)) → SimplexCategory)ᵒᵖ) :
    ((prism (timedLabelled (basePlanes k Bool))).obj m).obj K ⟶ ((configFamily k).obj m).obj K where
  app L := ↾fun z ↦
    (addColour (m := m.len) (SSet.stdSimplex.objEquiv z.2).toOrderHom z.1.1, z.1.2)
  naturality L L' f := by
    refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    refine Prod.ext (Labels.LabelledSimplex.ext_label ?_ fun q _ _ ↦ ?_) rfl
    · rfl
    · exact Prod.ext (ExtSimplex.map_comp f.unop.toOrderHom
        (SSet.stdSimplex.objEquiv z.2).toOrderHom _) rfl

variable (k) in
/-- **The configurations with two colours, coloured along the simplices.** -/
def configBase : prism (timedLabelled (basePlanes k Bool)) ⟶ configFamily k where
  app m :=
    { app := configBaseLevel k m
      naturality := fun K K' g ↦ by
        refine NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
        refine Prod.ext (Labels.LabelledSimplex.ext_label ?_ fun q _ _ ↦ ?_) rfl <;> rfl }
  naturality m n f := by
    refine diagram_hom_ext fun K L z ↦ ?_
    refine Prod.ext (Labels.LabelledSimplex.ext_label ?_ fun q _ _ ↦ ?_) rfl
    · rfl
    · exact Prod.ext (ExtSimplex.map_comp (SSet.stdSimplex.objEquiv z.2).toOrderHom
        f.toOrderHom _) rfl

/-- The graph of the colouring is a monomorphism. -/
instance mono_graph_configBase (m : SimplexCategory) : Mono ((graph (configBase k)).app m) :=
  (NatTrans.mono_iff_mono_app _).2 fun K ↦ (NatTrans.mono_iff_mono_app _).2 fun L ↦
    (mono_iff_injective _).2 fun ⟨⟨σ, I⟩, t⟩ ⟨⟨σ', I'⟩, t'⟩ e ↦ by
      obtain rfl : t = t' := (congrArg Prod.snd e :)
      obtain rfl : I = I' := (congrArg (fun z ↦ z.1.2) e :)
      have e' := (congrArg (fun z ↦ z.1.1) e :)
      refine Prod.ext (Prod.ext (Labels.LabelledSimplex.ext_label
        (congrArg Labels.LabelledSimplex.toPBordSimplex e' :) fun q hq hq' ↦ ?_) rfl) rfl
      exact congrArg Prod.snd (label_eq e' q hq hq')

variable (k) in
/-- Forgetting the colours in the simplices. -/
abbrev forgetSimplex (m : SimplexCategory) :
    timedLabelled (basePlanes k (ExtSimplex m.len × Bool)) ⟶ timedLabelled (basePlanes k Bool) :=
  timedMap ContinuousMap.snd fun _ ↦ rfl

/-- Forgetting the colours in the simplices is local, these being contractible. -/
theorem isLocal_forgetSimplex (m : SimplexCategory) : Local.IsLocal (forgetSimplex k m) := by
  refine Local.isLocal_of_levelwise fun K ↦ ?_
  let g : C(Bool, ExtSimplex m.len × Bool) :=
    (ContinuousMap.const Bool (ExtSimplex.vertex 0)).prodMk (ContinuousMap.id Bool)
  have hc : Continuous fun w : unitInterval × (ExtSimplex m.len × Bool) ↦
      ExtSimplex.lineTo (ExtSimplex.vertex 0) w.2.1 (w.1 : ℝ) := by
    unfold ExtSimplex.lineTo
    exact Continuous.subtype_mk (by fun_prop) _
  let H : C(unitInterval × (ExtSimplex m.len × Bool), ExtSimplex m.len × Bool) :=
    (ContinuousMap.mk _ hc).prodMk
      (ContinuousMap.snd.comp ContinuousMap.snd)
  have h := Labels.Labelled.isWeakEquivalence_map_app (a := basePlanes k (ExtSimplex m.len × Bool))
    (a' := basePlanes k Bool) ContinuousMap.snd (fun _ ↦ rfl) g (fun _ ↦ rfl) H (fun _ _ ↦ rfl)
    (fun z ↦ Prod.ext (ExtSimplex.lineTo_zero _ _) rfl)
    (fun z ↦ Prod.ext (ExtSimplex.lineTo_one _ _) rfl)
    ContinuousMap.snd (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    ((Slices.forgetTime k 0).obj K)
  exact ((HigherCat.Bridge.isWeakEquivalence_iff _).2 h).whiskerRight _

/-- **The colouring is local in every degree.** -/
theorem isLocal_configBase (m : SimplexCategory) : Local.IsLocal ((configBase k).app m) := by
  induction m using SimplexCategory.rec with
  | _ n =>
    refine Local.IsLocal.of_comp_right (isLocal_forgetSimplex ⦋n⦌) ?_
    have e : (configBase k).app ⦋n⦌ ≫ forgetSimplex k ⦋n⦌ =
        tensorFst (timedLabelled (basePlanes k Bool)) Δ[n] := by
      refine diagram_hom_ext fun K L z ↦ ?_
      refine Prod.ext (Labels.LabelledSimplex.ext_label ?_ fun q _ _ ↦ ?_) rfl <;> rfl
    exact e ▸ Local.isLocal_tensorFst _ n

/-- The faces of extended simplices with two colours are injective. -/
theorem simplexMap_δ_injective {n : ℕ} (i : Fin (n + 2)) :
    Function.Injective (simplexMap (δ i)) := fun x y e ↦ by
  refine Prod.ext ?_ (congrArg Prod.snd e :)
  rw [← ExtSimplex.faceProj_map i x.1, ← ExtSimplex.faceProj_map i y.1]
  exact congrArg (ExtSimplex.faceProj i) (congrArg Prod.fst e :)

/-- The faces of the families are monomorphisms. -/
theorem mono_configFamily_map (n : ℕ) (i : Fin (n + 2)) : Mono ((configFamily k).map (δ i)) :=
  (NatTrans.mono_iff_mono_app _).2 fun K ↦ (NatTrans.mono_iff_mono_app _).2 fun L ↦
    (mono_iff_injective _).2 fun ⟨σ, I⟩ ⟨σ', I'⟩ e ↦ by
      have e' := (congrArg Prod.fst e :)
      refine Prod.ext (Labels.LabelledSimplex.ext_label
        (congrArg Labels.LabelledSimplex.toPBordSimplex e' :) fun q hq hq' ↦ ?_)
        (congrArg Prod.snd e :)
      exact simplexMap_δ_injective i (label_eq e' q hq hq')

/-- Two faces of the families meet in their common face. -/
theorem exists_configFamily_face (n : ℕ) (i j : Fin (n + 2)) (hij : i ≤ j)
    {K : (Fin (k + (0 + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (y y' : (((configFamily k).obj ⦋n + 1⦌).obj K).obj L)
    (e : (((configFamily k).map (δ i.castSucc)).app K).app L y =
      (((configFamily k).map (δ j.succ)).app K).app L y') :
    ∃ z, (((configFamily k).map (δ j)).app K).app L z = y ∧
      (((configFamily k).map (δ i)).app K).app L z = y' := by
  obtain ⟨σ, I⟩ := y
  obtain ⟨σ', I'⟩ := y'
  obtain rfl : I = I' := (congrArg Prod.snd e :)
  have e' := (congrArg Prod.fst e :)
  have hM : σ.toPBordSimplex = σ'.toPBordSimplex :=
    (congrArg Labels.LabelledSimplex.toPBordSimplex e' :)
  have hL : ∀ q hq hq', ExtSimplex.map i.castSucc.succAbove (σ.label ⟨q, hq⟩).1 =
      ExtSimplex.map j.succ.succAbove (σ'.label ⟨q, hq'⟩).1 ∧
        (σ.label ⟨q, hq⟩).2 = (σ'.label ⟨q, hq'⟩).2 := fun q hq hq' ↦
    ⟨(congrArg Prod.fst (label_eq e' q hq hq') :), (congrArg Prod.snd (label_eq e' q hq hq') :)⟩
  have hq' : ∀ {q : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0)) × ExtSimplex L.unop.len},
      q.1 ∈ fibre σ.M q.2 → q.1 ∈ fibre σ'.M q.2 := fun {q} hq ↦ hM ▸ hq
  have h0 : ∀ q : Labels.points σ.M, (σ.label q).1.1 j = 0 := fun q ↦ by
    have h := (hL q.1 q.2 (hq' q.2)).1
    have h' := congrArg (fun s : ExtSimplex (n + 2) ↦ s.1 (i.castSucc.succAbove j)) h
    simp only [ExtSimplex.map_succAbove_val_succAbove] at h'
    rw [h', Fin.succAbove_castSucc_of_le _ _ hij, ExtSimplex.map_succAbove_val_self]
  let z : Labels.LabelledSimplex (basePlanes k (ExtSimplex n × Bool)) _ L.unop.len :=
    { toPBordSimplex := σ.toPBordSimplex
      isSubmanifold := σ.isSubmanifold
      label := ((ContinuousMap.mk (ExtSimplex.faceProj j)
        (ExtSimplex.continuous_faceProj j)).prodMap (ContinuousMap.id Bool)).comp σ.label
      toSubmodule_label := σ.toSubmodule_label }
  refine ⟨(z, I), Prod.ext (Labels.LabelledSimplex.ext_label rfl fun q hq _ ↦
      Prod.ext (ExtSimplex.map_faceProj j _ (h0 ⟨q, hq⟩)) rfl) rfl,
    Prod.ext (Labels.LabelledSimplex.ext_label hM fun q hq hq₂ ↦ Prod.ext ?_ (hL q hq hq₂).2) rfl⟩
  change ExtSimplex.map i.succAbove (ExtSimplex.faceProj j (σ.label ⟨q, hq⟩).1) = _
  refine ((ExtSimplex.faceProj_map j.succ _).symm.trans (congrArg (ExtSimplex.faceProj j.succ) ?_)
    ).trans (ExtSimplex.faceProj_map j.succ _)
  refine ((ExtSimplex.map_comp i.succAbove j.succ.succAbove _).symm.trans ((congrArg
    (fun f : Fin (n + 1) → Fin (n + 3) ↦
      ExtSimplex.map f (ExtSimplex.faceProj j (σ.label ⟨q, hq⟩).1))
    (congrArg (fun f : ⦋n⦌ ⟶ ⦋n + 2⦌ ↦ ⇑f.toOrderHom) (δ_comp_δ hij) :)).trans
      (ExtSimplex.map_comp j.succAbove i.castSucc.succAbove _))).trans ?_
  exact (congrArg (ExtSimplex.map i.castSucc.succAbove)
    (ExtSimplex.map_faceProj j _ (h0 ⟨q, hq⟩))).trans (hL q hq hq₂).1

/-- **Restriction to the configurations with two colours is a trivial fibration.** -/
theorem rlp_singMap_configBase {Z : Diagram (k + (0 + 1))} (hZ : Local.IsTarget Z) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      (singMap (graph (configBase k)) Z :
        sing (prismed (configFamily k)) Z ⟶
          Canon.mapSpace (timedLabelled (basePlanes k Bool)) Z) :=
  Local.rlp_singMap_graph (configBase k) mono_configFamily_map exists_configFamily_face
    isLocal_configBase hZ

end TangleGeneral.DimensionOne
