import Canon.TangleGeneral.Continuous.Proofs.Comparison
import Canon.TangleGeneral.Continuous.Proofs.Marked.CutModel
import Canon.TangleGeneral.Higher.Proofs.Classes.Open
import Canon.TangleGeneral.Labels.Proofs.UnionTransfer

/-!
# Marked tangles and their continuous families

For a condition on marked points the tangles labelled by values which meet it at every point form
a subdiagram of all labelled tangles.  When the condition is open they compare by a weak
equivalence at every level with the continuous families of marked members, which may be cut.  So
the locality of a class of families in a larger one, or of the union of two classes, gives the
same for the tangles.

## Main definitions

* `TangleGeneral.Continuous.markedSub G π`: the tangles with good values.
* `TangleGeneral.Continuous.markedCutSub G G' π`: the families of the smaller class.
* `TangleGeneral.Continuous.toMarkedDiagram G π`: the comparison.

## Main results

* `TangleGeneral.Continuous.isWeakEquivalence_toMarkedCutSub`: the comparison of a class.
* `TangleGeneral.Continuous.isLocal_homOfLE_markedSub`: the transfer of locality.
* `TangleGeneral.Continuous.isLocal_union_markedSub`: the transfer for unions of two classes.
* `TangleGeneral.Higher.isOpenCondition_filtrationCondition`: the steps are open classes.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex Labelled pathStart labelModel regridLabels)
open TangleGeneral.Local (Sub IsLocal)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Continuous

variable {k n : ℕ} {V : Type} [TopologicalSpace V] {G G' : MarkCondition k n V}
  {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}

/-- The labels of tangles with values. -/
abbrev markedTangles (π : C(X, Plane k n)) (V : Type) [TopologicalSpace V] :
    Local.Diagram (k + n) :=
  Labelled (r := 0) (pathStart (markProj π V))

variable (G π) in
/-- **The marked tangles of a condition:** every value is good at its point. -/
def markedSub : Sub (markedTangles π V) :=
  Sub.ofMem
    (fun {_ _} σ ↦ ∀ s, IsMarkedAt G (simplexMembers (σ : LabelledSimplex _ _ _) s))
    (fun {d _ _} f σ h s ↦ by
      let σ' : LabelledSimplex (r := 0) (pathStart (markProj π V)) (fun i ↦ (d.unop i).len) _ := σ
      show IsMarkedAt G (simplexMembers (σ'.spatial f.unop.toOrderHom) s)
      rw [congrFun (simplexMembers_spatial f.unop.toOrderHom σ') s]
      exact h _)
    fun {d _} a {_} σ h s ↦ by
      let σ' : LabelledSimplex (r := 0) (pathStart (markProj π V)) (fun i ↦ (d.unop i).len) _ := σ
      show IsMarkedAt G (simplexMembers (σ'.reindex fun i ↦ (a.unop i).toOrderHom) s)
      rw [congrFun (simplexMembers_reindex (fun i ↦ (a.unop i).toOrderHom) σ') s]
      exact ((isMarkedFamily_iff.2 ⟨isTangFamily_simplexMembers σ', h⟩).restrict _).good s

/-- A condition which holds more often gives more marked tangles. -/
theorem markedSub_mono (h : ∀ {U e v}, G.Good U e v → G'.Good U e v) :
    markedSub G π ≤ markedSub G' π :=
  fun _ _ _ hσ s e z hz ↦ h (hσ s e z hz)

variable (G G' π) in
/-- The families of marked members for one condition all of whose values meet another. -/
def markedCutSub : Sub (markedCutModel G' π).diagram :=
  Sub.ofMem (fun {d L} (v : ((markedCutModel G' π).level fun i ↦ (d.unop i).len).obj L) ↦
      ∀ s, IsMarkedAt G (v.1 s))
    (fun _ _ h _ ↦ h _)
    fun _ _ _ h s ↦ (h s).regrid _ _

/-- The condition of the model is met by all its families. -/
theorem mem_markedCutSub_self {d : (Fin (k + n) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (v : ((markedCutModel G π).diagram.obj d).obj L) : (markedCutSub G G π).Mem v :=
  v.2.2

variable (G π) in
/-- **The comparison:** marked tangles restricted to continuous families of marked members. -/
def toMarkedDiagram : (markedSub G π).toDiagram ⟶ (markedCutModel G π).diagram where
  app d :=
    { app := fun L ↦ ↾fun σ ↦ ⟨simplexMembers σ.1 ∘ stdToExt,
        (isTangFamily_simplexMembers σ.1).comp ⟨_, continuous_stdToExt⟩,
        fun s ↦ σ.2 (stdToExt s)⟩
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _
        fun (σ : {σ : LabelledSimplex _ _ _ // _}) ↦ Subtype.ext <| funext fun s ↦ by
          show simplexMembers (σ.1.spatial f.unop.toOrderHom) (stdToExt s) =
            simplexMembers σ.1 (stdToExt (Canon.TopologicalSimplex.map f.unop s))
          rw [simplexMembers_spatial, stdToExt_map]
          rfl }
  naturality _ _ g := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _
    fun (σ : {σ : LabelledSimplex _ _ _ // _}) ↦ Subtype.ext <| funext fun s ↦
      congrFun (simplexMembers_reindex (fun i ↦ (g.unop i).toOrderHom) σ.1) (stdToExt s)

variable (G G' π) in
/-- The tangles of the smaller class inside those of the larger. -/
def markedSubIn : Sub (markedSub G' π).toDiagram :=
  Sub.preimage (markedSub G' π).ι (markedSub G π)

/-- The comparison sends the smaller class to the smaller class. -/
theorem mem_markedCutSub_toMarkedDiagram {d : (Fin (k + n) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (σ : ((markedSub G' π).toDiagram.obj d).obj L)
    (h : (markedSubIn G G' π).Mem σ) :
    (markedCutSub G G' π).Mem (((toMarkedDiagram G' π).app d).app L σ) :=
  fun s ↦ h (stdToExt s)

variable (G G' π) in
/-- The comparison of a class inside a larger one. -/
abbrev toMarkedCutSub : (markedSubIn G G' π).toDiagram ⟶ (markedCutSub G G' π).toDiagram :=
  Sub.restrictAlong (toMarkedDiagram G' π) fun z hz ↦ mem_markedCutSub_toMarkedDiagram z hz

/-- **An open class compares** with its continuous families by a weak equivalence at every
level. -/
theorem isWeakEquivalence_toMarkedCutSub (hG : G.IsOpenCondition)
    (h : ∀ {U e v}, G.Good U e v → G'.Good U e v) (d : (Fin (k + n) → SimplexCategory)ᵒᵖ) :
    Canon.IsWeakEquivalence ((toMarkedCutSub G G' π).app d) := by
  let M := markedModel G hG π fun i ↦ (d.unop i).len
  let a : (markedSubIn G G' π).toDiagram.obj d ⟶ M.smooth :=
    { app := fun L ↦ ↾fun σ ↦ ⟨simplexMembers σ.1.1,
        ⟨isTangFamily_simplexMembers σ.1.1, stableTuple σ.1.1.toPBordSimplex, rfl⟩, σ.2⟩
      naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
        Subtype.ext (simplexMembers_spatial f.unop.toOrderHom σ.1.1) }
  have : ∀ L, IsIso (a.app L) := fun L ↦ (isIso_iff_bijective _).2
    ⟨fun σ τ e ↦ Subtype.ext (Subtype.ext (simplexMembers_injective (congrArg Subtype.val e :))),
      fun ⟨v, ⟨hv, hT⟩, hgood⟩ ↦ by
        obtain ⟨σ, rfl⟩ := exists_simplexMembers_eq hv hT
        exact ⟨⟨⟨σ, fun s e z hz ↦ h (hgood s e z hz)⟩, hgood⟩, rfl⟩⟩
  have := NatIso.isIso_of_isIso_app a
  let b : (pointwiseSub (tangModel (markProj π V) fun i ↦ (d.unop i).len) (IsMarkedAt G) :
      SSet.{0}) ⟶ (markedCutSub G G' π).toDiagram.obj d :=
    { app := fun L ↦ ↾fun v ↦ ⟨⟨v.1.1, v.1.2, fun s e z hz ↦ h (v.2 s e z hz)⟩, v.2⟩
      naturality := fun _ _ _ ↦ rfl }
  have : IsIso b :=
    ⟨{ app := fun L ↦ ↾fun v ↦ ⟨⟨v.1.1, v.1.2.1⟩, v.2⟩, naturality := fun _ _ _ ↦ rfl },
      rfl, rfl⟩
  rw [show (toMarkedCutSub G G' π).app d = a ≫ markedRestrict G hG π _ ≫ b from
    SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext (Subtype.ext rfl)]
  exact (Canon.IsWeakEquivalence.of_isIso a).comp
    ((isWeakEquivalence_markedRestrict G hG π _).comp (Canon.IsWeakEquivalence.of_isIso b))

/-- **The marked tangles of an open condition** compare with the continuous families of marked
members by a local map. -/
theorem isLocal_toMarkedDiagram (hG : G.IsOpenCondition) : IsLocal (toMarkedDiagram G π) := by
  have hin : ∀ {d L} (σ : ((markedSub G π).toDiagram.obj d).obj L),
      (markedSubIn G G π).Mem σ := fun σ ↦ σ.2
  have := Sub.isIso_lift (𝟙 (markedSub G π).toDiagram) (markedSubIn G G π)
    (fun σ ↦ hin σ) (fun {_ _} ↦ Function.injective_id) fun σ _ ↦ ⟨σ, rfl⟩
  have := Sub.isIso_lift (𝟙 (markedCutModel G π).diagram) (markedCutSub G G π)
    (fun v ↦ mem_markedCutSub_self v) (fun {_ _} ↦ Function.injective_id) fun v _ ↦ ⟨v, rfl⟩
  have e : toMarkedDiagram G π = Sub.lift (𝟙 _) (markedSubIn G G π) (fun σ ↦ hin σ) ≫
      toMarkedCutSub G G π ≫ inv (Sub.lift (𝟙 _) (markedCutSub G G π)
        fun v ↦ mem_markedCutSub_self v) := by
    rw [← Category.assoc, IsIso.eq_comp_inv]
    rfl
  rw [e]
  exact (Local.isLocal_of_isIso _).comp
    ((Local.isLocal_of_levelwise (isWeakEquivalence_toMarkedCutSub hG id)).comp
      (Local.isLocal_of_isIso _))

/-- **Transfer of locality:** when the families of the smaller class are local in those of the
larger, so are the tangles. -/
theorem isLocal_homOfLE_markedSub (hG : G.IsOpenCondition) (hG' : G'.IsOpenCondition)
    (h : ∀ {U e v}, G.Good U e v → G'.Good U e v) (hloc : IsLocal (markedCutSub G G' π).ι) :
    IsLocal (Sub.homOfLE (markedSub_mono (π := π) h)) := by
  have hi : IsLocal (markedSubIn G G' π).ι := by
    refine (isLocal_toMarkedDiagram hG').of_comp_right ?_
    rw [show (markedSubIn G G' π).ι ≫ toMarkedDiagram G' π =
      toMarkedCutSub G G' π ≫ (markedCutSub G G' π).ι from rfl]
    exact (Local.isLocal_of_levelwise (isWeakEquivalence_toMarkedCutSub hG h)).comp hloc
  have := Sub.isIso_lift (Sub.homOfLE (markedSub_mono (π := π) h)) (markedSubIn G G' π)
    (fun σ ↦ σ.2) (fun {_ _} _ _ e ↦ Subtype.ext (congrArg Subtype.val e :))
    fun σ hσ ↦ ⟨⟨σ.1, hσ⟩, rfl⟩
  rw [← Sub.lift_ι (Sub.homOfLE (markedSub_mono (π := π) h)) (markedSubIn G G' π) fun σ ↦ σ.2]
  exact (Local.isLocal_of_isIso _).comp hi

variable {G₁ G₂ G₁₂ : MarkCondition k n V}

/-- **Transfer for two classes:** when the families in one of two classes are local in a third,
so are the tangles in one of them. -/
theorem isLocal_union_markedSub (hG₁ : G₁.IsOpenCondition) (hG₂ : G₂.IsOpenCondition)
    (hG₁₂ : G₁₂.IsOpenCondition) (hG' : G'.IsOpenCondition)
    (h₁ : ∀ {U e v}, G₁.Good U e v → G'.Good U e v)
    (h₂ : ∀ {U e v}, G₂.Good U e v → G'.Good U e v)
    (h₁₂ : ∀ {U e v}, G₁₂.Good U e v ↔ G₁.Good U e v ∧ G₂.Good U e v)
    (hloc : IsLocal (Sub.union (markedCutSub G₁ G' π) (markedCutSub G₂ G' π)).ι) :
    IsLocal (Sub.homOfLE (show Sub.union (markedSub G₁ π) (markedSub G₂ π) ≤ markedSub G' π from
      fun _ _ _ hσ ↦ hσ.elim (markedSub_mono h₁ _) (markedSub_mono h₂ _))) := by
  have hsplit : ∀ {K : Fin (k + n) → ℕ} (μ : TangMember (markProj π V) K),
      IsMarkedAt G₁₂ μ ↔ IsMarkedAt G₁ μ ∧ IsMarkedAt G₂ μ := fun μ ↦
    ⟨fun h ↦ ⟨fun e z hz ↦ (h₁₂.1 (h e z hz)).1, fun e z hz ↦ (h₁₂.1 (h e z hz)).2⟩,
      fun h e z hz ↦ h₁₂.2 ⟨h.1 e z hz, h.2 e z hz⟩⟩
  have h' : ∀ {U e v}, G₁₂.Good U e v → G'.Good U e v := fun h ↦ h₁ (h₁₂.1 h).1
  have hU : IsLocal (Sub.union (markedSubIn G₁ G' π) (markedSubIn G₂ G' π)).ι :=
    Sub.isLocal_union_ι_of_map (toMarkedDiagram G' π)
      (r := markedSubIn G₁₂ G' π) (r' := markedCutSub G₁₂ G' π)
      (s' := markedCutSub G₁ G' π) (t' := markedCutSub G₂ G' π)
      (fun _ _ _ h s ↦ ((hsplit _).1 (h s)).1) (fun _ _ _ h s ↦ ((hsplit _).1 (h s)).2)
      (fun _ ha hb s ↦ (hsplit _).2 ⟨ha s, hb s⟩)
      (fun _ _ _ h s ↦ ((hsplit _).1 (h s)).1) (fun _ _ _ h s ↦ ((hsplit _).1 (h s)).2)
      (fun _ ha hb s ↦ (hsplit _).2 ⟨ha s, hb s⟩)
      (fun z hz ↦ mem_markedCutSub_toMarkedDiagram z hz)
      (fun z hz ↦ mem_markedCutSub_toMarkedDiagram z hz)
      (fun z hz ↦ mem_markedCutSub_toMarkedDiagram z hz)
      (isLocal_toMarkedDiagram hG')
      (Local.isLocal_of_levelwise (isWeakEquivalence_toMarkedCutSub hG₁₂ h'))
      (Local.isLocal_of_levelwise (isWeakEquivalence_toMarkedCutSub hG₁ h₁))
      (Local.isLocal_of_levelwise (isWeakEquivalence_toMarkedCutSub hG₂ h₂)) hloc
  let f := Sub.homOfLE (show Sub.union (markedSub G₁ π) (markedSub G₂ π) ≤ markedSub G' π from
    fun _ _ _ hσ ↦ hσ.elim (markedSub_mono h₁ _) (markedSub_mono h₂ _))
  have := Sub.isIso_lift f (Sub.union (markedSubIn G₁ G' π) (markedSubIn G₂ G' π))
    (fun σ ↦ σ.2) (fun {_ _} _ _ e ↦ Subtype.ext (congrArg Subtype.val e :))
    fun σ hσ ↦ ⟨⟨σ.1, hσ⟩, rfl⟩
  show IsLocal f
  rw [← Sub.lift_ι f (Sub.union (markedSubIn G₁ G' π) (markedSubIn G₂ G' π)) fun σ ↦ σ.2]
  exact (Local.isLocal_of_isIso _).comp hU

end TangleGeneral.Continuous

namespace TangleGeneral.Higher

/-- The steps of the filtration by the index are open classes. -/
theorem isOpenCondition_filtrationCondition (k n i : ℕ) :
    (filtrationCondition k n i).IsOpenCondition :=
  fun P _ S hS u hu ↦ isOpen_setOf_filtrationCondition i P S hS u hu

end TangleGeneral.Higher
