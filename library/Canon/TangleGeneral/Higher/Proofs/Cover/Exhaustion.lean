import Canon.TangleGeneral.Continuous.Proofs.Marked.Open
import Canon.TangleGeneral.Excision.Proofs.CutExhaustion
import Canon.TangleGeneral.Higher.Proofs.Models

/-!
# Exhaustion of a class of marked tangles by open classes

Let open conditions on marked points form a directed system under implication and cover a larger
one at the points of submanifolds.  A halved family of the larger class has one of them at all of
its points, so the continuous families which meet one of them include into all by a weak
equivalence in each space.  Smoothing keeps each of them, so the same holds for the tangles.

## Main definitions

* `TangleGeneral.Continuous.markedUnionModel`: the model of the families in one of the classes.

## Main results

* `TangleGeneral.Continuous.isWeakEquivalence_iUnion_markedCutSub`: exhaustion for families.
* `TangleGeneral.Continuous.isWeakEquivalence_homOfLE_iUnion_markedSub`: exhaustion for tangles.
* `TangleGeneral.Continuous.isLocal_homOfLE_iUnion_markedSub`: the inclusion is local.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord HigherTangle
open TangleGeneral.Excision (CutModel timesInside isOpen_timesInside regridMember)
open TangleGeneral.Labels (LabelledSimplex regridLabels)
open TangleGeneral.Local (Sub IsLocal)
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Continuous

variable {k n : ℕ} {V : Type} [TopologicalSpace V] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k n)} {ι : Type*} {Gs : ι → MarkCondition k n V} {G' : MarkCondition k n V}

variable (Gs π) in
/-- The model of the families whose values all meet one of a directed system of open
conditions. -/
def markedUnionModel [Nonempty ι] (hG : ∀ j, (Gs j).IsOpenCondition)
    (hdir : ∀ i j, ∃ m, (∀ U e v, (Gs i).Good U e v → (Gs m).Good U e v) ∧
      ∀ U e v, (Gs j).Good U e v → (Gs m).Good U e v)
    (K : Fin (k + n) → ℕ) : FamilyModel where
  Member := TangMember (markProj π V) K
  IsFamily v := IsTangFamily v ∧ ∃ j, ∀ s, IsMarkedAt (Gs j) (v s)
  isFamily_comp hv φ := ⟨hv.1.comp φ, hv.2.imp fun _ h s ↦ h (φ s)⟩
  isFamily_glue {_ _ _ _ v} C hC hcov hv := by
    refine ⟨IsTangFamily.of_closedCover C hC hcov fun j ↦ (hv j).1, ?_⟩
    choose i hi using fun j ↦ (hv j).2
    have hdir' : Directed (· ≤ ·) fun j ↦ (Gs j).Good := fun a b ↦ hdir a b
    obtain ⟨i₀, hi₀⟩ := hdir'.finite_le i
    refine ⟨i₀, fun s e z hz ↦ ?_⟩
    obtain ⟨j, hj⟩ := hcov s
    exact hi₀ j _ _ _ (hi j ⟨s, hj⟩ e z hz)
  IsSmooth v := (tangModel (markProj π V) K).IsSmooth v ∧ ∃ j, ∀ s, IsMarkedAt (Gs j) (v s)
  isFamily_of_isSmooth hv := ⟨hv.1.1, hv.2⟩
  isSmooth_comp hv f := ⟨(tangModel (markProj π V) K).isSmooth_comp hv.1 f,
    hv.2.imp fun _ h _ ↦ h _⟩
  IsRoomy v := IsRoomyFamily fun s ↦ (v s).base
  isRoomy_comp hv φ := hv.comp φ
  isRoomy_glue C hC hcov hv := IsRoomyFamily.of_closedCover C hC hcov hv
  shrink := TangMember.shrink
  shrink_zero μ := TangMember.ext (FamilyMember.shrink_zero μ.base) rfl
  isFamily_shrink hv θ := ⟨hv.1.shrink θ, hv.2⟩
  isSmooth_shrink hv c := ⟨(tangModel (markProj π V) K).isSmooth_shrink hv.1 c, hv.2⟩
  isRoomy_shrink_one hv := hv.1.isMemberFamily.isRoomyFamily_shrink_one
  isRoomy_shrink hv hr θ := hv.1.isMemberFamily.isRoomyFamily_shrink hr θ
  exists_smoothing {_ v} F hv hr hF := by
    obtain ⟨j, hj⟩ := hv.2
    obtain ⟨W, hW, h0, hs, hr', hF'⟩ := exists_markedSmoothing (hG j) F v
      (isMarkedFamily_iff.2 ⟨hv.1, hj⟩) hr fun i hi l' f hf ↦ (hF i hi l' f hf).1.2
    exact ⟨W, ⟨hW.isTangFamily, j, hW.good⟩, h0,
      ⟨⟨hW.isTangFamily.comp ⟨fun s ↦ (s, 1), by fun_prop⟩, hs⟩, j, fun s ↦ hW.good (s, 1)⟩,
      hr', hF'⟩

variable [Nonempty ι] (hG : ∀ j, (Gs j).IsOpenCondition)
  (hdir : ∀ i j, ∃ m, (∀ U e v, (Gs i).Good U e v → (Gs m).Good U e v) ∧
    ∀ U e v, (Gs j).Good U e v → (Gs m).Good U e v)
  (hcov : G'.IsCoveredBy Gs)

include hG hdir hcov in
/-- **Exhaustion for families.** For a directed system of open conditions covering a condition,
the families all of whose values meet one of them include into all of that condition by a weak
equivalence in each space. -/
theorem isWeakEquivalence_iUnion_markedCutSub (d : (Fin (k + n) → SimplexCategory)ᵒᵖ) :
    Canon.IsWeakEquivalence ((Sub.iUnion fun j ↦ markedCutSub (Gs j) G' π).ι.app d) := by
  let M := markedCutModel G' π
  let Q : ι → ∀ {K : Fin (k + n) → ℕ}, M.Member K → Canon.Bordism.Ambient (k + n) → Prop :=
    fun j _ μ e ↦ ∀ z, μ.label e = some z → (Gs j).Good μ.base.union e z.1.1.2
  have hQ : ∀ j {K K' : Fin (k + n) → ℕ} (lo hi : ∀ i, Fin (K' i + 1) → ℝ) (μ : M.Member K)
      (e : Canon.Bordism.Ambient (k + n)), e ∈ timesInside lo hi → Q j μ e →
        Q j (M.regrid lo hi μ) e := fun j K K' lo hi μ e he h z hz ↦ by
    show (Gs j).Good (regridMember lo hi μ.base).union e z.1.1.2
    rw [Labels.union_regridMember]
    refine (Gs j).good_congr ?_ (h z ((Labels.label_regridLabels_of_mem μ he).symm.trans hz))
    filter_upwards [(isOpen_timesInside lo hi).mem_nhds he] with y hy
    exact ⟨fun h ↦ ⟨h, hy⟩, And.left⟩
  have heq : (Sub.iUnion fun j ↦ markedCutSub (Gs j) G' π) = Sub.iUnion fun j ↦
      M.memberSub (fun μ ↦ ∀ e ∈ (M.base μ).union, Q j μ e)
        (CutModel.forall_mem_regrid hQ) :=
    Sub.ext fun v ↦ exists_congr fun j ↦ forall_congr' fun s ↦
      ⟨fun h e _ ↦ h e, fun h e z hz ↦ h e (v.2.1.mem_union hz) z hz⟩
  rw [heq]
  exact CutModel.isWeakEquivalence_iUnion_memberSub hQ
    (fun j _ _ v ↦ (hG j).isOpen_setOf_good v.2.1)
    (fun i j ↦ (hdir i j).imp fun _ h _ _ _ ↦
      ⟨fun hi z hz ↦ h.1 _ _ _ (hi z hz), fun hj z hz ↦ h.2 _ _ _ (hj z hz)⟩)
    (fun v p ↦ by
      obtain ⟨z, hz, hgood⟩ := (isMarkedFamily_iff.2 ⟨v.2.1, v.2.2⟩).exists_good p.2
      exact (hcov.exists_good v.2.1 hz hgood).imp fun j hj y hy ↦ Option.some_injective _ (hz.symm.trans hy) ▸ hj)
    d

omit [Nonempty ι] in
/-- The comparison of an open class is a weak equivalence in each space. -/
theorem isWeakEquivalence_toMarkedDiagram (hG' : G'.IsOpenCondition)
    (d : (Fin (k + n) → SimplexCategory)ᵒᵖ) :
    Canon.IsWeakEquivalence ((toMarkedDiagram G' π).app d) := by
  let a : (markedSub G' π).toDiagram.obj d ⟶ (markedSubIn G' G' π).toDiagram.obj d :=
    { app := fun L ↦ ↾fun σ ↦ ⟨σ, σ.2⟩ }
  let b : (markedCutSub G' G' π).toDiagram.obj d ⟶ (markedCutModel G' π).diagram.obj d :=
    (markedCutSub G' G' π).ι.app d
  have : IsIso a := ⟨(markedSubIn G' G' π).ι.app d, rfl,
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl⟩
  have : IsIso b :=
    ⟨{ app := fun L ↦ ↾fun v ↦ ⟨v, mem_markedCutSub_self v⟩ }, rfl, rfl⟩
  exact show Canon.IsWeakEquivalence (a ≫ (toMarkedCutSub G' G' π).app d ≫ b) from
    (Canon.IsWeakEquivalence.of_isIso a).comp
      ((isWeakEquivalence_toMarkedCutSub hG' id d).comp (Canon.IsWeakEquivalence.of_isIso b))

variable (hle : ∀ j U e v, (Gs j).Good U e v → G'.Good U e v)

include hle in
omit [Nonempty ι] in
/-- The tangles in one of the classes lie in the larger class. -/
theorem iUnion_markedSub_le : Sub.iUnion (fun j ↦ markedSub (Gs j) π) ≤ markedSub G' π :=
  fun _ _ _ ⟨j, h⟩ ↦ markedSub_mono (fun {_ _ _} ↦ hle j _ _ _) _ h

include hG hdir hcov in
/-- **Exhaustion for tangles.** For a directed system of open conditions covering an open
condition, the tangles all of whose values meet one of them include into those of that condition
by a weak equivalence in each space. -/
theorem isWeakEquivalence_homOfLE_iUnion_markedSub (hG' : G'.IsOpenCondition)
    (d : (Fin (k + n) → SimplexCategory)ᵒᵖ) :
    Canon.IsWeakEquivalence
      ((Sub.homOfLE (iUnion_markedSub_le (π := π) hle)).app d) := by
  let K := fun i ↦ (d.unop i).len
  let M := markedUnionModel π Gs hG hdir K
  let U := Sub.iUnion fun j ↦ markedCutSub (Gs j) G' π
  let a : (Sub.iUnion fun j ↦ markedSub (Gs j) π).toDiagram.obj d ⟶ M.smooth :=
    { app := fun L ↦ ↾fun σ ↦ ⟨simplexMembers σ.1,
        ⟨isTangFamily_simplexMembers σ.1, stableTuple σ.1.toPBordSimplex, rfl⟩, σ.2⟩
      naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
        Subtype.ext (simplexMembers_spatial f.unop.toOrderHom σ.1) }
  have : ∀ L, IsIso (a.app L) := fun L ↦ (isIso_iff_bijective _).2
    ⟨fun σ τ e ↦ Subtype.ext (simplexMembers_injective (congrArg Subtype.val e :)),
      fun ⟨v, ⟨hv, hT⟩, hgood⟩ ↦ by
        obtain ⟨σ, rfl⟩ := exists_simplexMembers_eq hv hT
        exact ⟨⟨σ, hgood⟩, rfl⟩⟩
  have := NatIso.isIso_of_isIso_app a
  let b : M.cont ⟶ U.toDiagram.obj d :=
    { app := fun L ↦ ↾fun v ↦
        ⟨⟨v.1, v.2.1, fun s e z hz ↦ v.2.2.elim fun j hj ↦ hle j _ _ _ (hj s e z hz)⟩, v.2.2⟩ }
  have : IsIso b := ⟨{ app := fun L ↦ ↾fun v ↦ ⟨v.1.1, v.1.2.1, v.2⟩ }, rfl, rfl⟩
  refine (Canon.IsWeakEquivalence.comp_iff_left (isWeakEquivalence_toMarkedDiagram hG' d)).1 ?_
  rw [show (Sub.homOfLE (iUnion_markedSub_le (π := π) hle)).app d ≫ (toMarkedDiagram G' π).app d =
    a ≫ M.restrict ≫ b ≫ U.ι.app d from rfl]
  exact (Canon.IsWeakEquivalence.of_isIso a).comp (M.isWeakEquivalence_restrict.comp
    ((Canon.IsWeakEquivalence.of_isIso b).comp
      (isWeakEquivalence_iUnion_markedCutSub hG hdir hcov d)))

include hG hdir hcov in
/-- **Exhaustion.** The tangles in one of a directed system of open classes include locally in
those of a class which they cover. -/
theorem isLocal_homOfLE_iUnion_markedSub (hG' : G'.IsOpenCondition) :
    IsLocal (Sub.homOfLE (iUnion_markedSub_le (π := π) hle)) :=
  Local.isLocal_of_levelwise (isWeakEquivalence_homOfLE_iUnion_markedSub hG hdir hcov hle hG')

end TangleGeneral.Continuous
