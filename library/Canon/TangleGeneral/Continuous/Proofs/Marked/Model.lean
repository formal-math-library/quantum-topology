import Canon.TangleGeneral.Continuous.Proofs.Deformations
import Canon.TangleGeneral.Continuous.Proofs.Marked.Member
import Canon.TangleGeneral.Continuous.Proofs.Model

/-!
# Smooth families of marked tangles model continuous ones

For a local condition on marked points which is open in continuous families, smoothing keeps the
condition.  So the members meeting the condition form a model of families inside that of all
labelled members: its smooth families, those of the larger model whose members meet the condition,
restrict by a weak equivalence to the continuous families with such members.

## Main definitions

* `TangleGeneral.Continuous.subModel`: the model of the members in a class.
* `TangleGeneral.Continuous.subModelCont`: their continuous families inside those of the model.
* `TangleGeneral.Continuous.MarkCondition.IsOpenCondition`: open conditions.
* `TangleGeneral.Continuous.IsMarkedAt G μ`: the members meeting a condition.
* `TangleGeneral.Continuous.markedModel G hG π K`: their model.

## Main results

* `TangleGeneral.Continuous.exists_markedSmoothing`: smoothing keeps an open condition.
* `TangleGeneral.Continuous.isWeakEquivalence_markedRestrict`: the comparison.
-/

open CategoryTheory Opposite Set Canon.Bordism HigherBord
open TangleGeneral.Labels (PathSpace)
open scoped unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Continuous

/-- The model of the members in a class which shrinking keeps and smoothing can keep. -/
def subModel (F : FamilyModel) (Q : F.Member → Prop)
    (hshrink : ∀ θ a, Q a → Q (F.shrink θ a))
    (hsmoothing : ∀ {l : ℕ} {v : ExtSimplex l → F.Member} (S : Finset (Fin (l + 1))),
      F.IsFamily v → (∀ s, Q (v s)) → F.IsRoomy v →
      (∀ j ∈ S, ∀ (m : ℕ) (f : Fin (m + 1) →o Fin (l + 1)), j ∉ Set.range f →
        F.IsSmooth (v ∘ ExtSimplex.map f)) →
      ∃ W : ExtSimplex l × I → F.Member, F.IsFamily W ∧ (∀ q, Q (W q)) ∧
        (∀ s, W (s, 0) = v s) ∧ F.IsSmooth (fun s ↦ W (s, 1)) ∧
        F.IsRoomy (fun s ↦ W (s, 1)) ∧
        ∀ j ∈ S, ∀ (s : ExtSimplex l) (t : I), s.1 j = 0 → W (s, t) = v s) : FamilyModel where
  Member := F.Member
  IsFamily v := F.IsFamily v ∧ ∀ s, Q (v s)
  isFamily_comp hv φ := ⟨F.isFamily_comp hv.1 φ, fun s ↦ hv.2 (φ s)⟩
  isFamily_glue C hC hcov hv := ⟨F.isFamily_glue C hC hcov fun j ↦ (hv j).1, fun s ↦ by
    obtain ⟨j, hj⟩ := hcov s
    exact (hv j).2 ⟨s, hj⟩⟩
  IsSmooth v := F.IsSmooth v ∧ ∀ s, Q (v s)
  isFamily_of_isSmooth hv := ⟨F.isFamily_of_isSmooth hv.1, hv.2⟩
  isSmooth_comp hv f := ⟨F.isSmooth_comp hv.1 f, fun s ↦ hv.2 _⟩
  IsRoomy v := F.IsRoomy v
  isRoomy_comp hv φ := F.isRoomy_comp hv φ
  isRoomy_glue C hC hcov hv := F.isRoomy_glue C hC hcov hv
  shrink := F.shrink
  shrink_zero := F.shrink_zero
  isFamily_shrink hv θ := ⟨F.isFamily_shrink hv.1 θ, fun s ↦ hshrink _ _ (hv.2 s)⟩
  isSmooth_shrink hv c := ⟨F.isSmooth_shrink hv.1 c, fun s ↦ hshrink _ _ (hv.2 s)⟩
  isRoomy_shrink_one hv := F.isRoomy_shrink_one hv.1
  isRoomy_shrink hv hr θ := F.isRoomy_shrink hv.1 hr θ
  exists_smoothing S hv hr hS := by
    obtain ⟨W, h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
      hsmoothing S hv.1 hv.2 hr fun j hj m f hf ↦ (hS j hj m f hf).1
    exact ⟨W, ⟨h₁, h₂⟩, h₃, ⟨h₄, fun s ↦ h₂ _⟩, h₅, h₆⟩

/-- The continuous families of a model of the members in a class, among those of the whole
model. -/
def subModelCont (F : FamilyModel) (Q : F.Member → Prop) (hshrink hsmoothing) :
    (subModel F Q hshrink hsmoothing).cont ⟶ (pointwiseSub F Q : SSet.{0}) where
  app _ := ↾fun v ↦ ⟨⟨v.1, v.2.1⟩, v.2.2⟩
  naturality _ _ _ := rfl

/-- They are all the families with members in the class. -/
theorem isWeakEquivalence_subModelCont (F : FamilyModel) (Q : F.Member → Prop)
    (hshrink hsmoothing) :
    Canon.IsWeakEquivalence (subModelCont F Q hshrink hsmoothing) := by
  have : ∀ L, IsIso ((subModelCont F Q hshrink hsmoothing).app L) := fun L ↦
    (isIso_iff_bijective _).2
      ⟨fun v w h ↦ Subtype.ext (congrArg (fun x ↦ x.1.1) h :),
        fun v ↦ ⟨⟨v.1.1, v.1.2, v.2⟩, rfl⟩⟩
  have := NatIso.isIso_of_isIso_app (subModelCont F Q hshrink hsmoothing)
  exact Canon.IsWeakEquivalence.of_isIso _

variable {k n : ℕ} {V : Type} [TopologicalSpace V] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k n)} {K : Fin (k + n) → ℕ}

/-- A condition is open when it holds on open sets of points of continuous families without
heights, for continuous values. -/
def MarkCondition.IsOpenCondition (G : MarkCondition k n V) : Prop :=
  ∀ (P : Type) [TopologicalSpace P] (S : Set (((Fin 0 → ℝ) × (Fin (k + n) → ℝ)) × P)),
    IsFibrewiseSubmanifold n S → ∀ u : S → V, Continuous u → IsOpen {p : ↥S | G.Good
      (inclLinear (k + n) 0 '' {e | (e, p.1.2) ∈ S}) (inclLinear (k + n) 0 p.1.1) (u p)}

/-- A member whose values meet the condition at all its labelled points. -/
def IsMarkedAt (G : MarkCondition k n V) (μ : TangMember (markProj π V) K) : Prop :=
  ∀ e z, μ.label e = some z → G.Good μ.base.union e z.1.1.2

/-- The families of marked members are the families of members meeting the condition. -/
theorem isMarkedFamily_iff {G : MarkCondition k n V} {P : Type} [TopologicalSpace P]
    {v : P → TangMember (markProj π V) K} :
    IsMarkedFamily G v ↔ IsTangFamily v ∧ ∀ s, IsMarkedAt G (v s) :=
  ⟨fun h ↦ ⟨h.isTangFamily, h.good⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Roomy families of marked members, smooth on some faces, deform to smooth ones, keeping them
over the hyperplanes of these faces, when the condition is open. -/
theorem exists_markedSmoothing {G : MarkCondition k n V} (hG : G.IsOpenCondition) {l : ℕ}
    (F : Finset (Fin (l + 1))) (v : ExtSimplex l → TangMember (markProj π V) K)
    (hv : IsMarkedFamily G v) (hr : IsRoomyFamily fun s ↦ (v s).base)
    (hF : IsSmoothOnFaces n F fun s ↦ (v s).base) :
    ∃ W : ExtSimplex l × I → TangMember (markProj π V) K, IsMarkedFamily G W ∧
      (∀ s, W (s, 0) = v s) ∧
      (∃ p : StablePBordTuple n (k + n) 1 K l,
        p.toFamily.member = fun s ↦ (W (s, 1)).base) ∧
      IsRoomyFamily (fun s ↦ (W (s, 1)).base) ∧
      ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : I), s.1 j = 0 → W (s, t) = v s :=
  exists_smoothing_of_steps F (IsFam := fun _ _ v ↦ IsMarkedFamily G v)
    (fun hv ↦ hv.isTangFamily) (fun hv φ ↦ hv.comp φ) IsMarkedFamily.of_closedCover
    (fun hv ↦ hv.congr_part) (TangMember.markedAffineTime G) (fun _ _ _ ↦ rfl)
    (TangMember.markedAffineTime_one G) (fun hv ↦ hv.affineTime)
    (fun v hv hr hF hI ↦ by
      obtain ⟨W, h₁, h₂, h₃, h₄, h, h₅⟩ := exists_tangSmoothing_of_smoothIntervals_good F v
        hv.isTangFamily hr hF hI (fun U e x ↦ G.Good U e x.2)
        (fun M U e x hU he ↦
          have hn : ∀ᶠ y in nhds e, y ∈ M ∩ U ↔ y ∈ M :=
            Filter.mem_of_superset (hU.mem_nhds he) fun y hy ↦ and_iff_left hy
          ⟨G.good_congr hn, G.good_congr (hn.mono fun _ ↦ Iff.symm)⟩)
        (fun P _ S hS u hu ↦ hG P S hS _ (continuous_snd.comp hu)) hv.good
      exact ⟨W, ⟨h₁, h⟩, h₂, h₃, h₄, h₅⟩)
    v hv hr hF

/-- The model of the members meeting an open condition, inside that of all labelled members. -/
def markedModel (G : MarkCondition k n V) (hG : G.IsOpenCondition) (π : C(X, Plane k n))
    (K : Fin (k + n) → ℕ) : FamilyModel :=
  subModel (tangModel (markProj π V) K) (IsMarkedAt G)
    (fun θ μ hμ e z hz ↦ by
      change G.Good (μ.base.shrink θ).union e z.1.1.2
      exact hμ e z hz)
    fun {l v} S hv hQ hr hS ↦ by
      obtain ⟨W, hW, h₀, h₁, hr₁, hS'⟩ := exists_markedSmoothing hG S v
        (isMarkedFamily_iff.2 ⟨hv, hQ⟩) hr fun j hj m f hf ↦ (hS j hj m f hf).2
      exact ⟨W, hW.isTangFamily, hW.good, h₀,
        ⟨hW.isTangFamily.comp ⟨fun s ↦ (s, 1), by fun_prop⟩, h₁⟩, hr₁, hS'⟩

/-- The smooth families of the members meeting the condition, restricted to the topological
simplices. -/
def markedRestrict (G : MarkCondition k n V) (hG : G.IsOpenCondition) (π : C(X, Plane k n))
    (K : Fin (k + n) → ℕ) : (markedModel G hG π K).smooth ⟶
      (pointwiseSub (tangModel (markProj π V) K) (IsMarkedAt G) : SSet.{0}) :=
  (markedModel G hG π K).restrict ≫ subModelCont _ _ _ _

/-- **Smooth marked families model the continuous ones with members meeting the condition.** -/
theorem isWeakEquivalence_markedRestrict (G : MarkCondition k n V) (hG : G.IsOpenCondition)
    (π : C(X, Plane k n)) (K : Fin (k + n) → ℕ) :
    Canon.IsWeakEquivalence (markedRestrict G hG π K) :=
  (markedModel G hG π K).isWeakEquivalence_restrict.comp (isWeakEquivalence_subModelCont _ _ _ _)

end TangleGeneral.Continuous
