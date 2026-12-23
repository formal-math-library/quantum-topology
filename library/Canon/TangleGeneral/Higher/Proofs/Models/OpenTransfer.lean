import Canon.TangleGeneral.Continuous.Proofs.ClopenCondition
import Canon.TangleGeneral.Higher.Proofs.Models

/-!
# Transfer to marked tangles for conditions on members

In marked tangles of an open condition let a class consist of those all whose members have a
property, or all have one of two.  When the smooth families with the properties model the
continuous ones, as they do for properties open in continuous families,
and these continuous families include locally in all, the class includes locally in the marked
tangles.

## Main definitions

* `TangleGeneral.Continuous.markedSmoothIso π G hG K`: marked tangles as smooth families.

## Main results

* `TangleGeneral.Continuous.isLocal_homOfLE_markedSub_of_restrict`,
  `isLocal_homOfLE_markedSub_of_two`: the transfer for one and for two properties.
-/

open CategoryTheory Simplicial Opposite Canon.Bordism HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex)
open TangleGeneral.Local (Sub IsLocal)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Continuous

variable {k n : ℕ} {V : Type} [TopologicalSpace V] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k n)} {G : MarkCondition k n V} (hG : G.IsOpenCondition)

variable (G π) in
/-- Marked tangles as smooth families of marked members. -/
def markedSmooth (K : (Fin (k + n) → SimplexCategory)ᵒᵖ) :
    (markedSub G π).toDiagram.obj K ⟶ (markedModel G hG π fun i ↦ (K.unop i).len).smooth where
  app _ := ↾fun σ ↦ ⟨simplexMembers σ.1,
    ⟨isTangFamily_simplexMembers σ.1, stableTuple σ.1.toPBordSimplex, rfl⟩, σ.2⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun σ ↦
    Subtype.ext (simplexMembers_spatial f.unop.toOrderHom σ.1)

/-- They are all these families. -/
theorem isIso_markedSmooth (K : (Fin (k + n) → SimplexCategory)ᵒᵖ) :
    IsIso (markedSmooth π G hG K) := by
  have : ∀ L, IsIso ((markedSmooth π G hG K).app L) := fun L ↦ (isIso_iff_bijective _).2
    ⟨fun σ τ e ↦ Subtype.ext (simplexMembers_injective (congrArg Subtype.val e :)),
      fun ⟨v, ⟨hv, hT⟩, hgood⟩ ↦ by
        obtain ⟨σ, rfl⟩ := exists_simplexMembers_eq hv hT
        exact ⟨⟨σ, hgood⟩, rfl⟩⟩
  exact NatIso.isIso_of_isIso_app _

variable (G π) in
/-- The marked tangles are the smooth families of marked members. -/
def markedSmoothIso (K : (Fin (k + n) → SimplexCategory)ᵒᵖ) :
    (markedSub G π).toDiagram.obj K ≅ (markedModel G hG π fun i ↦ (K.unop i).len).smooth :=
  have := isIso_markedSmooth (π := π) hG K
  asIso (markedSmooth π G hG K)

variable (Q Q' : ∀ K : Fin (k + n) → ℕ, TangMember (markProj π V) K → Prop)
  {A : Sub (markedTangles π V)} (hA : A ≤ markedSub G π)
  {Y : Sub (markedCutModel G π).diagram}

/-- **Transfer of locality to marked tangles.** When the smooth families with a property restrict
by weak equivalences to the continuous ones, and these include locally in all, the marked tangles
with the property include locally in those of the condition. -/
theorem isLocal_homOfLE_markedSub_of_restrict
    (hmem : ∀ {K : (Fin (k + n) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
      (σ : ((markedTangles π V).obj K).obj L), (markedSub G π).Mem σ → (A.Mem σ ↔
        ∀ s, Q (fun i ↦ (K.unop i).len) (simplexMembers (σ : LabelledSimplex _ _ _) s)))
    (hY : ∀ {K : (Fin (k + n) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
      (v : ((markedCutModel G π).diagram.obj K).obj L),
      Y.Mem v ↔ ∀ s, Q (fun i ↦ (K.unop i).len) (v.1 s))
    (hWE : ∀ K, Canon.IsWeakEquivalence (restrictPointwise (markedModel G hG π K) (Q K)))
    (hloc : IsLocal Y.ι) : IsLocal (Sub.homOfLE hA) :=
  isLocal_homOfLE_of_restrict hA (fun K ↦ markedModel G hG π fun i ↦ (K.unop i).len)
    (fun K ↦ smoothPointwiseSub _ (Q fun i ↦ (K.unop i).len))
    (fun K ↦ pointwiseSub _ (Q fun i ↦ (K.unop i).len)) (fun _ _ _ h s ↦ h (stdToExt s))
    (fun _ ↦ hWE _) (toMarkedDiagram G π) (markedSmoothIso π G hG) (fun _ ↦ Iso.refl _)
    (fun _ ↦ rfl) (fun _ _ σ ↦ hmem σ.1 σ.2) (fun _ _ v ↦ hY v) hloc

/-- **Transfer for two properties.** When this holds for each of two properties and for both at
once, and the continuous families all with one or all with the other include locally in all, the
marked tangles all with one or all with the other include locally in those of the condition. -/
theorem isLocal_homOfLE_markedSub_of_two
    (hmem : ∀ {K : (Fin (k + n) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
      (σ : ((markedTangles π V).obj K).obj L), (markedSub G π).Mem σ → (A.Mem σ ↔
        (∀ s, Q (fun i ↦ (K.unop i).len) (simplexMembers (σ : LabelledSimplex _ _ _) s)) ∨
          ∀ s, Q' (fun i ↦ (K.unop i).len) (simplexMembers (σ : LabelledSimplex _ _ _) s)))
    (hY : ∀ {K : (Fin (k + n) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
      (v : ((markedCutModel G π).diagram.obj K).obj L),
      Y.Mem v ↔ (∀ s, Q (fun i ↦ (K.unop i).len) (v.1 s)) ∨
        ∀ s, Q' (fun i ↦ (K.unop i).len) (v.1 s))
    (hQ : ∀ K, Canon.IsWeakEquivalence (restrictPointwise (markedModel G hG π K) (Q K)))
    (hQ' : ∀ K, Canon.IsWeakEquivalence (restrictPointwise (markedModel G hG π K) (Q' K)))
    (hboth : ∀ K, Canon.IsWeakEquivalence
      (restrictPointwise (markedModel G hG π K) fun μ ↦ Q K μ ∧ Q' K μ))
    (hloc : IsLocal Y.ι) : IsLocal (Sub.homOfLE hA) :=
  isLocal_homOfLE_of_restrict hA (fun K ↦ markedModel G hG π fun i ↦ (K.unop i).len)
    (fun K ↦ smoothPointwiseSub _ (Q fun i ↦ (K.unop i).len) ⊔
      smoothPointwiseSub _ (Q' fun i ↦ (K.unop i).len))
    (fun K ↦ pointwiseSub _ (Q fun i ↦ (K.unop i).len) ⊔
      pointwiseSub _ (Q' fun i ↦ (K.unop i).len))
    (fun _ _ _ hv ↦ hv.imp (fun h s ↦ h (stdToExt s)) fun h s ↦ h (stdToExt s))
    (fun _ ↦ isWeakEquivalence_restrictSub_sup (hQ _) (hQ' _) (hboth _))
    (toMarkedDiagram G π) (markedSmoothIso π G hG) (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)
    (fun _ _ σ ↦ hmem σ.1 σ.2) (fun _ _ v ↦ hY v) hloc

end TangleGeneral.Continuous
