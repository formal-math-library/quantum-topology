import Canon.TangleGeneral.Higher.Proofs.Models
import Canon.TangleGeneral.Local.Proofs.Faces

/-!
# The parts of a step of births

The marked tangles all whose members have a property form a subcomplex at each index, and a
subdiagram when selected intervals keep the property, as they keep the birth form.  The formed
tangles of a class whose members are stars, which selections of intervals need not keep, form the
part at the births of a step: with the middle class it is the class of the step as soon as a
formed tangle which is not all stars is middle.

## Main definitions

* `TangleGeneral.Higher.memberwisePart P`: all members have the property, at each index.
* `TangleGeneral.Higher.memberwiseSub P hP`: the subdiagram, for properties kept by selections.
* `TangleGeneral.Higher.formedSub P hP B`: the formed tangles of a class `B`.
* `TangleGeneral.Higher.starPart P hP B S`: the formed tangles of the class all members stars.

## Main results

* `TangleGeneral.Higher.starPart_sup`: the cover of the step.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)
open TangleGeneral.Continuous

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {V : Type} [TopologicalSpace V] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k n)} (P : ∀ {K : Fin (k + n) → ℕ}, TangMember (markProj π V) K → Prop)

/-- **The marked tangles all whose members have a property**, at one index. -/
def memberwisePart (K : (Fin (k + n) → SimplexCategory)ᵒᵖ) :
    ((markedTangles π V).obj K).Subcomplex where
  obj _ := {σ | ∀ s, P (simplexMembers (σ : LabelledSimplex _ _ _) s)}
  map {L _} f σ h s := by
    let σ' : LabelledSimplex (r := 0) (pathStart (markProj π V)) (fun i ↦ (K.unop i).len) _ := σ
    show P (simplexMembers (σ'.spatial f.unop.toOrderHom) s)
    rw [congrFun (simplexMembers_spatial f.unop.toOrderHom σ') s]
    exact h _

variable (hP : ∀ {K K' : Fin (k + n) → ℕ} (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1))
  (μ : TangMember (markProj π V) K), P μ → P (μ.restrict g))

/-- **The subdiagram of a property which selected intervals keep.** -/
def memberwiseSub : Sub (markedTangles π V) where
  set := memberwisePart P
  map_mem {K _} a {_} σ h s := by
    let σ' : LabelledSimplex (r := 0) (pathStart (markProj π V)) (fun i ↦ (K.unop i).len) _ := σ
    show P (simplexMembers (σ'.reindex fun i ↦ (a.unop i).toOrderHom) s)
    rw [congrFun (simplexMembers_reindex (fun i ↦ (a.unop i).toOrderHom) σ') s]
    exact hP _ _ (h s)

/-- **The formed tangles of a class**: all their members have the property. -/
def formedSub (B : Sub (markedTangles π V)) : Sub (markedTangles π V) :=
  Sub.inter (memberwiseSub P hP) B

variable (B : Sub (markedTangles π V))
  (S : ∀ {K : Fin (k + n) → ℕ}, TangMember (markProj π V) K → Prop)

/-- **The part at the births**: the formed tangles of a class all whose members are stars. -/
abbrev starPart (K : (Fin (k + n) → SimplexCategory)ᵒᵖ) :
    ((markedTangles π V).obj K).Subcomplex :=
  (formedSub P hP B).set K ⊓ memberwisePart S K

/-- **The part at the births covers the step with the middle**, when the formed tangles which are
not all stars are middle. -/
theorem starPart_sup (U : Sub (markedTangles π V))
    (h : ∀ {K : (Fin (k + n) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
      (σ : ((markedTangles π V).obj K).obj L), (formedSub P hP B).Mem σ →
        U.Mem σ ∨ σ ∈ (memberwisePart S K).obj L)
    (K : (Fin (k + n) → SimplexCategory)ᵒᵖ) :
    starPart P hP B S K ⊔ U.set K = (Sub.union (formedSub P hP B) U).set K :=
  le_antisymm (sup_le (fun _ _ hσ ↦ Or.inl hσ.1) fun _ _ hσ ↦ Or.inr hσ) fun _ σ hσ ↦
    hσ.elim (fun hσ ↦ (h σ hσ).elim Or.inr fun hs ↦ Or.inl ⟨hσ, hs⟩) Or.inr

end TangleGeneral.Higher
