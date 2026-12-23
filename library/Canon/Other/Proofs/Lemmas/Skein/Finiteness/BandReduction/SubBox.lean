import Canon.Other.Proofs.Lemmas.Skein.Encircling.ChartPiece

/-!
# Boxes inside a box

A chart of space that takes the cube into itself gives a smaller box. A link that holds framed
points in the box holds their pullback in the smaller one, and what is exchanged there is pushed
forward into the box.
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff

namespace Canon.Skein.Encircling

open LineKink (Space framed)

lemma fst_mem_of_mem_chartPush {ψ : Space → Space} {Q : Set (Space × Space)} {q : Space × Space}
    (h : q ∈ chartPush ψ Q) : q.1 ∈ ψ '' modelBox := by
  obtain ⟨p, hp, rfl⟩ := h
  exact mem_image_of_mem ψ hp.2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {φ : Space → M} {ψ : Space → Space} {C : Set (TangentBundle I M)}
  {Q Q' : Set (Space × Space)} {L L' : FramedLink I M}

variable (I) in
/-- The framed points of a link outside a smaller box. -/
def boxRest (φ : Space → M) (ψ : Space → Space) (C : Set (TangentBundle I M))
    (Q : Set (Space × Space)) : Set (TangentBundle I M) :=
  C ∪ framed I φ '' {q ∈ inBox Q | q.1 ∉ ψ '' modelBox}

/-- A link that holds framed points in a box holds those over a smaller box there. -/
lemma HoldsInBox.pullback (h : HoldsInBox φ C Q L) (hφ : ContMDiff (𝓡 3) I ∞ φ)
    (hinj : Injective φ) (hψ : ContDiff ℝ ∞ ψ) (hsub : ψ '' modelBox ⊆ modelBox)
    (hQ' : chartPush ψ Q' = {q ∈ Q | q.1 ∈ ψ '' modelBox}) :
    HoldsInBox (φ ∘ ψ) (boxRest I φ ψ C Q) Q' L := by
  rw [boxRest, show {q ∈ inBox Q | q.1 ∉ ψ '' modelBox} = inBox {q ∈ Q | q.1 ∉ ψ '' modelBox} from
    ext fun q => and_right_comm]
  exact h.to_chart hφ hinj hψ hsub hQ'.symm

/-- What is held in a smaller box in place of the framed points over it is held in the box. -/
lemma HoldsInBox.pushforward (h : HoldsInBox φ C Q L) (hφ : ContMDiff (𝓡 3) I ∞ φ)
    (hψ : ContDiff ℝ ∞ ψ) (hsub : ψ '' modelBox ⊆ modelBox)
    (h' : HoldsInBox (φ ∘ ψ) (boxRest I φ ψ C Q) Q' L') :
    HoldsInBox φ C ({q ∈ Q | q.1 ∉ ψ '' modelBox} ∪ chartPush ψ Q') L' := by
  refine ⟨h.1, ?_⟩
  rw [h'.2, image_framed_comp_chart hφ hψ, boxRest, union_assoc, ← image_union]
  congr 2
  ext q
  constructor
  · rintro (⟨⟨hq, hb⟩, hU⟩ | hq)
    · exact ⟨.inl ⟨hq, hU⟩, hb⟩
    · exact ⟨.inr hq, hsub (fst_mem_of_mem_chartPush hq)⟩
  · rintro ⟨⟨hq, hU⟩ | hq, hb⟩
    · exact .inl ⟨⟨hq, hb⟩, hU⟩
    · exact .inr hq

end Canon.Skein.Encircling

end
