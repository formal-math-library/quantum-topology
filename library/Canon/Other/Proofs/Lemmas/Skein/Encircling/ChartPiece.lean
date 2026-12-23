import Canon.Other.Proofs.Lemmas.Skein.Encircling.BoxPieces
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding

/-!
# A local model in a chart inside a box

A chart that maps the cube into itself turns a vertically framed model into framed points of the
box. A link that holds these points in the image of the cube agrees with the model in the composed
chart, and conversely.
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff

namespace Canon.Skein.Encircling

open LineKink (Space framed)

/-- The framed points that a vertically framed model gives in the image of the cube under a
chart. -/
def chartImage (ψ : Space → Space) (S : Set Space) : Set (Space × Space) :=
  (fun p => (ψ p, fderiv ℝ ψ p vertical)) '' (S ∩ modelBox)

/-- The framed points of the cube, moved by a chart. -/
def chartPush (ψ : Space → Space) (Q : Set (Space × Space)) : Set (Space × Space) :=
  (fun q => (ψ q.1, fderiv ℝ ψ q.1 q.2)) '' inBox Q

lemma chartImage_eq_push (ψ : Space → Space) (S : Set Space) :
    chartImage ψ S = chartPush ψ ((fun p => (p, vertical)) '' S) := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨_, ⟨⟨p, hp.1, rfl⟩, hp.2⟩, rfl⟩
  · rintro ⟨_, ⟨⟨p, hp, rfl⟩, hb⟩, rfl⟩; exact ⟨p, ⟨hp, hb⟩, rfl⟩

lemma chartPush_union {ψ : Space → Space} {Q Q' : Set (Space × Space)} :
    chartPush ψ (Q ∪ Q') = chartPush ψ Q ∪ chartPush ψ Q' := by
  rw [chartPush, chartPush, chartPush, ← image_union]
  congr 1
  ext q
  simp [inBox, or_and_right]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {φ : Space → M} {C : Set (TangentBundle I M)} {Q : Set (Space × Space)}
  {L : FramedLink I M} {ψ : Space → Space} {S : Set Space}

omit [IsManifold I ∞ M] in
/-- Framed points in a composed chart are their images in the box. -/
lemma image_framed_comp_chart (hφ : ContMDiff (𝓡 3) I ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (Q : Set (Space × Space)) :
    framed I (φ ∘ ψ) '' inBox Q = framed I φ '' chartPush ψ Q := by
  rw [chartPush, image_image]
  refine image_congr fun q hq => ?_
  rw [framed, tangentMap_comp_at _ (hφ.mdifferentiableAt (by simp))
    (hψ.contMDiff.mdifferentiableAt (n := ∞) (by simp))]
  refine congrArg (tangentMap (𝓡 3) I φ) (TotalSpace.ext rfl (heq_of_eq ?_))
  exact DFunLike.congr_fun (Closure.differential_eq_fderiv _ _) q.2

omit [IsManifold I ∞ M] in
/-- A model in a composed chart is the image of its framed points in the box. -/
lemma localPiece_comp_chart (hφ : ContMDiff (𝓡 3) I ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (S : Set Space) :
    localPiece (I := I) (φ ∘ ψ) S = framed I φ '' chartImage ψ S := by
  rw [← image_framed_vertical, image_framed_comp_chart hφ hψ, chartImage_eq_push]

/-- A link in a box is one in the box of a chart inside it, the points outside that being added to
those outside the box. -/
lemma HoldsInBox.to_chart (h : HoldsInBox φ C Q L) (hφ : ContMDiff (𝓡 3) I ∞ φ)
    (hinj : Injective φ) (hψ : ContDiff ℝ ∞ ψ) (hsub : ψ '' modelBox ⊆ modelBox)
    {Q' : Set (Space × Space)} (hQ : {q ∈ Q | q.1 ∈ ψ '' modelBox} = chartPush ψ Q') :
    HoldsInBox (φ ∘ ψ) (C ∪ framed I φ '' inBox {q ∈ Q | q.1 ∉ ψ '' modelBox}) Q' L := by
  refine ⟨?_, ?_⟩
  · rw [image_union, disjoint_union_left, image_comp]
    refine ⟨h.1.mono_right (image_mono hsub), Set.disjoint_left.2 ?_⟩
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ ⟨x, hx, e⟩
    exact hq.1.2 ((hinj e : x = q.1) ▸ hx)
  · rw [h.2, image_framed_comp_chart hφ hψ, ← hQ, union_assoc, ← image_union]
    congr 2
    ext q
    constructor
    · rintro ⟨hq, hb⟩
      by_cases hU : q.1 ∈ ψ '' modelBox
      exacts [.inr ⟨hq, hU⟩, .inl ⟨⟨hq, hU⟩, hb⟩]
    · rintro (⟨⟨hq, -⟩, hb⟩ | ⟨hq, hU⟩)
      exacts [⟨hq, hb⟩, ⟨hq, hsub hU⟩]

/-- A link that holds in the image of the cube just the points of a model agrees with it. -/
lemma HoldsInBox.agreesWith_chart (h : HoldsInBox φ C Q L) (hφ : ContMDiff (𝓡 3) I ∞ φ)
    (hinj : Injective φ) (hψ : ContDiff ℝ ∞ ψ) (hsub : ψ '' modelBox ⊆ modelBox)
    (hQ : {q ∈ Q | q.1 ∈ ψ '' modelBox} = chartImage ψ S) :
    AgreesWith (φ ∘ ψ) (C ∪ framed I φ '' inBox {q ∈ Q | q.1 ∉ ψ '' modelBox}) S L :=
  agreesWith_iff_holdsInBox.2 (h.to_chart hφ hinj hψ hsub (hQ.trans (chartImage_eq_push ψ S)))

/-- A link that agrees with a model in the composed chart holds its points in the box. -/
lemma holdsInBox_of_agreesWith_chart (hC : Disjoint (TotalSpace.proj '' C) (φ '' modelBox))
    (hφ : ContMDiff (𝓡 3) I ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hsub : ψ '' modelBox ⊆ modelBox)
    (h : AgreesWith (φ ∘ ψ) (C ∪ framed I φ '' inBox Q) S L) :
    HoldsInBox φ C (Q ∪ chartImage ψ S) L := by
  refine ⟨hC, ?_⟩
  rw [h.2, localPiece_comp_chart hφ hψ, union_assoc, ← image_union]
  congr 2
  ext q
  constructor
  · rintro (h | ⟨p, hp, rfl⟩)
    exacts [⟨.inl h.1, h.2⟩, ⟨.inr ⟨p, hp, rfl⟩, hsub ⟨p, hp.2, rfl⟩⟩]
  · rintro ⟨h | h, hb⟩
    exacts [.inl ⟨h, hb⟩, .inr h]

end Canon.Skein.Encircling
