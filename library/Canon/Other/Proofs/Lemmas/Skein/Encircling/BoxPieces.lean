import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.OuterPiece
import Canon.Other.Proofs.Lemmas.Skein.LineKink.Splice
import Mathlib.Data.Set.Card

/-!
# Links given by framed points of a box

A link holds a set of framed points of space in an embedded box when, outside the box, it is a
fixed set of framed points and, inside, the image of that set. Such a link is determined up to
isotopy. Straight vertically framed strands along the second axis, a radially framed circle round
them, and the span of the links that cross some level of the box in fewer points are named here.
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff

namespace Canon.Skein.Encircling

open LineKink (Space framed)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {φ : Space → M} {C : Set (TangentBundle I M)} {Q Q' : Set (Space × Space)}
  {L L' : FramedLink I M}

/-- The framed points of a set of framed points of space that lie over the open cube. -/
def inBox (Q : Set (Space × Space)) : Set (Space × Space) := {q ∈ Q | q.1 ∈ modelBox}

/-- Outside the box the link consists of the framed points `C`; inside it consists of those of
`Q`, moved into the manifold. -/
def HoldsInBox (φ : Space → M) (C : Set (TangentBundle I M)) (Q : Set (Space × Space))
    (L : FramedLink I M) : Prop :=
  Disjoint (TotalSpace.proj '' C) (φ '' modelBox) ∧ L.support = C ∪ framed I φ '' inBox Q

lemma HoldsInBox.congr (h : HoldsInBox φ C Q L) (e : inBox Q = inBox Q') :
    HoldsInBox φ C Q' L :=
  ⟨h.1, e ▸ h.2⟩

lemma HoldsInBox.congr_link (h : HoldsInBox φ C Q L) (e : L'.support = L.support) :
    HoldsInBox φ C Q L' :=
  ⟨h.1, e.trans h.2⟩

/-- Two links that hold the same framed points in a box are isotopic. -/
lemma HoldsInBox.isIsotopic [T2Space M] (h : HoldsInBox φ C Q L) (h' : HoldsInBox φ C Q' L')
    (e : inBox Q = inBox Q') : L.IsIsotopic L' :=
  FramedLink.isIsotopic_of_support_eq (by rw [h.2, h'.2, e])

omit [IsManifold I ∞ M] in
/-- The points of a vertically framed subset of space are those of a local piece. -/
lemma image_framed_vertical (S : Set Space) :
    framed I φ '' inBox ((fun p => (p, vertical)) '' S) = localPiece φ S := by
  ext z
  constructor
  · rintro ⟨_, ⟨⟨p, hp, rfl⟩, hb⟩, rfl⟩; exact ⟨p, ⟨hp, hb⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hb⟩, rfl⟩; exact ⟨_, ⟨⟨p, hp, rfl⟩, hb⟩, rfl⟩

lemma agreesWith_iff_holdsInBox {S : Set Space} :
    AgreesWith φ C S L ↔ HoldsInBox φ C ((fun p => (p, vertical)) '' S) L := by
  rw [AgreesWith, HoldsInBox, image_framed_vertical]

lemma HoldsInBox.mem_of_proj (h : HoldsInBox φ C Q L) (hφ : Injective φ) {z : TangentBundle I M}
    (hz : z ∈ L.support) {p : Space} (hp : p ∈ modelBox) (e : z.proj = φ p) :
    ∃ v, (p, v) ∈ Q ∧ z = framed I φ (p, v) := by
  rcases h.2.subset hz with hC | ⟨⟨p', v⟩, ⟨hq, -⟩, rfl⟩
  · exact absurd (e ▸ mem_image_of_mem φ hp) (h.1.notMem_of_mem_left (mem_image_of_mem _ hC))
  · obtain rfl : p' = p := hφ e
    exact ⟨v, hq, rfl⟩

lemma HoldsInBox.framed_mem (h : HoldsInBox φ C Q L) {q : Space × Space} (hq : q ∈ Q)
    (hb : q.1 ∈ modelBox) : framed I φ q ∈ L.support :=
  h.2.symm.subset (.inr (mem_image_of_mem _ ⟨hq, hb⟩))

lemma HoldsInBox.support_outside (h : HoldsInBox φ C Q L) :
    {z ∈ L.support | z.proj ∉ φ '' modelBox} = C := by
  ext z
  constructor
  · rintro ⟨hz, hout⟩
    rcases h.2.subset hz with hC | ⟨q, hq, rfl⟩
    · exact hC
    · exact absurd (mem_image_of_mem φ hq.2) hout
  · exact fun hz => ⟨h.2.symm.subset (.inl hz), h.1.notMem_of_mem_left (mem_image_of_mem _ hz)⟩

/-- Straight strands along the second axis at the given positions on the first, vertically
framed. -/
def lineSet (X : Finset ℝ) : Set (Space × Space) :=
  {q | q.1 0 ∈ X ∧ q.1 2 = 0 ∧ q.2 = vertical}

/-- The point at the angle `t` of the circle of radius `r` in the plane of the first and third
axes, clockwise from the first axis. -/
def circlePt (r t : ℝ) : Space := !₂[r * Real.cos t, 0, -(r * Real.sin t)]

/-- The round circle of radius `r` in the plane of the first and third axes, framed by the outward
unit normal in that plane. -/
def meridianSet (r : ℝ) : Set (Space × Space) := range fun t => (circlePt r t, circlePt 1 t)

variable [FiniteDimensional ℝ E] (o : ManifoldOrientation I M) (R : Type*) [CommRing R] (A : Rˣ)

/-- The span of the links that are `C` outside the box and meet some level of it in at most
`n - 2` points. -/
def fewerSpan (φ : Space → M) (C : Set (TangentBundle I M)) (n : ℕ) :
    Submodule R (SkeinModule o R A) :=
  Submodule.span R (SkeinModule.mk o R A ''
    {L | {z ∈ L.support | z.proj ∉ φ '' modelBox} = C ∧
      ∃ c : ℝ, |c| < 1 ∧ {p ∈ modelBox | p 1 = c ∧ φ p ∈ L.image}.encard + 2 ≤ n})

variable {o R A}

/-- A link that meets a level of the box only in a set of at most `n - 2` points lies in the
span. -/
lemma HoldsInBox.mk_mem_fewerSpan (h : HoldsInBox φ C Q L) (hφ : Injective φ) {n : ℕ} {c : ℝ}
    (hc : |c| < 1) {P : Finset Space} (hP : ∀ q ∈ inBox Q, q.1 1 = c → q.1 ∈ P)
    (hn : P.card + 2 ≤ n) : SkeinModule.mk o R A L ∈ fewerSpan o R A φ C n := by
  refine Submodule.subset_span ⟨L, ⟨h.support_outside, c, hc, ?_⟩, rfl⟩
  have hsub : {p ∈ modelBox | p 1 = c ∧ φ p ∈ L.image} ⊆ (P : Set Space) := fun p hp => by
    obtain ⟨z, hz, e⟩ := hp.2.2
    obtain ⟨v, hv, -⟩ := h.mem_of_proj hφ hz hp.1 e
    exact hP _ ⟨hv, hp.1⟩ hp.2.1
  calc _ ≤ ((P.card : ℕ) : ℕ∞) + 2 := by
        gcongr; exact (encard_le_encard hsub).trans (encard_coe_eq_coe_finsetCard P).le
    _ ≤ _ := by exact_mod_cast hn

end Canon.Skein.Encircling
