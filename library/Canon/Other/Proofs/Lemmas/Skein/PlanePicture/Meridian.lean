import Canon.Other.Proofs.Lemmas.Skein.Encircling.Loop
import Canon.Other.Proofs.Lemmas.Skein.FramingParity.LiftedLink
import Canon.Other.Proofs.Lemmas.Skein.SpaceWindow

/-!
# A meridian of a link in space

A link with a small round loop about one of its strands is `-(A⁴ + A⁻⁴)` times the link without
the loop: the case of one strand of the encircling lemma, which leaves no remainder.

## Main results

* `Canon.Skein.PlanePicture.mk_meridian`: the meridian lemma;
* `Canon.Skein.PlanePicture.isPositiveEmbedding_affineChart`: affine boxes.
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff

namespace Canon.Skein.PlanePicture

open FrameParity Encircling
open LineKink (framed)

lemma fewerSpan_one {R : Type*} [CommRing R] (A : Rˣ) (φ : E3 → E3)
    (C : Set (TangentBundle (𝓡 3) E3)) :
    fewerSpan (standardOrientation 3) R A φ C 1 = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro _ ⟨L, ⟨-, c, -, hc⟩, rfl⟩
  exfalso
  have h2 : (2 : ℕ∞) ≤ 1 := le_trans le_add_self hc
  exact absurd h2 (by norm_num)

lemma abs_lt_one_of_mem_meridian {q : E3 × E3} (hq : q ∈ meridianSet (3 / 4)) :
    q.1 ∈ modelBox := by
  obtain ⟨t, rfl⟩ := hq
  intro i
  fin_cases i <;> simp [circlePt, abs_mul] <;>
    nlinarith [Real.abs_cos_le_one t, Real.abs_sin_le_one t, abs_nonneg (Real.cos t),
      abs_nonneg (Real.sin t)]

/-- **The meridian lemma.** If the link has in a box one straight strand and no other point, the
same link with a round loop about the strand in the box is `-(A⁴ + A⁻⁴)` times it. -/
theorem mk_meridian {R : Type*} [CommRing R] (A : Rˣ) {φ : E3 → E3}
    (hφ : IsPositiveEmbedding (standardOrientation 3) φ) {L₀ L : FramedLink (𝓡 3) E3}
    (hline : {z ∈ L₀.support | z.proj ∈ φ '' modelBox} = framed (𝓡 3) φ '' inBox (lineSet {0}))
    (hL : L.support = L₀.support ∪ framed (𝓡 3) φ '' meridianSet (3 / 4)) :
    SkeinModule.mk (standardOrientation 3) R A L =
      -((A : R) ^ 4 + (↑A⁻¹ : R) ^ 4) • SkeinModule.mk (standardOrientation 3) R A L₀ := by
  set C := {z ∈ L₀.support | z.proj ∉ φ '' modelBox}
  have hd : Disjoint (TotalSpace.proj '' C) (φ '' modelBox) :=
    Set.disjoint_left.2 fun p hp => by obtain ⟨z, hz, rfl⟩ := hp; exact hz.2
  have h₀ : L₀.support = C ∪ framed (𝓡 3) φ '' inBox (lineSet {0}) := by
    rw [← hline]
    ext z
    by_cases h : z.proj ∈ φ '' modelBox
    · exact ⟨fun hz => .inr ⟨hz, h⟩, fun hz => hz.elim And.left And.left⟩
    · exact ⟨fun hz => .inl ⟨hz, h⟩, fun hz => hz.elim And.left And.left⟩
  have hin : inBox (lineSet {0} ∪ meridianSet (3 / 4)) =
      inBox (lineSet {0}) ∪ meridianSet (3 / 4) := by
    ext q
    simp only [inBox, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨h | h, hb⟩
      exacts [.inl ⟨h, hb⟩, .inr h]
    · rintro (⟨h, hb⟩ | h)
      exacts [⟨.inl h, hb⟩, ⟨.inr h, abs_lt_one_of_mem_meridian h⟩]
  have key := mk_encircled_sub_smul_mem (R := R) (X := ∅) (L := L) (L₀ := L₀) (C := C) hφ A
    (fun x hx => absurd hx (Finset.notMem_empty x))
    ⟨hd, by rw [insert_empty_eq, hin, image_union, ← union_assoc, ← h₀, hL]⟩
    ⟨hd, by rw [insert_empty_eq, ← h₀]⟩ (n := 1) rfl
  rw [fewerSpan_one, Submodule.mem_bot, sub_eq_zero] at key
  rw [key]
  congr 1
  ring

/-- The box about `b` with the axes given by a linear map. -/
def affineChart (b : E3) (M : E3 ≃L[ℝ] E3) (p : E3) : E3 := b + M p

lemma isPositiveEmbedding_affineChart (b : E3) (M : E3 ≃L[ℝ] E3)
    (hdet : 0 < Matrix.det (Matrix.of fun i j => M (EuclideanSpace.single j (1 : ℝ)) i)) :
    IsPositiveEmbedding (standardOrientation 3) (affineChart b M) :=
  ⟨(M.toHomeomorph.trans (Homeomorph.addLeft b)).isOpenEmbedding,
    (contDiff_const.add M.contDiff).contMDiff, finrank_euclideanSpace_fin,
    Closure.isPositiveFrame_affine b M hdet _⟩

lemma framed_affineChart (b : E3) (M : E3 ≃L[ℝ] E3) (q : E3 × E3) :
    framed (𝓡 3) (affineChart b M) q =
      (⟨b + M q.1, M q.2⟩ : TangentBundle (𝓡 3) E3) := by
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  show (mfderiv (𝓡 3) (𝓡 3) (fun p => b + M p) q.1 q.2 : E3) = M q.2
  rw [mfderiv_eq_fderiv, fderiv_const_add, ContinuousLinearEquiv.fderiv]
  rfl

end Canon.Skein.PlanePicture

end
