import Canon.Published2.FramingRelation
import Canon.Lemmas.Skein.Bracket.TwistedUnknot
import Canon.Lemmas.Skein.FramingTwist

/-!
# Tests for the framing relation

The classes in the Kauffman bracket skein module, the Kauffman bracket of framed links of `ℝ³`,
several twists, and a constant function.
-/

namespace Published2.FramingRelationSanity

open scoped Manifold ContDiff
open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **The framing relation of the skein module.** The classes of framed links in the Kauffman
bracket skein module satisfy the framing relation. -/
theorem skeinModule_mk [T2Space M] (o : Manifold.Orientation I M) (R : Type*) [CommRing R]
    (A : Rˣ) : SatisfiesFramingRelation o A (SkeinModule.mk o R A) :=
  fun _ _ h => SkeinModule.mk_eq_neg_pow_three_smul_of_isFramingTwist o R A h

/-- The Kauffman bracket of framed links of `ℝ³` satisfies the framing relation. -/
theorem bracket {R : Type*} [CommRing R] (A : Rˣ) :
    SatisfiesFramingRelation (R := R) (Manifold.Orientation.euclidean 3) A
      fun L => (L.bracket A : R) :=
  fun _ _ h => (IsFramingTwist.bracket_eq A h).trans (neg_mul _ _)

/-- Two positive twists multiply by `A⁶`. -/
theorem two_twists {o : Manifold.Orientation I M} {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] {A : Rˣ} {f : FramedLink I M → V} (hf : SatisfiesFramingRelation o A f)
    {L L₁ L₂ : FramedLink I M} (h₁ : IsFramingTwist o L L₁) (h₂ : IsFramingTwist o L₁ L₂) :
    f L₂ = (A : R) ^ 6 • f L := by
  rw [hf _ _ h₂, hf _ _ h₁, smul_neg, neg_neg, smul_smul, ← pow_add]

/-- For links of `ℝ³` the constant function `1` satisfies the framing relation only if `A³ = -1`:
the framing of a knot does get twists. -/
theorem const_one_iff {R : Type} [CommRing R] (A : Rˣ) :
    SatisfiesFramingRelation (R := R) (V := R) (Manifold.Orientation.euclidean 3) A
      (fun _ => 1) ↔ (A : R) ^ 3 = -1 := by
  refine ⟨fun h => ?_, fun h L L₁ _ => by rw [h, smul_eq_mul, mul_one, neg_neg]⟩
  obtain ⟨L, L₁, hL, -⟩ := exists_isFramingTwist_bracket_eq
  have h1 := h L L₁ hL
  rw [smul_eq_mul, mul_one] at h1
  exact neg_eq_iff_eq_neg.mp h1.symm

end Published2.FramingRelationSanity
