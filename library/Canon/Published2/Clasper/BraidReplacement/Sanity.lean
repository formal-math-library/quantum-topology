/-
Tests for the replacement of parallel strands of a link by a pure braid.
-/
import Canon.Lemmas.Clasper.PureBraidInsertion
import Canon.Lemmas.Clasper.PureBraidSelf
import Canon.Lemmas.Links2.Clasper.ReplacesStrands
import Canon.Published2.Clasper.BraidReplacement

/-!
# Tests for the replacement of parallel strands by a pure braid

The relation is Habiro's relation for the links as they stand.  Concentric circles and the circles
that follow a pure braid are related by this braid, and no link is related to itself by a full twist.
-/

namespace Published2.Clasper.BraidReplacementSanity

open _root_.Clasper Braid
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {a c n : ℕ} {P : Fin a × Bool → M} {o : Manifold.Orientation I M}

/-- Agreement. The relation is the insertion of a braid of the library. -/
theorem replacesStrands_iff_isBraidInsertion {γ γ' : Link I M P c} {b : PureBraidGroup n} :
    ReplacesStrands o γ γ' b ↔ γ.IsBraidInsertion o γ' b :=
  replacesStrands_iff

/-- Agreement. Two links are related by a pure braid up to ambient isotopy exactly when two links
isotopic to them are related by it as they stand. -/
theorem isRelatedByBraid_iff {γ γ' : Link I M P c} {b : PureBraidGroup n} :
    γ.IsRelatedByBraid o γ' b ↔ ∃ γ₀ γ₀' : Link I M P c,
      γ.Equivalent γ₀ ∧ γ'.Equivalent γ₀' ∧ ReplacesStrands o γ₀ γ₀' b := by
  simp only [replacesStrands_iff]
  rfl

/-- Nonexample. If a link is related to itself by a braid on two strands as it stands, then this
braid is trivial. -/
theorem eq_one_of_self {γ : Link I M P c} {b : PureBraidGroup 2} (h : ReplacesStrands o γ γ b) :
    b = 1 :=
  (replacesStrands_iff.1 h).eq_one_of_self_two

end General

/-- Example. In space, `n` concentric circles are related by every pure braid on `n` strands to the
circles that follow the braid during half a turn around their common axis. -/
theorem replacesStrands_braidCircles {n : ℕ} {P : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)}
    {w : List (Fin (n - 1) × Bool)} {b : PureBraidGroup n}
    (hw : BraidGroup.mk n (FreeGroup.mk w) = b) :
    ReplacesStrands (Manifold.Orientation.euclidean 3)
      (Link.ofLink (braidCircles [] strandPerm_nil) : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P n)
      (Link.ofLink (braidCircles w (strandPerm_eq_one_of_mk_eq hw))) b :=
  replacesStrands_iff.2 (isBraidInsertion_braidCircles hw)

/-- Example. In space, a closed link is related to itself by the braid without strands, also when
the parameters of its components are shifted. -/
theorem replacesStrands_of_shift {P : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)} {c : ℕ}
    {γ γ' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P c} (b : PureBraidGroup 0) (d : Fin c → ℝ)
    (h : ∀ j s, γ'.toFun j s = γ.toFun j (s + d j)) :
    ReplacesStrands (Manifold.Orientation.euclidean 3) γ γ' b :=
  replacesStrands_iff.2 (Link.isBraidInsertion_zero_of_shift b d h)

/-- Nonexample. In space, a closed link is not related to its reverse by the braid without
strands. -/
theorem not_replacesStrands_reverse {P : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)} {c : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) c) (j : Fin c) (b : PureBraidGroup 0) :
    ¬ ReplacesStrands (Manifold.Orientation.euclidean 3)
      (Link.ofLink L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P c) (Link.ofLink L.reverse) b :=
  fun h => Link.not_isBraidInsertion_zero_reverse L j b (replacesStrands_iff.1 h)

end Published2.Clasper.BraidReplacementSanity
