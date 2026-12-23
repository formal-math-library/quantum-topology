import Canon.Published2.FramedLevelSet.NormalFrame
import Canon.Tangle.Higher.Framing

/-!
# Framed level sets

A regular level set of a map from a Euclidean space to `ℝ^c` has a normal framing, by the
differential of the map. The framings of submanifolds out of which the categories of framed tangles
are built are nullhomotopies of the Gauss map of the normal planes, that is, homotopies of these
planes to a constant plane. A homotopy of the normal framing to a constant frame gives one of them.

## Main definition

* `Published2.FramedLevelSet.IsLevelFraming f U Φ`: the framing `Φ` comes from the normal framing of
  a level set of `f`.
-/

open HigherTangle

open scoped ContDiff

namespace Published2.FramedLevelSet

/-- The framing `Φ` of a submanifold `M₀` of a Euclidean space `V`, a nullhomotopy of the Gauss map
of the normal planes, is **the framing of a regular level set** of a map `f` from an open subset `U`
of `V` to `ℝ^c`. This means that `M₀` is the set of the zeros of `f`, that `0` is a regular value,
and that the planes of `Φ` are spanned by the vectors of a homotopy of frames. This homotopy begins
with the normal framing by the differential of `f` and ends with a constant frame.

See more: lurie-classification-tft-cobordism-hypothesis p.105
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.211; Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.212.
See more: Freed, Bordism: Old and New, Lecture 2, after Definition 2.31; Rognes, Spectral Sequences
Convention: the regular value is zero. -/
structure IsLevelFraming {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {c : ℕ} (f : V → Fin c → ℝ) (U : Set V) {M₀ : Set V}
    {P₀ : Submodule ℝ V} (Φ : Framing (StableFraming.self V) c M₀ P₀) : Prop where
  isOpen : IsOpen U
  contDiffOn : ContDiffOn ℝ ∞ f U
  mem_iff : ∀ x, x ∈ M₀ ↔ x ∈ U ∧ f x = 0
  surjective : ∀ x ∈ M₀, Function.Surjective (fderiv ℝ f x)
  exists_homotopy : ∃ w : C(M₀ × unitInterval, Fin c → V),
    (∀ (x : M₀) i, w (x, 0) i = normalFrame f x (surjective x x.2) (Pi.single i 1)) ∧
      (∀ x y, w (x, 1) = w (y, 1)) ∧
        ∀ x t, (Φ.toFun x t).toSubmodule = Submodule.span ℝ (Set.range (w (x, t)))

end Published2.FramedLevelSet
