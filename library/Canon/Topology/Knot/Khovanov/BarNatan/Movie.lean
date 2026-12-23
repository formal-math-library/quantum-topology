import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.PathCategory.Basic

/-!
# Traces of movies

`movieTrace` stacks the surfaces of the frames of a movie in time, and `IsotopicIn` compares two
surfaces up to a smooth ambient isotopy that moves points of a given region only.
-/

noncomputable section

open Set
open scoped ContDiff

universe v

namespace BarNatan

/-- The surface of a movie: the cylinder `A a × [0, 1]` for the empty movie; for `p` followed by
the frame `e`, the trace of `p` squeezed into times `[0, 1/2]` and the surface of `e` into
`[1/2, 1]`.

See more: bar-natan-tangles-cobordisms p.32
See more: bar-natan-tangles-cobordisms p.55
Convention: pictures and frame surfaces are given, that a frame starts and ends at its pictures is assumed where used; frames are stacked in time with a fixed rescaling, each new frame taking the second half, which is immaterial up to `IsotopicIn` (`isotopicIn_movieTrace_nil_cons`). -/
def movieTrace {V : Type*} [Quiver.{v} V] {Y : Type*} (A : V → Set Y)
    (S : ∀ {a b : V}, (a ⟶ b) → Set (Y × ℝ)) {a : V} : ∀ {b : V}, Quiver.Path a b → Set (Y × ℝ)
  | _, .nil => {p | p.1 ∈ A a ∧ p.2 ∈ Icc 0 1}
  | _, .cons q e =>
    (fun p => (p.1, p.2 / 2)) '' movieTrace A S q ∪ (fun p => (p.1, (p.2 + 1) / 2)) '' S e

/-- `S` and `S'` are smoothly ambient isotopic rel the complement of `U`: some diffeomorphisms
`Φ (s, ·)` of `Y × ℝ`, smooth in `s` as well, with inverses `Ψ (s, ·)`, start at the identity, fix
every point off `U`, and at time `1` carry `S` onto `S'`.

See more: bar-natan-tangles-cobordisms p.32
See more: bar-natan-tangles-cobordisms p.55
Convention: `U` is the open part of `D × (-ε, ε) × [0, 1]` off its boundary, so top, bottom and the segments over `B` stay fixed pointwise; a diffeomorphism of the box is one of the space fixed outside it; the time runs over `ℝ` and only `0` and `1` matter. -/
def IsotopicIn {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (U S S' : Set (Y × ℝ)) :
    Prop :=
  ∃ Φ Ψ : ℝ × (Y × ℝ) → Y × ℝ, ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Ψ ∧
    (∀ s x, Ψ (s, Φ (s, x)) = x ∧ Φ (s, Ψ (s, x)) = x) ∧ (∀ x, Φ (0, x) = x) ∧
      (∀ s x, x ∉ U → Φ (s, x) = x) ∧ (fun x => Φ (1, x)) '' S = S'

end BarNatan
