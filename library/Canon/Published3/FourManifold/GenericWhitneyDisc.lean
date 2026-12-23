/-
Whitney discs in general position.
-/
import Canon.TopologicalFour.Immersion.WhitneyDisc
import Mathlib.Data.Set.Card
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Whitney discs in general position

An immersed Whitney disc of surfaces in a 4-manifold may meet itself and the surfaces.  In general
position it does so only in finitely many points of its interior, in each of which two sheets cross
transversally.  These are the points that Whitney and finger moves deal with.

## Main definitions

* `Published3.FourManifold.IsGenericWhitneyDisc f W`: the Whitney disc `W` of the surfaces `f i` is
  in general position.
-/

open Set
open scoped Manifold

noncomputable section

namespace Published3.FourManifold

open TopologicalFour

/-- The bigon of the Whitney model, in the plane of the coordinates `(t, r)`. -/
def bigon : Set (ℝ × ℝ) := {z | z.1 ^ 2 - 1 ≤ z.2 ∧ z.2 ≤ 0}

variable {ES : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] {HS : Type*}
  [TopologicalSpace HS] {IS : ModelWithCorners ℝ ES HS}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {S : ι → Type*} [∀ i, TopologicalSpace (S i)] [∀ i, ChartedSpace HS (S i)]
  (f : ∀ i, S i → M) {i j : ι} {p p' : S i × S j} (W : WhitneyDisc IS IS I (f i) (f j) p p')

/-- The Whitney disc as a map of the `(t, r)`-plane. -/
def discMap (z : ℝ × ℝ) : M := W.toFun ((z.1, 0, 0), z.2)

/-- The surfaces and the Whitney disc, taken together. -/
def sheetMap : (Σ i, S i) ⊕ bigon → M := Sum.elim (fun s => f s.1 s.2) fun z => discMap f W z

/-- The tangent planes of the surfaces and of the Whitney disc. -/
def sheetTangent : (Σ i, S i) ⊕ bigon → Submodule ℝ E :=
  Sum.elim (fun s => (show ES →L[ℝ] E from mfderiv IS I (f s.1) s.2).range)
    fun z => (show ℝ × ℝ →L[ℝ] E from mfderiv 𝓘(ℝ, ℝ × ℝ) I (discMap f W) z).range

/-- The immersed Whitney disc `W`, which pairs two common points of the surfaces `f i` and `f j`, or
two double points of one surface, is in **general position** to the surfaces.  Of the surfaces and
the disc, taken together, only two sheets meet in a point of the disc, or three in a corner; so each
boundary arc is embedded and lies on one sheet only.  In the open disc there are only finitely many
points on two sheets, and these cross transversally.

See more: cot-knot-concordance-whitney p.53
Convention: said of one disc and a family of surfaces; the surfaces need not be in general position off the disc. -/
structure IsGenericWhitneyDisc : Prop where
  /-- At most two sheets of the disc and the surfaces meet in a point of the disc, three in a
  corner. -/
  encard_le : ∀ z ∈ bigon, (sheetMap f W ⁻¹' {discMap f W z}).encard ≤ if z.1 ^ 2 = 1 then 3 else 2
  /-- Other sheets meet the open disc in finitely many points. -/
  finite : {z : ℝ × ℝ | z ∈ interior bigon ∧ (sheetMap f W ⁻¹' {discMap f W z}).encard ≠ 1}.Finite
  /-- Other sheets are transverse to the open disc. -/
  transverse : ∀ z : bigon, (z : ℝ × ℝ) ∈ interior bigon → ∀ s, s ≠ Sum.inr z →
    sheetMap f W s = discMap f W z → sheetTangent f W s ⊔ sheetTangent f W (Sum.inr z) = ⊤

end Published3.FourManifold
