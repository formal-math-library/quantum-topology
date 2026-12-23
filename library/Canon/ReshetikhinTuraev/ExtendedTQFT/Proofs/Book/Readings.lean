/-
The surgery presentation, the matrix and the value of a monodromy of a planar page.
-/
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.QuantumInvariant.ClosureSurgery
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.Word
import Canon.ReshetikhinTuraev.Invariant

/-!
# Readings of a monodromy

Surgery on the closure of the framed pure braid of a monodromy gives the open book whose page is
the disc with one hole for each strand.  The word of the braid is read backwards, since the
operators of a braid on the colours of its strands compose in this order.

## Main definitions

* `PlanarBook.Monodromy.closure b`: the word of the closure.
* `PlanarBook.Monodromy.IsSurgery b M o`: the oriented manifold is the result of the surgery.
* `PlanarBook.Monodromy.matrix b`, `PlanarBook.Monodromy.signature b`: the linking matrix with
  the framings on the diagonal and its signature.
* `PlanarBook.Monodromy.kirbySum b`: the sum over the colourings of the components.

## Main results

* `PlanarBook.Monodromy.IsSurgery.of_diffeomorphic`: the result is one up to diffeomorphism.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits
open ReshetikhinTuraev
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.PlanarBook.Monodromy

variable {n : ℕ} (b : Monodromy n)

/-- The word of the closure: the word of the monodromy read backwards. -/
abbrev closure : List (Fin (n + 1 - 1) × Bool) :=
  b.word.reverse

section Surgery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The oriented manifold is the result of surgery on the closure with the framings. -/
def IsSurgery (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (o : Manifold.Orientation I M) : Prop :=
  ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1),
    Braid.IsClosedBraidFrom b.closure id L ∧ Kirby.IsSurgery ⟨L.toSphere, b.framing⟩ M o

variable {b} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {o' : Manifold.Orientation I' M'}

/-- The result of the surgery passes to diffeomorphic oriented manifolds. -/
theorem IsSurgery.of_diffeomorphic (h : b.IsSurgery M o) (hd : o.Diffeomorphic o') :
    b.IsSurgery M' o' := by
  obtain ⟨L, hL, hs⟩ := h
  exact ⟨L, hL, hs.of_diffeomorphic hd⟩

end Surgery

/-- The framing of a component of the closure. -/
def frame (c : Component b.closure) : ℤ :=
  b.framing (Quotient.out (s := Equiv.Perm.SameCycle.setoid (Braid.strandPerm b.closure)) c)

/-- The linking matrix of the closure with the framings on the diagonal. -/
def matrix : Matrix (Component b.closure) (Component b.closure) ℤ :=
  fun c d => if c = d then b.frame c else linkingMatrix b.closure c d

/-- The signature of the linking matrix. -/
def signature : ℤ :=
  (b.matrix.map (Int.cast : ℤ → ℝ)).signature

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] (k : Type w) [Field k] [Linear k C] {J : Type*} [Fintype J]
  (θ : 𝟭 C ≅ 𝟭 C) (V : J → C) [HasBiproduct V]

/-- The sum over the colourings of the components of the framed closure by members of a family of
the invariants weighted by the dimensions of the colours. -/
def kirbySum : k :=
  ∑ col : Component b.closure → J,
    (∏ c, TensorCat.ribbonScalarDim k θ (V (col c)) *
      TensorCat.twistScalar k θ (V (col c)) ^ b.frame c) *
      TensorCat.endScalar k (braidClosureValue.colouredTrace θ V b.closure col)

end FurtherProofs.PlanarBook.Monodromy

end
