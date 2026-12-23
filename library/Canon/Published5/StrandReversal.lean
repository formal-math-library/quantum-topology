/-
Reversing the orientation of all the strands of chord diagrams.
-/
import Canon.StrandChord.Algebra
import Canon.Lemmas.StrandChord.GlueSupport
import Canon.Lemmas.StrandChord.TurnLine

/-!
# Reversing all the strands of chord diagrams

Reversing the orientation of the skeleton turns a chord diagram into another one: the chords are
the same, and along the skeleton their end points are met in the opposite order. When the skeleton
is a family of strands, all the strands are reversed. This respects the four-term relations, so it
gives a linear map of the algebra of chord diagrams on the strands to itself. Done twice it gives
back the diagram.

## Main definitions

* `Published5.reverseStrands R X`: the reversal of all the strands, a linear bijection of the
  algebra of chord diagrams on the strands `X` over `R` onto itself.
-/

namespace Published5

open StrandChord

namespace reverseStrands

variable {X : Type*} [DecidableEq X]

/-- The chord diagram `D` with the orientation of every strand reversed. The chords of `D` have `k`
end points on a strand, at the heights `0, …, k - 1`; the one at the height `h` goes to the height
`k - 1 - h` of the same strand, and the chords join the same end points as before. -/
def diagram (D : Diagram X) : Diagram X :=
  Diagram.ofRaw (D.chords.image (Sym2.map fun z => (z.1, D.count z.1 - 1 - z.2)))

/-- Reversing all the strands is gluing every strand to itself upside down. The sign of this gluing
is `1`, because the number of the end points of the chords is even. -/
theorem of_diagram_eq_glue (R : Type*) [CommRing R] (D : Diagram X) :
    ChordAlgebra.of R X (diagram D) =
      D.glueSign (fun _ => true) •
        ChordAlgebra.of R X (D.glue (fun s => (s, 0)) fun _ => true) := by
  have hsign : D.glueSign (fun _ => true) = 1 := by
    unfold Diagram.glueSign
    simp only [Finset.filter_true, D.card_points_eq_two_mul_degree]
    exact Even.neg_one_pow (even_two_mul _)
  rw [hsign, one_smul, Diagram.glue_self_eq_ofRaw]
  simp only [if_true]
  rfl

/-- Reversing all the strands respects the four-term relations. -/
theorem isFourTermQuad (R : Type*) [CommRing R] {T : Fin 4 → Diagram X}
    (hT : Diagram.IsFourTermQuad T) :
    ChordAlgebra.of R X (diagram (T 0)) + ChordAlgebra.of R X (diagram (T 2)) =
      ChordAlgebra.of R X (diagram (T 1)) + ChordAlgebra.of R X (diagram (T 3)) := by
  simp only [of_diagram_eq_glue]
  exact ChordAlgebra.glue_isFourTermQuad R (p := fun s : X => (s, 0))
    (fun _ _ e => (Prod.mk.inj e).1) (fun _ => true) hT

/-- Reversing all the strands twice gives back the element. -/
theorem involutive (R : Type*) [CommRing R] :
    Function.Involutive (ChordAlgebra.liftLinear R (fun D => ChordAlgebra.of R X (diagram D))
      fun _ hT => isFourTermQuad R hT) := by
  have hp : Function.Injective fun s : X => (s, 0) := fun _ _ e => (Prod.mk.inj e).1
  have key : ChordAlgebra.liftLinear R (fun D => ChordAlgebra.of R X (diagram D))
      (fun _ hT => isFourTermQuad R hT) =
      ChordAlgebra.glue R (fun s : X => (s, 0)) fun _ => true := by
    refine LinearMap.ext_on (ChordAlgebra.span_range_of R) ?_
    rintro _ ⟨D, rfl⟩
    rw [ChordAlgebra.liftLinear_of, ChordAlgebra.glue_of R hp, of_diagram_eq_glue]
  intro x
  rw [key, ChordAlgebra.glue_glue R hp hp _ _ hp (t := fun _ => false) (fun _ => rfl)
    (fun _ _ _ h => absurd h (lt_irrefl _)) fun _ => rfl]
  exact ChordAlgebra.glue_self R (fun _ => 0) x

end reverseStrands

/-- The **reversal of all the strands** on the algebra of chord diagrams on the strands `X`: the
linear bijection of the algebra onto itself that sends the class of a chord diagram `D` to the
class of the diagram with the same chords on the strands with the opposite orientation
(`reverseStrands.diagram D`). It is its own inverse.

On a diagram it is the product, over all the strands, of the operations that reverse one strand and
multiply by `-1` to the number of the end points of chords on it; the total number of end points is
even, and no sign is left. It reverses products: what was on top is at the bottom.

See more: bar-natan-vassiliev-invariants p.50
See more: cdm-vassiliev-book p.139
Convention: the skeleton is a family of strands, where the sources have one circle, and all the strands are reversed; the reversed strands are again read as strands oriented upwards; the coefficients are any commutative ring, a field in the sources. -/
noncomputable def reverseStrands (R : Type*) [CommRing R] (X : Type*) [DecidableEq X] :
    ChordAlgebra R X ≃ₗ[R] ChordAlgebra R X :=
  LinearEquiv.ofInvolutive
    (ChordAlgebra.liftLinear R (fun D => ChordAlgebra.of R X (reverseStrands.diagram D))
      fun _ hT => reverseStrands.isFourTermQuad R hT)
    (reverseStrands.involutive R)

end Published5
