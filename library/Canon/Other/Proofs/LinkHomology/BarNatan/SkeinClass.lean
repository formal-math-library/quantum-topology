import Canon.Other.Proofs.Category.TraceGroup
import Canon.Other.Proofs.KnotPolynomial.TangleBracket
import Canon.Other.Proofs.LinkHomology.BarNatan.Grading

/-!
# The skein module in the trace group of the graded category

A crossingless tangle with `b` ends, multiplied by a power `q ^ m`, names the identity of an
object of the graded category of dotted cobordisms, and so a class in its trace group.
-/

namespace Canon.BarNatan

open CategoryTheory LaurentPolynomial

variable (k : Type*) [CommRing k]

/-- The Jones polynomial `Ĵ` of an oriented tangle diagram in the skein module, the morphisms from
`b` points to none in the Temperley–Lieb category with loop value `q + q⁻¹`: that of a positive
crossing is `q` times the `0`-smoothing less `q²` times the `1`-smoothing.



-/
noncomputable def skeinJones {b : ℕ} (D : VirtualTangleDiagram b) :
    TLCat.of (T 1 + T (-1) : k[T;T⁻¹]) b ⟶ TLCat.of (T 1 + T (-1)) 0 :=
  (show PlanarMatching b 0 →₀ ℤ[T;T⁻¹] from
      VirtualTangleDiagram.normalizedBracket (n := b) (m := 0) D).sum fun P c =>
    Finsupp.single P (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom k) (invert c))

/-- The smoothing without circles whose arcs are those of a matching of `b` points on a line with
the line closed up to the circle of ends, shifted by `m`. -/
def matchingObject {b : ℕ} (P : PlanarMatching b 0) (m : ℤ) : GradedDottedCob k b where
  toDottedCob := ⟨{ Circle := Fin 0, matching := P.reflect }⟩
  shift := m

/-- The comparison `σ` of the skein module of `b`-ended crossingless tangles, circles being
replaced by `q + q⁻¹`, with the trace group of the graded category of dotted cobordisms: `c q ^ m`
times a crossingless tangle goes to the class of `c` times the identity of that tangle, shifted by
`m`.



-/
noncomputable def skeinClass (b : ℕ) :
    (TLCat.of (T 1 + T (-1) : k[T;T⁻¹]) b ⟶ TLCat.of (T 1 + T (-1)) 0) →+
      TraceGroup (GradedDottedCob k b) :=
  Finsupp.liftAddHom fun P =>
    (Finsupp.liftAddHom fun m =>
        (TraceGroup.universalTrace (matchingObject k P m)).comp
          (AddMonoidHom.mk' (fun c : k => c • 𝟙 (matchingObject k P m))
            fun c c' => add_smul c c' _)).comp
      AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

end Canon.BarNatan
