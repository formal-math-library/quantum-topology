import Canon.RingTheory.HopfAlgebra.NicholsZoeller.Statements
import Canon.Lemmas.RingTheory.ComoduleFreeness
import Canon.Lemmas.RingTheory.HopfSubalgebraCoaction
import Canon.Lemmas.RingTheory.HopfSubalgebraFreeness
import Canon.Lemmas.RingTheory.HopfSubalgebraRestrict

/-!
# Proof of the Nichols–Zoeller theorem

Both freeness statements follow from Skryabin's rank argument for modules with a semilinear
coaction, applied to `H` with its comultiplication over a Hopf subalgebra.
-/

open scoped TensorProduct

universe u v

namespace HopfAlgebra

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- Proof of `IsHopfSubalgebra.free_left`.

Route: `exists_hopfAlgebra_bialgHom` restricts the structure maps; freeness is `module_free`, by
Skryabin's rank argument. `exists_leftCoaction`, `leftCoaction_semilinear` and
`leftCoaction_span` make `H` a module with a generating semilinear coaction over `K`;
`leftCoaction_mkQ_injective` is injectivity modulo proper ideals; `SemilinearCoaction.free`
concludes with the counit as character. Departure: the book has the freeness from surjective
functors between finite tensor categories (Corollary 6.2.5 with Theorems 6.1.16 and 6.2.1), which
are not used. -/
theorem IsHopfSubalgebra.free_left_proved {K : Subalgebra k H} (hK : IsHopfSubalgebra K) :
    (∃ i : HopfAlgebra k K, IsRestrictedStructure K i) ∧ Module.Free K H :=
  ⟨hK.exists_hopfAlgebra_bialgHom, hK.module_free⟩

/-- Proof of `IsHopfSubalgebra.free_right`.

Route: Skryabin's rank argument (`SemilinearCoaction.free`) for `K.op` acting on `H`, with the
counit as character. The coaction is `HopfAlgebra.exists_rightCoaction`; it is semilinear, generates
and stays injective modulo proper ideals by `HopfAlgebra.rightCoaction_semilinear`,
`HopfAlgebra.rightCoaction_span` and `HopfAlgebra.rightCoaction_mkQ_injective`. Departures: the book
has the freeness from surjective functors between finite tensor categories (Corollary 6.2.5 with
Theorems 6.1.16 and 6.2.1), which are not used; nor is the proof of Nichols and Zoeller, to whom the
book refers for Hopf algebras, and who treat all relative Hopf modules at once. -/
theorem IsHopfSubalgebra.free_right_proved {K : Subalgebra k H} (hK : IsHopfSubalgebra K) :
    Module.Free K.op H := by
  have : FiniteDimensional k K.op :=
    FiniteDimensional.of_injective K.op.val.toLinearMap Subtype.val_injective
  obtain ⟨r, hr⟩ := exists_rightCoaction K hK.comul_mem
  exact SemilinearCoaction.free r
    ((MulOpposite.opLinearEquiv k).toLinearMap.lTensor H ∘ₗ Coalgebra.comul)
    (rightCoaction_semilinear K r hr) (rightCoaction_span K)
    (fun P _ hP a ha =>
      rightCoaction_mkQ_injective K hK.comul_mem hK.antipode_mem r hr P hP a ha)
    (nonempty_algHom_op K).some

/-- Proof of `IsHopfSubalgebra.finrank_dvd`.

Route: `finrank_dvd_finrank`, that is, freeness by Skryabin's rank argument (`module_free`, as in
`IsHopfSubalgebra.free_left_proved`) and the tower law for dimensions, `Module.finrank_mul_finrank`.
Departure: the book has the freeness from surjective functors between finite tensor categories
(Corollary 6.2.5 with Theorems 6.1.16 and 6.2.1), which are not used. -/
theorem IsHopfSubalgebra.finrank_dvd_proved {K : Subalgebra k H} (hK : IsHopfSubalgebra K) :
    Module.finrank k K ∣ Module.finrank k H :=
  hK.finrank_dvd_finrank

end HopfAlgebra
