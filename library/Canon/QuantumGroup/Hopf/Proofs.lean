/-
The Hopf algebra structure of the quantum group: proof.
-/
import Canon.QuantumGroup.Hopf.Statements
import Canon.QuantumGroup.Hopf
import Canon.Lemmas.Hopf.AntipodeUnique

/-!
# The Hopf algebra structure on `U_q(𝔤)`: proof

Existence is the structure `Uq.hopfAlgebra`; uniqueness follows because an algebra map out of
`U_q(𝔤)` is determined by its values on the generators and the antipode of a bialgebra is unique.
-/

open scoped TensorProduct

namespace QuantumGroup

/-- **The Hopf algebra structure of `U_q(𝔤)`** (Etingof–Gelaki–Nikshych–Ostrik, Theorem 5.7.2):
proof of `Uq.existsUnique_hopfAlgebra`.

Route: the source gives no proof and refers to Chari–Pressley.  Existence: the coproduct, the
counit and the antipode are defined on the presentation by the universal property `Uq.lift`;
the defining relations are checked for their values (`Uq.comulE_mul_comulF_sub`,
`Uq.antipodeE_mul_antipodeF_sub`, `Uq.qSerre_comulE`, `Uq.qSerre_comulF`, `Uq.qSerre_antipodeE`,
`Uq.qSerre_antipodeF`), the quantum Serre relations through the description
of the Serre element as an iterated twisted commutator (`QuantumGroup.qSerre_eq_twAd`,
`QuantumGroup.qSerre_add_add`); the Hopf algebra axioms are checked on generators
(`Uq.comul_coassoc`, `Uq.counit_rTensor`, `Uq.counit_lTensor`, `Uq.antipode_left`,
`Uq.antipode_right`).  Uniqueness: the coproduct and the counit of a bialgebra are algebra maps,
hence determined by their values on `E_i`, `F_i`, `K_i` (`Uq.hom_ext_rootLattice`,
`Uq.bialgebra_unique`), and the antipode is the convolution inverse of the identity
(`Hopf.antipode_unique`, `Hopf.hopfAlgebra_ext`).  Departure: the hypothesis `q_i ≠ ±1` is not
used, since the inverse of `q_i - q_i⁻¹` in the defining relation is taken in the field `k`. -/
theorem Uq.existsUnique_hopfAlgebra_proved {I : Type*} [Finite I] (C : CartanDatum I) (k : Type*)
    [Field k] (q : kˣ) (_hq : ∀ i, (q : k) ^ C.d i ≠ 1 ∧ (q : k) ^ C.d i ≠ -1) :
    ∃! H : HopfAlgebra k (Uq k q (RootDatum.rootLattice C)),
      H.toAlgebra = Uq.instAlgebra k q (RootDatum.rootLattice C) ∧
        letI := H.toAlgebra
        ∀ i : I,
          H.comul (Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1)) =
              Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1) ⊗ₜ[k]
                Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1) ∧
            H.comul (Uq.E k q (RootDatum.rootLattice C) i) =
              Uq.E k q (RootDatum.rootLattice C) i ⊗ₜ[k]
                  Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1) +
                (1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k]
                  Uq.E k q (RootDatum.rootLattice C) i ∧
            H.comul (Uq.F k q (RootDatum.rootLattice C) i) =
              Uq.F k q (RootDatum.rootLattice C) i ⊗ₜ[k]
                  (1 : Uq k q (RootDatum.rootLattice C)) +
                Uq.K k q (RootDatum.rootLattice C) (-Finsupp.single i 1) ⊗ₜ[k]
                  Uq.F k q (RootDatum.rootLattice C) i ∧
            H.counit (Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1)) = 1 ∧
            H.counit (Uq.E k q (RootDatum.rootLattice C) i) = 0 ∧
            H.counit (Uq.F k q (RootDatum.rootLattice C) i) = 0 ∧
            H.antipode (Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1)) =
              Uq.K k q (RootDatum.rootLattice C) (-Finsupp.single i 1) ∧
            H.antipode (Uq.E k q (RootDatum.rootLattice C) i) =
              -(Uq.E k q (RootDatum.rootLattice C) i *
                Uq.K k q (RootDatum.rootLattice C) (-Finsupp.single i 1)) ∧
            H.antipode (Uq.F k q (RootDatum.rootLattice C) i) =
              -(Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1) *
                Uq.F k q (RootDatum.rootLattice C) i) := by
  refine ⟨Uq.hopfAlgebra k q (RootDatum.rootLattice C), ⟨rfl, fun i => ?_⟩, fun H hH => ?_⟩
  · refine ⟨Uq.comul_K _, Uq.comul_E i, Uq.comul_F i, Uq.counit_K _, Uq.counit_E i,
      Uq.counit_F i, ?_, ?_, ?_⟩
    · exact congrArg MulOpposite.unop (Uq.antipode_K _)
    · exact congrArg MulOpposite.unop (Uq.antipode_E i)
    · exact congrArg MulOpposite.unop (Uq.antipode_F i)
  · exact Hopf.hopfAlgebra_ext (Uq.bialgebra_unique H.toBialgebra hH.1 fun i =>
      ⟨(hH.2 i).1, (hH.2 i).2.1, (hH.2 i).2.2.1, (hH.2 i).2.2.2.1, (hH.2 i).2.2.2.2.1,
        (hH.2 i).2.2.2.2.2.1⟩)

end QuantumGroup
