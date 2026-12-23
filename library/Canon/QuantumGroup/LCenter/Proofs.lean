/-
Proof that the De Concini–Kac algebra is finite over its central `l`-centre.
-/
import Canon.QuantumGroup.LCenter.Statements
import Canon.Lemmas.QuantumGroup.DCK.Finite
import Canon.Lemmas.QuantumGroup.DCK.PresentedInjective
import Canon.Lemmas.QuantumGroup.DCK.BraidBound

/-!
# The De Concini–Kac algebra over its `l`-centre: proof
-/

namespace QuantumGroup

namespace DeConciniKacAlgebra

/-- The De Concini–Kac algebra is finite over its central `l`-centre, and it is the presented
algebra outside the exception named in the statement.

Route: for odd `l` the image of the Frobenius map in Tanisaki's proof is the `l`-centre, and what is
left is De Concini–Kac's proof. The PBW basis of the generic algebra (`Uq.exists_basis_dckMonomial`)
is one of the form over the functions regular at `ε`, so `U_ε` has a PBW basis and the braid
automorphisms (`Uq.exists_basis_specMonomial`, `Uq.braidSpec`); `E_i^l` and `F_i^l` are central by
the Serre relations, hence so are the `E_β^l`, `F_β^l`, and exponents reduce modulo `l`
(`Uq.lCenter_le_center`, `Uq.moduleFinite_lCenter`). Departure: the comparison with the presented
algebra is an induction on the degree in `U⁺` through the braid operators, which are shown to exist
on the presented algebra (`Uq.exists_braidEnd`, `Uq.specHom_bijective`). -/
theorem lCenter_central_and_finite_proved {I : Type*} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSemisimple) (l : ℕ) (hl : 1 < l) (hodd : Odd l)
    (hd : ∀ i, l.Coprime (C.d i)) (ε : ℂˣ) (hε : IsPrimitiveRoot (ε : ℂ) l) (w : List I)
    (hw : C.IsLongestWord w) :
    (Uq.deConciniKacSpecialization.lCenter ℂ C ε w l ≤ Subalgebra.center ℂ
        (Uq.deConciniKacSpecialization ℂ C ε) ∧
      Module.Finite (Uq.deConciniKacSpecialization.lCenter ℂ C ε w l)
        (Uq.deConciniKacSpecialization ℂ C ε)) ∧
    ((l = 3 → ∀ i j, C.cartan i j = -2 →
        ∀ m, m ≠ i → m ≠ j → C.cartan i m = 0 ∧ C.cartan j m = 0) →
      ∃ e : DeConciniKacAlgebra C ℂ ε ≃ₐ[ℂ]
          Uq.deConciniKacSpecialization ℂ C ε,
        ∀ i, e (Uq.E ℂ ε (RootDatum.rootLattice C) i) =
            Uq.deConciniKacSpecialization.E ℂ C ε i ∧
          e (Uq.F ℂ ε (RootDatum.rootLattice C) i) =
            Uq.deConciniKacSpecialization.F ℂ C ε i ∧
          e (Uq.K ℂ ε (RootDatum.rootLattice C) (Finsupp.single i 1)) =
            Uq.deConciniKacSpecialization.K ℂ C ε
              (Finsupp.single i 1)) := by
  have hfin := hC.1
  refine ⟨⟨Uq.lCenter_le_center hfin hl hodd hd hε w,
    Uq.moduleFinite_lCenter hfin hl hodd hd hε hw⟩, fun h3 => ?_⟩
  have hgood := Uq.isGoodValue_of_isPrimitiveRoot hfin hl hodd hd hε
  exact ⟨AlgEquiv.ofBijective (Uq.specHom hgood) (Uq.specHom_bijective hfin hgood fun i =>
      (Uq.exists_braidEnd hfin hl hodd hd hε h3 i).imp fun _ h => h.1),
    fun i => ⟨Uq.specHom_E hgood i, Uq.specHom_F hgood i, Uq.specHom_K hgood _⟩⟩

end DeConciniKacAlgebra

end QuantumGroup
