/-
Proof that the spectrum of the l-centre is the dual Poisson group.
-/
import Canon.QuantumGroup.DualPoissonGroup.Statements
import Canon.QuantumGroup.DualPoissonGroup.Proofs.BracketComparison
import Canon.QuantumGroup.DualPoissonGroup.Proofs.CoordinateEquiv
import Canon.QuantumGroup.DualPoissonGroup.Proofs.LCenterComul
import Canon.Lemmas.QuantumGroup.DCK.FormFree

/-!
# The spectrum of the `l`-centre is the dual Poisson group: proof
-/

noncomputable section

open InfinitesimalTranslation

namespace QuantumGroup

namespace Uq

/-- The form is free, the `l`-centre is closed under the bracket of the centre, and it is the
algebra of regular functions of `G*` with a multiple of the standard Poisson structure.

Route: the results of De Concini–Kac and De Concini–Kac–Procesi on the quantum coadjoint action,
with the comparison of brackets done at the identity.
* The basis of the specialised algebra by monomials in root vectors: `Uq.exists_basis_specMonomial`.
* `Z₀` is central (`Uq.lCenter_le_center`), stable under the braid automorphisms, which respect the
  bracket (`Uq.map_braidSpec_lCenter`, `Uq.braidSpec_centreBracket`), the same for every longest
  word (`Uq.lCenter_eq_of_isLongestWord`) and closed under the bracket
  (`Uq.centreBracket_mem_lCenter`).
* It is a Poisson Hopf algebra in the coordinates `E_β^l`, `F_β^l`, `K^l`: `Uq.lCenterEquiv`,
  `Uq.lCenterComul`, `Uq.lCenterComul_bracket`.
* Its linearisation at the identity is `𝔤` with a multiple of the cobracket of the standard
  r-matrix: `Uq.cotangentEquiv`, `Uq.lieCobracket_eq`.
* The isomorphism with the functions on `G*`: the infinitesimal translations give Lie algebras of
  derivations of the two triangular halves, hence coordinates on the two unipotent groups in which
  every translation is a left invariant field, `Uq.exists_coordinateEquiv`.
* The two Poisson structures are proportional: `Uq.exists_standardDualPoisson`.
Departures: the form is free because functionals with values in the Laurent polynomials separate
its elements (`Uq.free_deConciniKacFormAlgebra`), not by Lusztig's basis; and in place of
integrating to the group, the bracket and the standard formula are compared through their
derivatives at the identity (`LaurentCotangent.eq_zero_of_stable`). -/
theorem deConciniKacLCenter_spectrum_proved {I : Type*} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSimple) (l : ℕ) (hl : 1 < l) (hodd : Odd l)
    (hd : ∀ i, l.Coprime (C.d i)) (ε : ℂˣ) (hε : IsPrimitiveRoot (ε : ℂ) l) (w : List I)
    (hw : C.IsLongestWord w) :
    Module.Free (laurentSubalgebra ℂ ℂ) (DeConciniKacFormAlgebra ℂ (RootDatum.rootLattice C)) ∧
    (deConciniKacSpecialization.lCenter ℂ C ε w l ≤
        Subalgebra.center ℂ (deConciniKacSpecialization ℂ C ε) ∧
      ∀ w', C.IsLongestWord w' → deConciniKacSpecialization.lCenter ℂ C ε w' l =
        deConciniKacSpecialization.lCenter ℂ C ε w l) ∧
    (∃ P : PoissonAlgebra ℂ
        (Subalgebra.center ℂ (deConciniKacSpecialization ℂ C ε)),
      (∀ a b : Subalgebra.center ℂ (deConciniKacSpecialization ℂ C ε),
        ∀ c : deConciniKacSpecialization ℂ C ε,
        deConciniKacSpecialization.IsBracket ℂ (RootDatum.rootLattice C) ε
            (a : deConciniKacSpecialization ℂ C ε) (b : deConciniKacSpecialization ℂ C ε) c ↔
          c = P.bracket a b) ∧
      ∀ a b : Subalgebra.center ℂ (deConciniKacSpecialization ℂ C ε),
        (a : deConciniKacSpecialization ℂ C ε) ∈
            deConciniKacSpecialization.lCenter ℂ C ε w l →
          (b : deConciniKacSpecialization ℂ C ε) ∈
            deConciniKacSpecialization.lCenter ℂ C ε w l →
          (P.bracket a b : deConciniKacSpecialization ℂ C ε) ∈
            deConciniKacSpecialization.lCenter ℂ C ε w l) ∧
    ∃ (e : CartanMatrix.dualGroupFunctions C.cartan ≃ₐ[ℂ]
        deConciniKacSpecialization.lCenter ℂ C ε w l)
      (Q : PoissonAlgebra ℂ (CartanMatrix.dualGroupFunctions C.cartan)) (t : ℂ),
      t ≠ 0 ∧ (∃ c, CartanMatrix.IsStandardDualPoisson C hC.1 c Q) ∧
        ∀ f g, deConciniKacSpecialization.IsBracket ℂ (RootDatum.rootLattice C) ε
          (e f : deConciniKacSpecialization ℂ C ε) (e g : deConciniKacSpecialization ℂ C ε)
          (t • (e (Q.bracket f g) :
            deConciniKacSpecialization ℂ C ε)) := by
  have hfin := hC.1
  refine ⟨free_deConciniKacFormAlgebra, ⟨lCenter_le_center hfin hl hodd hd hε w,
    fun w' hw' => lCenter_eq_of_isLongestWord hfin hl hodd hd hε hw' hw⟩,
    ⟨centrePoisson ℂ C ε, isBracket_iff_centrePoisson, fun a b ha hb =>
      centreBracket_mem_lCenter hfin hl hodd hd hε hw ha hb⟩, ?_⟩
  have h1 := contractRight_aug_lCenterComul hfin hl hodd hd hε hw
  have h2 := contractLeft_aug_lCenterComul hfin hl hodd hd hε hw
  have h3 := lCenterComul_bracket hfin hl hodd hd hε hw
  have h4 := fun i r (hr : C.wordRoot w r = Finsupp.single i 1) =>
    lCenterComul_simple_pos hfin hl hodd hd hε hw hr
  have h5 := fun i r (hr : C.wordRoot w r = Finsupp.single i 1) =>
    lCenterComul_simple_neg hfin hl hodd hd hε hw hr
  have h6 := lCenterComul_assoc hfin hl hodd hd hε hw
  obtain ⟨θ, hθ0, hθD⟩ := exists_coordinateEquiv h1 (lCenterComul_torus hfin hl hodd hd hε hw)
    (lCenterComul_negMonomial_mem hfin hl hodd hd hε hw)
    (lCenterComul_posMonomial_mem hfin hl hodd hd hε hw) h2 h3 h4 h5 h6
  obtain ⟨Q, t, ht, hQ, hbr⟩ :=
    exists_standardDualPoisson hfin hl hodd hd hε hw h1 h3 h2 θ hθ0 hθD
  refine ⟨θ.trans (lCenterEquiv hfin hl hodd hd hε hw), Q, t, ht, hQ, fun f g => ?_⟩
  have hmem := coe_lCenterEquiv_mem_center hfin hl hodd hd hε hw
  refine (isBracket_iff_centrePoisson ⟨_, hmem _⟩ ⟨_, hmem _⟩ _).2 ?_
  rw [coe_centrePoisson_bracket]
  refine Eq.trans ?_ (coe_lCenterEquiv_bracket hfin hl hodd hd hε hw (θ f) (θ g))
  rw [hbr, map_smul]
  rfl

end Uq

end QuantumGroup
