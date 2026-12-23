/-
Finite reductions of the quantum representations of surfaces without banded points.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.EmptyLattice
import Canon.Lemmas.WRT.PointStateSpace.EmptyRepresentation
import Canon.Lemmas.WRT.PointStateSpace.FiniteFieldReduction
import Canon.WRT.IntegralLattice.Proofs.Invariance
import Canon.WRT.TQFT.Proofs

/-!
# Finite reductions of the quantum representations

The theory with framed links gives the representation of the extended mapping class group by
mapping cylinders; it keeps the lattice and the rational form, so it descends modulo every
nonzero ideal of `O_p`.

## Main results

* `WRT.exists_finiteFieldRepresentation_of_basis`: the theorem, given a basis of the lattice.
* `WRT.exists_finiteFieldRepresentation_proved`: the theorem.
-/

open scoped Manifold ContDiff
open BordismB Set

noncomputable section

namespace WRT

open PointStateSpace

/-- The finite reductions of the quantum representation, given a basis of the space that spans
the lattice.

Route: mapping cylinders act in the theory of `WRT.exists_tqft_proved`
(`BordismB.ExtendedTQFTB.exists_monoidHom_mappingCylinder`); they keep the lattice by
`WRT.existsUnique_operator_image_lattices`, and reduction is the quotient of the free
lattice (`WRT.PointStateSpace.finite_reduction`). -/
theorem exists_finiteFieldRepresentation_of_basis (p : ℕ) (hp : p.Prime) (hp₅ : 5 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (S : ExtendedSurface) {m : ℕ}
    (b : Module.Basis (Fin m) ℂ (PointStateSpace p A (BandedPoints.empty S)))
    (hb : Submodule.span (integralRing p A) (range b) = lattice p A (BandedPoints.empty S)) :
    let V := PointStateSpace p A (BandedPoints.empty S)
    let Λ := lattice p A (BandedPoints.empty S)
    ∃ ρ : S.extendedMappingClassGroup →* (V ≃ₗ[ℂ] V), IsQuantumRepresentation p A S ρ ∧
      (∀ φ, ρ φ '' (Λ : Set V) = Λ ∧
        ρ φ '' (rationalForm p A (BandedPoints.empty S) : Set V) =
          rationalForm p A (BandedPoints.empty S)) ∧
      ∀ 𝔞 : Ideal (integralRing p A), 𝔞 ≠ ⊥ →
        Finite (integralRing p A ⧸ 𝔞) ∧
        Finite (Λ ⧸ 𝔞 • (⊤ : Submodule (integralRing p A) Λ)) ∧
        (𝔞.IsPrime → IsField (integralRing p A ⧸ 𝔞) ∧
          Module.finrank (integralRing p A ⧸ 𝔞) (Λ ⧸ 𝔞 • (⊤ : Submodule (integralRing p A) Λ)) =
            Module.finrank ℂ V) ∧
        ∃ ρ' : S.extendedMappingClassGroup →*
            ((Λ ⧸ 𝔞 • (⊤ : Submodule (integralRing p A) Λ)) ≃ₗ[integralRing p A ⧸ 𝔞]
              (Λ ⧸ 𝔞 • (⊤ : Submodule (integralRing p A) Λ))),
          ∀ (φ : S.extendedMappingClassGroup) (x y : Λ), ρ φ (x : V) = (y : V) →
            ρ' φ (Submodule.Quotient.mk x) = Submodule.Quotient.mk y := by
  intro V Λ
  have : Fact p.Prime := ⟨hp⟩
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hord : orderOf A = 2 * p :=
    ((IsPrimitiveRoot.coe_units_iff.1 hA).eq_orderOf).symm
  obtain ⟨-, -, ⟨Z, hmap, -, -⟩, -, -⟩ := exists_tqft_proved p (by omega) A hord
  obtain ⟨ρ, hρ⟩ := exists_isQuantumRepresentation (S := S) Z hmap
  have hΛ : ∀ φ, ρ φ '' (Λ : Set V) = Λ := by
    rintro ⟨c, n⟩
    induction c using Quot.ind with | mk f => ?_
    obtain ⟨-, h⟩ := existsUnique_operator_image_lattices hp hodd hA f.2
      (P := BandedPoints.empty S) ⟨1, fun i => i.elim0, fun i => i.elim0⟩ n
    exact (h _ (hρ f n)).1
  exact ⟨ρ, hρ, fun φ => ⟨hΛ φ, image_rationalForm_eq hρ φ⟩,
    fun 𝔞 h𝔞 => finite_reduction hA b hb ρ hΛ 𝔞 h𝔞⟩

/-- **Finite-field reductions of the `SO(3)` quantum representations.**

Route: the cited page takes three facts from Gilmer and Gilmer–Masbaum. The free lattice of full
rank is `WRT.exists_basis_lattice_empty`, by coordinates in `ℤ[ζ, 1/h]` and one clearing power of
`h`, in place of lollipop tree bases; beneath it the integrality of the closed invariants, due to
Murakami and to Masbaum and Roberts, is `KirbyColour.exists_eq_eta_mul_of_isExtendedValue`.
The stability of the lattice is `WRT.existsUnique_operator_image_lattices`; the representation is
that of mapping cylinders in `WRT.exists_tqft_proved`
(`WRT.PointStateSpace.exists_isQuantumRepresentation`). The reduction
(`WRT.PointStateSpace.finite_reduction`) is taken at every nonzero ideal, not only at the powers
of `h`, and both classes of `p` modulo four are treated alike. -/
theorem exists_finiteFieldRepresentation_proved (p : ℕ) (hp : p.Prime) (hp₅ : 5 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (S : ExtendedSurface)
    [ConnectedSpace S.surface.carrier] :
    let V := PointStateSpace p A (BandedPoints.empty S)
    let Λ := lattice p A (BandedPoints.empty S)
    (∃ (m : ℕ) (b : Module.Basis (Fin m) ℂ V),
      Submodule.span (integralRing p A) (range b) = Λ ∧
        Submodule.span (coefficientField p A) (range b) =
          rationalForm p A (BandedPoints.empty S)) ∧
    ∃ ρ : S.extendedMappingClassGroup →* (V ≃ₗ[ℂ] V), IsQuantumRepresentation p A S ρ ∧
      (∀ φ, ρ φ '' (Λ : Set V) = Λ ∧
        ρ φ '' (rationalForm p A (BandedPoints.empty S) : Set V) =
          rationalForm p A (BandedPoints.empty S)) ∧
      ∀ 𝔞 : Ideal (integralRing p A), 𝔞 ≠ ⊥ →
        Finite (integralRing p A ⧸ 𝔞) ∧
        Finite (Λ ⧸ 𝔞 • (⊤ : Submodule (integralRing p A) Λ)) ∧
        (𝔞.IsPrime → IsField (integralRing p A ⧸ 𝔞) ∧
          Module.finrank (integralRing p A ⧸ 𝔞) (Λ ⧸ 𝔞 • (⊤ : Submodule (integralRing p A) Λ)) =
            Module.finrank ℂ V) ∧
        ∃ ρ' : S.extendedMappingClassGroup →*
            ((Λ ⧸ 𝔞 • (⊤ : Submodule (integralRing p A) Λ)) ≃ₗ[integralRing p A ⧸ 𝔞]
              (Λ ⧸ 𝔞 • (⊤ : Submodule (integralRing p A) Λ))),
          ∀ (φ : S.extendedMappingClassGroup) (x y : Λ), ρ φ (x : V) = (y : V) →
            ρ' φ (Submodule.Quotient.mk x) = Submodule.Quotient.mk y := by
  intro V Λ
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, b, hb, hbK⟩ := exists_basis_lattice_empty hp₅ hA S
  exact ⟨⟨m, b, hb, hbK⟩, exists_finiteFieldRepresentation_of_basis p hp hp₅ A hA S b hb⟩

end WRT
