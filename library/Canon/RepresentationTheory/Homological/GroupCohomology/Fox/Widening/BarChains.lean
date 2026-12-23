import Canon.RepresentationTheory.Homological.GroupCohomology.Fox

noncomputable section

namespace FoxWidening.BarChains

open MonoidAlgebra

theorem barBoundary₂_barPair_of {k G : Type} [CommRing k] [Group G] (a b : G) :
    groupHomology.barBoundary₂ (groupHomology.barPair (of k G a) (of k G b)) =
      of k G a - of k G (a * b) + of k G b := by
  apply MonoidAlgebra.coeff_injective
  simp [groupHomology.barBoundary₂, groupHomology.barPair, groupHomology.d₂₁, single_mul_single,
    coeff_sub, coeff_add]
  abel

theorem barPair_zmod2_of :
    groupHomology.barPair (of (ZMod 2) (Multiplicative ℤ) (Multiplicative.ofAdd 1))
        (of (ZMod 2) (Multiplicative ℤ) (Multiplicative.ofAdd 1)) =
      of (ZMod 2) (Multiplicative ℤ × Multiplicative ℤ)
        (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) := by
  simp [groupHomology.barPair, mapDomainRingHom_apply, mapDomain_single, single_mul_single]

theorem barBoundary₂_zmod2_of_of :
    groupHomology.barBoundary₂
        (groupHomology.barPair (of (ZMod 2) (Multiplicative ℤ) (Multiplicative.ofAdd 1))
          (of (ZMod 2) (Multiplicative ℤ) (Multiplicative.ofAdd 1))) =
      of (ZMod 2) (Multiplicative ℤ) (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1) := by
  rw [barBoundary₂_barPair_of, of_apply, of_apply]
  have h2 : single (Multiplicative.ofAdd (1 : ℤ)) (1 : ZMod 2) +
      single (Multiplicative.ofAdd (1 : ℤ)) 1 = 0 := by
    rw [← single_add, show (1 + 1 : ZMod 2) = 0 from rfl, single_zero]
  have hn : -single (Multiplicative.ofAdd (1 : ℤ) * Multiplicative.ofAdd 1) (1 : ZMod 2) =
      single (Multiplicative.ofAdd (1 : ℤ) * Multiplicative.ofAdd 1) 1 := by
    rw [← single_neg, show (-1 : ZMod 2) = 1 from rfl]
  calc _ = (single (Multiplicative.ofAdd (1 : ℤ)) (1 : ZMod 2) +
        single (Multiplicative.ofAdd (1 : ℤ)) 1) -
        single (Multiplicative.ofAdd (1 : ℤ) * Multiplicative.ofAdd 1) 1 := by abel
    _ = _ := by rw [h2, zero_sub, hn]

theorem zmod2_not_int : ¬ Nonempty (ZMod 2 ≃+* ℤ) := by
  rintro ⟨e⟩
  have : Finite ℤ := Finite.of_equiv (ZMod 2) e.toEquiv
  exact not_finite ℤ

theorem barBoundary₂_int_of_of :
    groupHomology.barBoundary₂
        (groupHomology.barPair (of ℤ (Multiplicative ℤ) (Multiplicative.ofAdd 1))
          (of ℤ (Multiplicative ℤ) (Multiplicative.ofAdd 1))) =
      2 • of ℤ (Multiplicative ℤ) (Multiplicative.ofAdd 1) -
        of ℤ (Multiplicative ℤ) (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1) := by
  rw [barBoundary₂_barPair_of]
  abel

end FoxWidening.BarChains
