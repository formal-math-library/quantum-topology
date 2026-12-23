import Canon.Other.Proofs.Lemmas.QuantumGroup.AffineAlternatingSum
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylFiltrationCharacter

/-!
# Alternating multiplicities in tensor products with modules on the walls

For modules with Weyl filtrations the alternating sum over the affine Weyl group of the
multiplicities of the `W(w · c)` is additive, is the delta function on Weyl modules inside the
walls, and vanishes on the tensor product of any of them with one whose highest weights all lie,
shifted by `ρ`, on walls.

## Main statements

* `Canon.LusztigSpecialisation.finsum_weylMultiplicity_tensor_eq_zero`
-/

noncomputable section

open CategoryTheory MonoidalCategory Finsupp Module

namespace Canon.LusztigSpecialisation

universe u

variable {I : Type} [Fintype I] {D : CartanDatum I} {k : Type u} [Field k] [CharZero k] {ζ : kˣ}
  {l : ℕ}

/-- The alternating sum of the multiplicities is that of any expansion of the character. -/
theorem finsum_weylMultiplicity_eq (hD : D.IsFiniteType) {V : Type u} [AddCommGroup V] [Module k V]
    [Module (LusztigSpecialisation D ζ) V] [IsScalarTower k (LusztigSpecialisation D ζ) V]
    {n : (I → ℤ) →₀ ℤ} (hn : ∀ κ ∈ n.support, D.weightLattice.IsDominant κ)
    (e : formalCharacter D ζ V = n.sum fun κ a => a • D.weylCharacter κ) (c : I → ℤ) :
    (∑ᶠ w : D.affineWeylGroup l, (LinearEquiv.det w.1.linear : ℤ) *
        weylMultiplicity D ζ V (w.1 (c + D.weylVector) - D.weylVector)) =
      D.affineAlternatingSum l c n :=
  finsum_congr fun _ => by rw [weylMultiplicity_eq_of_formalCharacter_eq_sum hD hn e]

/-- The alternating sum of the multiplicities vanishes on the tensor product of a module whose
Weyl layers all lie on walls with a module with a Weyl filtration. -/
theorem finsum_weylMultiplicity_tensor_eq_zero (hD : D.IsFiniteType)
    {X Y : FinDimModule k (LusztigSpecialisation D ζ)} (hX : IsTypeOne D ζ X)
    (hY : IsTypeOne D ζ Y) (hXW : HasWeylFiltration D ζ X) (hYW : HasWeylFiltration D ζ Y)
    (hwall : ∀ κ, weylMultiplicity D ζ X κ ≠ 0 → ∃ g ∈ D.affineWeylGroup l,
      (LinearEquiv.det g.linear : ℤ) = -1 ∧ g (κ + D.weylVector) = κ + D.weylVector)
    (c : I → ℤ) :
    (∑ᶠ w : D.affineWeylGroup l, (LinearEquiv.det w.1.linear : ℤ) *
        weylMultiplicity D ζ (X ⊗ Y : FinDimModule k (LusztigSpecialisation D ζ))
          (w.1 (c + D.weylVector) - D.weylVector)) = 0 := by
  obtain ⟨b, hb, hbm, eb⟩ := hXW.formalCharacter_eq_sum hD hX
  obtain ⟨d, hd, -, ed⟩ := hYW.formalCharacter_eq_sum hD hY
  obtain ⟨n, hn, -, en⟩ :=
    (hasWeylFiltration_tensor_of_isFiniteType hD hXW hYW).formalCharacter_eq_sum hD
      (isTypeOne_tensor hX hY)
  rw [finsum_weylMultiplicity_eq hD hn en]
  refine hD.affineAlternatingSum_eq_zero_of_sum hn
    (fun κ hκ => ⟨hb κ hκ, hwall κ (hbm κ ▸ mem_support_iff.1 hκ)⟩)
    (f := formalCharacter D ζ Y) (fun i => ?_) ?_ c
  · rw [ed, map_finsuppSum]
    exact Finsupp.sum_congr fun κ hκ => by
      rw [map_zsmul, (hD.weylCharacter_spec (hd κ hκ)).weightTransport_eq i]
  · rw [← en, formalCharacter_tensor hX hY, eb]

/-- Only finitely many terms of the alternating sum of the multiplicities are non-zero. -/
theorem finite_support_weylMultiplicity (hD : D.IsFiniteType) {V : Type u} [AddCommGroup V]
    [Module k V] [Module (LusztigSpecialisation D ζ) V]
    [IsScalarTower k (LusztigSpecialisation D ζ) V] [FiniteDimensional k V]
    (hV : IsTypeOne D ζ V) (hW : HasWeylFiltration D ζ V) (c : I → ℤ) :
    (Function.support fun w : D.affineWeylGroup l => (LinearEquiv.det w.1.linear : ℤ) *
      weylMultiplicity D ζ V (w.1 (c + D.weylVector) - D.weylVector)).Finite := by
  obtain ⟨n, -, hn, -⟩ := hW.formalCharacter_eq_sum hD hV
  simpa only [hn] using hD.finite_support_affineAlternatingSum (l := l) c n

/-- Inside the walls the alternating sum of a Weyl module is the delta function. -/
theorem finsum_weylMultiplicity_weylModule [DecidableEq (I → ℤ)] (hD : D.IsFiniteType) (n : I → ℕ)
    {c : I → ℤ} (hc : ∀ i, 0 < (c + D.weylVector) i)
    (hnb : ∀ w ∈ D.weightLattice.weylGroup, ∀ i,
      |w ((fun i => (n i : ℤ)) + D.weylVector) i| < D.translationMultiple l i)
    (hcb : ∀ w ∈ D.weightLattice.weylGroup, ∀ i,
      |w (c + D.weylVector) i| < D.translationMultiple l i) :
    (∑ᶠ w : D.affineWeylGroup l, (LinearEquiv.det w.1.linear : ℤ) *
        weylMultiplicity D ζ (WeylModule D ζ n) (w.1 (c + D.weylVector) - D.weylVector)) =
      if c = (fun i => (n i : ℤ)) then 1 else 0 := by
  have hn : ∀ κ ∈ (single (fun i => (n i : ℤ)) (1 : ℤ)).support, D.weightLattice.IsDominant κ :=
    fun μ hμ => by
      rw [Finset.mem_singleton.1 (support_single_subset hμ)]
      exact fun i => Int.natCast_nonneg _
  have he : formalCharacter D ζ (WeylModule D ζ n) =
      (single (fun i => (n i : ℤ)) (1 : ℤ)).sum fun κ a => a • D.weylCharacter κ := by
    rw [formalCharacter_weylModule hD,
      sum_single_index (h := fun κ m => m • D.weylCharacter κ) (zero_smul _ _), one_smul]
  rw [finsum_weylMultiplicity_eq hD hn he]
  refine hD.affineAlternatingSum_single (fun i => ?_) hc hnb hcb
  show 0 < (n i : ℤ) + D.weylVector i
  simp only [CartanDatum.weylVector]
  omega

end Canon.LusztigSpecialisation
