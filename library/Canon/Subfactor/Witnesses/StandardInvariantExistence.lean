import Canon.Subfactor.StandardInvariant
import Canon.Subfactor.Witnesses.RelativeCommutantLattice
import Canon.Lemmas.Subfactor.TowerLimit
import Canon.Lemmas.Subfactor.TowerVertical

/-!
# Every subfactor of finite index has a standard invariant

For factors `N ≤ M` of type II₁ with `[M : N] < ∞` the relative commutants of a Jones tower of
`N ≤ M`, with the Jones projections and the conditional expectations of the tower, form a standard
λ-lattice of commuting squares (`Subfactor.Tower.lattice`), and this lattice is a standard
invariant of `N ≤ M` (`Subfactor.isStandardInvariant_towerLattice`). A Jones tower exists
(`Subfactor.exists_isJonesTower_of_jonesIndex_ne_top`), so a standard invariant exists
(`Subfactor.exists_isStandard_isStandardInvariant`), on an algebra in the universe of the Hilbert
space.
-/

namespace Subfactor

universe u w

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The lattice of the relative commutants of a Jones tower of `N ≤ M` is a standard invariant of
`N ≤ M`: the tower itself, with the identity of its union, is the required realisation. -/
theorem isStandardInvariant_towerLattice {N M : VonNeumannAlgebra H} {B : Type (max u w)} [Ring B]
    [StarRing B] [Algebra ℂ B] [StarModule ℂ B] {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B}
    {tr : B →ₗ[ℂ] ℂ} (hJ : IsJonesTower N M T e tr) :
    IsStandardInvariant N M (Tower.lattice hJ) :=
  ⟨Tower.lattice_isStandard hJ, B, inferInstance, inferInstance, inferInstance, inferInstance,
    T, e, tr, hJ, StarAlgEquiv.refl ℂ _, fun _ _ _ => Iff.rfl, fun _ => rfl,
    fun i j x _ hz => Tower.tr_lattice_condR_mul hJ i j x hz, fun i => by
      obtain ⟨n, a, b, hab⟩ := Tower.exists_isBasisPairAt hJ.isAlgebraic i
      exact ⟨n, a, b, hab.1, hab.2.1, hab.2.2, fun j x => Tower.lattice_condL hJ hab j x⟩⟩

/-- **Every inclusion of factors of type II₁ of finite index has a standard invariant that is a
standard λ-lattice of commuting squares**, carried by an algebra in the universe of the Hilbert
space. -/
theorem exists_isStandard_isStandardInvariant {N M : VonNeumannAlgebra H}
    (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (h : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) :
    ∃ (𝔄 : Type w) (_ : Ring 𝔄) (_ : StarRing 𝔄) (_ : Algebra ℂ 𝔄) (_ : StarModule ℂ 𝔄)
      (G : CommutingSquareLattice 𝔄), G.IsStandard ∧ IsStandardInvariant N M G := by
  obtain ⟨B, _, _, _, _, T, e, tr, hJ⟩ := exists_isJonesTower_of_jonesIndex_ne_top hN hM hNM h
  exact ⟨_, _, _, _, _, Tower.lattice hJ, Tower.lattice_isStandard hJ,
    isStandardInvariant_towerLattice hJ⟩

end Subfactor
