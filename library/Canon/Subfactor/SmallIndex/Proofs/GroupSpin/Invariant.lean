import Canon.Subfactor.SmallIndex.Proofs.GroupSpin.Commutant
import Canon.Subfactor.SmallIndex.Proofs.GroupSpin.LatticeTransfer
import Canon.Subfactor.Witnesses.DualStandardInvariant
import Canon.Subfactor.Witnesses.StandardInvariantExistence
import Canon.Subfactor.StandardInvariantClass
import Canon.Lemmas.Subfactor.SmallIndex.DimensionBound

/-!
# The standard invariant of a group–subgroup subfactor depends only on the permutation action

For an outer action of a finite group `G` on a factor of type II₁ and the stabiliser `S` of a
point of a transitive action `ρ` on `Fin n`, the lattice of relative commutants of `R ^ G ⊆ R ^ S`
is the lattice of the fixed points of `ρ` in the spin tower. So two such inclusions with the same
`ρ` have isomorphic standard invariants, whatever the factors and the actions are; the factors
need not be hyperfinite.

## Main results

* `Subfactor.GroupSpin.lattice_isomorphic`: the lattices of two towers with one `ρ` are
  isomorphic.
* `Subfactor.GroupSpin.haveIsomorphicStandardInvariants`: so are the standard invariants.
* `Subfactor.GroupSpin.exists_isStandardInvariant`: a standard invariant whose algebras have the
  dimensions of the algebras of fixed spin operators.
-/

open scoped TensorProduct

universe u v

namespace Subfactor

namespace GroupSpin

open TensorTower JonesAmplification
open Tower (lattice)

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : Type v} [Group G] {n : ℕ} [NeZero n] {R P Q : VonNeumannAlgebra H}
  {ρ : G →* Equiv.Perm (Fin n)} {α : G →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)}
  [Fintype G]

variable {x₀ : Fin n} {S : Subgroup G} (hS : ∀ g, g ∈ S ↔ ρ g x₀ = x₀)
  (hρ : ∀ i, ∃ g, ρ g x₀ = i)

include hS hρ in
/-- The first vertical expectation of an amplified fixed spin operator is its diagonal part at
the first site. -/
theorem lexp_toAmbient (hα : IsOuterAction R α) (hR : R.IsIIOneFactor) {τ : (H →L[ℂ] H) → ℂ}
    (hτ : R.IsTrace τ) (hP : IsFixedPointAlgebra R α Set.univ P) (j : ℕ) {t : TensorTower n}
    (ht : t ∈ fixedSpin ρ j) :
    Tower.lexp (level ρ α) (jones R n) (jonesTrace hτ n) 0 (toAmbient R n t) =
      toAmbient R n (∑ p, siteUnit 0 p p * t * siteUnit 0 p p) := by
  obtain ⟨m, u, v, hu, hv, huv⟩ := exists_family_sandwich hS hα hR hρ
  have hbasis : Tower.IsBasisPairAt (level ρ α) (jones R n) 0 u v := by
    refine ⟨hu, hv, ?_⟩
    rw [jones, huv, show spinJones n (0 + 1) = avgProj 0 from spinJones_even 0, Finset.smul_sum,
      Finset.sum_congr rfl fun p _ => (siteUnit_eq_smul_avgProj (n := n) 0 p p).symm,
      sum_siteUnit_diag, Algebra.TensorProduct.one_def]
  have hmem : toAmbient R n t ∈ relativeCommutant (level ρ α 0) (level ρ α j) :=
    (relativeCommutant_level_zero (ρ := ρ) hα hR hP j).symm ▸ StarSubalgebra.mem_map.2 ⟨t, ht, rfl⟩
  rw [Tower.lexp_apply (isAlgebraicJonesTower hS hα hR hτ hρ) hbasis
    (Tower.mem_relativeCommutant_iff.1 hmem).2, toAmbient_apply, huv, toAmbient_apply]
  have htr : jonesTrace hτ n (jones R n 1) = (n : ℂ)⁻¹ := by
    show ampTr TensorTower.tr (traceFunctional hτ) (spinJones n 1 ⊗ₜ[ℂ] 1) = _
    rw [ampTr_tmul, tr_spinJones_one, traceFunctional_one, mul_one]
  rw [htr, TensorProduct.smul_tmul', smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne n)), one_smul]

section Compare

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {R' P' Q' : VonNeumannAlgebra K}
  {α' : G →* (R'.toStarSubalgebra ≃⋆ₐ[ℂ] R'.toStarSubalgebra)}

/-- **The lattices of two group–subgroup towers with the same permutation action are
isomorphic.** -/
theorem lattice_isomorphic (hα : IsOuterAction R α) (hR : R.IsIIOneFactor)
    {τ : (H →L[ℂ] H) → ℂ} (hτ : R.IsTrace τ) (hP : IsFixedPointAlgebra R α Set.univ P)
    (hQ : IsFixedPointAlgebra R α (S : Set G) Q) (hα' : IsOuterAction R' α')
    (hR' : R'.IsIIOneFactor) {τ' : (K →L[ℂ] K) → ℂ} (hτ' : R'.IsTrace τ')
    (hP' : IsFixedPointAlgebra R' α' Set.univ P')
    (hQ' : IsFixedPointAlgebra R' α' (S : Set G) Q') :
    (lattice (isJonesTower hS hα hR hτ hρ hP hQ)).Isomorphic
      (lattice (isJonesTower hS hα' hR' hτ' hρ hP' hQ')) :=
  Tower.lattice_isomorphic_of_maps (A := TensorTower n)
    (isJonesTower hS hα hR hτ hρ hP hQ) (isJonesTower hS hα' hR' hτ' hρ hP' hQ')
    (toAmbient R n) (toAmbient R' n) (toAmbient_injective hτ) (toAmbient_injective hτ')
    (spinJones n) (fixedSpin ρ) (fixedSpinOne ρ)
    (fun t => ∑ p, siteUnit 0 p p * t * siteUnit 0 p p) (fun _ => rfl) (fun _ => rfl)
    (fun j => relativeCommutant_level_zero hα hR hP j)
    (fun j => relativeCommutant_level_zero hα' hR' hP' j)
    (fun j => relativeCommutant_level_one hS hρ hα hR hP hQ j)
    (fun j => relativeCommutant_level_one hS hρ hα' hR' hP' hQ' j)
    (fun j _ ht => lexp_toAmbient hS hρ hα hR hτ hP j ht)
    (fun j _ ht => lexp_toAmbient hS hρ hα' hR' hτ' hP' j ht)

include hS hρ in
/-- **Group–subgroup inclusions with the same permutation action have isomorphic standard
invariants**, for arbitrary factors of type II₁ and outer actions. -/
theorem haveIsomorphicStandardInvariants {L : Type u} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] [CompleteSpace L] {R₂ P₂ Q₂ : VonNeumannAlgebra L}
    {α₂ : G →* (R₂.toStarSubalgebra ≃⋆ₐ[ℂ] R₂.toStarSubalgebra)}
    (hα : IsOuterAction R α) (hR : R.IsIIOneFactor) (hP : IsFixedPointAlgebra R α Set.univ P)
    (hQ : IsFixedPointAlgebra R α (S : Set G) Q) (hα₂ : IsOuterAction R₂ α₂)
    (hR₂ : R₂.IsIIOneFactor) (hP₂ : IsFixedPointAlgebra R₂ α₂ Set.univ P₂)
    (hQ₂ : IsFixedPointAlgebra R₂ α₂ (S : Set G) Q₂) :
    HaveIsomorphicStandardInvariants P Q P₂ Q₂ := by
  obtain ⟨τ, hτ⟩ := hR.2.2
  obtain ⟨τ₂, hτ₂⟩ := hR₂.2.2
  obtain ⟨𝔄, _, _, _, _, G₁, hG₁, hiso₁⟩ := StandardInvariantSanity.exists_isStandardInvariant_type
    (isStandardInvariant_towerLattice (isJonesTower hS hα hR hτ hρ hP hQ))
  obtain ⟨𝔅, _, _, _, _, G₂, hG₂, hiso₂⟩ := StandardInvariantSanity.exists_isStandardInvariant_type
    (isStandardInvariant_towerLattice (isJonesTower hS hα₂ hR₂ hτ₂ hρ hP₂ hQ₂))
  exact ⟨𝔄, 𝔅, _, _, _, _, _, _, _, _, G₁, G₂, hG₁, hG₂,
    hiso₁.symm.trans ((lattice_isomorphic hS hρ hα hR hτ hP hQ hα₂ hR₂ hτ₂ hP₂ hQ₂).trans hiso₂)⟩

end Compare

/-- The dimension of a relative commutant in the lattice of the tower. -/
theorem finrank_lattice_alg {N M : VonNeumannAlgebra H} {B : Type*} [Ring B] [StarRing B]
    [Algebra ℂ B] [StarModule ℂ B] {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
    (hJ : IsJonesTower N M T e tr) (i j : ℕ) :
    Module.finrank ℂ ((lattice hJ).alg i j) =
      Module.finrank ℂ (relativeCommutant (T i) (T j)) :=
  (Tower.latticeAlgEquiv hJ.isAlgebraic i j).finrank_eq

include hS hρ in
/-- A standard invariant of `R ^ G ⊆ R ^ S` in the lowest universe, whose algebras have the
dimensions of the algebras of fixed spin operators. -/
theorem exists_isStandardInvariant (hα : IsOuterAction R α) (hR : R.IsIIOneFactor)
    (hP : IsFixedPointAlgebra R α Set.univ P) (hQ : IsFixedPointAlgebra R α (S : Set G) Q) :
    ∃ (𝔄 : Type) (_ : Ring 𝔄) (_ : StarRing 𝔄) (_ : Algebra ℂ 𝔄) (_ : StarModule ℂ 𝔄)
      (L : CommutingSquareLattice 𝔄), IsStandardInvariant P Q L ∧
        (∀ j, Module.finrank ℂ (L.alg 0 j) = Module.finrank ℂ (fixedSpin ρ j)) ∧
        ∀ j, Module.finrank ℂ (L.alg 1 j) = Module.finrank ℂ (fixedSpinOne ρ j) := by
  obtain ⟨τ, hτ⟩ := hR.2.2
  obtain ⟨𝔄, i₁, i₂, i₃, i₄, L, hL, hiso⟩ :=
    StandardInvariantSanity.exists_isStandardInvariant_type
      (isStandardInvariant_towerLattice (isJonesTower hS hα hR hτ hρ hP hQ))
  refine ⟨𝔄, i₁, i₂, i₃, i₄, L, hL, fun j => ?_, fun j => ?_⟩
  · rw [← hiso.finrank_alg_eq, finrank_lattice_alg,
      finrank_relativeCommutant_level_zero hα hR hP]
  · rw [← hiso.finrank_alg_eq, finrank_lattice_alg,
      finrank_relativeCommutant_level_one hS hρ hα hR hP hQ]

end GroupSpin

end Subfactor
