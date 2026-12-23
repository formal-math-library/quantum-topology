import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeBimodules.CentralVectors
import Canon.Subfactor.StandardInvariant
import Canon.Subfactor.Witnesses.GapGrowth

/-!
# Box dimensions of an inclusion with an intermediate algebra

Let `N ⊆ M` be factors of type II₁, `f : R → A` a map of algebras with `A` a copy of `M` and let
the subalgebra `N₀` of `R` go onto the copy of `N`, with a map `R → N₀` of bimodules with a dual
basis. The dimension of the box space `A 0 (k + 1)` of the standard invariant of `N ⊆ M` is the
dimension of the maps from the unit bimodule over `R` to the alternating product
`((R ⊗_{N₀} R) ⊗ A) ⊗ ⋯` with `k + 1` factors of each kind.

## Main result

* `FarTopology.Subfactor.finrank_alg_succ_eq_finrank_unit_hom`
-/

open CategoryTheory MonoidalCategory Module Subfactor

universe u

namespace FarTopology.Subfactor

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- The box spaces of a standard invariant have the dimensions of the central vectors of the
tensor powers of `M` over `N`. -/
theorem finrank_alg_succ_eq_finrank_central {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] {G : CommutingSquareLattice 𝔄} (hG : IsStandardInvariant N M G) {A : Type u}
    [Ring A] [Algebra ℂ A] {Q : Subalgebra ℂ A} (φ : ↥M.toSubalgebra ≃ₐ[ℂ] A)
    (hφ : ∀ x, φ x ∈ Q ↔ x ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) (k : ℕ) :
    finrank ℂ (G.alg 0 (k + 1)) = finrank ℂ (TensorPowerSucc.central Q k) := by
  obtain ⟨-, B, _, _, _, _, T, e, tr, hT, ψ, hψ, -⟩ := hG
  have h1 : finrank ℂ (G.alg 0 (k + 1)) = finrank ℂ (relativeCommutant (T 0) (T (k + 1))) := by
    have hU : ∀ z, z ∈ relativeCommutant (T 0) (T (k + 1)) →
        z ∈ (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B) := fun z hz =>
      le_iSup (fun j => relativeCommutant (T 0) (T j)) (k + 1) hz
    exact LinearEquiv.finrank_eq
      { toFun := fun y => ⟨ψ y, (hψ 0 (k + 1) y).1 y.2⟩
        map_add' := fun y z => Subtype.ext (by simp)
        map_smul' := fun c y => Subtype.ext (by simp)
        invFun := fun z => ⟨ψ.symm ⟨z, hU z z.2⟩, (hψ 0 (k + 1) _).2 (by
          rw [ψ.apply_symm_apply]; exact z.2)⟩
        left_inv := fun y => Subtype.ext (ψ.symm_apply_apply y.1)
        right_inv := fun z => Subtype.ext (by simp) }
  obtain ⟨-, h2, -⟩ := TowerCentralVectorsSanity.finite_towerCentralVectors hT k.succPNat
  have h3 := TowerCentralVectorsSanity.finrank_towerCentralVectors_eq hT k.succPNat
  have h4 := TowerCentralVectorsSanity.map_congr_centralVectors φ hφ k.succPNat
  rw [h1, show T (k + 1) = T (k.succPNat : ℕ) from rfl, ← h2, h3]
  show finrank ℂ (TensorPower.centralVectors
    (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k.succPNat) = _
  refine (LinearEquiv.finrank_map_eq (TensorPowerSucc.congr φ hφ k) _).symm.trans ?_
  exact congrArg (fun S : Submodule ℂ (TensorPowerSucc Q k) => finrank ℂ S) h4

/-- **Box dimensions as multiplicities of the unit.** -/
theorem finrank_alg_succ_eq_finrank_unit_hom {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] {G : CommutingSquareLattice 𝔄} (hG : IsStandardInvariant N M G)
    {R A : Type u} [Ring R] [Algebra ℂ R] [Ring A] [Algebra ℂ A] {N₀ : Subalgebra ℂ R}
    {f : R →ₐ[ℂ] A} (φ : ↥M.toSubalgebra ≃ₐ[ℂ] A)
    (hφ : ∀ x, φ x ∈ N₀.map f ↔ x ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
    {E : R →ₗ[ℂ] R} (hEN : ∀ x, E x ∈ N₀) (hEl : ∀ a ∈ N₀, ∀ x, E (a * x) = a * E x)
    (hEr : ∀ a ∈ N₀, ∀ x, E (x * a) = E x * a) {ι : Type*} [Fintype ι] (c cs : ι → R)
    (hb : ∀ x, ∑ j, c j * E (cs j * x) = x) (hbs : ∀ x, ∑ j, E (x * c j) * cs j = x) (k : ℕ) :
    finrank ℂ (G.alg 0 (k + 1)) = finrank ℂ (𝟙_ (BimodCatB ℂ R) ⟶
      (fun Y : BimodCatB ℂ R => inducedBimod N₀ ⊗ (algObject f ⊗ Y))^[k + 1]
        (𝟙_ (BimodCatB ℂ R))) :=
  (finrank_alg_succ_eq_finrank_central hG φ hφ k).trans
    (finrank_central_eq_finrank_unit_hom rfl hEN hEl hEr c cs hb hbs k)

end FarTopology.Subfactor
