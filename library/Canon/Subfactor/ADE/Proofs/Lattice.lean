import Canon.Bridge.Proofs.Subfactor.FiniteDepth.Classification
import Canon.Lemmas.Subfactor.ComplexConjugateTower
import Canon.Subfactor.ADE.Proofs.RelativeCommutant
import Canon.Subfactor.FactorPrincipalGraph

/-!
# The tracial lattice of a subfactor with a given principal graph

In index below `4` the relative commutants of a Jones tower form a tracial standard λ-lattice
whose modulus squares to the index and whose algebras `A 0 k` have as dimensions the closed walks
at the base of the principal graph. Any lattice realised on the tower is isomorphic to it, and so
conjugacy of inclusions follows from isomorphism of realised lattices.

## Main results

* `Subfactor.exists_realised_lattice`: the lattice with its dimensions.
* `Subfactor.areConjugate_of_realisations`: classification by realised lattices.
-/

open Module

universe u v w z

namespace Subfactor

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- A lattice realised on a Jones tower is isomorphic to the tracial lattice of its relative
commutants. -/
theorem isomorphic_of_realisation {𝔄 : Type w} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄} (hJ : IsJonesTower N M T e tr)
    {L₀ : LambdaLattice (Tower.relativeCommutantUnion T)}
    (hL₀ : L₀.toCommutingSquareLattice = Tower.lattice hJ)
    (htr : ∀ x : Tower.relativeCommutantUnion T, L₀.tr x = tr (x : B))
    (φ : 𝔄 ≃⋆ₐ[ℂ] (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B))
    (hφ : ∀ i j x, x ∈ L.alg i j ↔ (φ x : B) ∈ relativeCommutant (T i) (T j))
    (hφe : ∀ j, (φ (L.e j) : B) = e j) (hφtr : ∀ x, L.tr x = tr (φ x)) : L.Isomorphic L₀ := by
  have halg : L₀.alg = Tower.latticeAlg T := congrArg CommutingSquareLattice.alg hL₀
  have he : L₀.e = (Tower.lattice hJ).e := congrArg CommutingSquareLattice.e hL₀
  refine ⟨φ, fun i j x => ?_, fun j => ?_, fun x => (htr _).trans (hφtr x).symm⟩
  · rw [hφ, halg]
    exact Tower.mem_latticeAlg.symm
  · rw [he]
    exact Subtype.ext (hφe j)

/-- The tracial lattice of the relative commutants is realised on its tower. -/
theorem realisation_refl (hJ : IsJonesTower N M T e tr)
    {L : LambdaLattice (Tower.relativeCommutantUnion T)}
    (hL : L.toCommutingSquareLattice = Tower.lattice hJ)
    (htr : ∀ x : Tower.relativeCommutantUnion T, L.tr x = tr (x : B)) :
    ∃ φ : Tower.relativeCommutantUnion T ≃⋆ₐ[ℂ]
        (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B),
      (∀ i j x, x ∈ L.alg i j ↔ (φ x : B) ∈ relativeCommutant (T i) (T j)) ∧
        (∀ j, (φ (L.e j) : B) = e j) ∧ ∀ x, L.tr x = tr (φ x) := by
  have halg : L.alg = Tower.latticeAlg T := congrArg CommutingSquareLattice.alg hL
  have he : L.e = (Tower.lattice hJ).e := congrArg CommutingSquareLattice.e hL
  refine ⟨StarAlgEquiv.refl ℂ _, fun i j x => ?_, fun j => ?_, htr⟩
  · rw [halg]
    exact Tower.mem_latticeAlg
  · rw [he]
    rfl

/-- **The lattice of a subfactor of index below `4`.** It is realised on a Jones tower, its
modulus squares to the index, and the dimension of `A 0 k` is the number of closed walks of
length `2 k` at the base of the principal graph. -/
theorem exists_realised_lattice {V : Type z} {Γ : PointedGraph V}
    (hΓ : VonNeumannAlgebra.IsPrincipalGraph N M Γ)
    (hlt : VonNeumannAlgebra.jonesIndex N M < 4) :
    ∃ (B : Type u) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B) (_ : StarModule ℂ B)
      (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ)
      (L : LambdaLattice (Tower.relativeCommutantUnion T)),
      IsJonesTower N M T e tr ∧ L.IsStandard ∧ L.modulus < 2 ∧
      VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (L.modulus ^ 2) ∧
      (∀ k, finrank ℂ (L.alg 0 k) = Γ.walkCount (2 * k) Γ.base) ∧
      ∃ φ : Tower.relativeCommutantUnion T ≃⋆ₐ[ℂ]
          (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B),
        (∀ i j x, x ∈ L.alg i j ↔ (φ x : B) ∈ relativeCommutant (T i) (T j)) ∧
          (∀ j, (φ (L.e j) : B) = e j) ∧ ∀ x, L.tr x = tr (φ x) := by
  obtain ⟨hN, hM, hNM, hidx, hg⟩ := hΓ
  obtain ⟨B, _, _, _, _, T, e, tr, hJ⟩ := exists_isJonesTower_of_jonesIndex_ne_top hN hM hNM hidx
  obtain ⟨L, hL, htr, hst, hlt2, hind⟩ := exists_lambdaLattice_of_jonesIndex_lt_four hJ hlt
  refine ⟨B, _, _, _, _, T, e, tr, L, hJ, hst, hlt2, hind, fun k => ?_,
    realisation_refl hJ hL htr⟩
  rw [← Tower.finrank_relativeCommutant_eq_walkCount hJ hg k,
    show L.alg = Tower.latticeAlg T from congrArg CommutingSquareLattice.alg hL]
  exact (Tower.latticeAlgEquiv hJ.isAlgebraic 0 k).finrank_eq

/-- **Classification by realised lattices.** Inclusions of index below `4` in hyperfinite factors
with isomorphic lattices realised on Jones towers are conjugate. -/
theorem areConjugate_of_realisations {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {P Q : VonNeumannAlgebra K}
    {B' : Type v} [Ring B'] [StarRing B'] [Algebra ℂ B'] [StarModule ℂ B']
    {T' : ℕ → StarSubalgebra ℂ B'} {e' : ℕ → B'} {tr' : B' →ₗ[ℂ] ℂ}
    {𝔄 : Type w} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}
    {𝔅 : Type z} [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅] {L' : LambdaLattice 𝔅}
    (hM' : M.IsHyperfiniteB) (hQ' : Q.IsHyperfiniteB)
    (hlt : VonNeumannAlgebra.jonesIndex N M < 4) (hlt' : VonNeumannAlgebra.jonesIndex P Q < 4)
    (hJ : IsJonesTower N M T e tr)
    (φ : 𝔄 ≃⋆ₐ[ℂ] (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B))
    (hφ : ∀ i j x, x ∈ L.alg i j ↔ (φ x : B) ∈ relativeCommutant (T i) (T j))
    (hφe : ∀ j, (φ (L.e j) : B) = e j) (hφtr : ∀ x, L.tr x = tr (φ x))
    (hJ' : IsJonesTower P Q T' e' tr')
    (φ' : 𝔅 ≃⋆ₐ[ℂ] (⨆ j, relativeCommutant (T' 0) (T' j) : StarSubalgebra ℂ B'))
    (hφ' : ∀ i j x, x ∈ L'.alg i j ↔ (φ' x : B') ∈ relativeCommutant (T' i) (T' j))
    (hφe' : ∀ j, (φ' (L'.e j) : B') = e' j) (hφtr' : ∀ x, L'.tr x = tr' (φ' x))
    (hiso : L.Isomorphic L') : AreConjugate N M P Q := by
  obtain ⟨L₀, hL₀, htr₀, -, -, -⟩ := exists_lambdaLattice_of_jonesIndex_lt_four hJ hlt
  obtain ⟨L₁, hL₁, htr₁, -, -, -⟩ := exists_lambdaLattice_of_jonesIndex_lt_four hJ' hlt'
  exact areConjugate_of_isomorphic_of_jonesIndex_lt_four hM' hQ' hJ hJ' hlt hlt' hL₀ hL₁
    (((isomorphic_of_realisation hJ hL₀ htr₀ φ hφ hφe hφtr).symm.trans hiso).trans
      (isomorphic_of_realisation hJ' hL₁ htr₁ φ' hφ' hφe' hφtr'))

end Subfactor
