import Canon.Lemmas.Subfactor.ADE.ArmAngles
import Canon.Lemmas.Subfactor.Chirality.Dynkin
import Canon.Lemmas.Subfactor.TracialLatticeConjugacy
import Canon.Subfactor.ADE.Proofs.Uniqueness

/-!
# The subfactors with principal graphs `E₆` and `E₈`

The lattice of a subfactor with pointed principal graph `E₆` or `E₈` differs from its conjugate,
and any other lattice with the same modulus and dimensions is isomorphic to one of the two. So
the subfactor is not conjugate to its complex conjugate and these are the only classes.

## Main results

* `Subfactor.classification_dynkinTypeE`: the classification.
-/

open PointedGraph
open scoped Real

universe u v w z

namespace Subfactor

/-- The closed walks at the base depend on the pointed graph only up to isomorphism. -/
theorem walkCount_base_eq_of_isomorphic {V : Type*} {W : Type*} {Γ : PointedGraph V}
    {Δ : PointedGraph W} (h : Γ.Isomorphic Δ) (k : ℕ) :
    Γ.walkCount k Γ.base = Δ.walkCount k Δ.base := by
  obtain ⟨e, he, hadj⟩ := h
  rw [← Γ.walkCount_congr Δ e he hadj k Γ.base, he]

/-- The angle of `E₆` or `E₈`, with the Coxeter number. -/
theorem exists_armAngle_dynkinTypeE {n : ℕ} (hn : n = 6 ∨ n = 8) :
    ∃ (A : ArmAngle (n - 4) 2 1) (h : ℕ), (n = 6 ∧ h = 12 ∨ n = 8 ∧ h = 30) ∧ A.x = π / h := by
  rcases hn with rfl | rfl
  · exact ⟨ArmAngle.typeE6, 12, .inl ⟨rfl, rfl⟩, by norm_num [ArmAngle.typeE6]⟩
  · exact ⟨ArmAngle.typeE8, 30, .inr ⟨rfl, rfl⟩, by norm_num [ArmAngle.typeE8]⟩

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- A subfactor of a hyperfinite factor with pointed principal graph `E₆` or `E₈` is not
conjugate to its complex conjugate, and every other one is conjugate to one of the two. -/
theorem classification_dynkinTypeE {n : ℕ} (hn : n = 6 ∨ n = 8) (hM : M.IsHyperfiniteB)
    {V : Type v} {Γ : PointedGraph V} (hΓ : VonNeumannAlgebra.IsPrincipalGraph N M Γ)
    (hiso : Γ.Isomorphic (dynkinTypeE n)) :
    ¬ AreConjugate N M N.complexConjugate M.complexConjugate ∧
      ∀ {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        {P Q : VonNeumannAlgebra K} {W : Type z} {Δ : PointedGraph W}, Q.IsHyperfiniteB →
        VonNeumannAlgebra.IsPrincipalGraph P Q Δ → Δ.Isomorphic (dynkinTypeE n) →
        AreConjugate P Q N M ∨ AreConjugate P Q N.complexConjugate M.complexConjugate := by
  obtain ⟨A, h, hnh, hx⟩ := exists_armAngle_dynkinTypeE hn
  have hu : ∀ {W : Type v} {Δ : PointedGraph W}, Δ.Isomorphic (dynkinTypeE n) →
      Δ.UnderlyingIsomorphic (threeArmTree (n - 4) 2 1) := fun ⟨f, _, hf⟩ => ⟨f, hf⟩
  have hlt := A.jonesIndex_lt_four hΓ (hu hiso)
  obtain ⟨B, _, _, _, _, T, e, tr, L, hJ, -, -, hind, hdim, φ, hφ, hφe, hφtr⟩ :=
    exists_realised_lattice hΓ hlt
  rw [A.jonesIndex_eq hΓ (hu hiso)] at hind
  have hd := A.modulus_eq L hind
  obtain ⟨hne, hcases⟩ := LambdaLattice.classification_of_walkCount_dynkinTypeE hnh
    (hd.trans (by rw [hx]))
    (fun k => (hdim k).trans (walkCount_base_eq_of_isomorphic hiso _))
  refine ⟨fun hc => hne (hc.isomorphic_conjugate hJ φ hφ hφe hφtr), ?_⟩
  intro K _ _ _ P Q W Δ hQ hΔ hisoΔ
  obtain ⟨f, hf0, hf⟩ := hisoΔ
  have huΔ : Δ.UnderlyingIsomorphic (threeArmTree (n - 4) 2 1) := ⟨f, hf⟩
  have hlt' := A.jonesIndex_lt_four hΔ huΔ
  obtain ⟨B', _, _, _, _, T', e', tr', L', hJ', -, -, hind', hdim', φ', hφ', hφe', hφtr'⟩ :=
    exists_realised_lattice hΔ hlt'
  rw [A.jonesIndex_eq hΔ huΔ] at hind'
  rcases hcases L' ((A.modulus_eq L' hind').trans hd.symm)
    (fun k => (hdim' k).trans (walkCount_base_eq_of_isomorphic ⟨f, hf0, hf⟩ _)) with hL | hL
  · exact .inl (areConjugate_of_realisations hQ hM hlt' hlt hJ' φ' hφ' hφe' hφtr' hJ φ hφ hφe
      hφtr hL)
  · obtain ⟨ψ, hψ, hψe, hψtr⟩ := exists_realisation_conjugate φ hφ hφe hφtr
    exact .inr (areConjugate_of_realisations hQ hM.complexConjugate hlt'
      ((VonNeumannAlgebra.jonesIndex_complexConjugate N M).trans_lt hlt) hJ' φ' hφ' hφe' hφtr'
      hJ.complexConjugate ψ hψ hψe hψtr hL)

end Subfactor
