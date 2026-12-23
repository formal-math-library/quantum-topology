import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Filling
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SpinFilling
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SublinkOfSpin
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentationUnique
import Canon.Other.Proofs.Manifold.Rokhlin.SpinBordism
import Canon.Other.Proofs.QuantumInvariant.WRT.KirbyMelvinNormalisation

/-!
# The invariant `τ₄` as a sum over spin structures: proof
-/

noncomputable section

open Finset

namespace Canon

/-- `τ₄` is the sum over the spin structures of the phases of their Rokhlin invariants.

Route: the manifold is surgery on a framed link, whose characteristic sublinks correspond to the
spin structures (`SpatialFramedLink.existsUnique_spin_of_isCharacteristicSet`,
`SpatialFramedLink.existsUnique_sublink`); at a primitive sixteenth root the cables in the value
leave one term for each such sublink, the phase of its residue
(`ClosedOrientedManifold.IsPresentedBy.isKirbyMelvinInvariant_four_iff_sum`). Every spin
structure bounds (`ClosedOrientedManifold.exists_spinFilling`) and every filling has the residue
as signature modulo sixteen (`Bordism.exists_hasSignature_residue`): the published proofs cite
Rokhlin's theorem, here proved from an ordered Morse function on the filling, whose handles of
index two extend the presentation of the lower level. -/
theorem kirbyMelvin_four_eq_sum_spin_proved (M : ClosedOrientedManifold 3)
    [ConnectedSpace M.carrier] :
    ∃ (S : Finset (ManifoldSpinStructure M.orientation 3))
      (μ : ManifoldSpinStructure M.orientation 3 → ZMod 16),
      (∀ σ, σ ∈ S) ∧
      (∀ σ m, IsRokhlinSpinInvariant σ m ↔ m = μ σ) ∧
      ∀ x : ℂ, M.IsKirbyMelvinInvariant 4 x ↔
        x = ∑ σ ∈ S, Complex.exp (-(3 * Real.pi * Complex.I * ((μ σ).val : ℂ) / 8)) := by
  classical
  obtain ⟨F, τ, ψ, σ, hτ, g⟩ := M.exists_gluing
  have hF : M.IsPresentedBy F :=
    ⟨M, ⟨F, F.isIsotopicUnoriented_refl, τ, ψ, σ, hτ, g⟩, AreOrientedHomeomorphic.refl _⟩
  choose C hC hC' using fun s : ManifoldSpinStructure M.orientation 3 =>
    F.existsUnique_sublink hτ g s
  choose spin hspin hspin' using fun D : {D // IsCharacteristicSet F.linkingMatrix D} =>
    F.existsUnique_spin_of_isCharacteristicSet hτ g D.2
  choose res hres using fun D : {D // IsCharacteristicSet F.linkingMatrix D} =>
    F.exists_hasRokhlinResidue D.2
  let e : ManifoldSpinStructure M.orientation 3 ≃
      {D // IsCharacteristicSet F.linkingMatrix D} :=
    { toFun := fun s => ⟨C s, (hC s).1⟩
      invFun := spin
      left_inv := fun s => (hspin' ⟨C s, (hC s).1⟩ s (hC s).2).symm
      right_inv := fun D => Subtype.ext (hC' (spin D) D.1 ⟨D.2, hspin D⟩).symm }
  have : Fintype (ManifoldSpinStructure M.orientation 3) := Fintype.ofEquiv _ e.symm
  refine ⟨univ, fun s => res (e s), mem_univ, fun s m => ⟨?_, ?_⟩, fun x => ?_⟩
  · rintro ⟨W, T, k, hT, hk, rfl⟩
    obtain ⟨k', hk', he⟩ :=
      W.exists_hasSignature_residue hT ⟨τ, ψ, σ, hτ, g, (hC s).2⟩ (hres (e s))
    rw [W.hasSignature_unique hk hk', he]
  · rintro rfl
    obtain ⟨W, -, T, hT⟩ := M.exists_spinFilling s
    obtain ⟨k, hk, he⟩ :=
      W.exists_hasSignature_residue hT ⟨τ, ψ, σ, hτ, g, (hC s).2⟩ (hres (e s))
    exact ⟨W, T, k, hT, hk, he.symm⟩
  · rw [hF.isKirbyMelvinInvariant_four_iff_sum
      (μ := fun D => if h : IsCharacteristicSet F.linkingMatrix D then res ⟨D, h⟩ else 0)
      (fun D hD => by rw [dif_pos hD]; exact hres ⟨D, hD⟩) x,
      Finset.sum_subtype (univ.filter (IsCharacteristicSet F.linkingMatrix))
        (p := IsCharacteristicSet F.linkingMatrix) (by simp)]
    refine Iff.of_eq (congrArg _ ?_)
    refine (Fintype.sum_equiv e _ _ fun s => ?_).symm
    simp only [dif_pos (e s).2]

end Canon
