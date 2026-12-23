import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Carried
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DiffeomorphId
import Canon.Other.Proofs.TQFT.NonSemisimple.CobordismCategory

/-!
# Diffeomorphism of decorated cobordisms is an equivalence relation

Diffeomorphisms of decorated cobordisms are inverted and composed, and the identity is one. So
being a composite depends only on the classes up to diffeomorphism.

## Main results

* `Canon.DecoratedCobordism.IsDiffeomorphic.symm`, `IsDiffeomorphic.trans`;
* `Canon.DecoratedCobordism.IsComposite.of_isDiffeomorphic`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

namespace DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo] {S T : DecoratedSurface r}

/-- The diffeomorphisms of decorated cobordisms may be inverted. -/
theorem IsDiffeomorphic.symm {M N : DecoratedCobordism S T} (h : M.IsDiffeomorphic N) :
    N.IsDiffeomorphic M := by
  obtain ⟨hw, φ, ho, hin, hout, hG, f, hf, hfφ, hc⟩ := h
  have hback : ∀ q : N.Complement, φ.symm q.1 ∈ M.graph.imageᶜ := fun q hq ↦
    q.2 (hG.image_eq.subset ⟨_, hq, φ.apply_symm_apply q.1⟩)
  let g : C(N.Complement, M.Complement) :=
    ⟨fun q ↦ ⟨φ.symm q.1, hback q⟩,
      (φ.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hg : MapsTo g (Subtype.val ⁻¹' N.basePoints) (Subtype.val ⁻¹' M.basePoints) := by
    rintro q (⟨x, hx, e⟩ | ⟨y, hy, e⟩)
    · exact Or.inl ⟨x, hx, (φ.symm_apply_eq.2 (e.symm.trans (hin x).symm)).symm⟩
    · exact Or.inr ⟨y, hy, (φ.symm_apply_eq.2 (e.symm.trans (hout y).symm)).symm⟩
  refine ⟨hw.symm, φ.symm, ho.symm_diffeomorph, fun x ↦ φ.symm_apply_eq.2 (hin x).symm,
    fun y ↦ φ.symm_apply_eq.2 (hout y).symm, hG.symm, g, hg, fun _ ↦ rfl, ?_⟩
  have hid : f.comp g = ContinuousMap.id N.Complement :=
    ContinuousMap.ext fun q ↦ Subtype.ext ((hfφ _).trans (φ.apply_symm_apply q.1))
  rw [← hc, RelativeCohomologyOne.map_map]
  simp only [hid]
  exact RelativeCohomologyOne.map_id _

/-- The diffeomorphisms of decorated cobordisms may be composed. -/
theorem IsDiffeomorphic.trans {M N K : DecoratedCobordism S T} (h : M.IsDiffeomorphic N)
    (h' : N.IsDiffeomorphic K) : M.IsDiffeomorphic K := by
  obtain ⟨hw, φ, ho, hin, hout, hG, f, hf, hfφ, hc⟩ := h
  obtain ⟨hw', ψ, ho', hin', hout', hG', f', hf', hfψ, hc'⟩ := h'
  refine ⟨hw.trans hw', φ.trans ψ,
    ho'.comp ho (ψ.mdifferentiable (by simp)) (φ.mdifferentiable (by simp)),
    fun x ↦ (congrArg ψ (hin x)).trans (hin' x), fun y ↦ (congrArg ψ (hout y)).trans (hout' y),
    EmbeddedRibbonGraph.IsCarriedBy.trans (g := ψ) φ.contMDiff ψ.contMDiff
      (fun x ↦ (ψ.mfderivToContinuousLinearEquiv (by simp) x).injective) hG hG',
    f'.comp f, hf'.comp hf, fun p ↦ (hfψ _).trans (congrArg ψ (hfφ p)), ?_⟩
  rw [← RelativeCohomologyOne.map_map f hf f' hf', hc', hc]

variable {U : DecoratedSurface r}

/-- Being a composite depends only on the classes up to diffeomorphism. -/
theorem IsComposite.of_isDiffeomorphic {M₁ M₁' : DecoratedCobordism S T}
    {M₂ M₂' : DecoratedCobordism T U} {C C' : DecoratedCobordism S U}
    (h₁ : M₁.IsDiffeomorphic M₁') (h₂ : M₂.IsDiffeomorphic M₂') (hC : C.IsDiffeomorphic C')
    (h : IsComposite M₁ M₂ C) : IsComposite M₁' M₂' C' := by
  obtain ⟨N₁, N₂, N, k₁, k₂, k, hg⟩ := h
  exact ⟨N₁, N₂, N, h₁.symm.trans k₁, h₂.symm.trans k₂, hC.symm.trans k, hg⟩

end DecoratedCobordism

end Canon

end
