/-
The central Chebyshev–Frobenius embedding of the skein algebra at `1`: proof.
-/
import Canon.Skein.QuantumFrobenius.Statements
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Surface.TorusType
import Canon.Skein.QuantumFrobenius.Proofs.CharacterIso
import Canon.Skein.QuantumFrobenius.Proofs.Embedding

/-!
# The central Chebyshev–Frobenius embedding: proof

The Chebyshev–Frobenius homomorphism of level `ℓ` starts at the parameter `ζ ^ (ℓ ^ 2) = 1`; its
image is central as `ζ ^ (2 ℓ) = 1`, and it is injective by leading terms.
-/

open scoped Manifold ContDiff
open Polynomial

attribute [local instance 10] ContMDiffMul.toIsManifold

universe u

namespace Skein

/-- **The Chebyshev–Frobenius embedding of Bonahon and Wong at an odd root of unity**; proved.

Route: the source quotes the theorem.  All but naturality is proved for links given by curves with
vector fields in `S × (0, 1)` and carried to bands in `S × ℝ` by
`Skein.OtherBridge.skeinAlgebraEquiv`.  The isomorphism with the characters follows Theorem 4.9
there, without its Poisson brackets (Turaev, Proposition 3.22, Lemma 3.23): Bullock, Frohman and
Kania-Bartoszyńska, and Przytycki and Sikora at `-1` is
`Canon.SkeinAlgebra.exists_algEquiv_characterRing`, with the reducedness of
`Canon.CharacterVariety.Relator.isReduced_characterRing_of_surfaceGroup`, and the signs of a spin
structure (Barrett) lead from `-1` to `1`, `Canon.SkeinAlgebra.exists_algEquiv_isSpinTraceHom`.
Theorem 4.10 (Bonahon and Wong) is proved in the skein-theoretic form of Lê, not by their quantum
trace: threading `T_ℓ` respects the skein relations, `Canon.SkeinModule.threaded_kauffmanTriple`;
the image is central by `Canon.IsChebyshevThreading.adjoin_range_union_le_center`; injectivity is by
leading terms on the multicurves of a band graph,
`Canon.IsFiniteTypeSurface.injective_of_isChebyshevThreading`.  The homomorphism is natural as
threading commutes with embeddings, `Skein.SkeinAlgebra.mapAlgHom_chebyshevFrobenius`, and simple
closed curves generate the algebra, `Skein.SkeinAlgebra.algHom_ext_of_curveClass`. -/
theorem SkeinAlgebra.exists_natural_central_chebyshevEmbedding_proved
    {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    (o : Manifold.Orientation (𝓡 2) S) {g p : ℕ} (hS : Surface.IsOfType S g 0 p) (x₀ : S)
    {ℓ : ℕ} (hℓ : Odd ℓ) (h1 : 1 < ℓ) (ζ : ℂˣ) (hζ : orderOf ζ = ℓ) :
    (∀ a b : SkeinModule (thickenedOrientation o) ℂ 1, a * b = b * a) ∧
    ∃ Fr : SkeinModule (thickenedOrientation o) ℂ 1 →ₐ[ℂ]
        SkeinModule (thickenedOrientation o) ℂ ζ,
      Function.Injective Fr ∧
      (∀ (k : ℕ) (K : Knot.Link (𝓡 2) S k),
        Fr (curveClass o ℂ 1 K.carrier) =
          (List.ofFn fun i : Fin k =>
            aeval (curveClass o ℂ ζ (Set.range (K i))) (Chebyshev.C ℂ ℓ)).prod) ∧
      Fr.range ≤ Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ ζ) ∧
      (∀ (S' : Type u) [TopologicalSpace S'] [T2Space S'] [ConnectedSpace S']
        [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S']
        (o' : Manifold.Orientation (𝓡 2) S') (g' p' : ℕ), Surface.IsOfType S' g' 0 p' →
        ∀ j : S → S', ContMDiff (𝓡 2) (𝓡 2) ∞ j → Function.Injective j → o.Preserves o' j →
        ∀ Fr' : SkeinModule (thickenedOrientation o') ℂ 1 →ₐ[ℂ]
            SkeinModule (thickenedOrientation o') ℂ ζ,
          (∀ (k : ℕ) (K : Knot.Link (𝓡 2) S' k),
            Fr' (curveClass o' ℂ 1 K.carrier) =
              (List.ofFn fun i : Fin k =>
                aeval (curveClass o' ℂ ζ (Set.range (K i))) (Chebyshev.C ℂ ℓ)).prod) →
          ∀ x, SkeinModule.map (thickenedOrientation o) (thickenedOrientation o') ℂ ζ
              (Prod.map j id) (Fr x) =
            Fr' (SkeinModule.map (thickenedOrientation o) (thickenedOrientation o') ℂ 1
              (Prod.map j id) x)) ∧
      ∀ (v₀ : Manifold.PuncturedTangentBundle (𝓡 2) S)
        (ξ : Surface.SpinStructureB (𝓡 2) S v₀),
        ∃ ψ : SkeinModule (thickenedOrientation o) ℂ 1 ≃ₐ[ℂ]
            CharacterVariety.characterCoordinateRing (FundamentalGroup S x₀),
          (∀ c : C(Circle, S), Function.Injective c →
            ∀ (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun t : ℝ => c (Circle.exp t)))
              (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t : ℝ => c (Circle.exp t)) t ≠ 0)
              (γ : FundamentalGroup S x₀)
              (h : FundamentalGroup (Manifold.PuncturedTangentBundle (𝓡 2) S) v₀),
              FundamentalGroup.RepresentsLoop γ c →
              FundamentalGroup.RepresentsLoop h
                (Manifold.PuncturedTangentBundle.tangentLift c hc hreg) →
              (ψ (curveClass o ℂ 1 (Set.range c)) :
                  CharacterVariety.characterSet (FundamentalGroup S x₀) → ℂ) =
                ((ξ.toMonoidHom h : ℤˣ) : ℤ) • CharacterVariety.traceFunction γ) ∧
          Function.Injective (Fr.comp ψ.symm.toAlgHom) ∧
          (Fr.comp ψ.symm.toAlgHom).range ≤
            Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ ζ) := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have := hS.secondCountableTopology
  -- a punctured closed surface is a surface of finite type
  have hF : Canon.IsFiniteTypeSurface (𝓡 2) S := by
    obtain ⟨D, P, -, -, -, -, ⟨e⟩⟩ := id hS
    exact ⟨hE, Surface.standard g, inferInstance, inferInstance,
      isCompact_iff_compactSpace.1 (Surface.isCompact_standard g), inferInstance,
      (Surface.isOfType_of_homeomorph_standard (Homeomorph.refl _)).connectedSpace,
      Canon.isOrientableManifold_of_manifoldOrientation (Surface.standardOrientation g).toOther, P,
      ⟨e.trans (Homeomorph.setCongr (by simp))⟩⟩
  obtain ⟨Fr, hFr, hinj, hcen⟩ :=
    SkeinAlgebra.exists_injective_central_chebyshevFrobenius hF o hℓ hζ
  refine ⟨fun a b => ?_, Fr, hinj, fun k K => hFr.map_curveClass_multicurve K, hcen, ?_,
    fun v₀ ξ => ?_⟩
  · let e := OtherBridge.skeinAlgebraEquiv ℂ 1 o hE
    refine e.symm.injective ((map_mul e.symm a b).trans (Eq.trans ?_ (map_mul e.symm b a).symm))
    exact Canon.SkeinAlgebra.mul_comm_of_eq_one_or_neg_one hE (.inl rfl) _ _
  · intro S' _ _ _ _ _ o' g' p' hS' j hj hjinj ho Fr' hFr' x
    have := hS'.secondCountableTopology
    exact SkeinAlgebra.map_prodMap_id_of_multicurve hE hj hjinj ho hℓ hζ hFr hFr' x
  · obtain ⟨ψ, hψ⟩ := SkeinAlgebra.exists_algEquiv_of_spinStructure o hF x₀ ξ
    refine ⟨ψ, hψ, hinj.comp ψ.symm.injective, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hcen ⟨_, rfl⟩

end Skein
