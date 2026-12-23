import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.AbelianFunctional
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.AbelianMember
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.CentralSupport
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.IrreducibleSupport
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.SurfaceFibre

/-!
# Every character is a shadow

On a closed connected three-manifold the irreducible, the non-central abelian and the central
characters are each shadows of non-zero functionals at a primitive root of unity of order `2 N`.

## Main results

* `Canon.Skein.characterVariety_subset_shadowSupport`
* `Canon.Skein.exists_root_characterVariety_subset_shadowSupport`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff MatrixGroups

namespace Canon.Skein

open CharacterVariety

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {x₀ : M} {A : ℂˣ} {N : ℕ}

/-- Every character is the shadow of a functional, given functionals with
abelian shadows on link complements in space. -/
theorem characterVariety_subset_shadowSupport (hN : Odd N) (h3 : 3 ≤ N)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * N))
    (hD : ∀ (P : SpatialFramedLink) (hP : IsOpen P.toLink.complement), 0 < P.numComponents →
      ∀ (x : (⟨P.toLink.complement, hP⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))))
        (t : Fin P.numComponents → ℂˣ), (∀ i, t i ≠ 1 ∧ t i ≠ -1) →
        ∃ φ : SkeinModule ((standardOrientation 3).restrict
            (⟨P.toLink.complement, hP⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))))
            ℂ A →ₗ[ℂ] ℂ,
          φ ≠ 0 ∧ HasShadow N (x₀ := x) (P.toLink.abelianCharacter t x) φ) :
    characterVariety (FundamentalGroup M x₀) ⊆ shadowSupport o A x₀ N :=
  characterVariety_subset_of_cases
    (fun _ => character_mem_shadowSupport_of_fibre o x₀
      fun S _ x _ hσ => exists_matrix_fibre_hasShadowAlong S x hN hA hσ)
    (fun h hh => add_inv_mem_shadowSupport hN h3 hA hD h hh)
    (fun h hh => mem_shadowSupport_central o hN h3 hA h hh)

/-- For odd `N ≥ 3` there is a primitive root of order `2 N` at which every character is the
shadow of a non-zero functional. -/
theorem exists_root_characterVariety_subset_shadowSupport (hN : Odd N) (h3 : 3 ≤ N) :
    ∃ A : ℂˣ, IsPrimitiveRoot (A : ℂ) (2 * N) ∧
      characterVariety (FundamentalGroup M x₀) ⊆ shadowSupport o A x₀ N :=
  have : N.AtLeastTwo := ⟨by omega⟩
  ⟨shadowRoot N, isPrimitiveRoot_shadowRoot hN, characterVariety_subset_shadowSupport hN h3
    (isPrimitiveRoot_shadowRoot hN) (exists_hasShadow_abelianCharacter hN h3)⟩

end Canon.Skein
