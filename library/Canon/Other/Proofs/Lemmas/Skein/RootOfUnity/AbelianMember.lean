import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.AbelianSupport
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.CharacterCases
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.Fillings
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.Root
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.SurgeryCoresExist

/-!
# Non-central abelian characters are shadows

A non-central abelian character of a closed three-manifold gives the link of suitable surgery
cores meridian values other than `1` and `-1`; a functional with that abelian shadow on the
complement of the link passes to the manifold and through all the fillings.

## Main results

* `Canon.Skein.add_inv_mem_shadowSupport`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {x₀ : M} {A : ℂˣ} {N : ℕ}

/-- The function `h + h⁻¹` of a homomorphism to `ℂˣ` with a value other than `1` and `-1` is the
shadow of a functional, given functionals with abelian shadows on link complements in space. -/
theorem add_inv_mem_shadowSupport (hN : Odd N) (h3 : 3 ≤ N)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * N))
    (hD : ∀ (P : SpatialFramedLink) (hP : IsOpen P.toLink.complement), 0 < P.numComponents →
      ∀ (x : (⟨P.toLink.complement, hP⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))))
        (t : Fin P.numComponents → ℂˣ), (∀ i, t i ≠ 1 ∧ t i ≠ -1) →
        ∃ φ : SkeinModule ((standardOrientation 3).restrict
            (⟨P.toLink.complement, hP⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))))
            ℂ A →ₗ[ℂ] ℂ,
          φ ≠ 0 ∧ HasShadow N (x₀ := x) (P.toLink.abelianCharacter t x) φ)
    (h : FundamentalGroup M x₀ →* ℂˣ) (hh : ∃ g, h g ≠ 1 ∧ h g ≠ -1) :
    (fun g => (h g : ℂ) + (h g : ℂ)⁻¹) ∈ shadowSupport o A x₀ N := by
  have : LocallyPathConnectedSpace M := locallyPathConnectedSpace_of_modelWithCorners (𝓡 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  obtain ⟨g₀, hg₀⟩ := hh
  obtain ⟨S, hS⟩ := exists_surgeryCores_noncentral o h ⟨g₀, not_or.2 hg₀⟩
  have hpos : 0 < S.coreLink.numComponents := Nat.pos_of_ne_zero fun h0 =>
    hg₀.1 (by rw [S.eq_one_of_isEmpty h h0]; rfl)
  have hne : S.coreLink.complement.Nonempty := S.coreLink.isPathConnected_complement.nonempty
  obtain ⟨v, hv⟩ := hne
  let x : S.linkOpens := ⟨v, hv⟩
  obtain ⟨φ, hφ0, hφ⟩ := S.exists_hasShadowAlong_abelian h hS x
    (hD S.framedCoreLink S.linkOpens.2 hpos x)
  refine mem_shadowSupport_of_fillings finrank_euclideanSpace_fin
    (fun i => (S.isLocalDiffeomorph_τ i).contMDiff) S.injective_τ S.isOrientationPreserving_τ
    S.disjoint_τ S.notMem_P hN h3 hA (CharacterVariety.add_inv_mem_characterVariety h)
    (fun i g hg h4 => ?_) rfl hφ0 hφ
  have h' : (h g : ℂ) * (h g : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (h g).ne_zero
  have : ((h g : ℂ) - (h g : ℂ)⁻¹) ^ 2 = 0 := by linear_combination h4 - 4 * h'
  have heq : (h g : ℂ) = (h g : ℂ)⁻¹ := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  refine hS i 0 g hg ?_
  have hsq : (h g : ℂ) ^ 2 = 1 := by rw [sq]; nth_rw 2 [heq]; exact h'
  rcases sq_eq_one_iff.1 hsq with e | e
  exacts [.inl (Units.ext e), .inr (Units.ext e)]

end Canon.Skein
