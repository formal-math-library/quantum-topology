/-
Positive tetrahedra and state sums carried along homeomorphisms.
-/
import Canon.QuantumHyperbolic.StateSum
import Canon.QuantumHyperbolic.StateSum.Proofs.Transport.Holonomy
import Canon.Lemmas.SingularHomology.PairBoundary
import Canon.Lemmas.SpineCalculus.TameLinkImage

/-!
# State sums carried along a homeomorphism

An orientation-preserving homeomorphism carries positive tetrahedra to positive tetrahedra, so a
D-triangulation and its image have the same state sum.

## Main results

* `SpineCalculus.map_ofSimplex_homeomorph`: the class of a simplex along a homeomorphism.
* `SpineCalculus.isPositive_image_iff`: positivity along a homeomorphism.
* `SpineCalculus.stateSum_imageDTriangulation`: the state sum along a homeomorphism.
-/

noncomputable section

open Set AlgebraicTopology TuraevViro QuantumHyperbolic

universe u v

namespace SpineCalculus

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homeomorphism of pairs sends the class of a singular simplex to the class of its image,
whether the simplex is a relative cycle or not. -/
theorem map_ofSimplex_homeomorph (R : Type v) [CommRing R] (e : X ≃ₜ Y) {B : Set X} {B' : Set Y}
    (hB : MapsTo e B B') (hB' : MapsTo e.symm B' B) (n : ℕ)
    (s : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    (relativeHomology.map R (e : C(X, Y)) (subset_univ B) (subset_univ B') (mapsTo_univ _ _)
      hB n).hom (relativeHomology.ofSimplex R univ B (subset_univ B) n s) =
        relativeHomology.ofSimplex R univ B' (subset_univ B') n ((e : C(X, Y)).comp s) := by
  by_cases hs : IsCycle R (relativeChainComplex R univ B (subset_univ B)) n
      (((toRelativeChainComplex R univ B (subset_univ B)).f n).hom
        (singularChainComplexB.ofSimplex R n (corestrict s univ fun _ => mem_univ _)))
  · exact relativeHomology.map_ofSimplex R _ n _ _ _ hB s (fun _ => mem_univ _) hs
  · have h0 : relativeHomology.ofSimplex R univ B (subset_univ B) n s = 0 :=
      (relativeHomology.ofSimplex_of_mem R _ _ _ n s fun _ => mem_univ _).trans
        (cycleClass_of_not_isCycle R n _ hs)
    refine ((congrArg _ h0).trans (map_zero _)).trans ((relativeHomology.ofSimplex_of_mem R _ _ _ n
      _ fun _ => mem_univ _).trans (cycleClass_of_not_isCycle R n _ fun h => hs ?_)).symm
    have h' := isCycle_map R (relativeChainMap R (e.symm : C(Y, X)) (subset_univ B')
      (subset_univ B) (mapsTo_univ _ _) hB') n _ h
    refine Eq.subst (motive := fun c => IsCycle R _ n c) ?_ h'
    have key := fun x : (singularChainComplexB R (univ : Set Y)).X n =>
      congrArg (fun g => (g.f n).hom x) (toRelativeChainComplex_relativeChainMap R
        (e.symm : C(Y, X)) (subset_univ B') (subset_univ B) (mapsTo_univ _ _) hB')
    refine (key _).trans (congrArg ((toRelativeChainComplex R univ B (subset_univ B)).f n).hom ?_)
    exact (singularChainComplexB.map_ofSimplex R _ _).trans
      (congrArg _ (ContinuousMap.ext fun z => Subtype.ext (e.symm_apply_apply (s z))))

variable {L : Set X} {L' : Set Y} {x₀ : X} {x₀' : Y} {ρ : FundamentalGroup X x₀ →* PSL2}
  {ρ' : FundamentalGroup Y x₀' →* PSL2}

/-- A homeomorphism that carries `μ` to `μ'` keeps the tetrahedra that are positive. -/
theorem isPositive_image_iff [T1Space Y] (T : DTriangulation X L ρ) (f : X ≃ₜ Y) (hL : f '' L = L')
    (η : Path.Homotopic.Quotient x₀ (f.symm x₀')) (g : PSL2)
    (hρ : ∀ ℓ, ρ' (FundamentalGroup.fromPath ℓ) =
      g * ρ (FundamentalGroup.fromPath (pullbackLoop f η ℓ)) * g⁻¹)
    {μ : TopManifold.ROrientation ℤ 3 X} {μ' : TopManifold.ROrientation ℤ 3 Y}
    (hμ : IsOrientationPreserving μ μ' f) (t : T.tri.Tet) :
    IsPositive (imageDTriangulation T f hL η g hρ) μ' t ↔ IsPositive T μ t := by
  unfold IsPositive
  rw [← (homologyAlong.bijective_map ℤ f f.isOpenEmbedding
    (T.simplex t stdSimplex.barycenter) 3).injective.eq_iff (b := (μ.toFun _).val), hμ]
  refine Eq.congr (Eq.symm ?_) rfl
  exact map_ofSimplex_homeomorph ℤ f (B := {T.simplex t stdSimplex.barycenter}ᶜ)
    (B' := {f (T.simplex t stdSimplex.barycenter)}ᶜ) _
    (fun y hy h => hy (f.symm_apply_eq.1 h)) 3 _

/-- A D-triangulation and its image along a homeomorphism that carries `μ` to `μ'` have the same
state sum. -/
theorem stateSum_imageDTriangulation [T1Space Y] (T : DTriangulation X L ρ) (f : X ≃ₜ Y)
    (hL : f '' L = L')
    (η : Path.Homotopic.Quotient x₀ (f.symm x₀')) (g : PSL2)
    (hρ : ∀ ℓ, ρ' (FundamentalGroup.fromPath ℓ) =
      g * ρ (FundamentalGroup.fromPath (pullbackLoop f η ℓ)) * g⁻¹)
    {μ : TopManifold.ROrientation ℤ 3 X} {μ' : TopManifold.ROrientation ℤ 3 Y}
    (hμ : IsOrientationPreserving μ μ' f) (N : ℕ) [NeZero N] :
    stateSum (imageDTriangulation T f hL η g hρ) N μ' = stateSum T N μ := by
  have h : IsPositive (imageDTriangulation T f hL η g hρ) μ' = IsPositive T μ :=
    funext fun t => propext (isPositive_image_iff T f hL η g hρ hμ t)
  have e : ∀ t, ((imageDTriangulation T f hL η g hρ).chargedTetrahedron μ' t).index = 1 ↔
      (T.chargedTetrahedron μ t).index = 1 := fun t =>
    ((imageDTriangulation T f hL η g hρ).index_chargedTetrahedron_eq_one_iff μ' t).trans
      ((iff_of_eq (congrFun h t)).trans (T.index_chargedTetrahedron_eq_one_iff μ t).symm)
  unfold stateSum symDilog
  simp only [e]
  rfl

end SpineCalculus

end
