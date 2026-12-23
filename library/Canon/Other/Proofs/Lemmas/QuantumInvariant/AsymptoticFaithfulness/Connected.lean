import Canon.Other.Proofs.Lemmas.Skein.ModelReduction
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ComponentPairing
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Classification
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Separation

/-!
# Generic skeins of connected closed surfaces are separated by pairings

A connected closed oriented surface is diffeomorphic to a standard surface, whose non-zero generic
skeins are separated by pairings in space, given freeness and the vanishing of traces of
handlebody skeins with vanishing pairings.
-/

noncomputable section

open scoped Manifold ContDiff LaurentPolynomial MatrixGroups

namespace Canon

open BHMVPlanar Skein.SpaceBracket SkeinAlgebra

/-- The pairing through a collar composed with a diffeomorphism of surfaces is the pairing of the
skein moved by it. -/
theorem IsBoundaryCollar.pairing_comp_diffeomorph {F G P : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) G] [IsManifold (𝓡 2) ∞ G] [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) P] [IsManifold (𝓡 2) ∞ P]
    {oF : ManifoldOrientation (𝓡 2) F} {oG : ManifoldOrientation (𝓡 2) G}
    {oP : ManifoldOrientation (𝓡 2) P} {genera : List ℕ} {R : Type*} [CommRing R] {A : Rˣ}
    {c : P × openUnitInterval → standardHandlebodyUnion genera}
    (hc : IsBoundaryCollar (Skein.thickeningOrientation oP)
      (standardHandlebodyOrientation genera) c)
    (e : F ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ G) (he : IsOrientationPreserving oF oG e)
    (φ : G ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ P) (hφ : IsOrientationPreserving oG oP φ)
    (hψ : IsOrientationPreserving oF oP (e.trans φ))
    (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hK : Disjoint K.image
      (Set.range (Subtype.val : standardHandlebodyUnion genera → EuclideanSpace ℝ (Fin 3))))
    (x : SkeinAlgebra oF R A) :
    IsBoundaryCollar.pairing (hc.comp_diffeomorph (e.trans φ) hψ) K hK x =
      spaceBracket A (SkeinModule.unionMap R A
        (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion genera))
        Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation genera) K hK
        (SkeinModule.map R A (hc.contMDiff_upperEmbedding φ.contMDiff)
          (hc.injective_upperEmbedding φ.injective)
          (hc.isOrientationPreserving_upperEmbedding φ.contMDiff hφ)
          (SkeinAlgebra.inducedMap R A e.contMDiff e.injective he x))) := by
  refine LinearMap.congr_fun (g := ((spaceBracket A).comp ((SkeinModule.unionMap R A
    (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion genera))
    Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation genera) K hK).comp
    ((SkeinModule.map R A (hc.contMDiff_upperEmbedding φ.contMDiff)
      (hc.injective_upperEmbedding φ.injective)
      (hc.isOrientationPreserving_upperEmbedding φ.contMDiff hφ)).comp
      (SkeinAlgebra.inducedMap R A e.contMDiff e.injective he).toLinearMap))))
    (SkeinModule.hom_ext fun L => ?_) x
  refine (pairing_mk (hc.comp_diffeomorph (e.trans φ) hψ) K hK L).trans (Eq.symm ?_)
  show spaceBracket A (SkeinModule.unionMap R A
    (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion genera))
    Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation genera) K hK
    (SkeinModule.map R A (hc.contMDiff_upperEmbedding φ.contMDiff)
      (hc.injective_upperEmbedding φ.injective)
      (hc.isOrientationPreserving_upperEmbedding φ.contMDiff hφ)
    (SkeinAlgebra.inducedMap R A e.contMDiff e.injective he (SkeinAlgebra.mk oF R A L)))) = _
  rw [SkeinAlgebra.inducedMap_mk]
  refine (congrArg (fun y => spaceBracket A (SkeinModule.unionMap R A
    (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion genera))
    Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation genera) K hK y))
    (SkeinModule.map_mk (o := Skein.thickeningOrientation oG) ..)).trans ?_
  refine congrArg (spaceBracket A) ((unionMap_eq_joinClass A _ K hK).trans ?_)
  refine congrArg (fun M => Skein.joinClass R A M K) ?_
  rw [inSpace, inSpace, FramedLink.map_map_comp, FramedLink.map_map_comp, FramedLink.map_map_comp]
  refine FramedLink.map_congr _ (funext fun p => ?_)
  simp only [Function.comp_apply, upperEmbedding, Diffeomorph.coe_trans]
  rfl

namespace QuantumRep

/-- A non-zero generic skein of a connected closed oriented surface pairs non-trivially with an
outer link through some collar in a standard handlebody, given freeness and the vanishing of
traces of handlebody skeins with vanishing pairings. -/
theorem exists_pairing_ne_zero_of_connected (S : ClosedOrientedManifold 2)
    [ConnectedSpace S.carrier]
    (hfree : ∀ g, Module.Free ℂ[T;T⁻¹]
      (SkeinAlgebra (StandardCollar.orientation g) ℂ[T;T⁻¹] genericParameter))
    (hvanish : ∀ (g : ℕ)
      (w : SkeinModule (standardHandlebodyOrientation [g]) ℂ[T;T⁻¹] genericParameter),
      (∀ (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
        (hK : Disjoint K.image
          (Set.range (Subtype.val : standardHandlebodyUnion [g] → EuclideanSpace ℝ (Fin 3)))),
        spaceBracket _ (SkeinModule.unionMap _ _
          (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion [g]))
          Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation [g])
          K hK w) = 0) →
      ∀ (y : standardHandlebodyUnion [g])
        (rep : FundamentalGroup (standardHandlebodyUnion [g]) y →* SL(2, ℂ)),
        Skein.traceForm rep (standardHandlebodyOrientation [g])
          (SkeinModule.coeffMap (LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1 : ℂˣ))
            (map_eval₂_genericParameter _ (-1 : ℂˣ)) w) = 0)
    {x : SkeinAlgebra S.orientation ℂ[T;T⁻¹] genericParameter} (hx : x ≠ 0) :
    ∃ (g : ℕ) (c : S.carrier × openUnitInterval → standardHandlebodyUnion [g])
      (hc : IsBoundaryCollar (Skein.thickeningOrientation S.orientation)
        (standardHandlebodyOrientation [g]) c)
      (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
      (hK : Disjoint K.image
        (Set.range (Subtype.val : standardHandlebodyUnion [g] → EuclideanSpace ℝ (Fin 3)))),
      IsBoundaryCollar.pairing hc K hK x ≠ 0 := by
  obtain ⟨g, e, he⟩ := StandardSurface.exists_diffeomorph_standardSurface S
  have := hfree g
  let e' : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ HandlebodyProfile.Surface g := e
  have he' : IsOrientationPreserving S.orientation (StandardCollar.orientation g) e' := he
  obtain ⟨φ, hφ, K, hK, hne⟩ := StandardSurface.exists_spaceBracket_ne_zero (hvanish g)
    (z := SkeinAlgebra.inducedMap ℂ[T;T⁻¹] genericParameter e'.contMDiff e'.injective he' x)
    fun h => hx (by
      rw [← map_map_of_leftInverse ℂ[T;T⁻¹] genericParameter e'.contMDiff e'.injective he'
        e'.symm.contMDiff e'.symm.injective he'.symm_diffeomorph e'.symm_apply_apply x, h,
        map_zero])
  have hψ : IsOrientationPreserving S.orientation (StandardCollar.orientation g) (e'.trans φ) :=
    hφ.comp he' (φ.mdifferentiable (by simp)) (e'.mdifferentiable (by simp))
  exact ⟨g, _, (StandardCollar.isBoundaryCollar g).comp_diffeomorph (e'.trans φ) hψ, K, hK,
    fun h => hne ((IsBoundaryCollar.pairing_comp_diffeomorph (StandardCollar.isBoundaryCollar g) e'
      he' φ hφ hψ K hK x).symm.trans h)⟩

end QuantumRep

end Canon

end
