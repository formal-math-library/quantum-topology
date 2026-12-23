import Canon.Other.Proofs.Lemmas.Skein.Coefficients.GenericParameter
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Detection

/-!
# Separation of generic skeins of the standard surface

A non-zero generic skein of the standard surface has, seen through some twisted collar of the
standard handlebody, a non-zero bracket pairing with some outer link, as soon as the skein algebra
is free and skeins of the handlebody with vanishing pairings have vanishing traces at `A = -1`.
-/

noncomputable section

open scoped Manifold ContDiff LaurentPolynomial MatrixGroups

namespace Canon.StandardSurface

open HandlebodyProfile Skein.SpaceBracket SkeinAlgebra

variable {g : ℕ}

/-- A non-zero generic skein of the standard surface pairs non-trivially with some outer link
through some collar of the standard handlebody, given the freeness of the algebra and the
vanishing of traces of handlebody skeins with vanishing pairings. -/
theorem exists_spaceBracket_ne_zero
    [Module.Free ℂ[T;T⁻¹] (SkeinAlgebra (StandardCollar.orientation g) ℂ[T;T⁻¹] genericParameter)]
    (hvanish : ∀ w : SkeinModule (standardHandlebodyOrientation [g]) ℂ[T;T⁻¹] genericParameter,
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
    {z : SkeinAlgebra (StandardCollar.orientation g) ℂ[T;T⁻¹] genericParameter} (hz : z ≠ 0) :
    ∃ (φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g)
      (hφ : IsOrientationPreserving (StandardCollar.orientation g) (StandardCollar.orientation g)
        φ) (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
      (hK : Disjoint K.image
        (Set.range (Subtype.val : standardHandlebodyUnion [g] → EuclideanSpace ℝ (Fin 3)))),
      spaceBracket _ (SkeinModule.unionMap _ _
        (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion [g]))
        Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation [g]) K hK
        (SkeinModule.map _ _
          ((StandardCollar.isBoundaryCollar g).contMDiff_upperEmbedding φ.contMDiff)
          ((StandardCollar.isBoundaryCollar g).injective_upperEmbedding φ.injective)
          ((StandardCollar.isBoundaryCollar g).isOrientationPreserving_upperEmbedding φ.contMDiff
            hφ) z)) ≠ 0 := by
  obtain ⟨j, u, rfl, hu⟩ := exists_eq_pow_smul_specialize_ne_zero (-1 : ℂˣ) hz
  obtain ⟨φ, hφ, y, rep, hne⟩ := exists_traceForm_map_ne_zero hu
  by_contra! h
  refine hne ?_
  have h0 := hvanish (SkeinModule.map _ _
    ((StandardCollar.isBoundaryCollar g).contMDiff_upperEmbedding φ.contMDiff)
    ((StandardCollar.isBoundaryCollar g).injective_upperEmbedding φ.injective)
    ((StandardCollar.isBoundaryCollar g).isOrientationPreserving_upperEmbedding φ.contMDiff hφ) u)
    (fun K hK => ?_) y rep
  · exact Eq.trans (congrArg (Skein.traceForm rep (standardHandlebodyOrientation [g]))
      (SkeinModule.coeffMap_map (o := Skein.thickeningOrientation (StandardCollar.orientation g))
        _ _ _ _ _ u).symm) h0
  · have hK' := h φ hφ K hK
    have hlin := ((spaceBracket genericParameter).comp ((SkeinModule.unionMap _ _
      (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion [g]))
      Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation [g]) K hK).comp
      (SkeinModule.map _ _
        ((StandardCollar.isBoundaryCollar g).contMDiff_upperEmbedding φ.contMDiff)
        ((StandardCollar.isBoundaryCollar g).injective_upperEmbedding φ.injective)
        ((StandardCollar.isBoundaryCollar g).isOrientationPreserving_upperEmbedding φ.contMDiff
          hφ)))).map_smul ((LaurentPolynomial.T 1 - LaurentPolynomial.C ((-1 : ℂˣ) : ℂ)) ^ j) u
    refine (mul_eq_zero.1 (hlin.symm.trans hK')).resolve_left (pow_ne_zero j fun hd => ?_)
    have := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) (1 : ℂˣ)) hd
    norm_num at this

end Canon.StandardSurface

end
