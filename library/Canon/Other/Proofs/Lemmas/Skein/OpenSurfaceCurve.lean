import Canon.Other.Proofs.Skein.CurveLift
import Canon.Other.Proofs.Skein.SkeinAlgebra.Map

/-!
# Curves of an open piece of a surface

A curve of an open piece of a surface is a curve of the surface, a curve of the surface inside the
piece is a curve of the piece, and the inclusion carries flat lifts to flat lifts.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.SimpleClosedCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {R : Type*} [CommRing R] {A : Rˣ} (U : TopologicalSpace.Opens M)

include o in
/-- A curve of an open piece of a surface as a curve of the surface. -/
lemma exists_curve_val (γ : SimpleClosedCurve I U) :
    ∃ γ' : SimpleClosedCurve I M, ∀ t, γ' t = (γ t : M) :=
  ⟨{ toFun := Subtype.val ∘ γ.toFun
     contMDiff_toFun := contMDiff_subtype_val.comp γ.contMDiff_toFun
     periodic := fun t => congrArg Subtype.val (γ.periodic t)
     injective_mod := fun s t h => γ.injective_mod s t (Subtype.ext h)
     immersion := fun t h => γ.immersion t <|
      (o.isOrientationPreserving_restrict U (γ t)).bijective.injective <| by
        rw [mfderiv_comp t ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
          (γ.contMDiff_toFun.mdifferentiableAt (by simp))] at h
        exact h.trans (map_zero _).symm }, fun _ => rfl⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A curve avoiding the complement of an open piece is a curve of the piece. -/
lemma exists_curve_restrict (γ : SimpleClosedCurve I M) (h : ∀ t, γ t ∈ U) :
    ∃ γ' : SimpleClosedCurve I U, ∀ t, (γ' t : M) = γ t := by
  have hd : ContMDiff 𝓘(ℝ) I ∞ fun u => (⟨γ u, h u⟩ : U) :=
    (ContMDiff.subtypeVal_comp_iff U _).1 γ.contMDiff_toFun
  refine ⟨{
    toFun := fun t => ⟨γ t, h t⟩
    contMDiff_toFun := hd
    periodic := fun t => Subtype.ext (γ.periodic t)
    injective_mod := fun s t hst => γ.injective_mod s t (congrArg Subtype.val hst)
    immersion := fun t h0 => γ.immersion t ?_ }, fun _ => rfl⟩
  change mfderiv 𝓘(ℝ, ℝ) I (Subtype.val ∘ fun u => (⟨γ u, h u⟩ : U)) t (1 : ℝ) = 0
  rw [mfderiv_comp t ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    (hd.mdifferentiableAt (by simp))]
  exact (congrArg (fun v => mfderiv I I (Subtype.val : U → M) ⟨γ t, h t⟩ v) h0).trans
    (ContinuousLinearMap.map_zero _)

/-- The inclusion of an open piece carries flat lifts to flat lifts. -/
lemma map_val_flatLift (γ : SimpleClosedCurve I U) (γ' : SimpleClosedCurve I M)
    (h : ∀ t, γ' t = (γ t : M)) :
    SkeinAlgebra.inducedMap R A (o := o.restrict U) contMDiff_subtype_val Subtype.val_injective
        (o.isOrientationPreserving_restrict U)
        (SkeinAlgebra.mk (o.restrict U) R A γ.flatLift) =
      SkeinAlgebra.mk o R A γ'.flatLift := by
  rw [SkeinAlgebra.inducedMap_mk]
  refine SkeinAlgebra.mk_eq_of_isIsotopic _ R A
    (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => funext fun t => ?_)
  have h₁ : MDifferentiableAt I I (Subtype.val : U → M) (γ t) :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have h₂ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (id : openUnitInterval → openUnitInterval) middleHeight :=
    mdifferentiableAt_id
  show γ'.flatBand t = tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ))
      (Prod.map Subtype.val id : U × openUnitInterval → M × openUnitInterval) (γ.flatBand t)
  simp only [tangentMap, SimpleClosedCurve.flatBand, equivTangentBundleProd]
  refine Bundle.TotalSpace.ext (Prod.ext (h t) rfl) (heq_of_eq ?_)
  rw [mfderiv_prodMap h₁ h₂, mfderiv_id]
  show ((0 : E), (1 : ℝ)) = (mfderiv I I (Subtype.val : U → M) (γ t) 0, (1 : ℝ))
  exact Prod.ext (map_zero _).symm rfl

end Canon.SimpleClosedCurve

end
