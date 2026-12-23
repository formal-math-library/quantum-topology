import Canon.Other.Proofs.Lemmas.Knot.TorusClass
import Canon.Other.Proofs.Lemmas.Skein.ClosedSurfaceBase.TraceIso
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.Detection
import Canon.Other.Proofs.Lemmas.TQFT.Collar.Kernel
import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.Gates
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.LoopDetection

/-!
# Detection of classical skeins of the standard surface in the standard handlebody

A skein of the standard surface at `A = -1` is non-zero only if, after a sequence of twists, its
image in the handlebody has a non-zero trace for some representation: a product of traces that
vanishes on the twisted handlebody representations vanishes at every representation.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff MatrixGroups Topology
open Canon.CharacterVariety Canon.CharacterVariety.HandlebodyDensity Canon.SurfaceWord

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g : ℕ}

/-- The trace of a skein of the standard surface, as a function on the representations of the
standard surface group. -/
theorem exists_evalRepresentation_eq_traceHom
    (u : SkeinAlgebra (StandardCollar.orientation g) ℂ (-1)) :
    ∃ f : SurfaceRing g, ∀ ρ : FundamentalGroup (Surface g) (base g) →* SL(2, ℂ),
      evalRepresentation (ρ.comp (presentation g)) f =
        Skein.traceHom ρ (StandardCollar.orientation g) u := by
  induction u using SkeinAlgebra.induction_on with
  | h0 => exact ⟨0, fun ρ => by simp⟩
  | hadd a b ha hb =>
    obtain ⟨fa, ha⟩ := ha
    obtain ⟨fb, hb⟩ := hb
    exact ⟨fa + fb, fun ρ => by simp [ha, hb]⟩
  | hmk c L =>
    have hg : ∀ i, ∃ γ : FundamentalGroup (Surface g) (base g),
        LoopRepresents (fun t => (L.curve i t).1) γ := fun i =>
      Skein.exists_loopRepresents
        ((Skein.thickeningProjection (Surface g)).comp (Skein.curveMap L i))
        ((Skein.isCircuit_curveMap L i).periodic.comp Prod.fst) (base g)
    choose γ hγ using hg
    choose w hw using fun i => presentation_surjective (γ i)
    refine ⟨c • ∏ i, -(universalMatrix _ (w i) 0 0 + universalMatrix _ (w i) 1 1), fun ρ => ?_⟩
    rw [map_smul, map_smul, Skein.traceHom_mk ρ _ L γ hγ, map_prod]
    refine congrArg (c • ·) (Finset.prod_congr rfl fun i _ => ?_)
    rw [map_neg, map_add, evalRepresentation_universalMatrix, evalRepresentation_universalMatrix,
      Skein.slTrace, Matrix.trace_fin_two, MonoidHom.comp_apply, hw]

/-- A non-zero skein at `A = -1` of the standard surface has, after a diffeomorphism, an image in
the standard handlebody with a non-zero trace for some representation. -/
theorem exists_traceForm_map_ne_zero {u : SkeinAlgebra (StandardCollar.orientation g) ℂ (-1)}
    (hu : u ≠ 0) :
    ∃ (φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g)
      (hφ : IsOrientationPreserving (StandardCollar.orientation g) (StandardCollar.orientation g)
        φ) (y : standardHandlebodyUnion [g])
      (rep : FundamentalGroup (standardHandlebodyUnion [g]) y →* SL(2, ℂ)),
      Skein.traceForm rep (standardHandlebodyOrientation [g])
        (SkeinModule.map ℂ (-1)
          ((StandardCollar.isBoundaryCollar g).contMDiff_upperEmbedding φ.contMDiff)
          ((StandardCollar.isBoundaryCollar g).injective_upperEmbedding φ.injective)
          ((StandardCollar.isBoundaryCollar g).isOrientationPreserving_upperEmbedding
              φ.contMDiff hφ)
          u) ≠ 0 := by
  by_contra! hall
  obtain ⟨f, hf⟩ := exists_evalRepresentation_eq_traceHom u
  suffices h0 : ∀ ρ : FundamentalGroup (Surface g) (base g) →* SL(2, ℂ),
      Skein.traceHom ρ (StandardCollar.orientation g) u = 0 by
    have hred : IsReduced (characterRing (FundamentalGroup (Surface g) (base g))) :=
      Relator.isReduced_characterRing_of_surfaceGroup
        (SurfaceCells.isFreeGroup_or_surfaceGroup (𝓡 2) finrank_euclideanSpace_fin (base g))
    obtain ⟨ρ, hρ⟩ := SkeinAlgebra.exists_traceHom_ne_zero
      finrank_euclideanSpace_fin (StandardCollar.orientation g) (base g) hu
    exact hρ (h0 ρ)
  intro ρ
  rw [← hf]
  refine eval_eq_zero_of_forall_twisted_handlebody f (fun X L hL ρ₁ hρ₁ => ?_) _
  obtain ⟨φ, hb, hφ, hx, hs⟩ :=
    exists_isOrientationPreserving_seq (StandardCollar.orientation g) hL
  obtain ⟨τ, hτ⟩ := exists_planeHom (g := g) X
  let T : FundamentalGroup (Surface g) (base g) →* SL(2, ℂ) :=
    τ.comp (FundamentalGroup.mapOfEq (planeMap g) rfl)
  let ρ' := T.comp (loopAction φ hb)
  have hρ' : ρ'.comp (presentation g) = ρ₁ := PresentedGroup.ext fun x => by
    rw [hρ₁]
    exact map_loopAction_presentation_of T hτ hL hx hs x
  rw [← hρ', hf]
  let hc := StandardCollar.isBoundaryCollar g
  let e₀ : C(Surface g × openUnitInterval, standardHandlebodyUnion [g]) :=
    ⟨IsBoundaryCollar.upperEmbedding (StandardCollar.collar g) φ,
      (hc.contMDiff_upperEmbedding φ.contMDiff).continuous⟩
  let F : C(Surface g × openUnitInterval, PuncturedPlane g) :=
    ((planeMap g).comp ⟨φ, φ.continuous⟩).comp (Skein.thickeningProjection (Surface g))
  have hhom : F.Homotopic ((handlebodyPlane g).comp e₀) := by
    refine ((planeMap_homotopic_collar (g := g) middleHeight).comp
      (ContinuousMap.Homotopic.refl
        ((⟨φ, φ.continuous⟩ : C(Surface g, Surface g)).comp
          (Skein.thickeningProjection (Surface g))))).trans ?_
    refine ⟨⟨⟨fun z => handlebodyPlane g (StandardCollar.collar g (φ z.2.1,
      ⟨(1 - (z.1 : ℝ)) * (middleHeight : ℝ) + z.1 * (Skein.raise z.2).2,
        convex_Ioo (0 : ℝ) 1 middleHeight.2 (Skein.raise z.2).2.2
          (by linarith [z.1.2.2]) z.1.2.1 (by ring)⟩)),
        (handlebodyPlane g).continuous.comp ((StandardCollar.contMDiff_collar g).continuous.comp
          ((φ.continuous.comp (by fun_prop)).prodMk (Continuous.subtype_mk (by
            have := (Skein.contMDiff_raise (I := 𝓡 2) (F := Surface g)).continuous
            fun_prop) _)))⟩, fun p => ?_, fun p => ?_⟩⟩
    · exact congrArg (fun t => handlebodyPlane g (StandardCollar.collar g (φ p.1, t)))
        (Subtype.ext (by simp))
    · exact congrArg (fun t => handlebodyPlane g (StandardCollar.collar g (φ p.1, t)))
        (Subtype.ext (by simp [Skein.raise]))
  obtain ⟨p, hp⟩ := exists_mulEquiv_of_homotopic hhom (x := (base g, middleHeight))
    (y := planeMap g (base g)) (congrArg (planeMap g) hb) rfl
  let rep := (τ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm.toMonoidHom).comp
    (FundamentalGroup.mapOfEq (handlebodyPlane g)
      (x := e₀ (base g, middleHeight)) rfl)
  refine Eq.trans (?_ : _ = Skein.traceForm rep _ _) (hall φ hφ _ rep)
  refine Eq.trans ?_ (Skein.traceForm_map rep (hc.contMDiff_upperEmbedding φ.contMDiff)
    (hc.injective_upperEmbedding φ.injective)
    (hc.isOrientationPreserving_upperEmbedding φ.contMDiff hφ) rfl u).symm
  show Skein.traceForm (Skein.thickenedRepresentation ρ') _ u = _
  congr 2
  ext1 γ
  show T (loopAction φ hb (FundamentalGroup.mapOfEq (Skein.thickeningProjection (Surface g))
      Skein.thickeningProjection_base γ)) =
    τ ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm
      (FundamentalGroup.mapOfEq (handlebodyPlane g) rfl (FundamentalGroup.mapOfEq e₀ rfl γ)))
  rw [mapOfEq_comp (handlebodyPlane g) e₀ rfl rfl rfl, ← hp γ, MulEquiv.symm_apply_apply]
  refine congrArg τ ?_
  rw [loopAction, mapOfEq_comp (⟨φ, φ.continuous⟩ : C(Surface g, Surface g))
      (Skein.thickeningProjection (Surface g)) Skein.thickeningProjection_base hb hb,
    mapOfEq_comp (planeMap g) _ hb rfl (congrArg (planeMap g) hb)]
  rfl

end Canon.StandardSurface

end
