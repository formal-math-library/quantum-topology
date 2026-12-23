import Canon.Other.Proofs.Lemmas.Manifold.Casson.Reversal
import Canon.Other.Proofs.Lemmas.Manifold.ClosedBordism
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Splice
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.SpliceEvaluation

/-!
# The exterior of a tube in a closed manifold as a filling of the torus

A closed manifold with a tube gives, through the bordism on it, a filling of the torus. For two
spliced manifolds the fillings glue to the spliced manifold, and the values of the composites with
links are the pair values of the stretched links, up to one power of `κ`.

## Main definitions

* `Canon.TubeExterior.closedExterior`: the exterior of a tube of a closed manifold.
* `Canon.TubeExterior.exteriorLift`: an open set off a closed tube carried into it.
* `Canon.TubeSplice.stretched₁`, `Canon.TubeSplice.stretched₂`: the maps of the two fillings.

## Main results

* `Canon.TubeSplice.exists_thetaValue_eq`
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ComplexConjugate

namespace Canon

/-- A tube of a closed manifold with its disc reflected is a tube of the reversed manifold. -/
theorem IsFramedLinkTubes.reverse {M : ClosedOrientedManifold 3} {t : Circle × ℂ → M.carrier}
    (h : IsFramedLinkTubes M.orientation fun _ : Fin 1 => t) :
    IsFramedLinkTubes M.reverse.orientation fun _ : Fin 1 => t ∘ discConj := by
  refine ⟨fun _ => ?_, Subsingleton.pairwise, inferInstance⟩
  have hc : coreCircle (t ∘ discConj) = coreCircle t := by
    simp [coreCircle, discConj_apply]
  rw [hc]
  exact (h.tube 0).comp_discConj

namespace TubeExterior

variable {M : ClosedOrientedManifold 3} {t : Circle × ℂ → M.carrier}

/-- The tube carried to the bordism on the manifold. -/
def closedTube (t : Circle × ℂ → M.carrier) : Fin 1 → Circle × ℂ → (closedBordism 2 M).carrier :=
  fun _ => closedBordismDiffeomorph 2 M ∘ t

theorem isFramedLinkTubes_closedTube (h : IsFramedLinkTubes M.orientation fun _ : Fin 1 => t) :
    IsFramedLinkTubes (closedBordism 2 M).orientation (closedTube t) :=
  ⟨fun _ => (h.tube (0 : Fin 1)).comp_of_range_subset (subset_univ _)
    (closedBordismDiffeomorph 2 M).injective.injOn
    (fun p _ => (closedBordismDiffeomorph 2 M).isLocalDiffeomorph p)
    (fun p _ => isOrientationPreserving_closedBordismDiffeomorph 2 M p),
    Subsingleton.pairwise, inferInstance⟩

/-- Off the core means off the core of the carried tube. -/
theorem mem_coresExterior_closedTube_iff {x : M.carrier} :
    closedBordismDiffeomorph 2 M x ∈ coresExterior (closedTube t) ↔ x ∉ coreCircle t := by
  refine not_congr ⟨fun hx => ?_, ?_⟩
  · obtain ⟨i, z, hz⟩ := mem_iUnion.1 hx
    exact ⟨z, (closedBordismDiffeomorph 2 M).injective hz⟩
  · rintro ⟨z, rfl⟩
    exact mem_iUnion.2 ⟨0, z, rfl⟩

/-- The exterior of a tube of a closed manifold. -/
abbrev closedExterior (h : IsFramedLinkTubes M.orientation fun _ : Fin 1 => t) :
    Bordism (tori 1) (ClosedOrientedManifold.empty 2) :=
  tubeBlowup (isFramedLinkTubes_closedTube h)

variable (h : IsFramedLinkTubes M.orientation fun _ : Fin 1 => t) {U : Opens M.carrier}
  (hU : ∀ x ∈ U, x ∉ t '' {p | ‖p.2‖ ≤ 2})

include hU in
theorem notMem_coreCircle_of_mem {x : M.carrier} (hx : x ∈ U) : x ∉ coreCircle t := by
  rintro ⟨z, rfl⟩
  exact hU _ hx ⟨(z, 0), by simp, rfl⟩

/-- An open set off the tube of radius two carried into the exterior. -/
def exteriorLift (x : U) : (closedExterior h).carrier :=
  OpenGluing.left (gluingMap _ (Equiv.refl _) (isFramedLinkTubes_closedTube h))
    ⟨closedBordismDiffeomorph 2 M x.1,
      mem_coresExterior_closedTube_iff.2 (notMem_coreCircle_of_mem hU x.2)⟩

theorem exteriorLift_injective : Injective (exteriorLift h hU) := fun x y e =>
  Subtype.ext ((closedBordismDiffeomorph 2 M).injective
    (congrArg Subtype.val (OpenGluing.left_injective e)))

theorem isLocalDiffeomorph_exteriorLift :
    IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ (exteriorLift h hU) := fun x => by
  set E := exterior (closedBordism 2 M) (isFramedLinkTubes_closedTube h)
  let g : U → E := fun y => ⟨closedBordismDiffeomorph 2 M y.1,
    mem_coresExterior_closedTube_iff.2 (notMem_coreCircle_of_mem hU y.2)⟩
  have hg : IsLocalDiffeomorphAt (𝓡 3) (collarModel 2) ∞ g x :=
    (E.isLocalDiffeomorph_val (g x)).of_comp
      (((closedBordismDiffeomorph 2 M).continuous.comp continuous_subtype_val).subtype_mk
        _).continuousAt
      ((U.isLocalDiffeomorph_val x).comp _ _
        ((closedBordismDiffeomorph 2 M).isLocalDiffeomorph _))
  exact hg.comp _ _ (OpenGluing.isLocalDiffeomorph_left _)

theorem exteriorLift_mem_interior (x : U) :
    exteriorLift h hU x ∈ (collarModel 2).interior (closedExterior h).carrier :=
  ((isLocalDiffeomorph_exteriorLift h hU x).isInteriorPoint_iff (by simp)).1
    BoundarylessManifold.isInteriorPoint

theorem stretchedMap_exteriorLift {N : Type*} (f : (closedBordism 2 M).carrier → N) (x : U) :
    stretchedMap (isFramedLinkTubes_closedTube h) f (exteriorLift h hU x) =
      f (closedBordismDiffeomorph 2 M x.1) := by
  refine (stretchedMap_left _ _).trans (congrArg f (pushStretch_of_notMem
    (isFramedLinkTubes_closedTube h) fun ⟨p, hp, he⟩ => hU x.1 x.2 ⟨p, ?_, ?_⟩))
  · exact le_of_lt (show ‖p.2‖ < 2 from hp)
  · exact (closedBordismDiffeomorph 2 M).injective he

end TubeExterior

namespace TubeSplice

open TubeExterior

variable {M₁ M₂ N : ClosedOrientedManifold 3} (D : TubeSplice M₁ M₂ N)

/-- The first filling mapped to the spliced manifold. -/
def stretched₁ : (closedExterior D.isFramedLinkTubes₁.reverse).carrier → N.carrier :=
  stretchedMap (isFramedLinkTubes_closedTube D.isFramedLinkTubes₁.reverse)
    (D.map₁ ∘ (closedBordismDiffeomorph 2 M₁.reverse).symm)

/-- The second filling mapped to the spliced manifold. -/
def stretched₂ : (closedExterior D.isFramedLinkTubes₂).carrier → N.carrier :=
  stretchedMap (isFramedLinkTubes_closedTube D.isFramedLinkTubes₂)
    (D.map₂ ∘ (closedBordismDiffeomorph 2 M₂).symm)

/-- The values of the composite of the two fillings with links are the values of a functional of
pair values on the stretched links, times one power of `κ`. -/
theorem exists_thetaValue_eq [ConnectedSpace N.carrier] {p : ℕ} {a : ℂˣ}
    (Φ : SkeinModule N.orientation ℂ a →ₗ[ℂ] ℂ)
    (hΦ : ∀ (K : FramedLink (𝓡 3) N.carrier) v,
      N.IsPairValue p a K v → v = Φ (SkeinModule.mk N.orientation ℂ a K))
    (l : Submodule ℝ (RealFirstCohomology (tori 1).carrier))
    (hl : IsLagrangian (tori 1).cupForm l) :
    let T : ExtendedSurface := ⟨tori 1, l, hl⟩
    let x : WeightedBordism ExtendedSurface.empty T :=
      ⟨(closedExterior D.isFramedLinkTubes₁.reverse).reverse, 0⟩
    let y : WeightedBordism T ExtendedSurface.empty :=
      ⟨closedExterior D.isFramedLinkTubes₂, 0⟩
    ∃ w : ℤ, ∀ L hL L₂ hL₂ (K : FramedLink (𝓡 3) N.carrier),
      K.support = tangentMap (collarModel 2) (𝓡 3) D.stretched₁ '' L.support ∪
          tangentMap (collarModel 2) (𝓡 3) D.stretched₂ '' L₂.support →
      ∀ v, ((x.withLink L hL).comp (y.withLink L₂ hL₂)).IsThetaValue p a v →
        v = LinkDiagram.bhmvKappa p a ^ w * Φ (SkeinModule.mk N.orientation ℂ a K) := by
  intro T x y
  set φ₁ := closedBordismDiffeomorph 2 M₁.reverse
  set φ₂ := closedBordismDiffeomorph 2 M₂
  have hc : coreCircle (D.tube₁ ∘ discConj) = coreCircle D.tube₁ := by
    simp [coreCircle, discConj_apply]
  have hw₁ : ∀ w ∈ coresExterior (closedTube (M := M₁.reverse) (D.tube₁ ∘ discConj)),
      φ₁.symm w ∉ coreCircle D.tube₁ := fun w hw hm =>
        (mem_coresExterior_closedTube_iff (M := M₁.reverse) (t := D.tube₁ ∘ discConj)).1
          ((φ₁.apply_symm_apply w).symm ▸ hw) (hc.symm ▸ hm)
  have hw₂ : ∀ w ∈ coresExterior (closedTube D.tube₂), φ₂.symm w ∉ coreCircle D.tube₂ :=
    fun w hw => mem_coresExterior_closedTube_iff.1 ((φ₂.apply_symm_apply w).symm ▸ hw)
  have ho₁ := (isOrientationPreserving_closedBordismDiffeomorph 2 M₁.reverse).symm_diffeomorph
  have ho₂ := (isOrientationPreserving_closedBordismDiffeomorph 2 M₂).symm_diffeomorph
  obtain ⟨w, hw⟩ := exists_isThetaValue_splice (p := p) (a := a)
    (isFramedLinkTubes_closedTube D.isFramedLinkTubes₁.reverse)
    (isFramedLinkTubes_closedTube D.isFramedLinkTubes₂)
    (f₁ := D.map₁ ∘ φ₁.symm) (f₂ := D.map₂ ∘ φ₂.symm)
    (fun u hu => (φ₁.symm.isLocalDiffeomorph u).comp _ _
      (D.isLocalDiffeomorphAt₁ _ (hw₁ u hu)))
    (fun u hu => (φ₂.symm.isLocalDiffeomorph u).comp _ _
      (D.isLocalDiffeomorphAt₂ _ (hw₂ u hu)))
    (fun u hu => (preservesOrientationAt_neg_neg_iff.2
      (D.preservesOrientationAt₁ _ (hw₁ u hu))).comp (ho₁ u)
      ((D.isLocalDiffeomorphAt₁ _ (hw₁ u hu)).mdifferentiableAt (by simp))
      ((φ₁.symm.isLocalDiffeomorph u).mdifferentiableAt (by simp)))
    (fun u hu => (D.preservesOrientationAt₂ _ (hw₂ u hu)).comp (ho₂ u)
      ((D.isLocalDiffeomorphAt₂ _ (hw₂ u hu)).mdifferentiableAt (by simp))
      ((φ₂.symm.isLocalDiffeomorph u).mdifferentiableAt (by simp)))
    (fun u hu u' hu' e => φ₁.symm.injective (D.injOn₁ (hw₁ u hu) (hw₁ u' hu') e))
    (fun u hu u' hu' e => φ₂.symm.injective (D.injOn₂ (hw₂ u hu) (hw₂ u' hu') e))
    (fun q hq => by
      show D.map₁ (φ₁.symm (φ₁ (D.tube₁ (discConj q)))) = D.map₂ (φ₂.symm (φ₂ (D.tube₂ _)))
      rw [φ₁.symm_apply_apply, φ₂.symm_apply_apply, D.map_tube _ (by simpa [discConj_apply])]
      refine congrArg (fun z => D.map₂ (D.tube₂ z)) (Prod.ext rfl ?_)
      show (conj q.2)⁻¹ = _
      rw [Complex.inv_def, Complex.conj_conj, Complex.normSq_conj, Complex.normSq_eq_norm_sq,
        Complex.real_smul, mul_comm])
    (fun u hu u' hu' e => by
      obtain ⟨q, hq⟩ := D.mem_range_of_eq _ (hw₁ u hu) _ (hw₂ u' hu') e
      refine ⟨discConj q, ?_⟩
      show φ₁ (D.tube₁ (discConj (discConj q))) = u
      rw [show discConj (discConj q) = q by simp [discConj_apply], hq, φ₁.apply_symm_apply])
    (eq_univ_of_forall fun z => by
      rcases D.cover.ge (mem_univ z) with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · exact .inl ⟨φ₁ u, (mem_coresExterior_closedTube_iff (M := M₁.reverse)
          (t := D.tube₁ ∘ discConj)).2 (hc.symm ▸ hu),
          congrArg D.map₁ (φ₁.symm_apply_apply u)⟩
      · exact .inr ⟨φ₂ u, mem_coresExterior_closedTube_iff.2 hu,
          congrArg D.map₂ (φ₂.symm_apply_apply u)⟩)
    l hl
  refine ⟨w, fun L hL L₂ hL₂ K hK v hv => ?_⟩
  obtain ⟨K', hK', hval⟩ := hw L hL L₂ hL₂
  obtain ⟨u, hu, rfl⟩ := hval v hv
  rw [hΦ K' u hu, SkeinModule.mk_eq_mk_of_isIsotopic
    (FramedLink.isIsotopic_of_support_eq (hK.trans hK'.symm)).symm]

end TubeSplice

end Canon

end
