import Canon.Other.Proofs.Lemmas.Skein.MarkedDiagram
import Canon.Other.Proofs.Lemmas.Skein.TangleMap
import Canon.Other.Proofs.Skein.Marked.Lamination

/-!
# Diagrams under isomorphisms of marked surfaces

An isomorphism of marked surfaces carries curve diagrams, their isotopies and the local moves
between them to those of the other surface, and irreducible diagrams to irreducible ones.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S T : MarkedSurface} (e : S.Iso T)

namespace Transport

variable (ψ : S.carrier ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ T.carrier)

/-- The differential of an isomorphism at a point, on the model plane. -/
def tangentEquiv (x : S.carrier) : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ψ.mfderivToContinuousLinearEquiv (by simp) x

/-- An isomorphism is injective. -/
lemma injective : Function.Injective (ψ : S.carrier → T.carrier) :=
  ψ.injective

/-- An isomorphism carries exactly the marked points to marked points. -/
lemma apply_mem_marked_iff (hψ : ψ '' S.marked = T.marked) {x : S.carrier} :
    ψ x ∈ T.marked ↔ x ∈ S.marked := by
  rw [← Finset.mem_coe, ← hψ, (injective ψ).mem_set_image, Finset.mem_coe]

/-- The velocity of the image of a curve. -/
lemma curveVelocityWithin_comp {a : Bool} {c : ℝ → S.carrier} {t : ℝ}
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (paramDomain a)) (ht : t ∈ paramDomain a) :
    curveVelocityWithin T a (ψ ∘ c) t =
      tangentEquiv ψ (c t) (curveVelocityWithin S a c t) := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (paramDomain a) t := by
    cases a
    · exact uniqueDiffWithinAt_univ.uniqueMDiffWithinAt
    · exact (uniqueDiffOn_Icc one_pos t ht).uniqueMDiffWithinAt
  rw [curveVelocityWithin, mfderiv_comp_mfderivWithin t
    (ψ.contMDiff.mdifferentiableAt (by simp))
    ((hc t ht).mdifferentiableWithinAt (by simp)) hu]
  rfl

/-- The inward velocity of the image of an arc at an end. -/
lemma endVelocity_comp {c : ℝ → S.carrier} (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (paramDomain true))
    (b : Bool) :
    endVelocity T (ψ ∘ c) b =
      tangentEquiv ψ (c (endParam b)) (endVelocity S c b) := by
  rw [endVelocity, endVelocity, map_smul,
    curveVelocityWithin_comp ψ hc (endParam_mem_paramDomain b)]

/-- A vector across the boundary is carried to one across the boundary. -/
lemma tangentEquiv_zero_ne {x : S.carrier} (hx : (𝓡∂ 2).IsBoundaryPoint x)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v 0 ≠ 0) : tangentEquiv ψ x v 0 ≠ 0 := by
  intro h0
  refine hv ?_
  have h1 := Skein.mfderiv_apply_zero_of_isBoundaryPoint (h := ψ.symm) (x := ψ x)
    (ψ.symm.contMDiff.mdifferentiableAt (by simp))
    ((Skein.isBoundaryPoint_diffeomorph ψ x).2 hx)
    (by rw [ψ.symm_apply_apply]; exact hx) _ h0
  have h2 := mfderiv_comp x (ψ.symm.contMDiff.mdifferentiableAt (by simp) (x := ψ x))
    (ψ.contMDiff.mdifferentiableAt (by simp))
  rw [show ψ.symm ∘ ψ = id from funext ψ.symm_apply_apply, mfderiv_id] at h2
  refine Eq.trans ?_ h1
  exact congrArg (fun L => (L v : EuclideanSpace ℝ (Fin 2)) 0) h2

/-- An isomorphism carries transverse multicurves to transverse multicurves. -/
lemma isTransverseMulticurve_comp (hψ : ψ '' S.marked = T.marked) {n : ℕ} {isArc : Fin n → Bool}
    {c : Fin n → ℝ → S.carrier}
    (h : IsTransverseMulticurve S isArc c) :
    IsTransverseMulticurve T isArc fun i => ψ ∘ c i := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
  have hinj := injective ψ
  refine ⟨fun i hi => (h₁ i hi).comp _, fun i => ψ.contMDiff.comp_contMDiffOn (h₂ i),
    fun i t ht => ?_, fun i hi b => ⟨(apply_mem_marked_iff ψ hψ).2 (h₄ i hi b).1, fun hb => ?_⟩,
    fun i t ht => ⟨(Skein.isInteriorPoint_diffeomorph _ _).2 (h₅ i t ht).1,
      fun hm => (h₅ i t ht).2 ((apply_mem_marked_iff ψ hψ).1 hm)⟩,
    fun i j s hs t ht hst hne => ?_,
    fun i j k r hr s hs t ht hrs hst => h₇ i j k r hr s hs t ht (hinj hrs) (hinj hst),
    fun i j hi hj a b hab hne r hr hv => ?_⟩
  · rw [curveVelocityWithin_comp ψ (h₂ i) ht]
    exact (tangentEquiv ψ _).map_ne_zero_iff.2 (h₃ i t ht)
  · rw [endVelocity_comp ψ (hi ▸ h₂ i)]
    exact tangentEquiv_zero_ne ψ ((Skein.isBoundaryPoint_diffeomorph _ _).1 hb)
      ((h₄ i hi b).2 ((Skein.isBoundaryPoint_diffeomorph _ _).1 hb))
  · rw [curveVelocityWithin_comp ψ (h₂ i) (innerDomain_subset _ hs),
      curveVelocityWithin_comp ψ (h₂ j) (innerDomain_subset _ ht), ← hinj hst]
    refine LinearIndependent.pair_iff.2 fun a b hab => LinearIndependent.pair_iff.1
      (h₆ i j s hs t ht (hinj hst) hne) a b ((tangentEquiv ψ (c i s)).injective ?_)
    rw [map_add, map_smul, map_smul, map_zero]
    exact hab
  · have hab' := hinj hab
    rw [endVelocity_comp ψ (hi ▸ h₂ i), endVelocity_comp ψ (hj ▸ h₂ j), ← hab', ← map_smul] at hv
    exact h₈ i j hi hj a b hab' hne r hr ((tangentEquiv ψ _).injective hv)

end Transport

namespace Iso

/-- An isomorphism carries planar windows to planar windows. -/
lemma isPlanarWindow_comp {φ : EuclideanSpace ℝ (Fin 2) → S.carrier} (h : IsPlanarWindow S φ) :
    IsPlanarWindow T (e.toDiffeomorph ∘ φ) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨e.toDiffeomorph.contMDiff.comp h₁, (Transport.injective e.toDiffeomorph).comp h₂,
    fun z => ?_⟩
  obtain ⟨hz, hm, hf⟩ := h₃ z
  refine ⟨(Skein.isInteriorPoint_diffeomorph _ _).2 hz,
    fun h => hm ((Transport.apply_mem_marked_iff e.toDiffeomorph
      e.image_marked).1 h), ?_⟩
  obtain ⟨_, hp⟩ := e.isOrientationPreserving (φ z)
  have hd := mfderiv_comp z (e.toDiffeomorph.contMDiff.mdifferentiableAt (by simp))
    (h₁.mdifferentiableAt (by simp))
  unfold MarkedSurface.IsPositiveFrame at hf ⊢
  rw [hd]
  refine (congrArg (Canon.IsPositiveFrame _) (funext fun i => ?_)).mp ((hp _).1 hf)
  simp only [frameMap, Function.comp_apply, Fin.cast_cast]
  generalize Fin.cast _ i = j
  fin_cases j <;> rfl

end Iso

namespace CurveDiagram

/-- The image of a diagram under an isomorphism of marked surfaces. -/
def map (D : CurveDiagram S) : CurveDiagram T where
  numCurves := D.numCurves
  isArc := D.isArc
  curve i := e.toDiffeomorph ∘ D.curve i
  isTransverse :=
    Transport.isTransverseMulticurve_comp e.toDiffeomorph e.image_marked D.isTransverse

variable {e} {D D' DA DB D₁ D₂ : CurveDiagram S}

/-- The components of the image of a diagram. -/
lemma component_map (i : Fin D.numCurves) :
    (D.map e).component i = e.toDiffeomorph '' D.component i :=
  image_comp e.toDiffeomorph (D.curve i) _

/-- The points of the image of a diagram. -/
lemma image_map : (D.map e).image = e.toDiffeomorph '' D.image := by
  simp only [image, image_iUnion]
  exact iUnion_congr fun i => component_map (e := e) (D := D) i

/-- The strand directions of the image of a diagram. -/
lemma directions_map (x : S.carrier) :
    (D.map e).directions (e.toDiffeomorph x) =
        Transport.tangentEquiv e.toDiffeomorph x '' D.directions x := by
  ext u
  constructor
  · rintro ⟨i, t, ht, hx, r, hr, hends, rfl⟩
    have hx' : D.curve i t = x := (Transport.injective e.toDiffeomorph) hx
    refine ⟨_, ⟨i, t, ht, hx', r, hr, hends, rfl⟩, ?_⟩
    rw [map_smul, ← hx']
    exact congrArg (r • ·)
      (Transport.curveVelocityWithin_comp e.toDiffeomorph
        (D.isTransverse.contMDiffOn i) ht).symm
  · rintro ⟨_, ⟨i, t, ht, hx, r, hr, hends, rfl⟩, rfl⟩
    refine ⟨i, t, ht, congrArg e.toDiffeomorph hx, r, hr, hends, ?_⟩
    rw [map_smul, ← hx]
    exact congrArg (r • ·)
      (Transport.curveVelocityWithin_comp e.toDiffeomorph
        (D.isTransverse.contMDiffOn i) ht).symm

/-- An isomorphism carries a smooth family of diagrams to one. -/
lemma IsFamilyFrom.map {Φ : Fin D.numCurves → ℝ → ℝ → S.carrier} (h : D.IsFamilyFrom Φ) :
    (D.map e).IsFamilyFrom fun i s t => e.toDiffeomorph (Φ i s t) :=
  ⟨fun i => e.toDiffeomorph.contMDiff.comp_contMDiffOn (h.1 i),
    fun s => Transport.isTransverseMulticurve_comp e.toDiffeomorph e.image_marked (h.2.1 s),
    fun i _ ht => congrArg e.toDiffeomorph (h.2.2 i ht)⟩

/-- An isomorphism carries isotopic diagrams to isotopic diagrams. -/
lemma IsIsotopic.map (h : D.IsIsotopic D') : (D.map e).IsIsotopic (D'.map e) := by
  induction h with
  | rel D D' h =>
    obtain ⟨Φ, hΦ, himg⟩ := h
    refine .rel _ _ ⟨_, hΦ.map, ?_⟩
    rw [image_map, ← himg, image_iUnion]
    exact iUnion_congr fun i => image_comp e.toDiffeomorph (Φ i 1) _
  | refl D => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- The image of the diagram without curves. -/
lemma image_map_empty : ((CurveDiagram.empty S).map e).image = (CurveDiagram.empty T).image := by
  simp [image_map]

/-- An isomorphism carries unions to unions. -/
lemma IsUnion.map (h : IsUnion D₁ D₂ D) : IsUnion (D₁.map e) (D₂.map e) (D.map e) := by
  refine ⟨by rw [image_map, image_map, image_map, h.1, image_union], fun y => ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x, e.toDiffeomorph x = y := e.toDiffeomorph.surjective y
  rw [directions_map, directions_map]
  exact (disjoint_image_iff (Transport.tangentEquiv e.toDiffeomorph x).injective).2 (h.2 x)

/-- An isomorphism carries resolutions of crossings to resolutions. -/
lemma IsResolution.map {φ : EuclideanSpace ℝ (Fin 2) → S.carrier} (h : IsResolution φ D DA DB) :
    IsResolution (e.toDiffeomorph ∘ φ) (D.map e) (DA.map e) (DB.map e) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  have hinj := (Transport.injective e.toDiffeomorph)
  refine ⟨e.isPlanarWindow_comp h₁, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [image_map, image_comp, ← image_inter hinj, ← image_sdiff hinj]
  · rw [h₂]
  · rw [h₃]
  · rw [h₄]
  · rw [h₅]
  · rw [h₆]

/-- An isomorphism carries loop removals to loop removals. -/
lemma IsLoopRemoval.map {k : ℕ} (h : IsLoopRemoval k D D') :
    IsLoopRemoval k (D.map e) (D'.map e) := by
  obtain ⟨f, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  have hinj := (Transport.injective e.toDiffeomorph)
  refine ⟨e.toDiffeomorph ∘ f, e.toDiffeomorph.toHomeomorph.isEmbedding.comp h₁, ?_, ?_, ?_, ?_, ?_⟩
  · rw [image_comp, image_map]; exact image_mono h₂
  · rw [image_comp]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(Skein.isInteriorPoint_diffeomorph _ _).2 (h₃ x hx).1,
      fun hm => (h₃ x hx).2 ((Transport.apply_mem_marked_iff e.toDiffeomorph e.image_marked).1 hm)⟩
  · rw [image_comp, image_map]; exact (disjoint_image_iff hinj).2 h₄
  · rw [image_comp, ← e.image_marked, ← image_inter hinj, ncard_image_of_injective _ hinj, h₅]
  · rw [image_comp, image_map, image_map, h₆, image_sdiff hinj]

/-- An isomorphism carries monogons to monogons. -/
lemma HasMonogon.map (h : D.HasMonogon) : (D.map e).HasMonogon := by
  obtain ⟨i, hi, hclosed, hdisj, f, h₁, h₂, h₃⟩ := h
  have hinj := (Transport.injective e.toDiffeomorph)
  refine ⟨i, hi, congrArg e.toDiffeomorph hclosed, fun j hj => ?_, e.toDiffeomorph ∘ f,
    e.toDiffeomorph.toHomeomorph.isEmbedding.comp h₁, ?_, ?_⟩
  · rw [component_map (e := e) (D := D) j, component_map (e := e) (D := D) i, ← e.image_marked,
      ← image_sdiff hinj]
    exact (disjoint_image_iff hinj).2 (hdisj j hj)
  · rw [image_comp, h₂, component_map]
  · rw [image_comp, image_map, ← e.image_marked, ← image_union]
    exact (disjoint_image_iff hinj).2 h₃

/-- An isomorphism carries irreducible diagrams to irreducible diagrams. -/
lemma IsIrreducible.map (h : D.IsIrreducible) : (D.map e).IsIrreducible := by
  have hinj := (Transport.injective e.toDiffeomorph)
  refine ⟨fun i j s hs t ht hst => h.1 i j s hs t ht (hinj hst), fun i ⟨f, h₁, h₂, h₃⟩ => ?_⟩
  set g := e.toDiffeomorph.symm.toHomeomorph
  have hg : g '' T.marked = S.marked := by
    show e.toDiffeomorph.symm '' T.marked = S.marked
    rw [← e.image_marked, image_image]
    simp
  refine h.2 i ⟨g ∘ f, g.isEmbedding.comp h₁, ?_, ?_⟩
  · rw [image_comp, h₂, component_map (e := e) (D := D) i, image_image]
    show (fun x => e.toDiffeomorph.symm (e.toDiffeomorph x)) '' D.component i = _
    simp
  · rw [image_comp, ← hg, ← image_inter g.injective, ncard_image_of_injective _ g.injective]
    exact h₃

end CurveDiagram

end Canon.MarkedSurface
