import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.SpaceOrientation

/-!
# Maps of space applied to links in the thickened twice-punctured disc

A smooth injective immersion of a part of space into the region over the disc carries curves and
framings in coordinates to curves and framings in coordinates. The maps into the thickened disc
that it induces from the thickened disc and from the thickened plane are orientation preserving
embeddings where its Jacobian is positive, and act on framed points by its differential.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Function

namespace Canon.Skein.TwicePuncturedDisc

open Skein.Torus

/-- A linear map of space with positive triple product is injective. -/
lemma injective_of_triple_pos {D : (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ) × ℝ}
    (h : 0 < triple (D ((1, 0), 0)) (D ((0, 1), 0)) (D ((0, 0), 1))) : Injective D := by
  have hdet : LinearMap.det (D : (ℝ × ℝ) × ℝ →ₗ[ℝ] (ℝ × ℝ) × ℝ) ≠ 0 := by
    rw [det_eq_triple]; exact h.ne'
  exact (LinearMap.equivOfDetNeZero _ hdet).injective

/-- Two independent vectors stay independent under an injective linear map. -/
lemma independent_map {D : (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ) × ℝ} (hD : Injective D) {v w : (ℝ × ℝ) × ℝ}
    (h : LinearIndependent ℝ ![v, w]) : LinearIndependent ℝ ![D v, D w] := by
  have := h.map' D.toLinearMap (LinearMap.ker_eq_bot.2 hD)
  rwa [show (D.toLinearMap ∘ ![v, w]) = ![D v, D w] from
    funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)] at this

/-- The image of coordinates of a link under an injective immersion of part of space. -/
theorem isDiscSpaceLink_pushforward {Q : Set ((ℝ × ℝ) × ℝ)} (hQ : IsOpen Q)
    {G : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ} (hG : ContDiffOn ℝ ∞ G Q) (hinj : InjOn G Q)
    (himm : ∀ p ∈ Q, Injective (fderiv ℝ G p)) (hmaps : MapsTo G Q discRegion)
    {n : ℕ} {V F : Fin n → ℝ → (ℝ × ℝ) × ℝ} (hV : ∀ i, ContDiff ℝ ∞ (V i))
    (hF : ∀ i, ContDiff ℝ ∞ (F i)) (hmem : ∀ i t, V i t ∈ Q) (hper : ∀ i, Periodic (V i) 1)
    (hperF : ∀ i, Periodic (F i) 1)
    (hinjV : ∀ i j s t, V i s = V j t → i = j ∧ ∃ k : ℤ, t = s + k)
    (hind : ∀ i t, LinearIndependent ℝ ![deriv (V i) t, F i t]) :
    IsDiscSpaceLink (fun i t => G (V i t)) fun i t => fderiv ℝ G (V i t) (F i t) := by
  refine ⟨fun i => hG.comp_contDiff (hV i) (hmem i),
    fun i => ((hG.fderiv_of_isOpen hQ (by simp)).comp_contDiff (hV i) (hmem i)).clm_apply (hF i),
    fun i t => hmaps (hmem i t), fun i t => congrArg G (hper i t), fun i t => ?_,
    fun i j s t h => hinjV i j s t (hinj (hmem i s) (hmem j t) h), fun i t => ?_⟩
  · show fderiv ℝ G (V i (t + 1)) (F i (t + 1)) = _
    rw [hper i t, hperF i t]
  · have hd : HasFDerivAt G (fderiv ℝ G (V i t)) (V i t) :=
      ((hG.contDiffAt (hQ.mem_nhds (hmem i t))).differentiableAt (by simp)).hasFDerivAt
    have hc : deriv (fun u => G (V i u)) t = fderiv ℝ G (V i t) (deriv (V i) t) :=
      (hd.comp_hasDerivAt t ((hV i).differentiable (by simp) t).hasDerivAt).deriv
    rw [hc]
    exact independent_map (himm _ (hmem i t)) (hind i t)

/-- The smooth families obtained by pushing smooth families forward. -/
lemma contDiff_pushforward {Q : Set ((ℝ × ℝ) × ℝ)} (hQ : IsOpen Q)
    {G : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ} (hG : ContDiffOn ℝ ∞ G Q) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {W H : X → (ℝ × ℝ) × ℝ} (hW : ContDiff ℝ ∞ W) (hH : ContDiff ℝ ∞ H)
    (hmem : ∀ x, W x ∈ Q) :
    ContDiff ℝ ∞ (fun x => G (W x)) ∧ ContDiff ℝ ∞ fun x => fderiv ℝ G (W x) (H x) :=
  ⟨hG.comp_contDiff hW hmem,
    ((hG.fderiv_of_isOpen hQ (by simp)).comp_contDiff hW hmem).clm_apply hH⟩

variable {G : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ}

/-- The map of the thickened disc given by a map of the region over it. -/
def spaceMap (G : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ) (x : twicePuncturedDisc × openUnitInterval) :
    twicePuncturedDisc × openUnitInterval :=
  spaceToDisc (G (discToSpace x))

lemma contMDiff_spaceMap (hG : ContDiffOn ℝ ∞ G discRegion)
    (hmaps : MapsTo G discRegion discRegion) :
    ContMDiff discModel discModel ∞ (spaceMap G) :=
  (contMDiffOn_spaceToDisc.comp hG.contMDiffOn hmaps).comp_contMDiff contMDiff_discToSpace
    discToSpace_mem

lemma injective_spaceMap (hinj : InjOn G discRegion) (hmaps : MapsTo G discRegion discRegion) :
    Injective (spaceMap G) := fun x y h => by
  rw [← spaceToDisc_discToSpace x, ← spaceToDisc_discToSpace y,
    hinj (discToSpace_mem x) (discToSpace_mem y)
      (injOn_spaceToDisc (hmaps (discToSpace_mem x)) (hmaps (discToSpace_mem y)) h)]

/-- Its differential is that of the map of space. -/
lemma differential_spaceMap (hmaps : MapsTo G discRegion discRegion)
    (hd : ∀ p ∈ discRegion, DifferentiableAt ℝ G p) (x : twicePuncturedDisc × openUnitInterval) :
    differential discModel discModel (spaceMap G) x = fderiv ℝ G (discToSpace x) := by
  have hg := (hd _ (discToSpace_mem x)).hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have e : differential discModel discModel (spaceToDisc ∘ (G ∘ discToSpace)) x =
      (differential spaceModel discModel spaceToDisc (G (discToSpace x))).comp
        (differential discModel spaceModel (G ∘ discToSpace) x) :=
    mfderiv_comp x (mdifferentiableAt_spaceToDisc (hmaps (discToSpace_mem x)))
      (hg.comp x (contMDiff_discToSpace.mdifferentiableAt (by simp)))
  refine e.trans ?_
  rw [differential_spaceToDisc (hmaps (discToSpace_mem x)),
    differential_comp hg (contMDiff_discToSpace.mdifferentiableAt (by simp)),
    differential_discToSpace, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  exact mfderiv_eq_fderiv

lemma isOrientationPreserving_spaceMap (hmaps : MapsTo G discRegion discRegion)
    (hd : ∀ p ∈ discRegion, DifferentiableAt ℝ G p)
    (hpos : ∀ p ∈ discRegion, 0 < triple (fderiv ℝ G p ((1, 0), 0)) (fderiv ℝ G p ((0, 1), 0))
      (fderiv ℝ G p ((0, 0), 1))) :
    IsOrientationPreserving (thickeningOrientation orientation) (thickeningOrientation orientation)
      (spaceMap G) := fun x => by
  rw [differential_spaceMap hmaps hd, discOrientation_orient, discOrientation_orient]
  exact (preservesOrientation_self_iff_det_pos _ _).2
    ((det_eq_triple _).symm ▸ hpos _ (discToSpace_mem x))

lemma tangentMap_spaceMap (hmaps : MapsTo G discRegion discRegion)
    (hd : ∀ p ∈ discRegion, DifferentiableAt ℝ G p) {p : (ℝ × ℝ) × ℝ} (hp : p ∈ discRegion)
    (f : (ℝ × ℝ) × ℝ) :
    tangentMap discModel discModel (spaceMap G) (spaceFramed p f) =
      spaceFramed (G p) (fderiv ℝ G p f) := by
  refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
  · show spaceMap G (spaceToDisc p) = spaceToDisc (G p)
    rw [spaceMap, discToSpace_spaceToDisc hp]
  · show differential discModel discModel (spaceMap G) (spaceToDisc p)
        (differential spaceModel discModel spaceToDisc p f) =
      differential spaceModel discModel spaceToDisc (G p) (fderiv ℝ G p f)
    rw [differential_spaceMap hmaps hd, differential_spaceToDisc hp,
      differential_spaceToDisc (hmaps hp), discToSpace_spaceToDisc hp]
    rfl

/-- The map of the thickened plane given by a map of space. -/
def planeMapToDisc (G : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ) (y : (ℝ × ℝ) × openUnitInterval) :
    twicePuncturedDisc × openUnitInterval :=
  spaceToDisc (G (planeToSpace y))

lemma contMDiff_planeMapToDisc (hG : ContDiff ℝ ∞ G)
    (hmaps : ∀ p : (ℝ × ℝ) × ℝ, p.2 ∈ Ioo (0 : ℝ) 1 → G p ∈ discRegion) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) discModel ∞ (planeMapToDisc G) :=
  contMDiffOn_spaceToDisc.comp_contMDiff (hG.contMDiff.comp contMDiff_planeToSpace) fun y =>
      hmaps _ y.2.2

lemma isOrientationPreserving_planeMapToDisc (hG : ContDiff ℝ ∞ G)
    (hmaps : ∀ p : (ℝ × ℝ) × ℝ, p.2 ∈ Ioo (0 : ℝ) 1 → G p ∈ discRegion)
    (hpos : ∀ p, 0 < triple (fderiv ℝ G p ((1, 0), 0)) (fderiv ℝ G p ((0, 1), 0))
      (fderiv ℝ G p ((0, 0), 1))) :
    IsOrientationPreserving (thickeningOrientation planeManifoldOrientation)
      (thickeningOrientation orientation) (planeMapToDisc G) := fun _ =>
  preservesOrientationAt_spaceToDisc_comp ((hG.differentiable (by simp)) _).hasFDerivAt
    (hmaps _ (Subtype.coe_prop _)) (hpos _)

lemma tangentMap_planeMapToDisc (hG : ContDiff ℝ ∞ G)
    (hmaps : ∀ p : (ℝ × ℝ) × ℝ, p.2 ∈ Ioo (0 : ℝ) 1 → G p ∈ discRegion)
    (y : (ℝ × ℝ) × openUnitInterval) (f : (ℝ × ℝ) × ℝ) :
    tangentMap (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) discModel (planeMapToDisc G) ⟨y, f⟩ =
      spaceFramed (G (planeToSpace y)) (fderiv ℝ G (planeToSpace y) f) := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show differential _ discModel (spaceToDisc ∘ G ∘ planeToSpace) y f =
    differential spaceModel discModel spaceToDisc _ (fderiv ℝ G (planeToSpace y) f)
  rw [differential_spaceToDisc_comp ((hG.differentiable (by simp)) _).hasFDerivAt (hmaps _ y.2.2),
    differential_spaceToDisc (hmaps _ y.2.2)]
  rfl

end Canon.Skein.TwicePuncturedDisc

end
