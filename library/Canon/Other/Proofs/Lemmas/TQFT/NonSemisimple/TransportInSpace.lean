import Canon.Other.Proofs.Lemmas.Manifold.RangeDiffeomorph
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Motion
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.AdaptedDiffeomorph
import Canon.Other.Proofs.TQFT.NonSemisimple.Pants

/-!
# Cobordisms in space carried onto a bordism there

A decorated cobordism and a bordism of the same surfaces that lie in space over one set, with the
same faces, are diffeomorphic over space, and the bordism with the image of the graph is the
transported cobordism: its picture is the image of the picture, its adapted collars are those that
read in space as the old ones up to the speed along the lines, and its class keeps vanishing on
paths between base points over the part of space where it vanished.

## Main definitions

* `Canon.DecoratedCobordism.transportAlong`

## Main results

* `Canon.DecoratedCobordism.exists_diffeomorph_inSpace`
* `Canon.DecoratedCobordism.ofGraph_transportAlong`
* `Canon.DecoratedCobordism.hasAdaptedCollar_transportAlong`,
  `Canon.DecoratedCobordism.hasAdaptedInCollar_transportAlong`
* `Canon.DecoratedCobordism.pathValue_transportAlong_eq_zero`
* `Canon.DecoratedCobordism.IsPlanarIn.transportAlong`,
  `Canon.DecoratedCobordism.IsPlanarIn.relabelIn`,
  `Canon.DecoratedCobordism.IsPlanarIn.relabel`
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

open Canon.Manifold
open Skein (RibbonPicture)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {S T : DecoratedSurface r} (M : DecoratedCobordism S T)
  (B : Bordism S.surface T.surface)

/-- An injective differential into space is bijective. -/
private lemma bijective_differential_of_injective {W : Type} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W] {j : W → E3}
    (hj : ∀ x, Injective (differential (collarModel 2) (𝓡 3) j x)) (x : W) :
    Bijective (differential (collarModel 2) (𝓡 3) j x) :=
  ⟨hj x, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (differential (collarModel 2) (𝓡 3) j x).toLinearMap) (by simp)).1 (hj x)⟩

/-- A cobordism and a bordism in space over one set with the same faces are diffeomorphic over
space, keeping orientation and faces. -/
theorem exists_diffeomorph_inSpace {g : M.Carrier → E3} {k : B.carrier → E3}
    (hg : ContMDiff (collarModel 2) (𝓡 3) ∞ g) (hgi : Injective g)
    (hgd : ∀ x, Injective (differential (collarModel 2) (𝓡 3) g x))
    (hgo : IsOrientationPreserving M.bordism.orientation (standardOrientation 3) g)
    (hk : ContMDiff (collarModel 2) (𝓡 3) ∞ k) (hki : Injective k)
    (hkd : ∀ x, Injective (differential (collarModel 2) (𝓡 3) k x))
    (hko : IsOrientationPreserving B.orientation (standardOrientation 3) k)
    (hrange : range g = range k) (hin : ∀ x, g (M.bordism.inFace x) = k (B.inFace x))
    (hout : ∀ y, g (M.bordism.outFace y) = k (B.outFace y)) :
    ∃ φ : M.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ B.carrier,
      IsOrientationPreserving M.bordism.orientation B.orientation φ ∧
      (∀ x, φ (M.bordism.inFace x) = B.inFace x) ∧
      (∀ y, φ (M.bordism.outFace y) = B.outFace y) ∧ ∀ x, k (φ x) = g x := by
  obtain ⟨φ, hφ⟩ := exists_diffeomorph_of_range_eq_of_bijective_mfderiv hg hgi
    (bijective_differential_of_injective hgd) hk hki (bijective_differential_of_injective hkd)
    hrange
  refine ⟨φ, fun x ↦ PreservesOrientationAt.of_comp_left (g := k) (hko (φ x)) ?_
    ((hk _).mdifferentiableAt (by simp)) (φ.mdifferentiable (by simp) x),
    fun x ↦ hki ((hφ _).trans (hin x)), fun y ↦ hki ((hφ _).trans (hout y)), hφ⟩
  rw [show k ∘ φ = g from funext hφ]
  exact hgo x

variable {M B} (φ : M.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ B.carrier)

/-- The differential of a diffeomorphism is injective. -/
private lemma injective_mfderiv_diffeomorph (x : M.Carrier) :
    Injective (mfderiv (collarModel 2) (collarModel 2) φ x) :=
  (φ.mfderivToContinuousLinearEquiv (by simp) x).injective

/-- The image of the graph. -/
abbrev mapGraph : EmbeddedRibbonGraph (UnrolledWeightModule r)
    (CouponColour (UnrolledWeightModule r)) (collarModel 2) B.carrier :=
  M.graph.map φ.contMDiff φ.injective (injective_mfderiv_diffeomorph φ)

/-- The graph is carried onto its image. -/
theorem isCarriedBy_mapGraph : EmbeddedRibbonGraph.IsCarriedBy φ M.graph (mapGraph φ) :=
  .of_tangentMap_eq (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) fun _ _ _ ↦ rfl

variable (ho : IsOrientationPreserving M.bordism.orientation B.orientation φ)
  (hin : ∀ x, φ (M.bordism.inFace x) = B.inFace x)
  (hout : ∀ y, φ (M.bordism.outFace y) = B.outFace y)

/-- The bordism with the image of the graph and the class pulled back. -/
@[reducible]
def transportAlong : DecoratedCobordism S T :=
  M.transport ho hin hout (isCarriedBy_mapGraph φ)

theorem isDiffeomorphic_transportAlong : M.IsDiffeomorphic (transportAlong φ ho hin hout) :=
  isDiffeomorphic_transport M ho hin hout (isCarriedBy_mapGraph φ)

/-- The picture of the transported cobordism is the image of the picture. -/
theorem ofGraph_transportAlong :
    RibbonPicture.ofGraph (transportAlong φ ho hin hout).graph =
      ((RibbonPicture.ofGraph M.graph).map φ : RibbonPicture _ _ (collarModel 2) B.carrier) :=
  M.graph.ofGraph_map φ.contMDiff φ.injective (injective_mfderiv_diffeomorph φ)

/-- An outgoing collar that reads in space as the old adapted one, up to the speed along the lines,
is adapted. -/
theorem hasAdaptedCollar_transportAlong (h : M.HasAdaptedCollar) {g : M.Carrier → E3}
    {k : B.carrier → E3} (hk : MDifferentiable (collarModel 2) (𝓡 3) k) (hki : Injective k)
    (hkd : ∀ x, Injective (differential (collarModel 2) (𝓡 3) k x)) (hφ : ∀ x, k (φ x) = g x)
    (hc : ∀ y z', ∃ z, g (M.bordism.outCollar (y, z)) = k (B.outCollar (y, z')) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ (v : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 1)),
        differential (collarModel 2) (𝓡 3) g (M.bordism.outCollar (y, z))
            (differential (collarModel 2) (collarModel 2) M.bordism.outCollar (y, z) (v, w)) =
          differential (collarModel 2) (𝓡 3) k (B.outCollar (y, z'))
            (differential (collarModel 2) (collarModel 2) B.outCollar (y, z') (v, a • w))) :
    (transportAlong φ ho hin hout).HasAdaptedCollar := by
  refine HasAdaptedCollar.transport ho hin hout (isCarriedBy_mapGraph φ)
    (M.graph.strandsAlong_map φ.contMDiff φ.injective (injective_mfderiv_diffeomorph φ)
      fun _ ↦ mdifferentiableAt_id).symm rfl h fun y z' ↦ ?_
  obtain ⟨z, hz, a, ha, hd⟩ := hc y z'
  have hzk : φ (M.bordism.outCollar (y, z)) = B.outCollar (y, z') := hki ((hφ _).trans hz)
  refine ⟨z, hzk, a, ha, fun v w ↦ hkd (B.outCollar (y, z')) ?_⟩
  refine Eq.trans ?_ (hd v w)
  rw [← hzk, show g = k ∘ φ from (funext hφ).symm]
  exact (DFunLike.congr_fun (mfderiv_comp _ (hk _) (φ.mdifferentiable (by simp) _)) _).symm

/-- An incoming collar that reads in space as the old adapted one, up to the speed along the lines,
is adapted. -/
theorem hasAdaptedInCollar_transportAlong (h : M.HasAdaptedInCollar) {g : M.Carrier → E3}
    {k : B.carrier → E3} (hk : MDifferentiable (collarModel 2) (𝓡 3) k) (hki : Injective k)
    (hkd : ∀ x, Injective (differential (collarModel 2) (𝓡 3) k x)) (hφ : ∀ x, k (φ x) = g x)
    (hc : ∀ y z', ∃ z, g (M.bordism.inCollar (y, z)) = k (B.inCollar (y, z')) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ (v : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 1)),
        differential (collarModel 2) (𝓡 3) g (M.bordism.inCollar (y, z))
            (differential (collarModel 2) (collarModel 2) M.bordism.inCollar (y, z) (v, w)) =
          differential (collarModel 2) (𝓡 3) k (B.inCollar (y, z'))
            (differential (collarModel 2) (collarModel 2) B.inCollar (y, z') (v, a • w))) :
    (transportAlong φ ho hin hout).HasAdaptedInCollar := by
  refine HasAdaptedInCollar.transport ho hin hout (isCarriedBy_mapGraph φ)
    (M.graph.strandsAlong_map φ.contMDiff φ.injective (injective_mfderiv_diffeomorph φ)
      fun _ ↦ mdifferentiableAt_id).symm rfl h fun y z' ↦ ?_
  obtain ⟨z, hz, a, ha, hd⟩ := hc y z'
  have hzk : φ (M.bordism.inCollar (y, z)) = B.inCollar (y, z') := hki ((hφ _).trans hz)
  refine ⟨z, hzk, a, ha, fun v w ↦ hkd (B.inCollar (y, z')) ?_⟩
  refine Eq.trans ?_ (hd v w)
  rw [← hzk, show g = k ∘ φ from (funext hφ).symm]
  exact (DFunLike.congr_fun (mfderiv_comp _ (hk _) (φ.mdifferentiable (by simp) _)) _).symm

/-- Where the class vanished on paths between base points the transported one does. -/
theorem pathValue_transportAlong_eq_zero {s : Set M.Carrier}
    (h : ∀ (p q : M.Complement) (γ : Path p q) (hp : p.1 ∈ M.basePoints) (hq : q.1 ∈ M.basePoints),
      (∀ t, (γ t).1 ∈ s) → RelativeCohomologyOne.pathValue γ hp hq M.omega = 0)
    {p q : (transportAlong φ ho hin hout).Complement} (γ : Path p q)
    (hp : p.1 ∈ (transportAlong φ ho hin hout).basePoints)
    (hq : q.1 ∈ (transportAlong φ ho hin hout).basePoints) (hs : ∀ t, φ.symm (γ t).1 ∈ s) :
    RelativeCohomologyOne.pathValue γ hp hq (transportAlong φ ho hin hout).omega = 0 :=
  pathValue_transport_eq_zero M ho hin hout (isCarriedBy_mapGraph φ) h γ hp hq hs

/-- The transported cobordism lies planar where the old one did. -/
theorem IsPlanarIn.transportAlong {D : Set E3} {g : M.Carrier → E3} {k : B.carrier → E3}
    (h : M.IsPlanarIn D g) (hk : ContMDiff (collarModel 2) (𝓡 3) ∞ k) (hki : Injective k)
    (hkd : ∀ x, Injective (differential (collarModel 2) (𝓡 3) k x))
    (hko : IsOrientationPreserving B.orientation (standardOrientation 3) k)
    (hφ : ∀ x, k (φ x) = g x) :
    (DecoratedCobordism.transportAlong φ ho hin hout).IsPlanarIn D k := by
  obtain ⟨-, -, -, -, hrange, himage, hband, hzero⟩ := h
  have hd : ∀ x w, differential (collarModel 2) (𝓡 3) k (φ x)
      (differential (collarModel 2) (collarModel 2) φ x w) =
        differential (collarModel 2) (𝓡 3) g x w := fun x w ↦ by
    rw [show g = k ∘ φ from (funext hφ).symm]
    exact (DFunLike.congr_fun (mfderiv_comp x ((hk _).mdifferentiableAt (by simp))
      (φ.mdifferentiable (by simp) x)) w).symm
  refine ⟨hk, hki, hkd, hko, ?_, fun x hx ↦ ?_, fun e t ht ↦ ?_, fun p q γ hp hq hγ ↦ ?_⟩
  · exact ((φ.surjective.range_comp k).symm.trans (congrArg range (funext hφ))).trans hrange
  · obtain ⟨y, hy, rfl⟩ := (M.graph.image_map φ.contMDiff φ.injective
      (injective_mfderiv_diffeomorph φ)).subset hx
    rw [hφ]
    exact himage y hy
  · obtain ⟨a, ha, he⟩ := hband e t (by rcases e with i | i <;> exact ht)
    refine ⟨a, ha, ?_⟩
    refine Eq.trans ?_ (he.trans (congrArg (fun v ↦ a • planeFraming v) ?_))
    · rcases e with i | i <;> exact hd _ _
    · refine ((hd (M.graph.curve e t) (M.graph.velocity e t)).symm.trans ?_)
      rcases e with i | i <;>
        exact congrArg (differential (collarModel 2) (𝓡 3) k _)
          (M.graph.velocity_map φ.contMDiff φ.injective (injective_mfderiv_diffeomorph φ) _
            ht).symm
  · refine pathValue_transportAlong_eq_zero φ ho hin hout (s := {x | g x 2 ≤ 0}) hzero γ hp hq
      fun t ↦ ?_
    show g (φ.symm (γ t).1) 2 ≤ 0
    rw [← hφ, φ.apply_symm_apply]
    exact hγ t

/-- A relabelling of the incoming surface keeps a cobordism planar. -/
theorem IsPlanarIn.relabelIn {D : Set E3} {g : M.Carrier → E3} (h : M.IsPlanarIn D g)
    {S' : DecoratedSurface r} (L : DecoratedSurface.Relabelling S' S) :
    (M.relabelIn L).IsPlanarIn D g := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, hzero⟩ := h
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, fun p q γ hp hq hγ ↦
    (RelativeCohomologyOne.pathValue_map _ _ γ hp hq M.omega).trans
      (hzero p q _ ((precomp_basePoints M.bordism L).subset hp)
        ((precomp_basePoints M.bordism L).subset hq) hγ)⟩

/-- A relabelling of the outgoing surface keeps a cobordism planar. -/
theorem IsPlanarIn.relabel {D : Set E3} {g : M.Carrier → E3} (h : M.IsPlanarIn D g)
    {T' : DecoratedSurface r} (L : DecoratedSurface.Relabelling T T') :
    (M.relabel L).IsPlanarIn D g := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, hzero⟩ := h
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, fun p q γ hp hq hγ ↦
    (RelativeCohomologyOne.pathValue_map _ _ γ hp hq M.omega).trans
      (hzero p q _ ((postcomp_basePoints M.bordism L).subset hp)
        ((postcomp_basePoints M.bordism L).subset hq) hγ)⟩

end Canon.DecoratedCobordism

end
