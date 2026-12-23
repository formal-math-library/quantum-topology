/-
Changes of the gluing maps of manifolds glued along spheres.
-/
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.GluingComposition
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.IsotopicRegular
import Canon.Other.Proofs.Lemmas.Manifold.TangentMapCongr

/-!
# Changes of gluing maps

Gluing maps follow an oriented homeomorphism of the glued manifold and one of the piece that
carries discs to discs, two gluings of the same data differ by an oriented homeomorphism, and at
points where both are regular so is this homeomorphism.

## Main results

* `HandleCalculus.IsGluedBy.exists_orientedHomeomorph`
* `HandleCalculus.IsGluedBy.homeomorph_comp`, `HandleCalculus.IsGluedBy.precomp`
* `HandleCalculus.IsGluedBy.isOpenEmbedding_comp`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

open Canon Canon.SphereGluingData

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {ι σ : Type} [Finite σ] {D : SphereGluingData ι σ} {N N' : ClosedOrientedManifold 3}
  {f : ∀ a, (D.part a).carrier → N.carrier} {f' : ∀ a, (D.part a).carrier → N'.carrier}

/-- The map of all pieces of a gluing to one manifold is continuous. -/
theorem IsGluedBy.continuousOn_parts (h : D.IsGluedBy (fun _ : Unit => N) (fun _ => ()) f) :
    ContinuousOn (fun x : D.Parts => f x.1 x.2) D.exterior :=
  ((continuous_sigma fun _ => continuous_id :
    Continuous fun z : Σ _ : Unit, N.carrier => z.2)).comp_continuousOn h.continuousOn

/-- Two gluings of the same data differ by an oriented homeomorphism. -/
theorem IsGluedBy.exists_orientedHomeomorph [Finite ι]
    (h : D.IsGluedBy (fun _ : Unit => N) (fun _ => ()) f)
    (h' : D.IsGluedBy (fun _ : Unit => N') (fun _ => ()) f') :
    ∃ e : N.carrier ≃ₜ N'.carrier,
      IsTopologicallyOrientationPreserving N.orientation N'.orientation e ∧
        ∀ a, ∀ x ∈ D.interior a, e (f a x) = f' a x := by
  obtain ⟨e, he⟩ := h.exists_homeomorph h'
  refine ⟨e, isTopologicallyOrientationPreserving_of_dense e.continuous e.injective
    (S := (fun x : D.Parts => f x.1 x.2) '' {x | x.2 ∈ D.interior x.1}) (fun y => ?_) ?_,
    fun a x hx => he ⟨a, x⟩ (mk_mem_exterior_of_mem_interior hx)⟩
  · obtain ⟨x, hx, e'⟩ := h.surjOn (mem_univ (⟨(), y⟩ : Σ _ : Unit, N.carrier))
    obtain rfl : f x.1 x.2 = y := congrArg Sigma.snd e'
    exact ((IsGluedBy.continuousOn_parts h x hx).mono fun z hz =>
      mk_mem_exterior_of_mem_interior hz).mem_closure_image (exterior_subset_closure hx)
  · rintro _ ⟨⟨a, x⟩, hx, rfl⟩
    refine (isTopologicallyOrientationPreservingAt_comp_iff (D.interior a).isOpen hx
      (h.continuousOn_interior a) (h.injOn_interior a) isOpen_univ (mem_univ _)
      e.continuous.continuousOn e.injective.injOn (h.at_interior hx)).1
      ((h'.at_interior hx).congr ?_)
    filter_upwards [(D.interior a).isOpen.mem_nhds hx] with z hz
    exact (he ⟨a, z⟩ (mk_mem_exterior_of_mem_interior hz)).symm

/-- Gluing maps followed by an oriented homeomorphism are gluing maps. -/
theorem IsGluedBy.homeomorph_comp (h : D.IsGluedBy (fun _ : Unit => N) (fun _ => ()) f)
    (e : N.carrier ≃ₜ N'.carrier)
    (he : IsTopologicallyOrientationPreserving N.orientation N'.orientation e) :
    D.IsGluedBy (fun _ : Unit => N') (fun _ => ()) fun a x => e (f a x) := by
  have hF : D.gluingMap (fun _ : Unit => N') (fun _ => ()) (fun a x => e (f a x)) =
      Sigma.map id (fun _ => e) ∘ D.gluingMap (fun _ : Unit => N) (fun _ => ()) f := rfl
  have hinj : Injective (Sigma.map (β₁ := fun _ : Unit => N.carrier)
      (β₂ := fun _ : Unit => N'.carrier) id fun _ => e) :=
    Injective.sigma_map injective_id fun _ => e.injective
  refine ⟨?_, ?_, fun x hx y hy => ?_, fun a => ?_⟩
  · rw [hF]
    exact (continuous_sigma (f := Sigma.map (β₁ := fun _ : Unit => N.carrier)
      (β₂ := fun _ : Unit => N'.carrier) id fun _ => e) fun _ =>
        (continuous_sigmaMk (σ := fun _ : Unit => N'.carrier) (i := ())).comp
          e.continuous).comp_continuousOn h.continuousOn
  · rintro ⟨_, w⟩ -
    obtain ⟨x, hx, e'⟩ := h.surjOn (mem_univ (⟨(), e.symm w⟩ : Σ _ : Unit, N.carrier))
    exact ⟨x, hx, congrArg (Sigma.mk (β := fun _ : Unit => N'.carrier) ())
      ((congrArg (fun z => e z.2) e').trans (e.apply_symm_apply w))⟩
  · rw [hF]
    exact hinj.eq_iff.trans (h.eq_iff x hx y hy)
  · exact he.homeomorph_comp (h.orientation a)

variable {D₁ D₂ : SphereGluingData Unit σ} {g : ∀ a, (D₁.part a).carrier → N.carrier}

/-- A gluing map of a piece follows a homeomorphism that carries the discs to those of other
data. -/
theorem IsGluedBy.precomp (h : D₁.IsGluedBy (fun _ : Unit => N) (fun _ => ()) g)
    (e : (D₁.part ()).carrier ≃ₜ (D₂.part ()).carrier)
    (he : IsTopologicallyOrientationPreserving (D₁.part ()).orientation (D₂.part ()).orientation e)
    (hd : ∀ s b, ∀ v : E3, ‖v‖ ≤ 1 → e (D₁.disc s b v) = D₂.disc s b v) :
    D₂.IsGluedBy (fun _ : Unit => N) (fun _ => ()) fun _ x => g () (e.symm x) := by
  let Φ : D₂.Parts → D₁.Parts := fun x => ⟨(), e.symm x.2⟩
  have hΦi : Injective Φ := fun ⟨_, x⟩ ⟨_, y⟩ h =>
    congrArg (Sigma.mk _) (e.symm.injective (eq_of_heq (Sigma.mk.inj h).2))
  have hΦd : ∀ s b, ∀ v : E3, ‖v‖ ≤ 1 → Φ (D₂.discIn s b v) = D₁.discIn s b v := fun s b v hv =>
    congrArg (Sigma.mk ()) (e.symm_apply_eq.2 (hd s b v hv).symm)
  have hΦe : ∀ x, Φ x ∈ D₁.exterior ↔ x ∈ D₂.exterior := fun x => by
    simp only [mem_exterior_iff]
    refine forall₂_congr fun s b => forall₂_congr fun v hv => ?_
    rw [← hΦd s b v hv.le, hΦi.ne_iff]
  have hF : D₂.gluingMap (fun _ : Unit => N) (fun _ => ()) (fun _ x => g () (e.symm x)) =
      D₁.gluingMap (fun _ : Unit => N) (fun _ => ()) g ∘ Φ := rfl
  refine ⟨?_, ?_, fun x hx y hy => ?_, fun a => ?_⟩
  · rw [hF]
    exact h.continuousOn.comp (continuous_sigma (f := Φ) fun _ =>
      (continuous_sigmaMk (σ := fun a => (D₁.part a).carrier) (i := ())).comp
        e.symm.continuous).continuousOn fun x hx => (hΦe x).2 hx
  · intro w hw
    obtain ⟨⟨⟨⟩, x⟩, hx, e'⟩ := h.surjOn hw
    have hΦx : Φ ⟨(), e x⟩ = ⟨(), x⟩ := congrArg (Sigma.mk ()) (e.symm_apply_apply x)
    exact ⟨⟨(), e x⟩, (hΦe _).1 (hΦx.symm ▸ hx), by rw [hF, comp_apply, hΦx, e']⟩
  · rw [hF, comp_apply, comp_apply, h.eq_iff _ ((hΦe x).2 hx) _ ((hΦe y).2 hy), hΦi.eq_iff]
    refine or_congr Iff.rfl (exists₂_congr fun s b => exists_congr fun v =>
      and_congr_right fun hv => ?_)
    have hv' := (mem_sphere_zero_iff_norm.1 hv).le
    rw [← hΦd s b v hv', ← hΦd s (!b) v hv', hΦi.eq_iff, hΦi.eq_iff]
  · obtain rfl : a = () := rfl
    have hmem : ∀ x : D₂.interior (), e.symm x.1 ∈ D₁.interior () := fun x hx => x.2 (by
      obtain ⟨s, hs⟩ := mem_iUnion.1 hx
      obtain ⟨b, v, hv, e'⟩ := mem_iUnion.1 hs
      refine mem_iUnion.2 ⟨s, mem_iUnion.2 ⟨b, v, hv, hΦi ?_⟩⟩
      exact (hΦd s b v (mem_closedBall_zero_iff.1 hv)).trans e')
    refine isTopologicallyOrientationPreserving_iff_forall_at.2
      ⟨(h.continuousOn_interior ()).comp_continuous
        (e.symm.continuous.comp continuous_subtype_val) hmem, fun x => ?_⟩
    refine (isTopologicallyOrientationPreservingAt_restrict_iff
      (f := fun y => g () (e.symm y)) x).2 ?_
    exact (isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ _)
      e.symm.continuous.continuousOn e.symm.injective.injOn (D₁.interior ()).isOpen (hmem x)
      (h.continuousOn_interior ()) (h.injOn_interior ())
      (he.homeomorph_symm.at x.1)).2 (h.at_interior (hmem x))

/-- An oriented disc in the interior of a piece gives one in the glued manifold. -/
theorem IsGluedBy.isOpenEmbedding_comp [Finite ι]
    (h : D.IsGluedBy (fun _ : Unit => N) (fun _ => ()) f) {a : ι} {j : E3 → (D.part a).carrier}
    (hj : IsOpenEmbedding j) (hjU : ∀ v, j v ∈ D.interior a) :
    IsOpenEmbedding (f a ∘ j) ∧
      (∀ {o : ManifoldOrientation (𝓡 3) (D.part a).carrier}
          {o' : ManifoldOrientation (𝓡 3) N.carrier},
        (∀ x ∈ D.interior a, IsTopologicallyOrientationPreservingAt o o' (f a) x) →
        IsTopologicallyOrientationPreserving (standardOrientation 3) o j →
        IsTopologicallyOrientationPreserving (standardOrientation 3) o' (f a ∘ j)) := by
  have hc : Continuous (f a ∘ j) :=
    (h.continuousOn_interior a).comp_continuous hj.continuous hjU
  refine ⟨.of_continuous_injective_isOpenMap hc
    (fun v w e => hj.injective (h.injOn_interior a (hjU v) (hjU w) e)) (fun U hU => ?_),
    fun ho hjo => isTopologicallyOrientationPreserving_iff_forall_at.2 ⟨hc, fun v => ?_⟩⟩
  · rw [image_comp]
    exact h.isOpen_image (hj.isOpenMap U hU) (image_subset_iff.2 fun v _ => hjU v)
  · exact (isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ v)
      hj.continuous.continuousOn hj.injective.injOn (D.interior a).isOpen (hjU v)
      (h.continuousOn_interior a) (h.injOn_interior a) (hjo.at v)).2 (ho _ (hjU v))

end HandleCalculus

namespace HandleCalculus

open Canon.Smoothing (regularSet)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace H Z]

/-- If a map agrees near a point with a regular map followed by it, it is regular at the image
and its tangent map is that of the composite. -/
theorem tangentMap_tangentMap_of_eventually_comp {e : Y → Z} {f : X → Y} {f' : X → Z}
    {b : TangentBundle I X} (hf : IsLocalDiffeomorphAt I I ∞ f b.proj)
    (hf' : IsLocalDiffeomorphAt I I ∞ f' b.proj) (h : ∀ᶠ x in 𝓝 b.proj, e (f x) = f' x) :
    IsLocalDiffeomorphAt I I ∞ e (f b.proj) ∧
      tangentMap I I e (tangentMap I I f b) = tangentMap I I f' b := by
  have he : e ∘ f =ᶠ[𝓝 b.proj] f' := h
  have hl := hf.of_comp_right (h := e) (hf'.congr_of_eventuallyEq he)
  refine ⟨hl, ?_⟩
  rw [← tangentMap_comp_at b (hl.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))]
  exact tangentMap_eq_of_eventuallyEq he

end HandleCalculus

end
