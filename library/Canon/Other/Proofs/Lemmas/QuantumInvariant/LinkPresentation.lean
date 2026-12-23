import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix
import Canon.Other.Proofs.Lemmas.Knot.FramingReversal
import Canon.Other.Proofs.Lemmas.Knot.ProjectionBasic
import Canon.Other.Proofs.Lemmas.Knot.SphereBand
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedDiagram
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Existence
import Canon.Other.Proofs.Lemmas.Skein.CircleLift
import Canon.Other.Proofs.QuantumInvariant.WRT.LinkInManifold

/-!
# Existence of presentations of banded links

Whatever components of a projection are marked, tubes with the blackboard framings around the
marked ones have a surgery gluing, and the gluing map carries the other components with their
blackboard fields onto a banded link of the result.

## Main results

* `Canon.LinkDiagram.IsProjectionOf.exists_isLinkPresentedBy`
* `Canon.ClosedOrientedManifold.IsLinkPresentedBy.exists_isSurgeryPresentation`
* `Canon.ClosedOrientedManifold.IsLinkPresentedBy.exists_periodic_lift`: without crossings every
  component of the presented link winds zero times under every map to the circle.
-/

noncomputable section

open scoped Manifold ContDiff
open Set

namespace Canon

section MapOn

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {M N : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]

/-- A band inside an open set is carried to a band by a map which is a smooth injective immersion
on that set. -/
theorem IsFramedLinkBand.mapOn {n : ℕ} {band : Fin n → ℝ → TangentBundle I M}
    (h : IsFramedLinkBand band) {f : M → N} {U : Set M} (hU : IsOpen U)
    (hband : ∀ i t, (band i t).proj ∈ U) (hf : ContMDiffOn I J ∞ f U) (hinj : InjOn f U)
    (himm : ∀ x ∈ U, Function.Injective (mfderiv I J f x)) :
    IsFramedLinkBand fun i t => tangentMap I J f (band i t) := by
  have hd : ∀ x ∈ U, MDifferentiableAt I J f x := fun x hx =>
    (hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  refine ⟨fun i => ?_, fun i t => congrArg (tangentMap I J f) (h.periodic i t),
    fun i j s t hst => h.injective i j s t (hinj (hband i s) (hband j t) hst), fun i t => ?_⟩
  · have hc := (hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn).comp_contMDiff
      (h.smooth i) fun t => hband i t
    convert hc using 1
    exact funext fun t =>
      (tangentMapWithin_eq_tangentMap (hU.uniqueMDiffOn _ (hband i t)) (hd _ (hband i t))).symm
  · set γ : ℝ → M := fun u => (band i u).proj
    have hγ : MDifferentiableAt 𝓘(ℝ) I γ t := (h.contMDiff_proj i).mdifferentiableAt (by simp)
    have hv : curveVelocity J (f ∘ γ) t = mfderiv I J f (γ t) (curveVelocity I γ t) := by
      rw [curveVelocity, mfderiv_comp t (hd _ (hband i t)) hγ]
      rfl
    have hli := (h.independent i t).map' (mfderiv I J f (γ t)).toLinearMap
      (LinearMap.ker_eq_bot.2 (himm _ (hband i t)))
    show LinearIndependent ℝ (M := TangentSpace J (f (γ t)))
      ![curveVelocity J (f ∘ γ) t, mfderiv I J f (γ t) (band i t).2]
    rw [hv]
    have e : (![mfderiv I J f (γ t) (curveVelocity I γ t), mfderiv I J f (γ t) (band i t).2] :
        Fin 2 → TangentSpace J (f (γ t))) =
        (mfderiv I J f (γ t)).toLinearMap ∘ ![curveVelocity I γ t, (band i t).2] := by
      funext j; fin_cases j <;> rfl
    rw [e]
    exact hli

end MapOn

/-- The components in `C` of a framed link, with their framings. -/
def SpatialFramedLink.restrictTo (F : SpatialFramedLink) (C : Finset (Fin F.numComponents)) :
    SpatialFramedLink where
  toLink := F.toLink.sublink C
  framing j := F.framing (C.orderEmbOfFin rfl j)
  isFraming _ := F.isFraming _

/-- All the components give the link itself. -/
theorem SpatialFramedLink.isIsotopicUnoriented_restrictTo_of_eq_univ (F : SpatialFramedLink)
    {C : Finset (Fin F.numComponents)} (hC : C = Finset.univ) :
    F.IsIsotopicUnoriented (F.restrictTo C) := by
  subst hC
  have h : ∀ j, (Finset.univ : Finset (Fin F.numComponents)).orderEmbOfFin rfl j =
      Fin.cast (Finset.card_fin _) j :=
    fun j => (congrFun (Finset.orderEmbOfFin_unique rfl (fun _ => Finset.mem_univ _)
      (Fin.cast_strictMono (Finset.card_fin _))) j).symm
  let c : Fin F.numComponents ≃ Fin (F.restrictTo Finset.univ).numComponents :=
    finCongr (Finset.card_fin _).symm
  have hc : ∀ i, (Finset.univ : Finset (Fin F.numComponents)).orderEmbOfFin rfl (c i) = i :=
    fun i => (h _).trans (Fin.ext rfl)
  refine ⟨fun _ => false, c, .refl, fun _ => .id, fun i t => ?_, fun i => ?_⟩
  · exact (congrArg (fun j => F.curve j t) (hc i)).symm
  · simp [AmbientIsotopy.refl, CircleReparam.id, SpatialFramedLink.reverseComponents,
      Link.reverseComponents, SpatialFramedLink.restrictTo, Link.sublink]
    have key : ∀ j, j = i → AreFramingsHomotopic (F.curve j) (F.framing i) (F.framing j) :=
      fun j hj => hj ▸ (F.isFraming i).homotopic_refl
    exact key _ (hc i)

/-- A component outside a sublink misses it. -/
theorem Link.notMem_sublink_image {L : Link} {C : Finset (Fin L.numComponents)}
    {i : Fin L.numComponents} (hi : i ∉ C) (t : ℝ) : L.curve i t ∉ (L.sublink C).image := by
  rintro hm
  obtain ⟨j, s, hs⟩ := mem_iUnion.1 hm
  exact hi ((L.eq_imp _ _ _ _ hs).1 ▸ C.orderEmbOfFin_mem rfl j)

namespace LinkDiagram.IsProjectionOf

/-- Every projection, with any components marked, presents a banded link in the manifold of its
surgery, the surgery on the whole framed link when all components are marked. -/
theorem exists_isLinkPresentedBy {D : LinkDiagram} {F : Link} (h : D.IsProjectionOf F)
    (S : Finset D.Component) :
    ∃ (M : ClosedOrientedManifold 3) (L : FramedLink (𝓡 3) M.carrier),
      M.IsLinkPresentedBy L D S ∧ (S = Finset.univ →
        (F.blackboard h.1.immersed).IsSurgeryPresentation M.orientation) := by
  obtain ⟨hF, strand, hv⟩ := h
  obtain ⟨e, he⟩ := (hv.visits hF).exists_componentEquiv
  set T := S.map e.toEmbedding with hT
  obtain ⟨τ, hτ⟩ := ((F.blackboard hF.immersed).restrictTo T).exists_hasTubeFramings
  obtain ⟨M, ψ, σ, g⟩ := hτ.1.exists_isSurgeryGluing
  set U := (F.sublink T).imageᶜ
  have hU : IsOpen U := (F.sublink T).isCompact_image.isClosed.isOpen_compl
  have hq : ∀ x ∈ U, toSphereThree x ∉ (F.sublink T).sphereImage := fun x hx ⟨y, hy, e⟩ =>
    hx (toSphereThree_injective e ▸ hy)
  have hl : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (ψ ∘ toSphereThree) x := fun x hx =>
    (isLocalDiffeomorphAt_of_injOn isOpen_univ contMDiff_toSphereThree.contMDiffOn
        toSphereThree_injective.injOn
        (fun y _ => (preservesOrientationAt_toSphereThree y).bijective) (mem_univ _)).comp _ _
      (g.exterior_localDiffeomorph _ (hq x hx))
  let u : Fin (Fintype.card {i : D.Component // i ∉ S}) ≃ {i : D.Component // i ∉ S} :=
    (Fintype.equivFin _).symm
  let E : Fin (Fintype.card {i : D.Component // i ∉ S}) → Fin F.numComponents := fun j => e (u j)
  have hE : Function.Injective E := e.injective.comp (Subtype.val_injective.comp u.injective)
  have hFb := (F.blackboard hF.immersed).isFramedLinkBand
  have hb : IsFramedLinkBand fun j t =>
      (⟨F.curve (E j) t, (F.blackboard hF.immersed).framing (E j) t⟩ : TangentBundle (𝓡 3) _) :=
    ⟨fun j => hFb.smooth (E j), fun j => hFb.periodic (E j),
      fun i j s t hst => ⟨hE (hFb.injective (E i) (E j) s t hst).1,
        (hFb.injective (E i) (E j) s t hst).2⟩,
      fun j => hFb.independent (E j)⟩
  have hmem : ∀ j t, F.curve (E j) t ∈ U := fun j t =>
    Link.notMem_sublink_image (C := T) (i := E j) (fun hm => (u j).2 (by
      obtain ⟨x, hx, hxe⟩ := Finset.mem_map.1 hm
      rwa [← e.injective hxe])) t
  have hM := hb.mapOn hU hmem (fun x hx => (hl x hx).contMDiffAt.contMDiffWithinAt)
    (fun x hx y hy h => toSphereThree_injective
      (g.exterior_injective (hq x hx) (hq y hy) h))
    (fun x hx => ((hl x hx).mfderivToContinuousLinearEquiv (by simp)).injective)
  refine ⟨M, ⟨_, _, hM⟩, ⟨F, hF, strand, e, hv, he, τ, ψ, σ, hτ, g, _, .refl _, u, fun j t => rfl⟩,
    fun hS => ⟨_, ?_, τ, ψ, σ, hτ, g⟩⟩
  exact (F.blackboard hF.immersed).isIsotopicUnoriented_restrictTo_of_eq_univ
    (by rw [hT, hS]; exact Finset.map_univ_equiv e)

end LinkDiagram.IsProjectionOf

/-- A manifold presented with every component marked is the surgery on a projection of the
diagram framed by the blackboard. -/
theorem ClosedOrientedManifold.IsLinkPresentedBy.exists_isSurgeryPresentation
    {M : ClosedOrientedManifold 3} {L : FramedLink (𝓡 3) M.carrier} {D : LinkDiagram}
    (h : M.IsLinkPresentedBy L D Finset.univ) :
    ∃ (F : Link) (hF : D.IsProjectionOf F),
      (F.blackboard hF.1.immersed).IsSurgeryPresentation M.orientation := by
  obtain ⟨F, hF, strand, e, hv, -, τ, ψ, σ, hτ, g, -⟩ := h
  refine ⟨F, ⟨hF, strand, hv⟩, (F.blackboard hF.immersed).restrictTo
    (Finset.univ.map e.toEmbedding), ?_, τ, ψ, σ, hτ, g⟩
  exact (F.blackboard hF.immersed).isIsotopicUnoriented_restrictTo_of_eq_univ
    (Finset.map_univ_equiv e)

/-- Under a map to the circle every component of the framed link has a periodic lift. -/
def HasPeriodicLifts {M : ClosedOrientedManifold 3} (L : FramedLink (𝓡 3) M.carrier)
    (f : C(M.carrier, Circle)) : Prop :=
  ∀ j, ∃ θ : ℝ → ℝ, Continuous θ ∧ Function.Periodic θ 1 ∧
    ∀ t, Circle.exp (θ t) = f (L.curve j t)

/-- Isotopic framed links have periodic lifts together. -/
theorem FramedLink.IsIsotopic.hasPeriodicLifts_iff {M : ClosedOrientedManifold 3}
    {L L' : FramedLink (𝓡 3) M.carrier} (h : L.IsIsotopic L') (f : C(M.carrier, Circle)) :
    HasPeriodicLifts L f ↔ HasPeriodicLifts L' f := by
  induction h with
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | rel x y hxy =>
    obtain ⟨e, r, Φ, hs, hb, h0, h1⟩ := hxy
    let G : Fin x.numComponents → ℝ × ℝ → Circle := fun i p => f (Φ i p).proj
    have hG : ∀ i, Continuous (G i) := fun i => f.continuous.comp
      ((Bundle.contMDiff_proj (IB := 𝓡 3)
        (TangentSpace (𝓡 3) : M.carrier → Type _)).comp (hs i)).continuous
    have hper : ∀ i s, Function.Periodic (fun t => G i (s, t)) 1 := fun i s t =>
      congrArg (fun p : TangentBundle (𝓡 3) M.carrier => f p.proj) ((hb s).periodic i t)
    have hflip : ∀ (i : Fin x.numComponents) (γ : ℝ → Circle),
        (∃ θ : ℝ → ℝ, Continuous θ ∧ Function.Periodic θ 1 ∧ ∀ t, Circle.exp (θ t) = γ t) →
        ∃ θ : ℝ → ℝ, Continuous θ ∧ Function.Periodic θ 1 ∧
          ∀ t, Circle.exp (θ t) = γ (if r i then -t else t) := fun i γ ⟨θ, hc, hp, hl⟩ => by
      cases r i
      · exact ⟨θ, hc, hp, hl⟩
      · exact ⟨fun t => θ (-t), hc.comp continuous_neg,
          fun t => by simpa [sub_eq_add_neg, add_comm] using hp.sub_eq (-t), fun t => hl _⟩
    constructor
    · intro hx j
      obtain ⟨i, rfl⟩ := e.surjective j
      obtain ⟨θ, hc, hp, hl⟩ := hflip i (fun t => G i (1, t))
        (exists_periodic_lift_of_homotopy (hG i) (hper i) (b := 0)
          (by simpa [G, h0, FramedLink.curve] using hx i) 1)
      refine ⟨θ, hc, hp, fun t => (hl t).trans ?_⟩
      simp only [G, h1, FramedLink.curve]
      cases r i <;> simp
    · intro hy i
      obtain ⟨θ, hc, hp, hl⟩ := exists_periodic_lift_of_homotopy (hG i) (hper i) (b := 1)
        (by simpa [G, h1, FramedLink.curve] using hflip i (fun t => f (y.curve (e i) t)) (hy (e i))) 0
      exact ⟨θ, hc, hp, fun t => by simpa [G, h0, FramedLink.curve] using hl t⟩

/-- A component presented by a diagram without crossings winds zero times under every map of the
manifold to the circle: above the marked components it can be shrunk to a point. -/
theorem ClosedOrientedManifold.IsLinkPresentedBy.exists_periodic_lift
    {M : ClosedOrientedManifold 3} {L : FramedLink (𝓡 3) M.carrier} {D : LinkDiagram}
    {S : Finset D.Component} (h : M.IsLinkPresentedBy L D S) (h0 : D.numCrossings = 0)
    (f : C(M.carrier, Circle)) : HasPeriodicLifts L f := by
  obtain ⟨F, hF, strand, e, hv, -, τ, ψ, σ, -, g, L', hiso, ι, hι⟩ := h
  rw [hiso.hasPeriodicLifts_iff f]
  intro j
  set T := S.map e.toEmbedding
  set i := e (ι j).1 with hi
  have hiT : i ∉ T := fun hm => (ι j).2 (by
    obtain ⟨x, hx, hxe⟩ := Finset.mem_map.1 hm
    rwa [← e.injective hxe])
  have hshadow : ∀ k ∈ T, ∀ t u, F.shadow k u ≠ F.shadow i t := fun k hk t u hku => by
    have hd : F.IsDoublePoint (i, Int.fract t) := by
      refine ⟨(k, Int.fract u), ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩,
        fun hh => hiT ((show k = i from hh.1) ▸ hk), ?_⟩
      show F.shadow k (Int.fract u) = F.shadow i (Int.fract t)
      rw [← F.shadow_add_int k (Int.fract u) ⌊u⌋, ← F.shadow_add_int i (Int.fract t) ⌊t⌋,
        Int.fract_add_floor, Int.fract_add_floor, hku]
    obtain ⟨⟨c, -⟩, -⟩ := (hv.2.1 (i, Int.fract t)).2
      ⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, hd⟩
    exact (h0 ▸ c).elim0
  obtain ⟨C, hC⟩ := ((F.sublink T).isCompact_image.image
    ((PiLp.continuous_apply 2 _ (2 : Fin 3)))).bddAbove
  set U := (F.sublink T).imageᶜ
  have hc : ContinuousOn (fun x => f (ψ (toSphereThree x))) U := fun x hx =>
    (f.continuous.continuousAt.comp ((g.exterior_localDiffeomorph
        (toSphereThree x) fun ⟨y, hy, e⟩ =>
      hx (toSphereThree_injective e ▸ hy)).contMDiffAt.continuousAt.comp
        continuous_toSphereThree.continuousAt)).continuousWithinAt
  have hlow : ∀ z : ℝ × ℝ,
      (!₂[F.curve i z.2 0, F.curve i z.2 1, (1 - z.1) * F.curve i z.2 2 + z.1 * (C + 1)] :
        EuclideanSpace ℝ (Fin 3)) ∈ U := fun z hm => by
    obtain ⟨k, u, hk⟩ := mem_iUnion.1 hm
    refine hshadow _ (T.orderEmbOfFin_mem rfl k) z.2 u (Prod.ext ?_ ?_)
    · exact (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) hk).trans (by simp [Link.shadow])
    · exact (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) hk).trans (by simp [Link.shadow])
  have hhigh : ∀ z : ℝ × ℝ,
      (!₂[(1 - z.1) * F.curve i z.2 0, (1 - z.1) * F.curve i z.2 1, C + 1] :
        EuclideanSpace ℝ (Fin 3)) ∈ U := fun z hm => by
    have := hC (Set.mem_image_of_mem (fun x : EuclideanSpace ℝ (Fin 3) => x 2) hm)
    simp at this
    linarith
  have hγ := (F.smooth i).continuous
  have hstep : ∀ c : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), Continuous c → (∀ z, c z ∈ U) →
      (∀ s t, c (s, t + 1) = c (s, t)) →
      (∃ θ : ℝ → ℝ, Continuous θ ∧ Function.Periodic θ 1 ∧
        ∀ t, Circle.exp (θ t) = f (ψ (toSphereThree (c (1, t))))) →
      ∃ θ : ℝ → ℝ, Continuous θ ∧ Function.Periodic θ 1 ∧
        ∀ t, Circle.exp (θ t) = f (ψ (toSphereThree (c (0, t)))) := fun c hcc hcU hp hb =>
    exists_periodic_lift_of_homotopy (G := fun z => f (ψ (toSphereThree (c z))))
      (hc.comp_continuous hcc hcU) (fun s t => by simp only [hp]) hb 0
  have top := hstep
    (fun z => !₂[(1 - z.1) * F.curve i z.2 0, (1 - z.1) * F.curve i z.2 1, C + 1])
    (by fun_prop) hhigh (fun s t => by simp [F.periodic i t]) (by
      obtain ⟨w, hw⟩ := Circle.exp_surjective
        (f (ψ (toSphereThree (!₂[0, 0, C + 1] : EuclideanSpace ℝ (Fin 3)))))
      exact ⟨fun _ => w, continuous_const, fun _ => rfl, fun t => by simpa using hw⟩)
  obtain ⟨θ, hθ, hp, hl⟩ := hstep
    (fun z => !₂[F.curve i z.2 0, F.curve i z.2 1, (1 - z.1) * F.curve i z.2 2 + z.1 * (C + 1)])
    (by fun_prop) hlow (fun s t => by simp [F.periodic i t]) (by simpa using top)
  refine ⟨θ, hθ, hp, fun t => ?_⟩
  rw [hl t, FramedLink.curve, hι j t]
  refine congrArg (fun x => f (ψ (toSphereThree x))) (PiLp.ext fun m => ?_)
  fin_cases m <;> simp [hi]

end Canon

end
