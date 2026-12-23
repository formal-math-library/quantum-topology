/-
The value of a closed cobordism on the three-sphere seen through regular charts.
-/
import Canon.Lemmas.Bordism.Boundary
import Canon.Lemmas.Bordism.StableInvariance.MeridianSwap
import Canon.Lemmas.BordismPresentation.Model.Proofs.HomeoSmoothing
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Theory.SphereValue
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Theory.BallModels

/-!
# The value of a graph seen piece by piece

Let a closed cobordism be homeomorphic to the 3-sphere and let its graph be shown by charts which
the homeomorphism carries to charts of the sphere, all regular at the points of the pieces.  Then
the homeomorphism can be smoothed without moving the pieces, so the cobordism has the value of
any diagram of the slab which shows the images of the pieces.

## Main results

* `BordismPresentation.ModularFunctor.exists_diffeomorph_sphere_of_regular`: smoothing.
* `BordismPresentation.ModularFunctor.HasInvariantValue.value_of_pieces`.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB Set Filter
open TensorCat

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- A closed bordism has interior points only. -/
theorem isInteriorPoint_of_isEmpty
    (X : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2))
    (x : X.carrier) : (𝓡∂ (2 + 1)).IsInteriorPoint x := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro h
  obtain ⟨v, -⟩ := X.range_boundaryMap.ge h
  rcases v with v | v <;> exact isEmptyElim v

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- **A homeomorphism onto the sphere smoothed off a closed set.** -/
theorem exists_diffeomorph_sphere_of_regular
    (X : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2))
    (F : X.carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) {P : Set X.carrier}
    (hP : IsClosed P) (hreg : ∀ x ∈ P, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡 3) ∞ F x)
    {x₀ : X.carrier} (hx₀ : x₀ ∈ P)
    (hor : X.orientation.PreservesAt (Manifold.sphereOrientation 3) F x₀) :
    ∃ e : X.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      X.orientation.Preserves (Manifold.sphereOrientation 3) e ∧
        ∀ x ∈ P, ⇑e =ᶠ[𝓝 x] F := by
  let D := Manifold.OverHalfSpace.diffeomorph 3
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞
  obtain ⟨V, hV, hPV, hVR⟩ := normal_exists_closure_subset hP
    (isOpen_iff_mem_nhds.2 fun x ⟨Φ, hx, he⟩ =>
      mem_of_superset (Φ.open_source.mem_nhds hx) fun y hy => ⟨Φ, hy, he⟩ :
      IsOpen {x | IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡 3) ∞ F x}) hreg
  obtain ⟨Φ, hΦ⟩ := BordismPresentation.exists_diffeomorph_eqOn_of_boundary
    (N := Manifold.OverHalfSpace 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (I := 𝓡∂ (2 + 1)) (by simp) (F.trans D.toHomeomorph)
    (fun x => iff_of_true (isInteriorPoint_of_isEmpty X x) BoundarylessManifold.isInteriorPoint)
    (isClosed_closure (s := V)) (fun x hx => absurd (isInteriorPoint_of_isEmpty X x) hx)
    (fun x hx => (hVR hx).comp _ _ (D.isLocalDiffeomorph _))
  have key : ∀ x ∈ P, ⇑(Φ.trans D.symm) =ᶠ[𝓝 x] F := fun x hx => by
    filter_upwards [hV.mem_nhds (hPV hx)] with y hy
    show D.symm (Φ y) = F y
    rw [hΦ (subset_closure hy)]
    exact D.symm_apply_apply _
  refine ⟨Φ.trans D.symm, ?_, key⟩
  have : PreconnectedSpace X.carrier := by
    have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      isConnected_iff_connectedSpace.1 (isConnected_sphere (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
    exact (F.symm.surjective.connectedSpace F.symm.continuous).toPreconnectedSpace
  exact Manifold.Orientation.preserves_of_connected (Φ.trans D.symm).isLocalDiffeomorph
    (hor.congr_of_eventuallyEq (key x₀ hx₀).symm)

/-- The points of a figure of space. -/
def figurePoints {C : Type 1} [Category.{0} C] (F : Figure C) : Set (ℝ × ℝ × ℝ) :=
  Prod.fst '' F.1 ∪ ⋃ w ∈ F.2, range w.1

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)]

omit [MonoidalLinear ℂ C] in
/-- **The value seen piece by piece.**  The charts `c i` show the graph by the figures `F i` and
become the charts `g i` in the sphere under `F₀`; all are regular at the points of the pieces and
one is positive; `χ` shows the diagram `G` as the union of the pieces.  Then the value is that of
`G`. -/
theorem HasInvariantValue.value_of_pieces (h : IsModular ℂ θ) {I : InvariantData θ} {D : ℂ}
    {T : GraphTheory C} (hT : HasInvariantValue I D T)
    (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
    (hX : X.IsAdmissible) (hw : X.weight = 0)
    (F₀ : X.toBordismB.carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {ι : Type} (c : ι → ℝ × ℝ × ℝ → X.toBordismB.carrier)
    (g : ι → ℝ × ℝ × ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (F : ι → Figure C)
    (hfig : X.graph.figure = ⨆ i, Figure.image (𝓡∂ (2 + 1)) (c i) (F i))
    (hreg : ∀ i, ∀ p ∈ figurePoints (F i),
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (c i) p ∧
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (g i) p ∧ ⇑F₀ ∘ c i =ᶠ[𝓝 p] g i)
    {i₀ : ι} {p₀ : ℝ × ℝ × ℝ} (hp₀ : p₀ ∈ figurePoints (F i₀))
    (hc₀ : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      X.toBordismB.orientation (c i₀) p₀)
    (hg₀ : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.sphereOrientation 3) (g i₀) p₀)
    {χ : ℝ × ℝ × ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ χ coneSlab) (hinj : InjOn χ coneSlab)
    (hpos : ∀ p ∈ coneSlab, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
      spaceOrientation).PreservesAt (Manifold.sphereOrientation 3) χ p)
    {G : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hG : Figure.image (𝓡 3) χ G.figure = ⨆ i, Figure.image (𝓡 3) (g i) (F i))
    (hA : (Boundary.empty : Boundary C).IsCentred) {z : ℂ}
    (hz : G.presentedVal h.1.2 hA hA = z • 𝟙 _) :
    T.value (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (T := 𝟙_ _) X hX) = D⁻¹ * z := by
  have hF : ∀ x ∈ X.graph.support, ∃ i, ∃ p ∈ figurePoints (F i), c i p = x := by
    have hsub : X.graph.support ⊆ Sigma.fst '' X.graph.figure.1 ∪
        ⋃ w ∈ X.graph.figure.2, range w.1 := by
      rintro x ((hx | ⟨y, -, -⟩) | ⟨y, -, -⟩)
      · exact X.graph.iUnion_chart_image_support_eq.le hx
      · exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) y
      · exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) y
    intro x hx
    rcases hsub hx with ⟨z, hz, rfl⟩ | hx'
    · rw [hfig, Prod.fst_iSup, iSup_eq_iUnion] at hz
      obtain ⟨i, v, hv, rfl⟩ := mem_iUnion.1 hz
      exact ⟨i, v.1, Or.inl ⟨v, hv, rfl⟩, rfl⟩
    · obtain ⟨w, hw, q, rfl⟩ := mem_iUnion₂.1 hx'
      rw [hfig, Prod.snd_iSup, iSup_eq_iUnion] at hw
      obtain ⟨i, w₀, hw₀, -, hs⟩ := mem_iUnion.1 hw
      obtain ⟨q', hq'⟩ : w.1 q ∈ range (c i ∘ w₀.1) := hs.range_eq ▸ mem_range_self q
      exact ⟨i, w₀.1 q', Or.inr (mem_iUnion₂.2 ⟨w₀, hw₀, q', rfl⟩), hq'⟩
  have hFreg : ∀ i, ∀ p ∈ figurePoints (F i),
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡 3) ∞ F₀ (c i p) := fun i p hp => by
    obtain ⟨h₁, h₂, h₃⟩ := hreg i p hp
    exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq h₁ h₂ h₃
  let P := X.graph.support ∪ {c i₀ p₀}
  have hP : IsClosed P := (CobordismGraph.isClosed_support X.graph).union isClosed_singleton
  have hcP : c i₀ p₀ ∈ P := Or.inr rfl
  have hor : X.toBordismB.orientation.PreservesAt (Manifold.sphereOrientation 3) F₀
      (c i₀ p₀) := by
    obtain ⟨h₁, h₂, h₃⟩ := hreg i₀ p₀ hp₀
    exact Manifold.Orientation.PreservesAt.of_comp_right hc₀
      (hg₀.congr_of_eventuallyEq h₃.symm) ((hFreg i₀ p₀ hp₀).mdifferentiableAt (by simp))
      (h₁.mdifferentiableAt (by simp))
  obtain ⟨e, he, heq⟩ := exists_diffeomorph_sphere_of_regular X.toBordismB F₀ hP
    (fun x hx => hx.elim (fun hx => by
      obtain ⟨i, p, hp, rfl⟩ := hF x hx
      exact hFreg i p hp) fun hx => by
      rw [show x = c i₀ p₀ from hx]
      exact hFreg i₀ p₀ hp₀) hcP hor
  have hsupp : ∀ i, ∀ p ∈ figurePoints (F i), c i p ∈ P := by
    intro i p hp
    refine Or.inl (Or.inl (Or.inl ?_))
    rw [X.graph.iUnion_chart_image_support_eq, hfig, Prod.fst_iSup, Prod.snd_iSup,
      iSup_eq_iUnion, iSup_eq_iUnion]
    rcases hp with ⟨v, hv, rfl⟩ | hp
    · exact Or.inl ⟨_, mem_iUnion.2 ⟨i, v, hv, rfl⟩, rfl⟩
    · obtain ⟨w₀, hw₀, q, rfl⟩ := mem_iUnion₂.1 hp
      refine Or.inr (mem_iUnion₂.2 ⟨(c i ∘ w₀.1, w₀.2), mem_iUnion.2 ⟨i, w₀, hw₀, rfl, ?_⟩,
        q, rfl⟩)
      exact IsSameCoupon.refl _
  have hci : ∀ i, Figure.image (𝓡∂ (2 + 1)) (c i) (F i) =
      Figure.image (𝓡∂ (2 + 1)) (⇑e.symm ∘ g i) (F i) := fun i =>
    have key : ∀ p ∈ figurePoints (F i), c i =ᶠ[𝓝 p] ⇑e.symm ∘ g i := fun p hp => by
      obtain ⟨h₁, -, h₃⟩ := hreg i p hp
      filter_upwards [h₃, h₁.contMDiffAt.continuousAt.eventually (heq _ (hsupp i p hp))]
        with q hq hq'
      show c i q = e.symm (g i q)
      rw [← hq]
      show c i q = e.symm (F₀ (c i q))
      rw [← hq', e.symm_apply_apply]
    image_congr_of_eventuallyEq _ (fun z hz => key _ (Or.inl ⟨z, hz, rfl⟩)) fun w hw q =>
      (key _ (Or.inr (mem_iUnion₂.2 ⟨w, hw, q, rfl⟩))).eq_of_nhds
  have hXfig : X.graph.figure = Figure.image (𝓡∂ (2 + 1)) (⇑e.symm ∘ χ) G.figure := by
    rw [hfig, iSup_congr hci, Figure.image_diffeomorph_comp, hG]
    simp only [Figure.image_diffeomorph_comp]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_iSup, iSup_eq_iUnion, image_iUnion]
    · simp only [Prod.snd_iSup, iSup_eq_iUnion, image_iUnion]
  have hes : ∀ y, (Manifold.sphereOrientation 3).PreservesAt X.toBordismB.orientation e.symm y :=
    fun y => (he (e.symm y)).of_comp_left
      (((Manifold.sphereOrientation 3).preservesAt_id y).congr_of_eventuallyEq
        (Eventually.of_forall fun x => (e.apply_symm_apply x).symm))
      (e.contMDiff.mdifferentiable (by simp) _) (e.symm.contMDiff.mdifferentiable (by simp) _)
  exact hT.value_sphere_of_presentedVal_eq h X hX hw e he
    (e.symm.contMDiff.comp_contMDiffOn hχ) (e.symm.injective.comp_injOn hinj)
    (fun p hp => (hes _).comp (hpos p hp) ((e.symm.contMDiff _).mdifferentiableAt (by simp))
      ((hχ.contMDiffAt (isOpen_coneSlab.mem_nhds hp)).mdifferentiableAt (by simp)))
    hXfig hA hz

end BordismPresentation.ModularFunctor

end
