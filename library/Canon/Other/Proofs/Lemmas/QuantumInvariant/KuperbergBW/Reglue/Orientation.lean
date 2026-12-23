import Canon.Other.Proofs.Lemmas.Manifold.Disc.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.SplittingNode
import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt.Sides
import Canon.Other.Proofs.Lemmas.Manifold.SwapOrientation
import Canon.Other.Proofs.Manifold.BoundaryOrientation
import Canon.Other.Proofs.Manifold.Surgery.Presentation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Orientation of a reglued splitting

A homeomorphism from the manifold of a node which carries the middle surface to an embedded
surface and keeps the two sides preserves orientation as soon as, at one point, a positive frame of
the surface followed by a normal pointing from the first side to the second is positive in the
target. The normal may be given by a topological collar or, for a smoothly embedded surface, by a
vector.

## Main results

* `SplittingNode.areOrientedHomeomorphic_of_chart`: a chart of the target adapted to the surface;
* `SplittingNode.areOrientedHomeomorphic_of_collar`: a topological collar;
* `SplittingNode.areOrientedHomeomorphic_of_normal`: a smooth embedding and a normal vector.
-/

noncomputable section

open Set Filter Function Module Topology
open scoped Manifold ContDiff

namespace Canon

/-- Space as the horizontal plane times the vertical line. -/
def planeLineSplit : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (WithLp.toLp 2 ![v 0, v 1], v 2)
      invFun := fun p => WithLp.toLp 2 ![p.1 0, p.1 1, p.2]
      map_add' := fun v w => by
        refine Prod.ext ?_ (by simp)
        ext i; fin_cases i <;> simp
      map_smul' := fun c v => by
        refine Prod.ext ?_ (by simp)
        ext i; fin_cases i <;> simp
      left_inv := fun v => by ext i; fin_cases i <;> simp
      right_inv := fun p => by
        refine Prod.ext ?_ (by simp)
        ext i; fin_cases i <;> simp }

/-- The height is the last coordinate. -/
@[simp] theorem planeLineSplit_snd (v : EuclideanSpace ℝ (Fin 3)) : (planeLineSplit v).2 = v 2 :=
  rfl

/-- The standard frame of space is the frame of the plane followed by the line. -/
theorem preservesOrientation_planeLineSplit :
    PreservesOrientation planeLineSplit.toLinearEquiv.toLinearMap (euclideanOrientation 3)
      (prodOrientation (euclideanOrientation 2) realOrientation) := by
  refine preservesOrientation_of_isPositiveFrame planeLineSplit.bijective
    (isPositiveFrame_orientation_self _) (by simp [finrank_prod]) ?_
  have hf : frameMap planeLineSplit.toLinearEquiv.toLinearMap (by simp [finrank_prod])
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
        (finCongr finrank_euclideanSpace_fin.symm)) =
      prodFrame ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
          (finCongr finrank_euclideanSpace_fin.symm))
        ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)) := by
    funext k
    obtain ⟨s, rfl⟩ :=
      (prodFrameEquiv (EuclideanSpace ℝ (Fin 2)) ℝ).surjective k
    rcases s with s | s
    · obtain ⟨s, rfl⟩ := (finCongr finrank_euclideanSpace_fin.symm).surjective s
      fin_cases s <;> refine Prod.ext (PiLp.ext fun i => ?_) ?_ <;>
        [fin_cases i; skip; fin_cases i; skip] <;>
        simp [frameMap, prodFrame, planeLineSplit, prodFrameEquiv, finSumFinEquiv, Fin.ext_iff]
    · obtain ⟨s, rfl⟩ := (finCongr (finrank_self ℝ).symm).surjective s
      fin_cases s
      refine Prod.ext (PiLp.ext fun i => ?_) ?_ <;> [fin_cases i; skip] <;>
        simp [frameMap, prodFrame, planeLineSplit, prodFrameEquiv, finSumFinEquiv, Fin.ext_iff]
  rw [hf, isPositiveFrame_prodOrientation_iff]
  exact .inl ⟨isPositiveFrame_orientation_self _, isPositiveFrame_orientation_self _⟩

variable {F : ClosedOrientedManifold 2}

/-- A surface parametrised near the origin of the plane with positive differential there, read
along an orientation-preserving collar, gives a positive parametrisation of space. -/
theorem isTopologicallyOrientationPreservingAt_collarRead {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
    {oS : ManifoldOrientation (𝓡 2) S} {X : ClosedOrientedManifold 3}
    {C : S × ℝ → X.carrier} {g : EuclideanSpace ℝ (Fin 2) → S}
    (hC : ∀ q, MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C q) (hinj : Injective C)
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsOpen D) (h0 : 0 ∈ D) (hgc : ContinuousOn g D)
    (hgi : InjOn g D) (hgd : MDifferentiableAt (𝓡 2) (𝓡 2) g 0)
    (hgo : PreservesOrientation (differential (𝓡 2) (𝓡 2) g 0).toLinearMap
      (euclideanOrientation 2) (oS.orient (g 0)))
    (hCo : PreservesOrientation (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C (g 0, 0)).toLinearMap
      (prodOrientation (oS.orient (g 0)) realOrientation) (X.orientation.orient (C (g 0, 0)))) :
    IsTopologicallyOrientationPreservingAt (standardOrientation 3) X.orientation
      (fun v => C (g (planeLineSplit v).1, (planeLineSplit v).2)) 0 := by
  have hW : IsOpen ((fun v => (planeLineSplit v).1) ⁻¹' D) := hD.preimage (by fun_prop)
  refine isTopologicallyOrientationPreservingAt_of_preservesOrientation hW (by simpa using h0)
    ?_ ?_ ?_ ?_
  · refine (continuous_iff_continuousAt.2 fun q => (hC q).continuousAt).comp_continuousOn ?_
    exact (hgc.comp (by fun_prop : Continuous fun v => (planeLineSplit v).1).continuousOn
      fun v hv => hv).prodMk (by fun_prop)
  · intro v hv w hw e
    have he := Prod.ext_iff.1 (hinj e)
    exact planeLineSplit.injective (Prod.ext (hgi hv hw he.1) he.2)
  all_goals
    set P : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (ContinuousLinearMap.fst ℝ _ ℝ).comp planeLineSplit.toContinuousLinearMap
    set Z : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ _ ℝ).comp planeLineSplit.toContinuousLinearMap
    have h1 : HasMFDerivAt (𝓡 3) (𝓡 2) (g ∘ P) 0 ((differential (𝓡 2) (𝓡 2) g 0).comp P) :=
      HasMFDerivAt.comp 0 (by rw [map_zero P]; exact hgd.hasMFDerivAt)
        P.hasFDerivAt.hasMFDerivAt
    have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ) Z 0 Z := Z.hasFDerivAt.hasMFDerivAt
    have h3 := h1.prodMk h2
    have h4 : HasMFDerivAt (𝓡 3) (𝓡 3) (fun v => C (g (planeLineSplit v).1, (planeLineSplit v).2)) 0
        ((differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C (g 0, 0)).comp
          (((differential (𝓡 2) (𝓡 2) g 0).comp P).prod Z)) := by
      refine HasMFDerivAt.comp 0 ?_ h3
      show HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C (g (P 0), Z 0) _
      rw [map_zero P, map_zero Z]
      exact (hC (g 0, 0)).hasMFDerivAt
  · exact h4.mdifferentiableAt
  · rw [differential, h4.mfderiv]
    show PreservesOrientation _ (euclideanOrientation 3) _
    have hz : (planeLineSplit 0).1 = (0 : EuclideanSpace ℝ (Fin 2)) ∧
        (planeLineSplit 0).2 = (0 : ℝ) := by
      simp
    rw [hz.1, hz.2]
    have := (preservesOrientation_planeLineSplit.comp
      (hgo.prodMap (preservesOrientation_id realOrientation))).comp hCo
    convert this using 1
    exact LinearMap.ext fun v => rfl

/-- The inverse of a chart has positive differential where the chart has. -/
theorem preservesOrientation_differential_symm {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
    {oS : ManifoldOrientation (𝓡 2) S}
    {c : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {p : S} (hp : p ∈ c.source)
    (hcp : c p = 0) (hcs : MDifferentiableAt (𝓡 2) (𝓡 2) c p)
    (hcs' : MDifferentiableAt (𝓡 2) (𝓡 2) c.symm 0)
    (hco : PreservesOrientation (differential (𝓡 2) (𝓡 2) c p).toLinearMap (oS.orient p)
      (euclideanOrientation 2)) :
    PreservesOrientation (differential (𝓡 2) (𝓡 2) c.symm 0).toLinearMap (euclideanOrientation 2)
      (oS.orient p) := by
  have hcp' : c.symm 0 = p := by rw [← hcp, c.left_inv hp]
  have h0t : (0 : EuclideanSpace ℝ (Fin 2)) ∈ c.target := hcp ▸ c.map_source hp
  refine hco.symm fun v => ?_
  have h := mfderiv_comp (I := 𝓡 2) (I' := 𝓡 2) (I'' := 𝓡 2) (0 : EuclideanSpace ℝ (Fin 2))
    (hcp'.symm ▸ hcs) hcs'
  rw [(eventuallyEq_of_mem (c.open_target.mem_nhds h0t) fun w hw => c.right_inv hw :
    (c ∘ c.symm) =ᶠ[𝓝 0] id).mfderiv_eq, mfderiv_id, hcp'] at h
  exact (DFunLike.congr_fun h v).symm

/-- Around a point of an oriented surface there is a chart centred there with positive
differential and smooth inverse. -/
theorem exists_positiveChartAt {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (o : ManifoldOrientation (𝓡 2) S) (p : S) :
    ∃ c : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)), p ∈ c.source ∧ c p = 0 ∧
      MDifferentiableAt (𝓡 2) (𝓡 2) c p ∧ ContMDiffAt (𝓡 2) (𝓡 2) ∞ c.symm 0 ∧
      PreservesOrientation (differential (𝓡 2) (𝓡 2) c p).toLinearMap (o.orient p)
        (euclideanOrientation 2) := by
  have hp0 := mem_chart_source (EuclideanSpace ℝ (Fin 2)) p
  set c₀ := chartAt (EuclideanSpace ℝ (Fin 2)) p with hc₀
  obtain ⟨L, hL⟩ := exists_preservesOrientation (o.orient p) (euclideanOrientation 2)
  let T : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (Homeomorph.addRight (-(c₀ p))).trans L.toHomeomorph
  let c := c₀.trans T.toOpenPartialHomeomorph
  have hpc : p ∈ c.source := ⟨hp0, mem_univ _⟩
  have hcp : c p = 0 := by simp [c, T]
  have hcs : HasMFDerivAt (𝓡 2) (𝓡 2) c p L.toContinuousLinearMap := by
    have h1 : HasMFDerivAt (𝓡 2) (𝓡 2) c₀ p (ContinuousLinearMap.id ℝ _) := by
      have h := (mdifferentiableAt_extChartAt (I := 𝓡 2) hp0).hasMFDerivAt.congr_mfderiv
        (mfderiv_extChartAt_self (I := 𝓡 2) (x := p))
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [hc₀])
    have h2 : HasMFDerivAt (𝓡 2) (𝓡 2) (fun x => L (x + -(c₀ p))) (c₀ p) L.toContinuousLinearMap :=
      HasFDerivAt.hasMFDerivAt
        ((L.hasFDerivAt.comp (c₀ p) ((hasFDerivAt_id (c₀ p)).add_const (-(c₀ p)))).congr_fderiv
          (ContinuousLinearMap.ext fun v => rfl))
    exact (h2.comp p h1).congr_of_eventuallyEq (Eventually.of_forall fun x => rfl)
  have h0t : (0 : EuclideanSpace ℝ (Fin 2)) ∈ c.target := hcp ▸ c.map_source hpc
  have hc' : ContMDiffAt (𝓡 2) (𝓡 2) ∞ c.symm 0 := by
    have h1 : ContDiff ℝ ∞ fun w => T.symm w := by
      rw [show (fun w => T.symm w) = fun w => L.symm w + c₀ p from
        funext fun w => by simp [T, Homeomorph.addRight]]
      exact L.symm.contDiff.add contDiff_const
    exact (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p)
      h0t.2).comp 0 h1.contMDiff.contMDiffAt
  refine ⟨c, hpc, hcp, hcs.mdifferentiableAt, hc', ?_⟩
  rw [differential, hcs.mfderiv]
  exact hL

namespace SplittingNode

variable {M' M : ClosedOrientedManifold 3} [ConnectedSpace M.carrier] {N : SplittingNode M'}
  {φ : F.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ N.middle.surface.carrier} {Ψ : M'.carrier ≃ₜ M.carrier}
  {ι : F.carrier → M.carrier} {U V : Set M.carrier}
  {c : OpenPartialHomeomorph F.carrier (EuclideanSpace ℝ (Fin 2))} {p : F.carrier}

/-- The homeomorphism preserves orientation when some positive parametrisation of the target near
a point of the surface has the surface as horizontal plane and the two sides below and above. -/
theorem areOrientedHomeomorphic_of_chart
    (hφ : IsOrientationPreserving F.orientation N.middle.surface.orientation φ)
    (hι : ∀ q, Ψ (N.middle.collar (φ q, 0)) = ι q) (hU : Ψ '' closure N.middle.lowSide = U)
    (hV : Ψ '' N.middle.lowSideᶜ = V) (hp : p ∈ c.source) (hcp : c p = 0)
    (hcs : MDifferentiableAt (𝓡 2) (𝓡 2) c p) (hcs' : MDifferentiableAt (𝓡 2) (𝓡 2) c.symm 0)
    (hco : PreservesOrientation (differential (𝓡 2) (𝓡 2) c p).toLinearMap
      (F.orientation.orient p) (euclideanOrientation 2))
    (K : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M.carrier) (h0 : 0 ∈ K.source)
    (hfix : ∀ v ∈ K.source, v 2 = 0 → K v = ι (c.symm (planeLineSplit v).1))
    (hKU : ∀ v ∈ K.source, K v ∈ U → v 2 ≤ 0) (hKV : ∀ v ∈ K.source, K v ∈ V → 0 ≤ v 2)
    (hK : IsTopologicallyOrientationPreservingAt (standardOrientation 3) M.orientation K 0) :
    AreOrientedHomeomorphic M'.orientation M.orientation := by
  have : ConnectedSpace M'.carrier := Ψ.symm.surjective.connectedSpace Ψ.symm.continuous
  have h0t : (0 : EuclideanSpace ℝ (Fin 2)) ∈ c.target := hcp ▸ c.map_source hp
  have hcp' : c.symm 0 = p := by rw [← hcp, c.left_inv hp]
  have hgo : PreservesOrientation (differential (𝓡 2) (𝓡 2) (φ ∘ c.symm) 0).toLinearMap
      (euclideanOrientation 2) (N.middle.surface.orientation.orient ((φ ∘ c.symm) 0)) := by
    rw [differential, mfderiv_comp 0 (φ.mdifferentiable (by simp) _) hcs']
    rw [show (φ ∘ c.symm) (0 : EuclideanSpace ℝ (Fin 2)) = φ (c.symm 0) from rfl]
    exact (preservesOrientation_differential_symm hp hcp hcs hcs' hco).comp
      (hcp' ▸ hφ (c.symm 0))
  have hgd : MDifferentiableAt (𝓡 2) (𝓡 2) (φ ∘ c.symm) 0 :=
    (φ.mdifferentiable (by simp) _).comp 0 hcs'
  have hgi : InjOn (φ ∘ c.symm) c.target :=
    φ.injective.comp_injOn c.symm.injOn
  have hgc : ContinuousOn (φ ∘ c.symm) c.target :=
    φ.continuous.comp_continuousOn c.continuousOn_symm
  have hK' := isTopologicallyOrientationPreservingAt_collarRead (g := φ ∘ c.symm)
    (fun q => N.middle.isLocalDiffeomorph.mdifferentiable (by simp) q) N.middle.injective
    c.open_target h0t hgc hgi hgd hgo (N.middle.preservesOrientation _)
  set K' := fun v => N.middle.collar ((φ ∘ c.symm) (planeLineSplit v).1, (planeLineSplit v).2)
  have hW : IsOpen ((fun v => (planeLineSplit v).1) ⁻¹' c.target) :=
    c.open_target.preimage (by fun_prop)
  refine ⟨Ψ, (IsTopologicallyOrientationPreservingAt.of_sameSides (i := (2 : Fin 3)) hW
    (by simpa using h0t) ?_ ?_ h0 isOpen_univ (mem_univ _) Ψ.continuous.continuousOn
    Ψ.injective.injOn ?_ ?_ ?_ hK' hK).isTopologicallyOrientationPreserving Ψ.continuous
    Ψ.injective⟩
  · exact N.middle.isLocalDiffeomorph.contMDiff.continuous.comp_continuousOn
      ((hgc.comp (by fun_prop : Continuous fun v => (planeLineSplit v).1).continuousOn
        fun v hv => hv).prodMk (by fun_prop))
  · intro v hv w hw e
    have he := Prod.ext_iff.1 (N.middle.injective e)
    exact planeLineSplit.injective (Prod.ext (hgi hv hw he.1) he.2)
  · intro v hv hvK hv2
    show Ψ (N.middle.collar (φ (c.symm (planeLineSplit v).1), (planeLineSplit v).2)) = K v
    rw [planeLineSplit_snd, hv2, hι, hfix v hvK hv2]
  all_goals intro v hv hv2 w hw e
  all_goals
    have hz : w 2 ≠ 0 := by
      intro h
      rw [hfix w hw h, ← hι] at e
      have := congrArg Prod.snd (N.middle.injective (Ψ.injective e))
      simp only [planeLineSplit_snd] at this
      linarith
  · refine (hKU w hw (e.symm ▸ hU ▸ mem_image_of_mem Ψ ?_)).lt_of_ne hz
    exact subset_closure (Or.inr ⟨_, ⟨mem_univ _, by simpa using hv2⟩, rfl⟩)
  · refine (hKV w hw (e.symm ▸ hV ▸ mem_image_of_mem Ψ ?_)).lt_of_ne' hz
    rw [N.middle.compl_lowSide]
    exact Or.inr (Or.inr ⟨_, ⟨mem_univ _, by simpa using hv2⟩, rfl⟩)

/-- The homeomorphism preserves orientation when a topological collar of the surface from the
first side to the second is positive at one point. -/
theorem areOrientedHomeomorphic_of_collar
    (hφ : IsOrientationPreserving F.orientation N.middle.surface.orientation φ)
    (hι : ∀ q, Ψ (N.middle.collar (φ q, 0)) = ι q) (hU : Ψ '' closure N.middle.lowSide = U)
    (hV : Ψ '' N.middle.lowSideᶜ = V) (hp : p ∈ c.source) (hcp : c p = 0)
    (hcs : MDifferentiableAt (𝓡 2) (𝓡 2) c p) (hcs' : MDifferentiableAt (𝓡 2) (𝓡 2) c.symm 0)
    (hco : PreservesOrientation (differential (𝓡 2) (𝓡 2) c p).toLinearMap
      (F.orientation.orient p) (euclideanOrientation 2))
    {C : F.carrier × ℝ → M.carrier} (hC : IsOpenEmbedding C) (hC0 : ∀ q, C (q, 0) = ι q)
    (hCU : ∀ q t, C (q, t) ∈ U → t ≤ 0) (hCV : ∀ q t, C (q, t) ∈ V → 0 ≤ t)
    (hK : IsTopologicallyOrientationPreservingAt (standardOrientation 3) M.orientation
      (fun v => C (c.symm (planeLineSplit v).1, (planeLineSplit v).2)) 0) :
    AreOrientedHomeomorphic M'.orientation M.orientation := by
  have : Nonempty (F.carrier × ℝ) := ⟨(p, 0)⟩
  refine areOrientedHomeomorphic_of_chart hφ hι hU hV hp hcp hcs hcs' hco
    ((planeLineSplit.toHomeomorph.toOpenPartialHomeomorph.trans
      (c.symm.prod (OpenPartialHomeomorph.refl ℝ))).trans (hC.toOpenPartialHomeomorph C))
    ?_ (fun v hv hv2 => ?_) (fun v _ h => hCU _ _ h) (fun v _ h => hCV _ _ h) hK
  · simpa [← hcp] using c.map_source hp
  · show C (c.symm (planeLineSplit v).1, (planeLineSplit v).2) = _
    rw [planeLineSplit_snd, hv2, hC0]

/-- The homeomorphism preserves orientation when the surface is smoothly embedded and at one point
a vector pointing from the first side to the second, put before a positive frame of the surface,
gives a positive frame of the target. -/
theorem areOrientedHomeomorphic_of_normal
    (hφ : IsOrientationPreserving F.orientation N.middle.surface.orientation φ)
    (hι : ∀ q, Ψ (N.middle.collar (φ q, 0)) = ι q) (hU : Ψ '' closure N.middle.lowSide = U)
    (hV : Ψ '' N.middle.lowSideᶜ = V) (hs : ContMDiff (𝓡 2) (𝓡 3) ∞ ι) (p : F.carrier)
    {ν : EuclideanSpace ℝ (Fin 3)}
    (hνV : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (extChartAt (𝓡 3) (ι p)).symm (extChartAt (𝓡 3) (ι p) (ι p) + t • ν) ∈ V \ U)
    (hνU : ∀ᶠ t : ℝ in 𝓝[<] 0,
      (extChartAt (𝓡 3) (ι p)).symm (extChartAt (𝓡 3) (ι p) (ι p) + t • ν) ∈ U \ V)
    (hνo : PreservesOrientation (normalFirstMap (𝓡 3) (𝓡 2) ι p ν).toLinearMap
      (prodOrientation realOrientation (F.orientation.orient p))
      (M.orientation.orient (ι p))) :
    AreOrientedHomeomorphic M'.orientation M.orientation := by
  obtain ⟨c, hpc, hcp, hcs, hc', hco⟩ := exists_positiveChartAt F.orientation p
  have h0t : (0 : EuclideanSpace ℝ (Fin 2)) ∈ c.target := hcp ▸ c.map_source hpc
  have hcs' : MDifferentiableAt (𝓡 2) (𝓡 2) c.symm 0 := hc'.mdifferentiableAt (by simp)
  have hgo := preservesOrientation_differential_symm hpc hcp hcs hcs' hco
  have hcp' : c.symm 0 = p := by rw [← hcp, c.left_inv hpc]
  -- the chart of the target
  set ψ := chartAt (EuclideanSpace ℝ (Fin 3)) (ι p)
  have hψ : ι p ∈ ψ.source := mem_chart_source _ _
  set P : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.fst ℝ _ ℝ).comp planeLineSplit.toContinuousLinearMap with hPdef
  set Z : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ _ ℝ).comp planeLineSplit.toContinuousLinearMap with hZdef
  set D := differential (𝓡 2) (𝓡 3) ι p
  set B := differential (𝓡 2) (𝓡 2) c.symm 0
  set f := fun v => ψ (ι (c.symm (P v))) + Z v • ν with hfdef
  set A₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (D.comp (B.comp P)) + Z.smulRight ν
  have hA : PreservesOrientation A₀.toLinearMap (euclideanOrientation 3)
      (M.orientation.orient (ι p)) := by
    have h := ((preservesOrientation_planeLineSplit.comp
      (hgo.prodMap (preservesOrientation_id realOrientation))).comp
      ((preservesOrientation_prodComm_line_plane (finrank_self ℝ) finrank_euclideanSpace_fin
        realOrientation (F.orientation.orient p)).symm
          (B := (LinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).toLinearMap)
          fun y => rfl)).comp hνo
    refine cast (congrArg (fun X => PreservesOrientation X (euclideanOrientation 3)
      (M.orientation.orient (ι p))) (LinearMap.ext fun v => ?_)) h
    show Z v • ν + D (B (P v)) = D (B (P v)) + Z v • ν
    exact add_comm _ _
  let A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (LinearEquiv.ofBijective A₀.toLinearMap hA.bijective).toContinuousLinearEquiv
  have hgm : ContMDiffAt (𝓡 2) (𝓡 3) ∞ (fun w => ψ (ι (c.symm w))) 0 := by
    have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ ψ (ι p) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hψ
    exact ContMDiffAt.comp 0 (g := ψ) (hcp'.symm ▸ h1) ((hs _).comp 0 hc')
  have hgD : HasFDerivAt (fun w => ψ (ι (c.symm w))) (D.comp B) 0 := by
    have h := (HasMFDerivAt.comp 0 (hcp'.symm ▸ (hs.mdifferentiableAt (by simp)).hasMFDerivAt :
      HasMFDerivAt (𝓡 2) (𝓡 3) ι (c.symm 0) D) hcs'.hasMFDerivAt).2
    simp [writtenInExtChartAt, hcp', chartAt_self_eq, mfld_simps, Function.comp_def] at h
    exact hasFDerivWithinAt_univ.1 h
  have hfd : HasFDerivAt f (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) 0 := by
    have h1 : HasFDerivAt (fun v => ψ (ι (c.symm (P v)))) ((D.comp B).comp P) 0 :=
      HasFDerivAt.comp 0 (g := fun w => ψ (ι (c.symm w))) (f := P)
        (by rw [map_zero P]; exact hgD) P.hasFDerivAt
    exact h1.add (Z.hasFDerivAt.smul_const ν)
  have hfc : ContDiffAt ℝ ∞ f 0 := by
    have h1 : ContDiffAt ℝ ∞ (fun v => ψ (ι (c.symm (P v)))) 0 :=
      ContDiffAt.comp 0 (g := fun w => ψ (ι (c.symm w))) (f := P)
        (by rw [map_zero P]; exact contMDiffAt_iff_contDiffAt.1 hgm)
        P.contDiff.contDiffAt
    exact h1.add (Z.contDiff.contDiffAt.smul contDiffAt_const)
  let e := hfc.toOpenPartialHomeomorph f hfd (by simp)
  have he : ∀ v, e v = f v := fun v => rfl
  let K₀ := e.trans ψ.symm
  have hf0 : f 0 = ψ (ι p) := by
    show ψ (ι (c.symm (P 0))) + Z 0 • ν = _
    rw [map_zero P, map_zero Z, hcp', zero_smul, add_zero]
  have h00 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ K₀.source :=
    ⟨hfc.mem_toOpenPartialHomeomorph_source hfd (by simp),
      show f 0 ∈ ψ.target from hf0 ▸ ψ.map_source hψ⟩
  have hK00 : K₀ 0 = ι p := by
    show ψ.symm (f 0) = _
    rw [hf0, ψ.left_inv hψ]
  have hfixK : ∀ v ∈ K₀.source, Z v = 0 → ι (c.symm (P v)) ∈ ψ.source →
      K₀ v = ι (c.symm (P v)) := fun v _ hv2 h => by
    show ψ.symm (f v) = _
    simp [f, hv2, ψ.left_inv h]
  -- the surface and the two sides
  have hιeq : ι = fun q => Ψ (N.middle.collar (φ q, 0)) := funext fun q => (hι q).symm
  have hιc : Continuous ι := hs.continuous
  have hιi : Injective ι := fun a b h => by
    rw [← hι, ← hι] at h
    exact φ.injective (congrArg Prod.fst (N.middle.injective (Ψ.injective h)))
  have hιe : IsEmbedding ι := (hιc.isClosedEmbedding hιi).isEmbedding
  have hr : U ∩ V ⊆ range ι := by
    rw [← hU, ← hV, ← image_inter Ψ.injective, ← Set.sdiff_eq]
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ frontier N.middle.lowSide := by rwa [N.middle.isOpen_lowSide.frontier_eq]
    rw [N.middle.closure_lowSide.1] at hx'
    obtain ⟨⟨q, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩ := hx'
    exact ⟨φ.symm q, by rw [← hι, φ.apply_symm_apply]⟩
  have hUc : IsClosed U := hU ▸ Ψ.isClosedMap _ isClosed_closure
  have hVc : IsClosed V := hV ▸ Ψ.isClosedMap _ N.middle.isOpen_lowSide.isClosed_compl
  have hcov : ∀ x, x ∈ U ∨ x ∈ V := fun x => by
    rw [← hU, ← hV]
    obtain ⟨y, rfl⟩ := Ψ.surjective x
    by_cases hy : y ∈ N.middle.lowSide
    exacts [.inl (mem_image_of_mem _ (subset_closure hy)), .inr (mem_image_of_mem _ hy)]
  -- a small ball
  set R := K₀.source ∩ (P ⁻¹' c.target ∩ (fun v => c.symm (P v)) ⁻¹' (ι ⁻¹' ψ.source))
  have hR : R ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 3)) := by
    have hP : Tendsto P (𝓝 0) (𝓝 0) := P.continuous.tendsto' 0 0 (map_zero P)
    refine inter_mem (K₀.open_source.mem_nhds h00)
      (inter_mem (hP (c.open_target.mem_nhds h0t)) ?_)
    have h1 : Tendsto (fun v => ι (c.symm (P v))) (𝓝 0) (𝓝 (ι p)) := by
      have := ((hιc.tendsto _).comp (c.continuousAt_symm h0t).tendsto).comp hP
      rwa [hcp'] at this
    exact h1 (ψ.open_source.mem_nhds hψ)
  obtain ⟨ε, hε, hεR⟩ := Metric.mem_nhds_iff.1 hR
  let lift : F.carrier → EuclideanSpace ℝ (Fin 3) := fun q => planeLineSplit.symm (c q, 0)
  have hS : IsOpen (c.source ∩ lift ⁻¹' Metric.ball 0 ε) :=
    (planeLineSplit.symm.continuous.comp_continuousOn (c.continuousOn.prodMk continuousOn_const)
      ).isOpen_inter_preimage c.open_source Metric.isOpen_ball
  obtain ⟨O, hO, hOeq⟩ := hιe.isInducing.isOpen_iff.1 hS
  have hpO : ι p ∈ O := by
    have : p ∈ ι ⁻¹' O := by
      rw [hOeq]
      exact ⟨hpc, by
        simp [lift, hcp, hε, show ((0, 0) : EuclideanSpace ℝ (Fin 2) × ℝ) = 0 from rfl]⟩
    exact this
  obtain ⟨δ, hδ, hδR⟩ := Metric.mem_nhds_iff.1 (inter_mem (Metric.ball_mem_nhds _ hε)
    ((K₀.continuousAt h00).preimage_mem_nhds (hO.mem_nhds (hK00.symm ▸ hpO))))
  have hsub : Metric.ball 0 δ ⊆ K₀.source := fun v hv => (hεR (hδR hv).1).1
  have hlev : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) δ, K₀ v ∈ range ι → Z v = 0 := by
    rintro v hv ⟨q, hq⟩
    have hqS : q ∈ c.source ∩ lift ⁻¹' Metric.ball 0 ε := by
      rw [← hOeq]
      show ι q ∈ O
      rw [hq]
      exact (hδR hv).2
    have hPl : P (lift q) = c q := by simp [P, lift]
    have hZl : Z (lift q) = 0 := by simp [Z, lift]
    have hw := hfixK (lift q) (hεR hqS.2).1 hZl (hεR hqS.2).2.2
    rw [hPl, c.left_inv hqS.1, hq] at hw
    rw [← K₀.injOn (hεR hqS.2).1 (hsub hv) hw]
    exact hZl
  have hray : ∀ t : ℝ, K₀ (planeLineSplit.symm (0, t)) = ψ.symm (ψ (ι p) + t • ν) := fun t => by
    show ψ.symm (f (planeLineSplit.symm (0, t))) = _
    have h2 : planeLineSplit.symm ((0 : EuclideanSpace ℝ (Fin 2)), t) 2 = t :=
      congrArg Prod.snd (planeLineSplit.apply_symm_apply (0, t))
    simp [f, P, Z, hcp', h2]
  have hlim : Tendsto (fun t : ℝ => planeLineSplit.symm (0, t)) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun t : ℝ => planeLineSplit.symm (0, t)).tendsto' 0 0
      (by simp [show ((0, 0) : EuclideanSpace ℝ (Fin 2) × ℝ) = 0 from rfl])
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, CompTriple.comp_eq] at hνV hνU
  have hside : ∀ (H : Set (EuclideanSpace ℝ (Fin 3))) (l : Filter ℝ) [NeBot l]
      (X Y : Set M.carrier),
      Convex ℝ H → (∀ v ∈ H, Z v ≠ 0) → (l ≤ 𝓝 0) →
      (∀ᶠ t in l, planeLineSplit.symm (0, t) ∈ H) → IsClosed X → IsClosed Y →
      (∀ x, x ∈ X ∨ x ∈ Y) → X ∩ Y ⊆ range ι →
      (∀ᶠ t in l, ψ.symm (ψ (ι p) + t • ν) ∈ X \ Y) →
      ∀ v ∈ Metric.ball 0 δ ∩ H, K₀ v ∉ Y := by
    intro H l _ X Y hH hHz hl hHl hXc hYc hXY hXYr hev v hv
    obtain ⟨t, ht1, ht2, ht3⟩ := (hev.and (hHl.and
      ((hlim.mono_left hl).eventually (Metric.ball_mem_nhds _ hδ)))).exists
    have hpre : IsPreconnected (K₀ '' (Metric.ball 0 δ ∩ H)) :=
      ((convex_ball _ _).inter hH).isPreconnected.image _
        (K₀.continuousOn.mono (inter_subset_left.trans hsub))
    have hoff : K₀ '' (Metric.ball 0 δ ∩ H) ⊆ Yᶜ ∪ Xᶜ := by
      rintro _ ⟨w, hw, rfl⟩
      rcases hXY (K₀ w) with h | h
      · exact .inl fun h' => hHz w hw.2 (hlev w hw.1 (hXYr ⟨h, h'⟩))
      · exact .inr fun h' => hHz w hw.2 (hlev w hw.1 (hXYr ⟨h', h⟩))
    exact hpre.subset_left_of_subset_union hYc.isOpen_compl hXc.isOpen_compl
      (disjoint_left.2 fun x h h' => (hXY x).elim h' h) hoff
      ⟨_, mem_image_of_mem _ ⟨ht3, ht2⟩, by rw [hray]; exact ht1.2⟩ (mem_image_of_mem _ hv)
  have hZeq : ∀ v, Z v = v 2 := fun v => rfl
  refine areOrientedHomeomorphic_of_chart hφ hι hU hV hpc hcp hcs hcs' hco
    (K₀.restrOpen (Metric.ball 0 δ) Metric.isOpen_ball) ⟨h00, Metric.mem_ball_self hδ⟩
    (fun v hv hv2 => ?_) (fun v hv h => ?_) (fun v hv h => ?_) ?_
  · exact hfixK v hv.1 hv2 (hεR (hδR hv.2).1).2.2
  · by_contra hlt
    refine hside {w | 0 < Z w} (𝓝[>] 0) V U (convex_halfSpace_gt Z.isLinear 0)
      (fun w hw => ne_of_gt hw) nhdsWithin_le_nhds ?_ hVc hUc (fun x => (hcov x).symm)
      (by rwa [inter_comm]) hνV v ⟨hv.2, not_le.1 hlt⟩ h
    filter_upwards [self_mem_nhdsWithin] with t ht using by simpa [Z] using ht
  · by_contra hlt
    refine hside {w | Z w < 0} (𝓝[<] 0) U V (convex_halfSpace_lt Z.isLinear 0)
      (fun w hw => ne_of_lt hw) nhdsWithin_le_nhds ?_ hUc hVc hcov hr hνU v
      ⟨hv.2, not_le.1 hlt⟩ h
    filter_upwards [self_mem_nhdsWithin] with t ht using by simpa [Z] using ht
  · refine ⟨A, ?_, ?_⟩
    · show PreservesOrientation A₀.toLinearMap (euclideanOrientation 3) _
      rw [show (K₀.restrOpen (Metric.ball 0 δ) Metric.isOpen_ball) 0 = ι p from hK00]
      exact hA
    have hAf : HasFDerivAt (fun v => A.symm (f v))
        ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) 0 :=
      (A.symm.hasFDerivAt.comp 0 hfd).congr_fderiv
        (ContinuousLinearMap.ext fun v => A.symm_apply_apply v)
    have hAc : ∀ᶠ v in 𝓝 0, ContinuousAt (fun v => A.symm (f v)) v :=
      (eventually_mem_set.2 (K₀.open_source.mem_nhds h00)).mono fun v hv =>
        A.symm.continuous.continuousAt.comp (e.continuousAt hv.1)
    have hdeg := (isOrientationPreservingAt_iff_det_pos hAf hAc).2
      (by simp [ContinuousLinearMap.det])
    simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, CompTriple.comp_eq, chartAt_self_eq,
      OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm, id_eq]
    rw [isOrientationPreservingAt_iff] at hdeg ⊢
    refine hdeg.congr (eventuallyEq_of_mem (K₀.open_source.mem_nhds h00) fun v hv => ?_)
    show A.symm (f v) = A.symm (chartAt _ (K₀ 0) (ψ.symm (f v)))
    rw [hK00]
    exact congrArg A.symm (ψ.right_inv hv.2).symm

end SplittingNode

end Canon

end
