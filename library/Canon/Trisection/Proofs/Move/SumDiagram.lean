/-
The diagram of a sum of trisections.
-/
import Canon.Lemmas.HandleCalculus.Proofs.AdaptedBall.Replace
import Canon.Lemmas.HandleCalculus.Proofs.Diagram.Assembly
import Canon.Trisection.Moves
import Canon.Trisection.Proofs.Loose.Sum
import Canon.Trisection.Proofs.Move.Colour
import Canon.Trisection.Proofs.Move.LocalSurfaceMap
import Canon.Trisection.Proofs.Move.PlaneChart
import Canon.Trisection.Proofs.Move.SystemDiagram

/-!
# The diagram of a sum of trisections

When two trisections with diagrams are summed along trisection charts whose discs avoid the
curves, the two maps of the sum restrict to the surfaces and carry the curves to a diagram of
the sum.  This diagram is the connected sum of the two diagrams in the sense of
`Trisection.IsStabilisation`, for any second summand.

## Main definitions and results

* `HandleCalculus.IsSumMaps`: the data of a connected sum of diagrams.
* `HandleCalculus.exists_sumDiagram`: the diagram of a sum.
-/

open Set Function Metric Filter Topology Canon
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The diagram `T'` is the connected sum of `T` and `T₀` along the discs `e`, `e₀`, by the maps
`f`, `f₀`. -/
structure IsSumMaps (T T₀ T' : Trisection.Diagram) (e : ℂ → T.surface.carrier)
    (e₀ : ℂ → T₀.surface.carrier) (f : T.surface.carrier → T'.surface.carrier)
    (f₀ : T₀.surface.carrier → T'.surface.carrier) : Prop where
  /-- The first disc is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding e
  /-- The first disc is smooth. -/
  smoothDisc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ e
  /-- The second disc is an open embedding. -/
  isOpenEmbedding₀ : IsOpenEmbedding e₀
  /-- The second disc is smooth. -/
  smoothDisc₀ : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ e₀
  /-- The first disc meets no curve. -/
  disjoint : ∀ c, Disjoint (e '' closedBall 0 2) (T.system c)
  /-- The second disc meets no curve. -/
  disjoint₀ : ∀ c, Disjoint (e₀ '' closedBall 0 2) (T₀.system c)
  /-- The first map is a local diffeomorphism off the disc. -/
  smooth : IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ f (e '' closedBall 0 (1 / 2))ᶜ
  /-- The second map is a local diffeomorphism off the disc. -/
  smooth₀ : IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ f₀ (e₀ '' closedBall 0 (1 / 2))ᶜ
  /-- The first map preserves orientation. -/
  preserves : ∀ x ∉ e '' closedBall 0 (1 / 2),
    T.surface.orientation.PreservesAt T'.surface.orientation f x
  /-- The second map preserves orientation. -/
  preserves₀ : ∀ x ∉ e₀ '' closedBall 0 (1 / 2),
    T₀.surface.orientation.PreservesAt T'.surface.orientation f₀ x
  /-- The first map is injective off the disc. -/
  injOn : InjOn f (e '' closedBall 0 (1 / 2))ᶜ
  /-- The second map is injective off the disc. -/
  injOn₀ : InjOn f₀ (e₀ '' closedBall 0 (1 / 2))ᶜ
  /-- The two parts cover the surface. -/
  cover : f '' (e '' closedBall 0 (1 / 2))ᶜ ∪ f₀ '' (e₀ '' closedBall 0 (1 / 2))ᶜ = univ
  /-- On the annuli they are glued by the inverse. -/
  glue : ∀ z : ℂ, 1 / 2 < ‖z‖ → ‖z‖ < 2 → f (e z) = f₀ (e₀ z⁻¹)
  /-- They meet only on the annuli. -/
  overlap : ∀ x ∉ e '' closedBall 0 (1 / 2), ∀ y ∉ e₀ '' closedBall 0 (1 / 2), f x = f₀ y →
    ∃ z : ℂ, 1 / 2 < ‖z‖ ∧ ‖z‖ < 2 ∧ e z = x ∧ e₀ z⁻¹ = y
  /-- The curves are those of the two summands. -/
  system_eq : ∀ c, T'.system c = f '' T.system c ∪ f₀ '' T₀.system c

/-- A connected sum with a standard stabilising diagram is a stabilisation. -/
theorem IsSumMaps.isStabilisation {T T₀ T' : Trisection.Diagram} {e : ℂ → T.surface.carrier}
    {e₀ : ℂ → T₀.surface.carrier} {f : T.surface.carrier → T'.surface.carrier}
    {f₀ : T₀.surface.carrier → T'.surface.carrier} (h : IsSumMaps T T₀ T' e e₀ f f₀)
    (h₀ : Trisection.IsStandardStabilising T₀) : Trisection.IsStabilisation T T' :=
  ⟨T₀, e, e₀, f, f₀, h₀, h.isOpenEmbedding, h.smoothDisc, h.isOpenEmbedding₀, h.smoothDisc₀,
    h.disjoint, h.disjoint₀, h.smooth, h.smooth₀, h.preserves, h.preserves₀, h.injOn, h.injOn₀,
    h.cover, h.glue, h.overlap, h.system_eq⟩

section Curves

variable {F G : Type} [TopologicalSpace F] [ChartedSpace E2 F] [TopologicalSpace G]
  [ChartedSpace E2 G] {f : F → G} {U : Set F}

/-- The image of an embedded circle under a local diffeomorphism injective on a set that
contains it is an embedded circle. -/
theorem isSmoothEmbedding_comp_of_localDiffeomorphOn [IsManifold (𝓡 2) ∞ F]
    [IsManifold (𝓡 2) ∞ G] [T2Space G] (o : ManifoldOrientation (𝓡 2) G)
    (hd : IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ f U) (hi : InjOn f U) {a : Circle → F}
    (ha : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ a) (hU : range a ⊆ U) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (f ∘ a) := by
  obtain ⟨γ, hγ⟩ := exists_curve_map hd hi (SimpleClosedCurve.ofCircle a ha)
    (by rwa [SimpleClosedCurve.range_ofCircle])
  obtain ⟨g, hg, hgγ⟩ := γ.exists_isSmoothEmbedding_circle o
  suffices e : g = f ∘ a from e ▸ hg
  funext u
  obtain ⟨θ, -, rfl⟩ := Circle.surjOn_exp_neg_pi_pi (mem_univ u)
  have h1 := (hgγ (θ / (2 * π))).trans (hγ _)
  rw [show 2 * π * (θ / (2 * π)) = θ by field_simp] at h1
  refine h1.trans ?_
  show f (a _) = f (a _)
  rw [show 2 * π * (θ / (2 * π)) = θ by field_simp]

/-- The velocities of the images of two curves are independent with those of the curves. -/
theorem linearIndependent_velocity_comp {a b : Circle → F}
    (ha : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ a)
    (hb : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ b) {s t : ℝ}
    (hf : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f (a (Circle.exp s)))
    (e : a (Circle.exp s) = b (Circle.exp t))
    (h : LinearIndependent ℝ ![Trisection.velocity a s, Trisection.velocity b t]) :
    LinearIndependent ℝ ![Trisection.velocity (f ∘ a) s, Trisection.velocity (f ∘ b) t] := by
  set L : E2 →L[ℝ] E2 := mfderiv (𝓡 2) (𝓡 2) f (a (Circle.exp s)) with hL
  have hv : ∀ (d : Circle → F) (u : ℝ), Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ d →
      d (Circle.exp u) = a (Circle.exp s) →
      Trisection.velocity (f ∘ d) u = L (Trisection.velocity d u) := fun d u hd hu => by
    have h1 : MDifferentiableAt 𝓘(ℝ) (𝓡 2) (fun θ : ℝ => d (Circle.exp θ)) u :=
      ((hd.contMDiff.comp (contMDiff_circleExp (m := ∞))).mdifferentiable (by simp)) u
    have h2 := mfderiv_comp (I := 𝓘(ℝ)) (I' := 𝓡 2) (I'' := 𝓡 2) (g := f)
      (f := fun θ : ℝ => d (Circle.exp θ)) u (hu ▸ hf.mdifferentiableAt (by simp)) h1
    refine (DFunLike.congr_fun h2 (1 : ℝ)).trans ?_
    rw [hL, ← hu]
    rfl
  rw [hv a s ha rfl, hv b t hb e.symm,
    show ![L (Trisection.velocity a s), L (Trisection.velocity b t)] =
      L.toLinearMap ∘ ![Trisection.velocity a s, Trisection.velocity b t] from
      funext fun i => by fin_cases i <;> rfl]
  exact h.map' _ (LinearMap.ker_eq_bot.2 (hf.bijective_mfderiv (by simp)).1)

end Curves

section Part

variable {S S' : Manifold.OrientedManifold.{0} (𝓡 2)} {X X' : Manifold.OrientedManifold.{0} (𝓡 4)}
  {Φ : S.carrier × E2 → X.carrier} {Φ' : S'.carrier × E2 → X'.carrier}
  {P : Fin 3 → Set X.carrier} {P' : Fin 3 → Set X'.carrier} {j : X.carrier → X'.carrier}
  {p : S.carrier}

/-- A map of manifolds keeping the pieces off a point of the core restricts to the cores. -/
theorem exists_surfaceMap [Nonempty S'.carrier] (h : IsSectorTube P Φ) (h' : IsSectorTube P' Φ')
    (hpr : (S.orientation.prod (Manifold.Orientation.euclidean 2)).Preserves X.orientation Φ)
    (hpr' : (S'.orientation.prod (Manifold.Orientation.euclidean 2)).Preserves X'.orientation Φ')
    (hl : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ j {Φ (p, 0)}ᶜ) (hi : InjOn j {Φ (p, 0)}ᶜ)
    (hor : ∀ x, x ≠ Φ (p, 0) → X.orientation.PreservesAt X'.orientation j x)
    (hmem : ∀ x, x ≠ Φ (p, 0) → ∀ c, j x ∈ P' c ↔ x ∈ P c) :
    ∃ f : S.carrier → S'.carrier, (∀ x, x ≠ p → Φ' (f x, 0) = j (Φ (x, 0))) ∧
      IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ f {p}ᶜ ∧
      (∀ x, x ≠ p → S.orientation.PreservesAt S'.orientation f x) ∧ InjOn f {p}ᶜ := by
  have hne : ∀ x, x ≠ p → Φ (x, (0 : E2)) ≠ Φ (p, 0) := fun x hx e =>
    hx (congrArg Prod.fst (h.isOpenEmbedding.injective e))
  have hex : ∀ x, ∃ y, x ≠ p → Φ' (y, 0) = j (Φ (x, 0)) := fun x => by
    by_cases hx : x = p
    · exact ⟨Classical.arbitrary _, fun h1 => absurd hx h1⟩
    · have hm : j (Φ (x, 0)) ∈ ⋂ c, P' c := mem_iInter.2 fun c => (hmem _ (hne x hx) c).2
        (mem_iInter.1 (h.iInter_eq.ge ⟨(x, 0), ⟨mem_univ _, rfl⟩, rfl⟩) c)
      obtain ⟨⟨y, w⟩, ⟨-, rfl : w = 0⟩, hy⟩ := h'.iInter_eq.subset hm
      exact ⟨y, fun _ => hy⟩
  choose f hf using hex
  have hev : ∀ x, x ≠ p → ∀ᶠ z in 𝓝 x, j (Φ (z, 0)) = Φ' (f z, 0) := fun x hx =>
    eventually_of_mem (isOpen_compl_singleton.mem_nhds hx) fun z hz => (hf z hz).symm
  refine ⟨f, hf, fun x => isLocalDiffeomorphAt_surfaceMap h h' (hl ⟨_, hne x.1 x.2⟩) (hev x.1 x.2),
    fun x hx => preservesAt_surfaceMap h h' (hl ⟨_, hne x hx⟩) (hev x hx) hpr hpr'
      (hor _ (hne x hx)) (eventually_of_mem (isOpen_compl_singleton.mem_nhds (hne x hx))
        fun z hz c hc => (hmem z hz c).2 hc),
    fun x hx y hy e => congrArg Prod.fst (h.isOpenEmbedding.injective
      (hi (hne x hx) (hne y hy) (by rw [← hf x hx, ← hf y hy, e])))⟩

/-- A disc of a face is carried to one of the new face. -/
theorem BoundsFaceDisc.comp_map (h : IsSectorTube P Φ) {f : S.carrier → S'.carrier}
    (hf : ∀ x, x ≠ p → Φ' (f x, 0) = j (Φ (x, 0)))
    (hl : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ j {Φ (p, 0)}ᶜ) (hi : InjOn j {Φ (p, 0)}ᶜ)
    (hmem : ∀ x, x ≠ Φ (p, 0) → ∀ c, j x ∈ P' c ↔ x ∈ P c) {c : Fin 3} {a : Circle → S.carrier}
    (ha : BoundsFaceDisc P Φ c a) (hp : p ∉ range a) : BoundsFaceDisc P' Φ' c (f ∘ a) := by
  obtain ⟨F, hF, hFr, hFb, hFa⟩ := ha
  have hne : ∀ z, F z ≠ Φ (p, 0) := fun z e => by
    have hz : ‖(z : ℂ)‖ = 1 := (hFb z).1 (e ▸
      mem_iInter.1 (h.iInter_eq.ge ⟨(p, 0), ⟨mem_univ _, rfl⟩, rfl⟩) (c + 1))
    let u : Circle := ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
    exact hp ⟨u, congrArg Prod.fst (h.isOpenEmbedding.injective ((hFa z u rfl).symm.trans e))⟩
  have hjc : Continuous (j ∘ F) := continuous_iff_continuousAt.2 fun z =>
    ContinuousAt.comp (g := j) (f := F) (hl ⟨_, hne z⟩).contMDiffAt.continuousAt
      hF.continuous.continuousAt
  refine ⟨j ∘ F, (hjc.isClosedEmbedding fun a b e => hF.injective
      (hi (hne a) (hne b) e)).isEmbedding,
    range_subset_iff.2 fun z => ⟨(hmem _ (hne z) _).2 (hFr (mem_range_self z)).1,
      (hmem _ (hne z) _).2 (hFr (mem_range_self z)).2⟩,
    fun z => (hmem _ (hne z) _).trans (hFb z), fun z u e => ?_⟩
  show j (F z) = Φ' (f (a u), 0)
  rw [hFa z u e, hf _ fun e' => hp (e' ▸ mem_range_self u)]

end Part

variable {T T₀ : Trisection.Diagram} {X X₀ : Manifold.OrientedManifold.{0} (𝓡 4)}
  {Φ : T.surface.carrier × E2 → X.carrier} {Φ₀ : T₀.surface.carrier × E2 → X₀.carrier}
  {piece piece' : Fin 3 → Set X.carrier} {piece₀ : Fin 3 → Set X₀.carrier}
  {φ : EuclideanSpace ℝ (Fin 4) → X.carrier} {ψ : EuclideanSpace ℝ (Fin 4) → X₀.carrier}
  {j : X.carrier → X.carrier} {j₀ : X₀.carrier → X.carrier} {k' : Fin 3 → ℕ}
  {Z : Set T.surface.carrier} {Z₀ : Set T₀.surface.carrier}

/-- **The diagram of a sum of trisections** is the connected sum of their diagrams. -/
theorem exists_sumDiagram (h : IsDiagramTube T X Φ piece) (h₀ : IsDiagramTube T₀ X₀ Φ₀ piece₀)
    (hd : IsSumData X.orientation X₀.orientation piece piece₀ piece' φ ψ j j₀)
    (hT' : IsTrisection (T.genus + T₀.genus) k' piece')
    (hZ : ∀ c, T.system c ⊆ Z) (hφ : ∀ x ∈ Z, Φ (x, 0) ∉ range φ)
    (hZ₀ : ∀ c, T₀.system c ⊆ Z₀) (hZ₀c : IsClosed Z₀) (hψ : ∀ x ∈ Z₀, Φ₀ (x, 0) ≠ ψ 0) :
    ∃ (T' : Trisection.Diagram) (Φ' : T'.surface.carrier × E2 → X.carrier)
      (e : ℂ → T.surface.carrier) (e₀ : ℂ → T₀.surface.carrier)
      (f : T.surface.carrier → T'.surface.carrier)
      (f₀ : T₀.surface.carrier → T'.surface.carrier),
      IsDiagramTube T' X Φ' piece' ∧ T'.genus = T.genus + T₀.genus ∧ T'.k = k' ∧
      IsSumMaps T T₀ T' e e₀ f f₀ ∧ Disjoint (range e) Z ∧
      Disjoint (e₀ '' closedBall 0 2) Z₀ ∧ Φ (e 0, 0) = φ 0 ∧ Φ₀ (e₀ 0, 0) = ψ 0 ∧
      (∀ x, x ≠ e 0 → Φ' (f x, 0) = j (Φ (x, 0))) ∧
      ∀ x, x ≠ e₀ 0 → Φ' (f₀ x, 0) = j₀ (Φ₀ (x, 0)) := by
  have := h₀.compactSpace_surface
  have := hT'.compactSpace
  have ht := h.isSectorTube
  have ht₀ := h₀.isSectorTube
  -- the scale
  obtain ⟨r, hr, hrZ⟩ : ∃ r : ℝ, 0 < r ∧ ∀ v : E2, ‖v‖ ≤ 2 / r →
      ψ (corePlane v) ∉ (fun x => Φ₀ (x, 0)) '' Z₀ := by
    have hcl : IsClosed ((fun x => Φ₀ (x, 0)) '' Z₀) := (hZ₀c.isCompact.image
      (h₀.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const))).isClosed
    have hc : Continuous fun v => ψ (corePlane v) :=
      hd.right.1.continuous.comp corePlane.continuous
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hcl.isOpen_compl.preimage hc) 0 (by
      show ψ (corePlane 0) ∉ _
      rw [map_zero]
      rintro ⟨x, hx, e⟩
      exact hψ x hx e)
    refine ⟨3 / ε, by positivity, fun v hv => hball (mem_ball_zero_iff.2 (hv.trans_lt ?_))⟩
    rw [div_div_eq_mul_div, div_lt_iff₀ three_pos]
    linarith
  set L := scaledPlane hr.ne' with hL
  set L₀ := Complex.conjCLE.trans (scaledPlane (inv_ne_zero hr.ne')) with hL₀
  obtain ⟨e, hem, hel, he, hesurj⟩ := exists_corePlaneChart ht hd.left L
  obtain ⟨e₀, hem₀, hel₀, he₀, hesurj₀⟩ := exists_corePlaneChart ht₀ hd.right L₀
  have hc : Φ (e 0, 0) = φ 0 := by rw [he, map_zero, map_zero]
  have hc₀ : Φ₀ (e₀ 0, 0) = ψ 0 := by rw [he₀, map_zero, map_zero]
  have heZ : Disjoint (range e) Z := disjoint_left.2 fun x ⟨z, e'⟩ hx =>
    hφ x hx (e' ▸ he z ▸ mem_range_self _)
  have heZ₀ : Disjoint (e₀ '' closedBall 0 2) Z₀ := disjoint_left.2 fun x ⟨w, hw, e'⟩ hx => by
    refine hrZ (L₀ w) ?_ ⟨x, hx, e' ▸ he₀ w⟩
    show ‖scaledPlane (inv_ne_zero hr.ne') (starRingEnd ℂ w)‖ ≤ 2 / r
    rw [norm_scaledPlane, Complex.norm_conj, abs_of_pos (inv_pos.2 hr), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hw) (inv_pos.2 hr).le
  have hsum : ∀ z : ℂ, z ≠ 0 → j (Φ (e z, 0)) = j₀ (Φ₀ (e₀ z⁻¹, 0)) := fun z hz => by
    rw [he, he₀, hd.glue _ fun h1 => hz (L.injective
      (injective_corePlane (h1.trans ((congrArg corePlane (map_zero L)).trans
        (map_zero corePlane)).symm))), inv₄_corePlane_scaledPlane hr.ne' hz]
  -- the surface
  obtain ⟨S, _, _, _, _, _, _, _, Φ', ht'⟩ := hT'.isLocallyTrisected.exists_sectorTube
    (isClosed_iInter hT'.isClosed_piece)
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace E2 S
  obtain ⟨R, hR⟩ := exists_orientation_preserves_prod X.orientation ht'.isLocalDiffeomorph
    (by rw [finrank_euclideanSpace_fin]; decide)
  let S' : Manifold.OrientedManifold.{0} (𝓡 2) := { carrier := S, orientation := R }
  have : Nonempty S'.carrier := (inferInstance : Nonempty S)
  have hmem : ∀ x, x ≠ Φ (e 0, 0) → ∀ c, j x ∈ piece' c ↔ x ∈ piece c := fun x hx =>
    hd.apply_mem_iff (hc ▸ hx)
  have hmem₀ : ∀ x, x ≠ Φ₀ (e₀ 0, 0) → ∀ c, j₀ x ∈ piece' c ↔ x ∈ piece₀ c := fun x hx =>
    hd.apply₀_mem_iff (hc₀ ▸ hx)
  obtain ⟨f, hf, hfl, hfo, hfi⟩ := exists_surfaceMap (S' := S') (X' := X) (j := j) ht ht'
    h.preserves hR (hc ▸ hd.smooth) (hc ▸ hd.injOn) (hc ▸ hd.preserves) hmem
  obtain ⟨f₀, hf₀, hf₀l, hf₀o, hf₀i⟩ := exists_surfaceMap (S' := S') (X' := X) (j := j₀) ht₀ ht'
    h₀.preserves hR (hc₀ ▸ hd.smooth₀) (hc₀ ▸ hd.injOn₀) (hc₀ ▸ hd.preserves₀) hmem₀
  set D := e '' closedBall (0 : ℂ) (1 / 2) with hD
  set D₀ := e₀ '' closedBall (0 : ℂ) (1 / 2) with hD₀
  have hne : ∀ {x}, x ∉ D → x ≠ e 0 := fun {x} hx e' =>
    hx (e' ▸ mem_image_of_mem e (mem_closedBall_self (by norm_num)))
  have hne₀ : ∀ {x}, x ∉ D₀ → x ≠ e₀ 0 := fun {x} hx e' =>
    hx (e' ▸ mem_image_of_mem e₀ (mem_closedBall_self (by norm_num)))
  have hfe : ∀ z : ℂ, z ≠ 0 → f (e z) = f₀ (e₀ z⁻¹) := fun z hz =>
    congrArg Prod.fst (ht'.isOpenEmbedding.injective (a₁ := (f (e z), 0))
      (a₂ := (f₀ (e₀ z⁻¹), 0))
      (by rw [hf _ fun e' => hz (hem.injective e'),
        hf₀ _ fun e' => inv_ne_zero hz (hem₀.injective e'), hsum z hz]))
  have hout : ∀ {A : Type} {g : ℂ → A}, Injective g → ∀ {w : ℂ},
      g w ∉ g '' closedBall 0 (1 / 2) ↔ 1 / 2 < ‖w‖ := fun {A g} hg {w} => by
    rw [hg.mem_set_image, mem_closedBall_zero_iff, not_le]
  have hover : ∀ x ∉ D, ∀ y ∉ D₀, f x = f₀ y →
      ∃ z : ℂ, 1 / 2 < ‖z‖ ∧ ‖z‖ < 2 ∧ e z = x ∧ e₀ z⁻¹ = y := by
    intro x hx y hy exy
    have hj : j (Φ (x, 0)) = j₀ (Φ₀ (y, 0)) := by rw [← hf x (hne hx), ← hf₀ y (hne₀ hy), exy]
    have h1 : Φ (x, 0) ≠ φ 0 := fun e' => hne hx (congrArg Prod.fst
      (h.isOpenEmbedding.injective (e'.trans hc.symm)))
    have h2 : Φ₀ (y, 0) ≠ ψ 0 := fun e' => hne₀ hy (congrArg Prod.fst
      (h₀.isOpenEmbedding.injective (e'.trans hc₀.symm)))
    obtain ⟨v, -, hv, -⟩ := hd.exists_of_eq h1 h2 hj
    obtain ⟨z, rfl⟩ := hesurj x ⟨v, hv.symm⟩
    have hz : z ≠ 0 := fun e' => hne hx (congrArg e e')
    obtain rfl : e₀ z⁻¹ = y := by
      refine congrArg Prod.fst (h₀.isOpenEmbedding.injective (a₁ := (e₀ z⁻¹, 0)) (a₂ := (y, 0))
        (hd.injOn₀ (fun e' => inv_ne_zero hz (hem₀.injective (congrArg Prod.fst
          (h₀.isOpenEmbedding.injective (e'.trans hc₀.symm))))) h2 ?_))
      rw [← hsum z hz, hj]
    have h3 := (hout hem₀.injective).1 hy
    rw [norm_inv] at h3
    refine ⟨z, (hout hem.injective).1 hx, ?_, rfl, rfl⟩
    have hpos := norm_pos_iff.2 hz
    have h4 := mul_lt_mul_of_pos_right h3 hpos
    rw [inv_mul_cancel₀ hpos.ne'] at h4
    linarith
  have hcover : f '' Dᶜ ∪ f₀ '' D₀ᶜ = univ := eq_univ_of_forall fun y => by
    have hy : Φ' (y, 0) ∈ ⋂ c, piece' c := ht'.iInter_eq.ge ⟨(y, 0), ⟨mem_univ _, rfl⟩, rfl⟩
    rcases hd.cover.ge (mem_univ (Φ' (y, 0))) with ⟨x, hx, hxy⟩ | ⟨x, hx, hxy⟩
    · obtain ⟨⟨u, w⟩, ⟨-, rfl : w = 0⟩, rfl⟩ := ht.iInter_eq.subset (mem_iInter.2 fun c =>
        (hd.apply_mem_iff hx c).1 (hxy ▸ mem_iInter.1 hy c))
      have hu : u ≠ e 0 := fun e' => hx (e' ▸ hc)
      obtain rfl : f u = y :=
        congrArg Prod.fst (ht'.isOpenEmbedding.injective ((hf u hu).trans hxy))
      by_cases hD' : u ∈ D
      · obtain ⟨z, hz, rfl⟩ := hD'
        have hz0 : z ≠ 0 := fun e' => hu (congrArg e e')
        refine Or.inr ⟨e₀ z⁻¹, (hout hem₀.injective).2 ?_, (hfe z hz0).symm⟩
        rw [mem_closedBall_zero_iff] at hz
        rw [norm_inv]
        calc (1 / 2 : ℝ) < 2 := by norm_num
          _ ≤ ‖z‖⁻¹ := by
            rw [le_inv_comm₀ two_pos (norm_pos_iff.2 hz0)]
            linarith
      · exact Or.inl ⟨u, hD', rfl⟩
    · obtain ⟨⟨u, w⟩, ⟨-, rfl : w = 0⟩, rfl⟩ := ht₀.iInter_eq.subset (mem_iInter.2 fun c =>
        (hd.apply₀_mem_iff hx c).1 (hxy ▸ mem_iInter.1 hy c))
      have hu : u ≠ e₀ 0 := fun e' => hx (e' ▸ hc₀)
      obtain rfl : f₀ u = y :=
        congrArg Prod.fst (ht'.isOpenEmbedding.injective ((hf₀ u hu).trans hxy))
      by_cases hD' : u ∈ D₀
      · obtain ⟨z, hz, rfl⟩ := hD'
        have hz0 : z ≠ 0 := fun e' => hu (congrArg e₀ e')
        refine Or.inl ⟨e z⁻¹, (hout hem.injective).2 ?_, by rw [hfe _ (inv_ne_zero hz0), inv_inv]⟩
        rw [mem_closedBall_zero_iff] at hz
        rw [norm_inv]
        calc (1 / 2 : ℝ) < 2 := by norm_num
          _ ≤ ‖z‖⁻¹ := by
            rw [le_inv_comm₀ two_pos (norm_pos_iff.2 hz0)]
            linarith
      · exact Or.inr ⟨u, hD', rfl⟩
  -- the curves
  have hball : closedBall (0 : ℂ) (1 / 2) ⊆ closedBall 0 2 :=
    closedBall_subset_closedBall (by norm_num)
  have hdis : ∀ c, Disjoint (e '' closedBall 0 2) (T.system c) := fun c =>
    heZ.mono (image_subset_range _ _) (hZ c)
  have hdis₀ : ∀ c, Disjoint (e₀ '' closedBall 0 2) (T₀.system c) := fun c =>
    heZ₀.mono_right (hZ₀ c)
  have hU : ∀ c i, range (T.curve c i) ⊆ Dᶜ := fun c i x hx hxD =>
    disjoint_left.1 (hdis c) (image_mono hball hxD) (mem_iUnion.2 ⟨i, hx⟩)
  have hU₀ : ∀ c i, range (T₀.curve c i) ⊆ D₀ᶜ := fun c i x hx hxD =>
    disjoint_left.1 (hdis₀ c) (image_mono hball hxD) (mem_iUnion.2 ⟨i, hx⟩)
  have hfl' : IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ f Dᶜ := fun x => hfl ⟨x.1, hne x.2⟩
  have hf₀l' : IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ f₀ D₀ᶜ := fun x => hf₀l ⟨x.1, hne₀ x.2⟩
  have hfi' : InjOn f Dᶜ := hfi.mono fun x hx => hne hx
  have hf₀i' : InjOn f₀ D₀ᶜ := hf₀i.mono fun x hx => hne₀ hx
  set γ : Fin 3 → Fin (T.genus + T₀.genus) → Circle → S'.carrier := fun c =>
    Fin.append (fun i => f ∘ T.curve c i) fun i => f₀ ∘ T₀.curve c i with hγ
  have hl : ∀ c i, γ c (Fin.castAdd _ i) = f ∘ T.curve c i := fun c i => Fin.append_left ..
  have hr' : ∀ c i, γ c (Fin.natAdd _ i) = f₀ ∘ T₀.curve c i := fun c i => Fin.append_right ..
  have hmix : ∀ c c' i i', Disjoint (range (f ∘ T.curve c i)) (range (f₀ ∘ T₀.curve c' i')) :=
    fun c c' i i' => disjoint_left.2 fun y ⟨u, hu⟩ ⟨v, hv⟩ => by
      obtain ⟨z, -, hz, hze, -⟩ := hover _ (hU c i (mem_range_self u)) _
        (hU₀ c' i' (mem_range_self v)) (hu.trans hv.symm)
      exact disjoint_left.1 (hdis c) (hze ▸ mem_image_of_mem e (mem_closedBall_zero_iff.2 hz.le))
        (mem_iUnion.2 ⟨i, mem_range_self u⟩)
  have hD' := T.areDiagramCurves
  have hD₀' := T₀.areDiagramCurves
  have hsmooth : ∀ c i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (γ c i) := fun c i => by
    refine i.addCases (fun i => ?_) fun i => ?_
    · rw [hl]
      exact isSmoothEmbedding_comp_of_localDiffeomorphOn R.toOther hfl' hfi'
        (hD'.isSmoothEmbedding c i) (hU c i)
    · rw [hr']
      exact isSmoothEmbedding_comp_of_localDiffeomorphOn R.toOther hf₀l' hf₀i'
        (hD₀'.isSmoothEmbedding c i) (hU₀ c i)
  have hrange : ∀ c, (⋃ i, range (γ c i)) = f '' T.system c ∪ f₀ '' T₀.system c := fun c => by
    simp only [Trisection.Diagram.system, image_iUnion, ← range_comp]
    refine Subset.antisymm (iUnion_subset fun i => ?_) (union_subset (iUnion_subset fun i => ?_)
      (iUnion_subset fun i => ?_))
    · refine i.addCases (fun i => ?_) fun i => ?_
      · exact (hl c i ▸ subset_iUnion (fun i => range (f ∘ T.curve c i)) i).trans subset_union_left
      · exact (hr' c i ▸ subset_iUnion (fun i => range (f₀ ∘ T₀.curve c i)) i).trans
          subset_union_right
    · exact hl c i ▸ subset_iUnion (fun i => range (γ c i)) _
    · exact hr' c i ▸ subset_iUnion (fun i => range (γ c i)) _
  have hpw : ∀ c, Pairwise fun i i' => Disjoint (range (γ c i)) (range (γ c i')) := fun c i i' => by
    refine i.addCases (fun a => ?_) (fun a => ?_) <;> refine i'.addCases (fun b hne => ?_)
      fun b hne => ?_ <;> simp only [hl, hr']
    · rw [range_comp, range_comp]
      refine Disjoint.image ?_ hfi' (hU c a) (hU c b)
      exact T.disjoint c fun e' => hne (by rw [e'])
    · exact hmix _ _ _ _
    · exact (hmix _ _ _ _).symm
    · rw [range_comp, range_comp]
      refine Disjoint.image ?_ hf₀i' (hU₀ c a) (hU₀ c b)
      exact T₀.disjoint c fun e' => hne (by rw [e'])
  have hdisc : ∀ c i, BoundsFaceDisc piece' Φ' c (γ c i) := fun c i => by
    refine i.addCases (fun i => ?_) fun i => ?_
    · rw [hl]
      exact BoundsFaceDisc.comp_map (P' := piece') ht hf (hc ▸ hd.smooth) (hc ▸ hd.injOn) hmem
        (h.disc c i) fun hx => hne (hU c i hx) rfl
    · rw [hr']
      exact BoundsFaceDisc.comp_map (P' := piece') ht₀ hf₀ (hc₀ ▸ hd.smooth₀) (hc₀ ▸ hd.injOn₀)
        hmem₀ (h₀.disc c i) fun hx => hne₀ (hU₀ c i hx) rfl
  have hconn : ∀ c, IsConnected (⋃ i, range (γ c i))ᶜ := fun c => by
    have hcomp : ∀ (V : Trisection.Diagram), IsConnected (V.system c)ᶜ := fun V => by
      have h2 := (Standard.isCutSystem_colourCurve V c).2
      simp only [Standard.colourCurve, SimpleClosedCurve.range_ofCircle] at h2
      exact h2
    have hpre : IsPreconnected (f '' ((T.system c)ᶜ \ D)) :=
      (isPreconnected_sdiff_chartDisc (hcomp T).isPreconnected hem
        (subset_compl_iff_disjoint_right.2 (hdis c))).image f
        fun x hx => (hfl' ⟨x, hx.2⟩).contMDiffAt.continuousAt.continuousWithinAt
    have hpre₀ : IsPreconnected (f₀ '' ((T₀.system c)ᶜ \ D₀)) :=
      (isPreconnected_sdiff_chartDisc (hcomp T₀).isPreconnected hem₀
        (subset_compl_iff_disjoint_right.2 (hdis₀ c))).image f₀
        fun x hx => (hf₀l' ⟨x, hx.2⟩).contMDiffAt.continuousAt.continuousWithinAt
    have hset : (⋃ i, range (γ c i))ᶜ =
        f '' ((T.system c)ᶜ \ D) ∪ f₀ '' ((T₀.system c)ᶜ \ D₀) := by
      rw [hrange]
      refine Subset.antisymm (fun y hy => ?_) (union_subset ?_ ?_)
      · rcases hcover.ge (mem_univ y) with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
        · exact Or.inl ⟨x, ⟨fun hx' => hy (Or.inl (mem_image_of_mem f hx')), hx⟩, rfl⟩
        · exact Or.inr ⟨x, ⟨fun hx' => hy (Or.inr (mem_image_of_mem f₀ hx')), hx⟩, rfl⟩
      · rintro _ ⟨x, ⟨hx, hxD⟩, rfl⟩ (⟨x', hx', e'⟩ | ⟨y, hy, e'⟩)
        · obtain ⟨i, hi⟩ := mem_iUnion.1 hx'
          exact hx (hfi' (hU c i hi) hxD e' ▸ hx')
        · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
          obtain ⟨z, hz1, hz2, -, hz⟩ := hover x hxD y (hU₀ c i hi) e'.symm
          refine disjoint_left.1 (hdis₀ c) (hz ▸ mem_image_of_mem e₀ (mem_closedBall_zero_iff.2 ?_))
            hy
          rw [norm_inv, inv_le_comm₀ (one_half_pos.trans hz1) two_pos]
          linarith
      · rintro _ ⟨x, ⟨hx, hxD⟩, rfl⟩ (⟨y, hy, e'⟩ | ⟨x', hx', e'⟩)
        · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
          obtain ⟨z, -, hz2, hz, -⟩ := hover y (hU c i hi) x hxD e'
          exact disjoint_left.1 (hdis c)
            (hz ▸ mem_image_of_mem e (mem_closedBall_zero_iff.2 hz2.le)) hy
        · obtain ⟨i, hi⟩ := mem_iUnion.1 hx'
          exact hx (hf₀i' (hU₀ c i hi) hxD e' ▸ hx')
    rw [hset]
    have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
    have hm : e 1 ∈ (T.system c)ᶜ \ D := ⟨fun h' => disjoint_left.1 (hdis c)
      (mem_image_of_mem e (mem_closedBall_zero_iff.2 (by rw [h1]; norm_num))) h',
      (hout hem.injective).2 (by rw [h1]; norm_num)⟩
    have hm₀ : e₀ (1 : ℂ)⁻¹ ∈ (T₀.system c)ᶜ \ D₀ := ⟨fun h' => disjoint_left.1 (hdis₀ c)
      (mem_image_of_mem e₀ (mem_closedBall_zero_iff.2 (by rw [norm_inv, h1]; norm_num))) h',
      (hout hem₀.injective).2 (by rw [norm_inv, h1]; norm_num)⟩
    exact ⟨⟨_, Or.inl (mem_image_of_mem f hm)⟩, hpre.union (f (e 1))
      (mem_image_of_mem f hm) (hfe 1 one_ne_zero ▸ mem_image_of_mem f₀ hm₀) hpre₀⟩
  have hTD : Trisection.AreDiagramCurves (T.genus + T₀.genus) k' γ :=
    { isSmoothEmbedding := hsmooth
      transverse := fun c c' hcc i i' s t => by
        refine i.addCases (fun a => ?_) (fun a => ?_) <;> refine i'.addCases (fun b exy => ?_)
          fun b exy => ?_ <;> simp only [hl, hr'] at exy ⊢
        · have e' := hfi' (hU c a (mem_range_self _)) (hU c' b (mem_range_self _)) exy
          exact linearIndependent_velocity_comp (hD'.isSmoothEmbedding c a)
            (hD'.isSmoothEmbedding c' b) (hfl' ⟨_, hU c a (mem_range_self _)⟩) e'
            (hD'.transverse c c' hcc a b s t e')
        · exact (disjoint_left.1 (hmix c c' a b) (mem_range_self _) ⟨_, exy.symm⟩).elim
        · exact (disjoint_left.1 (hmix c' c b a) (mem_range_self _) ⟨_, exy⟩).elim
        · have e' := hf₀i' (hU₀ c a (mem_range_self _)) (hU₀ c' b (mem_range_self _)) exy
          exact linearIndependent_velocity_comp (hD₀'.isSmoothEmbedding c a)
            (hD₀'.isSmoothEmbedding c' b) (hf₀l' ⟨_, hU₀ c a (mem_range_self _)⟩) e'
            (hD₀'.transverse c c' hcc a b s t e')
      noTriple := fun i l m => by
        rw [disjoint_left]
        rintro y ⟨hy0, hy1⟩ hy2
        revert hy0 hy1 hy2
        refine i.addCases (fun a => ?_) (fun a => ?_) <;> refine l.addCases (fun b => ?_)
          (fun b => ?_) <;> refine m.addCases (fun d => ?_) (fun d => ?_) <;>
          simp only [hl, hr'] <;> intro hy0 hy1 hy2
        all_goals first
          | exact disjoint_left.1 (hmix _ _ _ _) hy0 hy1
          | exact disjoint_left.1 (hmix _ _ _ _) hy1 hy0
          | exact disjoint_left.1 (hmix _ _ _ _) hy0 hy2
          | exact disjoint_left.1 (hmix _ _ _ _) hy2 hy0
          | skip
        · rw [range_comp] at hy0 hy1 hy2
          obtain ⟨x, hx, rfl⟩ := hy0
          obtain ⟨x', hx', e'⟩ := hy1
          obtain ⟨x'', hx'', e''⟩ := hy2
          obtain rfl := hfi' (hU _ _ hx') (hU _ _ hx) e'
          obtain rfl := hfi' (hU _ _ hx'') (hU _ _ hx) e''
          exact disjoint_left.1 (hD'.noTriple a b d) ⟨hx, hx'⟩ hx''
        · rw [range_comp] at hy0 hy1 hy2
          obtain ⟨x, hx, rfl⟩ := hy0
          obtain ⟨x', hx', e'⟩ := hy1
          obtain ⟨x'', hx'', e''⟩ := hy2
          obtain rfl := hf₀i' (hU₀ _ _ hx') (hU₀ _ _ hx) e'
          obtain rfl := hf₀i' (hU₀ _ _ hx'') (hU₀ _ _ hx) e''
          exact disjoint_left.1 (hD₀'.noTriple a b d) ⟨hx, hx'⟩ hx''
      heegaard := fun c => hT'.exists_heegaard ht' γ (fun c i => (hsmooth c i).isEmbedding)
        hpw hconn hdisc c }
  refine ⟨.ofCurves S' hTD, Φ', e, e₀, f, f₀, ?_, rfl, rfl, ?_, heZ, heZ₀, hc, hc₀, hf, hf₀⟩
  · refine ⟨ht'.isOpenEmbedding, ht'.isLocalDiffeomorph, hR, hT'.iUnion_eq, ht'.preimage_eq,
      ?_, fun c => ?_, hT'.exists_faceHomeomorph, hdisc⟩
    · refine Eq.trans ?_ ht'.iInter_eq
      ext y
      rw [mem_iInter_fin_three 0]
      exact ⟨fun hy => ⟨hy.1.1, hy.1.2, hy.2⟩, fun hy => ⟨⟨hy.1, hy.2.1⟩, hy.2.2⟩⟩
    · obtain ⟨q, h1, h2, h3, h4, h5⟩ := hT'.piece c
      exact ht'.exists_cornerData ⟨h1, h2, h3, h4, h5⟩
  · exact ⟨hem, hel, hem₀, hel₀, hdis, hdis₀, hfl', hf₀l', fun x hx => hfo x (hne hx),
      fun x hx => hf₀o x (hne₀ hx), hfi', hf₀i', hcover,
      fun z hz _ => hfe z (norm_pos_iff.1 (one_half_pos.trans hz)), hover, hrange⟩

end HandleCalculus

end
