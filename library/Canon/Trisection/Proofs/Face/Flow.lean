/-
The flow on a face whose ascending circles are prescribed curves.
-/
import Canon.Bridge.Proofs.Heegaard.NodeSides
import Canon.Other.Proofs.Lemmas.Manifold.CompactCutoff
import Canon.Other.Proofs.Lemmas.Manifold.Morse
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.ZeroIndex
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Existence
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Handlebody.Complement
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SelfIndexing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGenus
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SideDiscs
import Canon.Trisection.Proofs.Standard.Extension
import Canon.Trisection.Proofs.Standard.Sides

/-!
# The flow on a face with prescribed ascending circles

On a smooth handlebody in a closed three-manifold, with curves on its frontier that cut it to a
planar surface and bound discs inside, there is a flow which enters along the frontier, has zeros
of index two and three only and no orbit inside between two zeros of index two, and whose orbits
from the frontier into the zeros of index two start on the given curves.

It is the standard side of the sphere with its flow reversed, carried over by an extension of a
diffeomorphism of the surfaces that takes the cores of its saddles to the curves.

## Main results

* `HandleCalculus.exists_pushedField`: a field and a function carried over and cut off.
* `HandleCalculus.flow_pushed_eq`: its orbits are the images of the orbits.
* `HandleCalculus.exists_faceFlow`: the flow on the handlebody.
-/

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

open Canon Standard

section Pushed

variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]

/-- Near the image of a compact set a field and a function carried over by a partial
diffeomorphism agree with a smooth field and a smooth function of the whole manifold. -/
theorem exists_pushedField (Ψ : PartialDiffeomorph (𝓡 n) (𝓡 n) M N ∞) {K : Set M}
    (hK : IsCompact K) (hKs : K ⊆ Ψ.source) {X : M → EuclideanSpace ℝ (Fin n)}
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    ∃ (V : N → EuclideanSpace ℝ (Fin n)) (ψ : N → ℝ) (W : Set M),
      IsOpen W ∧ K ⊆ W ∧ W ⊆ Ψ.source ∧
      ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun y => (⟨y, V y⟩ : TangentBundle (𝓡 n) N)) ∧
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ ∧
      ∀ x ∈ W, V (Ψ x) = differential (𝓡 n) (𝓡 n) Ψ x (X x) ∧
        ψ =ᶠ[𝓝 (Ψ x)] f ∘ Ψ.symm := by
  obtain ⟨χ, N₀, hχ, hN₀, hKN, hone, hsupp, -⟩ := exists_cutoff_of_isCompact (E := EuclideanSpace ℝ (Fin n))
    (hK.image_of_continuousOn (Ψ.contMDiffOn.continuousOn.mono hKs)) Ψ.open_target
    (image_subset_iff.2 fun x hx => Ψ.map_source (hKs hx))
  set V₀ : N → EuclideanSpace ℝ (Fin n) :=
    fun y => differential (𝓡 n) (𝓡 n) Ψ (Ψ.symm y) (X (Ψ.symm y))
  have hsec : ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun y => (⟨y, V₀ y⟩ : TangentBundle (𝓡 n) N)) Ψ.target := by
    refine ((Ψ.contMDiffOn.contMDiffOn_tangentMapWithin (m := ∞) le_rfl
      Ψ.open_source.uniqueMDiffOn).comp (hX.comp_contMDiffOn Ψ.symm.contMDiffOn)
      fun y hy => Ψ.map_target hy).congr fun y hy => ?_
    have hs : Ψ.symm y ∈ Ψ.source := Ψ.map_target hy
    rw [comp_apply, comp_apply, tangentMapWithin_eq_tangentMap
      (Ψ.open_source.uniqueMDiffOn _ hs)
      ((Ψ.contMDiffOn.contMDiffAt (Ψ.open_source.mem_nhds hs)).mdifferentiableAt (by simp))]
    exact Bundle.TotalSpace.ext (Ψ.right_inv hy).symm (HEq.refl _)
  refine ⟨χ • V₀, fun y => χ y * f (Ψ.symm y), Ψ.source ∩ Ψ ⁻¹' N₀,
    Ψ.toOpenPartialHomeomorph.isOpen_inter_preimage hN₀,
    subset_inter hKs (image_subset_iff.1 hKN), inter_subset_left,
    ContMDiffOn.smul_section_of_tsupport hχ.contMDiffOn Ψ.open_target hsupp hsec, ?_,
    fun x hx => ⟨?_, ?_⟩⟩
  · exact contMDiff_of_tsupport fun y hy => (hχ y).mul (hf.contMDiffAt.comp y
      (Ψ.symm.contMDiffOn.contMDiffAt
        (Ψ.open_target.mem_nhds (hsupp (tsupport_mul_subset_left hy)))))
  · show χ (Ψ x) • V₀ (Ψ x) = _
    rw [hone _ hx.2, one_smul]
    exact congrArg
      (fun z => (differential (𝓡 n) (𝓡 n) Ψ z (X z) : EuclideanSpace ℝ (Fin n))) (Ψ.left_inv hx.1)
  · filter_upwards [hN₀.mem_nhds hx.2] with y hy
    simp [hone y hy]

/-- As long as an orbit stays where a field is carried over, its image is the orbit of the image
field. -/
theorem flow_pushed_eq {Ψ : PartialDiffeomorph (𝓡 n) (𝓡 n) M N ∞} {W : Set M} (hW : IsOpen W)
    (hWs : W ⊆ Ψ.source) {F : ℝ → M → M} {X : M → EuclideanSpace ℝ (Fin n)}
    (hF : IsFlowOf F X) {Φ : ℝ → N → N} {V : N → EuclideanSpace ℝ (Fin n)} (hΦ : IsFlowOf Φ V)
    (hVs : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun y => (⟨y, V y⟩ : TangentBundle (𝓡 n) N))
    (hV : ∀ x ∈ W, V (Ψ x) = differential (𝓡 n) (𝓡 n) Ψ x (X x)) {x : M} {t : ℝ} (ht : 0 ≤ t)
    (hstay : ∀ s ∈ Icc 0 t, F s x ∈ W) : Φ t (Ψ x) = Ψ (F t x) := by
  have hcont : Continuous fun s => F s x :=
    hF.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨ε, hε, hεsub⟩ :=
    isCompact_Icc.exists_thickening_subset_open (hW.preimage hcont) hstay
  have hin : ∀ s ∈ Ioo (-ε) (t + ε), F s x ∈ W := fun s hs => by
    refine hεsub (Metric.mem_thickening_iff.2 ?_)
    rcases lt_trichotomy s 0 with h | rfl | h
    · exact ⟨0, ⟨le_rfl, ht⟩, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1]⟩
    · exact ⟨0, ⟨le_rfl, ht⟩, by simpa using hε⟩
    · rcases le_or_gt s t with h' | h'
      · exact ⟨s, ⟨h.le, h'⟩, by simpa using hε⟩
      · exact ⟨t, ⟨ht, le_rfl⟩, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.2]⟩
  have hcurve : IsMIntegralCurveOn (I := 𝓡 n) (fun s => Ψ (F s x)) (fun y => V y) (Ioo (-ε) (t + ε)) := by
    intro s hs
    have h := (((Ψ.contMDiffOn.contMDiffAt (Ψ.open_source.mem_nhds (hWs (hin s hs))))
      |>.mdifferentiableAt (by simp)).hasMFDerivAt).comp s (hF.isIntegralCurve x s)
    refine (h.congr_mfderiv (ContinuousLinearMap.ext fun (r : ℝ) => ?_)).hasMFDerivWithinAt
    exact ((differential (𝓡 n) (𝓡 n) Ψ (F s x)).map_smul r (X (F s x))).trans
      (congrArg (fun v : EuclideanSpace ℝ (Fin n) => r • v) (hV _ (hin s hs)).symm)
  have h := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (I := 𝓡 n)
    (show (0 : ℝ) ∈ Ioo (-ε) (t + ε) from ⟨by linarith, by linarith⟩)
    (hVs.of_le (by simp)) ((hΦ.isIntegralCurve (Ψ x)).isMIntegralCurveOn _) hcurve
    (by simp [hΦ.map_zero, hF.map_zero])
  exact h ⟨by linarith, by linarith⟩

end Pushed

/-- The smooth handlebody `A`, bounded by the thickened surface `c` with the curves `κ` bounding
discs in it, has a flow which enters along the surface, with zeros of index two and three, with no
orbit inside into one of index two and with the curves as their ascending circles. -/
theorem exists_faceFlow {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ConnectedSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (o : ManifoldOrientation (𝓡 2) S) {Y : Canon.ClosedOrientedManifold 3}
    {c : S × EuclideanSpace ℝ (Fin 1) → Y.carrier} (hco : IsOpenEmbedding c)
    (hcl : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ c) {g : ℕ} {A : Set Y.carrier}
    (hA : Manifold3.IsSmoothHandlebody g A) (hAc : ∀ x w, c (x, w) ∈ A ↔ w 0 ≤ 0)
    (hfr : frontier A = range fun x => c (x, 0)) (κ : Fin g → Circle → S)
    (hκ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (κ i))
    (hκd : Pairwise fun i j => Disjoint (range (κ i)) (range (κ j)))
    (hκc : IsConnected (⋃ i, range (κ i))ᶜ)
    (hdisc : ∀ i, ∃ F : closedBall (0 : ℂ) 1 → Y.carrier, IsEmbedding F ∧ range F ⊆ A ∧
      (∀ z : closedBall (0 : ℂ) 1, F z ∈ range (fun x => c (x, 0)) ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = c (κ i u, 0)) :
    ∃ (ψ : Y.carrier → ℝ) (V : Y.carrier → EuclideanSpace ℝ (Fin 3))
      (φ : ℝ → Y.carrier → Y.carrier) (p : Fin g → Y.carrier),
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ψ ∧
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, V y⟩ : TangentBundle (𝓡 3) Y.carrier)) ∧
      IsFlowOf φ V ∧ {y ∈ A | V y = 0}.Finite ∧
      (∀ y ∈ A, V y = 0 → y ∈ interior A ∧ ∃ i, (i = 2 ∨ i = 3) ∧ IsLinearZero V y i ∧
        IsNondegenerateCriticalPoint (𝓡 3) ψ y ∧
        ∀ᶠ z in 𝓝[≠] y, 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) ψ z (V z)) ∧
      (∀ y ∈ A, V y ≠ 0 → 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) ψ y (V y)) ∧
      (∀ x u, mfderiv ((𝓡 2).prod (𝓡 1)) (𝓡 3) c (x, 0) u = V (c (x, 0)) → u.2 0 < 0) ∧
      (∀ y q, (∀ t, φ t y ∈ A) → IsLinearZero V q 2 →
        Tendsto (fun t => φ t y) atTop (𝓝 q) → y = q) ∧
      Injective p ∧ (∀ i, p i ∈ A ∧ IsLinearZero V (p i) 2) ∧
      (∀ y ∈ A, IsLinearZero V y 2 → y ∈ range p) ∧
      ∀ i x, Tendsto (fun t => φ t (c (x, 0))) atTop (𝓝 (p i)) ↔ x ∈ range (κ i) := by
  -- the collar of `A`
  have hAk : IsCompact A := hA.isCompact
  set C : S × ℝ → Y.carrier := levelCollar c 1
  have hline : ∀ t, heightLine 1 t 0 = t := fun t => by simp [heightLine_apply, sideSign]
  have hCA : ∀ x t, C (x, t) ∈ A ↔ t ≤ 0 := fun x t => by
    show c _ ∈ A ↔ _
    rw [hAc, hline]
  have hCfr : ∀ x t, C (x, t) ∈ frontier A ↔ t = 0 := fun x t => by
    rw [hfr]
    refine ⟨fun ⟨y, hy⟩ => ?_, fun h => ⟨x, h ▸ (levelCollar_zero c 1 x).symm⟩⟩
    have e := congrArg Prod.snd (hco.injective hy)
    rw [← hline t]
    exact (congrArg (fun w : EuclideanSpace ℝ (Fin 1) => w 0) e).symm
  have hcl' : closure (interior A) = A := by
    refine subset_antisymm ((closure_mono interior_subset).trans hAk.isClosed.closure_eq.le)
      fun y hy => ?_
    by_cases hi : y ∈ interior A
    · exact subset_closure hi
    obtain ⟨x, rfl⟩ := hfr.le ⟨subset_closure hy, hi⟩
    have hlim : Tendsto (fun t => C (x, t)) (𝓝[<] (0 : ℝ)) (𝓝 (c (x, 0))) := by
      rw [← levelCollar_zero c 1 x]
      exact ((hco.continuous.comp (continuous_const.prodMk (heightLine 1).continuous)).tendsto
        0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht => ?_)
    rw [← self_sdiff_frontier]
    exact ⟨(hCA x t).2 (le_of_lt ht), fun h => ht.ne ((hCfr x t).1 h)⟩
  have hside : IsSideCollar C (interior A) := by
    have hd : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod (𝓡 1)) ∞
        fun z : S × ℝ => (z.1, heightLine 1 z.2) :=
      IsLocalDiffeomorph.prodMap (Diffeomorph.refl (𝓡 2) S ∞).isLocalDiffeomorph
        (g := heightLine 1) fun t => (heightLine 1).toDiffeomorph.isLocalDiffeomorph t
    refine ⟨fun z => (hd z).comp _ _ (hcl _), fun z w e => ?_, fun x t => ?_, isOpen_interior, ?_⟩
    · have e' := hco.injective e
      simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at e'
      exact Prod.ext e'.1 e'.2
    · rw [← self_sdiff_frontier, Set.mem_sdiff, hCA, hCfr]
      exact ⟨fun h => lt_of_le_of_ne h.1 h.2, fun h => ⟨h.le, h.ne⟩⟩
    · rw [frontier, interior_interior, hcl', ← hAk.isClosed.frontier_eq, hfr]
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨(x, 0), ⟨mem_univ _, rfl⟩, levelCollar_zero c 1 x⟩
      · rintro ⟨⟨x, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩
        exact ⟨x, (levelCollar_zero c 1 x).symm⟩
  have hh : Manifold3.IsSmoothHandlebody g (closure (interior A)) := hcl'.symm ▸ hA
  -- the systems of curves and the extension
  obtain ⟨H, m, hm, ⟨e⟩⟩ := exists_sphereSide g
  obtain ⟨B⟩ := m.nonempty_saddleBands
  have : ConnectedSpace m.surface.carrier := m.connectedSpace
  obtain ⟨v⟩ := nonempty_cutVertex hh hside rfl
  set κc : Fin g → SimpleClosedCurve (𝓡 2) S := fun i => .ofCircle (κ i) (hκ i)
  have hrange : ∀ i, (κc i).range = range (κ i) := fun i => SimpleClosedCurve.range_ofCircle (hκ i)
  have hcut : IsCutSystem κc := by
    refine ⟨fun i j hij => ?_, ?_⟩
    · show Disjoint (κc i).range (κc j).range
      rw [hrange, hrange]
      exact hκd hij
    · simp only [hrange]
      exact hκc
  set S₀ : Canon.ClosedOrientedManifold 2 := { carrier := S, orientation := o }
  have : ConnectedSpace S₀.carrier := ‹ConnectedSpace S›
  obtain ⟨σ, -, hσ⟩ := CutVertex.exists_diffeomorph_image_eq (S' := S₀) (B.cutVertex e)
    (CutVertex.ofCutSystem o v hcut)
  have hσ' : ∀ i, σ '' m.comingFrom (e i).1 = range (κ i) := fun i => by
    rw [← B.range_core, ← hrange]
    exact hσ i
  obtain ⟨Ψ, δ, hδ, hsrc, him, hgerm⟩ := exists_extension (S' := S₀) m.isSideCollar hm hside hh σ
    (B.cutVertex e) (fun i => by
      obtain ⟨d, hd, -, hdi, hrim, hin⟩ := B.boundsSmoothDiscIn_unstable (e i)
      refine ⟨d, hd.continuous.continuousOn, fun z hz => ?_, hdi.mono sphere_subset_closedBall,
        hrim⟩
      rcases (mem_closedBall.1 hz).lt_or_eq with h | h
      · exact subset_closure (hin (mem_image_of_mem d (mem_ball.2 h))).1
      · obtain ⟨p, -, hp⟩ := hrim.subset (mem_image_of_mem d (mem_sphere.2 h))
        exact frontier_subset_closure (m.closure_lowSide.1.ge ⟨(p, 0), ⟨trivial, rfl⟩, hp⟩))
    (fun i => by
      obtain ⟨G, hG, hGm, -, hGr⟩ := hdisc i
      have : Nonempty Y.carrier := ⟨G ⟨0, mem_closedBall_self zero_le_one⟩⟩
      set D : ℂ → Y.carrier := extend Subtype.val G fun _ => Classical.arbitrary _
      have hD : ∀ z : closedBall (0 : ℂ) 1, D z = G z := Subtype.val_injective.extend_apply G _
      refine ⟨D, continuousOn_iff_continuous_domRestrict.2
          (hG.continuous.congr fun z => (hD z).symm),
        fun z hz => hcl'.symm ▸ hD ⟨z, hz⟩ ▸ hGm (mem_range_self _), fun z hz w hw e' => ?_, ?_⟩
      · rw [hD ⟨z, sphere_subset_closedBall hz⟩, hD ⟨w, sphere_subset_closedBall hw⟩] at e'
        exact congrArg Subtype.val (hG.injective e')
      · rw [hσ i, show ((CutVertex.ofCutSystem o v hcut).curve i).range = range (κ i) from
          hrange i, ← range_comp]
        ext y
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨⟨z, hz⟩, ((levelCollar_zero c 1 _).trans (((hD ⟨z, sphere_subset_closedBall
            hz⟩).trans (hGr ⟨z, sphere_subset_closedBall hz⟩ ⟨z, hz⟩ rfl)).symm))⟩
        · rintro ⟨u, rfl⟩
          exact ⟨u, u.2, ((hD ⟨u, sphere_subset_closedBall u.2⟩).trans (hGr _ u rfl)).trans
            (levelCollar_zero c 1 _).symm⟩)
  rw [hcl'] at him
  -- the reversed field and function, carried over
  obtain ⟨f, hf, hg, hval, hcrit⟩ := m.exists_isSelfIndexing
  have hK : IsCompact (closure m.lowSide) := (Bridge.sideBelow_zero m).symm ▸ m.isCompact_sideBelow 0
  obtain ⟨V, ψ, W, hWo, hKW, hWs, hVs, hψs, hW⟩ := exists_pushedField Ψ hK hsrc
    (X := fun x => -H.field x) H.contMDiff_field.neg_section (f := fun x => -f x) hf.1.1.neg
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hVs
  have hF := H.isFlow.reverse
  have hback : ∀ x ∈ closure m.lowSide, ∀ t, 0 ≤ t → H.flow (-t) x ∈ closure m.lowSide := by
    rw [(Bridge.sideBelow_zero m).symm]
    rintro x (hx | ⟨⟨p, s⟩, ⟨-, hs : s ≤ 0⟩, rfl⟩) t ht
    · exact .inl ((H.toLinearZeroFlow.flow_mem_lowGraph_iff _).2 hx)
    · exact .inr ⟨(p, -t + s), ⟨trivial, show -t + s ≤ 0 by linarith⟩, (m.flow_collar p s _).symm⟩
  have horbit : ∀ x ∈ closure m.lowSide, ∀ t, 0 ≤ t → φ t (Ψ x) = Ψ (H.flow (-t) x) :=
    fun x hx t ht => flow_pushed_eq hWo hWs hF hφ hVs (fun y hy => (hW y hy).1) ht
      fun s hs => hKW (hback x hx s hs.1)
  have hlimit : ∀ x ∈ closure m.lowSide, ∀ q ∈ closure m.lowSide,
      Tendsto (fun t => φ t (Ψ x)) atTop (𝓝 (Ψ q)) ↔
        Tendsto (fun t => H.flow t x) atBot (𝓝 q) := by
    intro x hx q hq
    have hev : ∀ᶠ t : ℝ in atTop, φ t (Ψ x) = Ψ (H.flow (-t) x) :=
      (eventually_ge_atTop (0 : ℝ)).mono (horbit x hx)
    rw [tendsto_congr' hev]
    constructor
    · intro h
      have h' : Tendsto (fun t => H.flow (-t) x) atTop (𝓝 q) := by
        have hc : ContinuousAt Ψ.symm (Ψ q) := Ψ.symm.contMDiffOn.continuousOn.continuousAt
          (Ψ.open_target.mem_nhds (Ψ.map_source (hsrc hq)))
        have h2 := hc.tendsto.comp h
        rw [show Ψ.symm (Ψ q) = q from Ψ.left_inv (hsrc hq)] at h2
        exact h2.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht =>
          Ψ.left_inv (hsrc (hback x hx t ht)))
      simpa [comp_def] using h'.comp tendsto_neg_atBot_atTop
    · exact fun h => ((Ψ.contMDiffOn.continuousOn.continuousAt
        (Ψ.open_source.mem_nhds (hsrc hq))).tendsto.comp h).comp tendsto_neg_atTop_atBot
  have hpre : ∀ y ∈ A, ∃ x ∈ closure m.lowSide, Ψ x = y := fun y hy => him.ge hy
  have hmemA : ∀ x ∈ closure m.lowSide, Ψ x ∈ A := fun x hx => him.le (mem_image_of_mem Ψ hx)
  have hΨ : ∀ x ∈ Ψ.source, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Ψ x :=
    fun x hx => PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ Ψ hx
  -- the zeros
  have hlowA : ∀ x ∈ m.lowSide, Ψ x ∈ interior A := fun x hx => mem_interior.2
    ⟨Ψ '' m.lowSide, image_subset_iff.2 fun z hz => hmemA z (subset_closure hz),
      Ψ.toOpenPartialHomeomorph.isOpen_image_of_subset_source m.isOpen_lowSide
        (subset_closure.trans hsrc), mem_image_of_mem Ψ hx⟩
  have hzeros : ∀ x ∈ closure m.lowSide, V (Ψ x) = 0 →
      x ∈ m.lowSide ∧ ∃ i ≤ 1, x ∈ H.zeros i := by
    intro x hx h0
    rw [(hW x (hKW hx)).1] at h0
    have hX0 : H.field x = 0 := neg_eq_zero.1
      ((bijective_differential (hΨ x (hsrc hx)) (by simp)).1 (h0.trans (map_zero _).symm))
    obtain ⟨i, hi⟩ := H.exists_mem_zeros x hX0
    have hnh : x ∉ H.highGraph := m.notMem_highGraph_of_mem_sideBelow ((Bridge.sideBelow_zero m).symm ▸ hx)
    have hi1 : i ≤ 1 := by
      by_contra h
      have h3 := H.toLinearZeroFlow.le_three_of_mem_zeros hi
      obtain rfl | rfl : i = 2 ∨ i = 3 := by omega
      · exact hnh (.inr ⟨x, hi, tendsto_const_nhds.congr fun t =>
          (H.toLinearZeroFlow.flow_zero_eq hi t).symm⟩)
      · exact hnh (.inl hi)
    refine ⟨.inl ?_, i, hi1, hi⟩
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact .inl hi
    · exact .inr ⟨x, hi, tendsto_const_nhds.congr fun t =>
        (H.toLinearZeroFlow.flow_zero_eq hi t).symm⟩
  have hzero : ∀ i, ∀ x ∈ H.zeros i, x ∈ closure m.lowSide → IsLinearZero V (Ψ x) (3 - i) :=
    fun i x hi hx => (H.isLinearZero i x hi).neg.map hWo (hKW hx) (hΨ x (hsrc hx))
      fun z hz => (hW z hz).1
  have hlow : ∀ i, (e i).1 ∈ closure m.lowSide := fun i =>
    subset_closure (.inl (.inr ⟨_, (e i).2, tendsto_const_nhds.congr fun t =>
      (H.toLinearZeroFlow.flow_zero_eq (e i).2 t).symm⟩))
  have hp2 : ∀ i, IsLinearZero V (Ψ (e i).1) 2 := fun i => hzero 1 _ (e i).2 (hlow i)
  have htwo : ∀ x ∈ closure m.lowSide, IsLinearZero V (Ψ x) 2 → x ∈ H.zeros 1 := by
    intro x hx h2
    obtain ⟨-, i, hi1, hi⟩ := hzeros x hx h2.field_eq_zero
    have := (hzero i x hi hx).unique h2
    obtain rfl : i = 1 := by omega
    exact hi
  -- the function
  have hdiff : ∀ x ∈ W, differential (𝓡 3) 𝓘(ℝ, ℝ) ψ (Ψ x) (V (Ψ x)) =
      differential (𝓡 3) 𝓘(ℝ, ℝ) (fun z => -f z) x (-H.field x) := fun x hx => by
    have hev : ψ ∘ Ψ =ᶠ[𝓝 x] fun z => -f z := by
      filter_upwards [((hΨ x (hWs hx)).contMDiffAt.continuousAt.tendsto).eventually (hW x hx).2,
        Ψ.open_source.mem_nhds (hWs hx)] with z hz hzs
      exact hz.trans (congrArg (fun u => -f u) (Ψ.left_inv hzs))
    have hd : differential (𝓡 3) 𝓘(ℝ, ℝ) (fun z => -f z) x =
        (differential (𝓡 3) 𝓘(ℝ, ℝ) ψ (Ψ x)).comp (differential (𝓡 3) (𝓡 3) Ψ x) :=
      (hev.mfderiv_eq.symm).trans (mfderiv_comp x (hψs.mdifferentiable (by simp) _)
        ((hΨ x (hWs hx)).mdifferentiableAt (by simp)))
    rw [(hW x hx).1, hd]
    rfl
  have hpos : ∀ y ∈ A, V y ≠ 0 → 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) ψ y (V y) := by
    intro y hy h0
    obtain ⟨x, hx, rfl⟩ := hpre y hy
    rw [hdiff x (hKW hx)]
    refine hg.neg.2.1 x fun hc => h0 ?_
    obtain ⟨i, hi⟩ := hcrit x (isCriticalPoint_neg_iff.1 hc)
    rw [(hW x (hKW hx)).1, H.toLinearZeroFlow.field_eq_zero hi, neg_zero, map_zero]
  have hfin : {y ∈ A | V y = 0}.Finite := by
    refine ((((H.zeros 0).finite_toSet.union (H.zeros 1).finite_toSet)).image Ψ).subset ?_
    rintro y ⟨hy, h0⟩
    obtain ⟨x, hx, rfl⟩ := hpre y hy
    obtain ⟨-, i, hi1, hi⟩ := hzeros x hx h0
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact mem_image_of_mem Ψ (.inl hi)
    · exact mem_image_of_mem Ψ (.inr hi)
  refine ⟨ψ, V, φ, fun i => Ψ (e i).1, hψs, hVs, hφ, hfin, ?_, hpos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy h0
    obtain ⟨x, hx, rfl⟩ := hpre y hy
    obtain ⟨hxl, i, hi1, hi⟩ := hzeros x hx h0
    have hint := hlowA x hxl
    refine ⟨hint, 3 - i, by omega, hzero i x hi hx, ?_, ?_⟩
    · refine IsNondegenerateCriticalPoint.congr_of_eventuallyEq ?_ (hW x (hKW hx)).2
      refine IsNondegenerateCriticalPoint.comp_isLocalDiffeomorphAt (g := fun z => -f z)
        (PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ Ψ.symm (Ψ.map_source (hsrc hx))) ?_
      rw [show Ψ.symm (Ψ x) = x from Ψ.left_inv (hsrc hx)]
      exact (hf.1.2 x (hval i x hi).1).neg
    · have hne : ∀ᶠ z in 𝓝[≠] Ψ x, z ∉ {y ∈ A | V y = 0} := by
        filter_upwards [(hfin.sdiff (t := {Ψ x})).isClosed.isOpen_compl.mem_nhds
          (x := Ψ x) (by simp) |> mem_nhdsWithin_of_mem_nhds, self_mem_nhdsWithin] with z hz hzx h
        exact hz ⟨h, hzx⟩
      filter_upwards [hne, mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hint)]
        with z hz hzi
      exact hpos z (interior_subset hzi) fun h => hz ⟨interior_subset hzi, h⟩
  · intro x u hu
    set p := σ.symm x
    have hp0 : m.collar (p, 0) ∈ closure m.lowSide :=
      frontier_subset_closure (m.closure_lowSide.1.ge ⟨(p, 0), ⟨trivial, rfl⟩, rfl⟩)
    have hcol : ∀ t, |t| < δ → Ψ (H.flow t (m.collar (p, 0))) = c (x, heightLine 1 t) := by
      intro t ht
      rw [m.flow_collar, add_zero, (hgerm p t ht).2]
      exact congrArg (fun a => c (a, heightLine 1 t)) (σ.apply_symm_apply x)
    have h1 : HasMFDerivAt 𝓘(ℝ) (𝓡 3) (fun t => Ψ (H.flow t (m.collar (p, 0)))) 0
        ((differential (𝓡 3) (𝓡 3) Ψ (H.flow 0 (m.collar (p, 0)))).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (H.field (H.flow 0 (m.collar (p, 0)))))) :=
      (((hΨ _ (by rw [H.isFlow.map_zero]; exact hsrc hp0)).mdifferentiableAt
        (by simp)).hasMFDerivAt).comp 0 (H.isFlow.isIntegralCurve _ 0)
    have h2 := ((hcl.mdifferentiable (by simp) (x, heightLine 1 0)).hasMFDerivAt).comp (0 : ℝ)
      ((hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := 𝓡 2) x (0 : ℝ)).prodMk
        (hasMFDerivAt_iff_hasFDerivAt.2 (heightLine 1).hasFDerivAt))
    have h3 := DFunLike.congr_fun (hasMFDerivAt_unique (h1.congr_of_eventuallyEq
      ((Metric.ball_mem_nhds (0 : ℝ) hδ) |> eventually_of_mem <| fun t ht =>
        (hcol t (by simpa using ht)).symm)) h2) (1 : ℝ)
    have hc0 : c (x, 0) = Ψ (m.collar (p, 0)) := by
      have h := hcol 0 (by simpa using hδ)
      rw [H.isFlow.map_zero, map_zero] at h
      exact h.symm
    have hv : V (c (x, 0)) =
        -differential (𝓡 3) (𝓡 3) Ψ (m.collar (p, 0)) (H.field (m.collar (p, 0))) := by
      rw [hc0, (hW _ (hKW hp0)).1]
      exact map_neg _ _
    have h4 : differential (𝓡 3) (𝓡 3) Ψ (m.collar (p, 0)) (H.field (m.collar (p, 0))) =
        differential ((𝓡 2).prod (𝓡 1)) (𝓡 3) c (x, 0)
          ((0 : EuclideanSpace ℝ (Fin 2)), heightLine 1 1) := by
      rw [H.isFlow.map_zero] at h3
      have e0 : heightLine 1 (0 : ℝ) = 0 := map_zero _
      rw [e0] at h3
      have e1 : ∀ w : EuclideanSpace ℝ (Fin 3), (1 : ℝ) • w = w := one_smul ℝ
      exact ((congrArg (differential (𝓡 3) (𝓡 3) Ψ (m.collar (p, 0))) (e1 _)).symm).trans h3
    have h5 : u = (-((0 : EuclideanSpace ℝ (Fin 2)), heightLine 1 1) :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) := by
      refine (bijective_differential (hcl (x, 0)) (by simp)).1 ?_
      refine hu.trans (hv.trans ?_)
      rw [h4]
      exact (map_neg (differential ((𝓡 2).prod (𝓡 1)) (𝓡 3) c (x, 0)) _).symm
    rw [h5]
    show -(heightLine 1 1 0) < 0
    rw [hline]
    norm_num
  · intro y q hall hq hlim
    obtain ⟨z, hz, rfl⟩ := hpre q (hAk.isClosed.mem_of_tendsto hlim (Eventually.of_forall hall))
    have hz1 := htwo z hz hq
    obtain ⟨x, hx, rfl⟩ := hpre y (hφ.map_zero y ▸ hall 0)
    have hstay : ∀ t, 0 ≤ t → H.flow t x ∈ closure m.lowSide := fun t ht => by
      obtain ⟨xt, hxt, ext⟩ := hpre _ (hall (-t))
      have h := horbit xt hxt t ht
      rw [ext, ← hφ.map_add, add_neg_cancel, hφ.map_zero] at h
      have hx' : x = H.flow (-t) xt := Ψ.injOn (hsrc hx) (hsrc (hback xt hxt t ht)) h
      rwa [hx', H.isFlow.apply_neg]
    have hlow' : x ∈ H.lowGraph := by
      rw [(Bridge.sideBelow_zero m).symm] at hx hstay
      rcases hx with h | ⟨⟨p, s⟩, -, rfl⟩
      · exact h
      have := hstay (|s| + 1) (by positivity)
      rw [m.flow_collar, m.collar_mem_sideBelow_iff] at this
      linarith [neg_abs_le s]
    have hlim' := (hlimit x hx z hz).1 hlim
    rcases hlow' with h0 | ⟨q', hq', htop⟩
    · exfalso
      have hxz : z = x := tendsto_nhds_unique hlim' (tendsto_const_nhds.congr fun t =>
        (H.toLinearZeroFlow.flow_zero_eq h0 t).symm)
      exact LinearZeroFlow.notMem_zeros_zero_of_mem_zeros_one hz1 (hxz ▸ h0)
    · rcases eq_or_ne x q' with rfl | hne
      · exact congrArg Ψ (tendsto_nhds_unique (tendsto_const_nhds.congr fun t =>
          (H.toLinearZeroFlow.flow_zero_eq hq' t).symm) hlim')
      · obtain ⟨p, hp, hbot⟩ := H.hasBranchesToExtrema.1 x q' hq' hne htop
        exact absurd (tendsto_nhds_unique hlim' hbot ▸ hp)
          (LinearZeroFlow.notMem_zeros_zero_of_mem_zeros_one hz1)
  · exact fun i j h => e.injective (Subtype.ext (Ψ.injOn (hsrc (hlow i)) (hsrc (hlow j)) h))
  · exact fun i => ⟨hmemA _ (hlow i), hp2 i⟩
  · intro y hy h2
    obtain ⟨x, hx, rfl⟩ := hpre y hy
    exact ⟨e.symm ⟨x, htwo x hx h2⟩, by simp⟩
  · intro i x
    set p := σ.symm x
    have hp0 : m.collar (p, 0) ∈ closure m.lowSide :=
      frontier_subset_closure (m.closure_lowSide.1.ge ⟨(p, 0), ⟨trivial, rfl⟩, rfl⟩)
    have hxp : c (x, 0) = Ψ (m.collar (p, 0)) := by
      rw [(hgerm p 0 (by simpa using hδ)).2, ← levelCollar_zero c 1 x]
      exact congrArg (fun a => C (a, 0)) (σ.apply_symm_apply x).symm
    rw [hxp, hlimit _ hp0 _ (hlow i), ← funext (m.collar_eq_flow p), ← hσ' i]
    exact ⟨fun h => ⟨p, h, σ.apply_symm_apply x⟩,
      fun ⟨q, hq, e'⟩ => show σ.symm x ∈ m.comingFrom _ by
        rw [← e', σ.symm_apply_apply]
        exact hq⟩

end HandleCalculus

end
