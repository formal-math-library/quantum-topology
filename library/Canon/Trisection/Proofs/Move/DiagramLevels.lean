/-
The levels of the nodes of two manifolds of one diagram.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.Tubes
import Canon.Trisection.Proofs.Move.CurveTubes
import Canon.Trisection.Proofs.Move.LevelDiffeo
import Canon.Trisection.Proofs.Node.Circles
import Canon.Trisection.Proofs.Node.Field

/-!
# The nodes of two manifolds of one diagram

A manifold of a diagram has a node whose tubes are about the curves of the last colour in the
surface and leave the surface.  Such tubes are those of fixed tubes about the curves up to
isotopy and parameters, so the nodes of two manifolds of one diagram have corresponding levels
with corresponding framed cores.

## Main results

* `HandleCalculus.exists_node_of_isDiagramOf_tubes`: the node and the directions of its tubes.
* `HandleCalculus.exists_surfaceTubes`: the fixed tubes about the curves.
* `HandleCalculus.exists_areSlideRelated_of_isDiagramOf`: the levels correspond.
-/

open Set Function Metric Topology Filter Complex
open scoped Manifold ContDiff Real
open Canon (differential)

noncomputable section

namespace HandleCalculus

open Cerf

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

/-- **A diagram gives a node with tubes leaving the surface.** -/
theorem exists_node_of_isDiagramOf_tubes {T : Trisection.Diagram}
    {X : Manifold.OrientedManifold.{0} (𝓡 4)} (hX : Trisection.IsDiagramOf T X) :
    ∃ (f : X.carrier → ℝ) (N : Cerf.Node X.carrier)
      (o : Manifold.Orientation (𝓡 3) (PieceSplitting.boundary (T.k 0)).carrier)
      (c : T.surface.carrier × E1 → (PieceSplitting.boundary (T.k 0)).carrier)
      (H : Fin 2 → Set (PieceSplitting.boundary (T.k 0)).carrier)
      (j : (PieceSplitting.boundary (T.k 0)).carrier → X.carrier),
      Canon.IsMorseFunction (𝓡 4) f ∧ Cerf.IsNodeOf f N ∧ N.IsRegular ∧
        IsLevelConfiguration T (orientedBoundary (T.k 0) o) c H ∧
        IsLevelCopy N X.orientation (orientedBoundary (T.k 0) o) j ∧
        ∃ σ : Fin N.count ≃ Fin T.genus, ∀ i,
          (∀ s, ∃ x ∈ range (T.curve 2 (σ i)), j (c (x, 0)) = N.tube i (s, 0)) ∧
          ∃ ξ : ℂ, ξ ≠ 0 ∧ ∀ s x v, j (c (x, 0)) = N.tube i (s, 0) →
            mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 4) (N.tube i) (s, 0) ((0 : ℝ), ξ) ≠
              mfderiv (𝓡 2) (𝓡 4) (fun y => j (c (y, 0))) x v := by
  obtain ⟨Φ, piece, h⟩ := exists_isDiagramTube hX
  obtain ⟨τ, c₁, A, U, J, ψ, V, φ, p, Z, χ, hJ, hV, hZ, hle, hlt⟩ := h.exists_diagramField
  obtain ⟨N, hcut, hN, hcirc⟩ := hZ.exists_fieldNode h hJ hV hle hlt
  obtain ⟨f, hf, hps⟩ := hZ.exists_pseudoGradient
  obtain ⟨σ, hσ⟩ := hZ.exists_tubeCircles h hJ hV hN hcut hcirc
  obtain ⟨g, e, hd⟩ := h.exists_pieceData 0
  obtain ⟨o, c, hce, hcfg⟩ := h.exists_levelConfiguration hd.continuousOn hd.injOn hd.image_eq
    hd.isLocalDiffeomorphOn_chart hd.injOn_chart hd.mem_iff fun x r θ h0 h1 h2 h3 => by
      simpa using hd.apply_polar x r θ h0 h1 h2 h3
  have hreg : ∀ y, τ y = 0 → differential (𝓡 4) 𝓘(ℝ, ℝ) τ y ≠ 0 := fun y hy h0 => by
    have := hZ.isFlowCut.pos y hy
    rw [h0] at this
    exact lt_irrefl (0 : ℝ) this
  obtain ⟨hval, hcopy⟩ := hd.exists_levelCopy h hcfg.isLocalDiffeomorph hce hcfg.preserves
    hZ.isFlowCut.contMDiff hle hlt hreg
  have hj : (fun y => openedMap Φ g (PieceSplitting.incl (c (y, 0)))) = fun y => Φ (y, 0) :=
    funext fun y => by rw [hval]; simp [shrink]
  refine ⟨f, N, o, c, _, fun y => openedMap Φ g (PieceSplitting.incl y), hf, ⟨Z, χ, hps, hN⟩,
    hN.isRegular, hcfg, hcopy N hcut, σ, fun i => ⟨fun s => ?_, ?_⟩⟩
  · obtain ⟨x, hx, hxs⟩ := (hσ i).1 s
    exact ⟨x, hx, (congrFun hj x).trans hxs⟩
  · obtain ⟨ξ, hξ0, hξ⟩ := (hσ i).2
    refine ⟨ξ, hξ0, fun s x v hs => ?_⟩
    rw [hj]
    exact hξ s x v ((congrFun hj x).symm.trans hs)

variable {T : Trisection.Diagram} {Y : Canon.ClosedOrientedManifold 3}
  {c : T.surface.carrier × E1 → Y.carrier} {H : Fin 2 → Set Y.carrier}

/-- The normal coordinate followed by the surface across the curve. -/
private def bandLine : ℂ →L[ℝ] E1 :=
  (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).comp
    Complex.reCLM

/-- **Tubes about the curves of the last colour.**  Their imaginary normal coordinate runs in the
surface. -/
theorem exists_surfaceTubes (h : IsLevelConfiguration T Y c H) :
    ∃ K : Fin T.genus → ℝ × ℂ → Y.carrier, IsTubes K ∧
      (∀ l s, K l (s, 0) = c (T.curve 2 l (Circle.exp s), 0)) ∧
      ∀ l (t a y : ℝ), ∃ v : EuclideanSpace ℝ (Fin 2),
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (K l) (t, 0) (a, y • I) :
            EuclideanSpace ℝ (Fin 3)) =
          mfderiv (𝓡 2) (𝓡 3) (fun x => c (x, 0)) (T.curve 2 l (Circle.exp t)) v := by
  have : T2Space T.surface.carrier :=
    (h.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft (0 : E1))).t2Space
  obtain ⟨hcpt, -⟩ := h.compactSpace_and_connectedSpace
  choose e he hcore using fun l => Canon.exists_annularBand T.surface.orientation.toOther
    (Canon.SimpleClosedCurve.ofCircle (T.curve 2 l)
      (T.isSmoothEmbedding 2 l))
  have hcurve : ∀ l t, e l (t / (2 * π), 0) = T.curve 2 l (Circle.exp t) := fun l t => by
    rw [hcore]
    show T.curve 2 l (Circle.exp (2 * π * (t / (2 * π)))) = _
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
  set A : ℝ × ℂ →L[ℝ] ℝ × ℝ :=
    (((2 * π)⁻¹ : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
  set L : ℝ × ℂ →L[ℝ] E1 := bandLine.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)
  set K₀ : Fin T.genus → ℝ × ℂ → Y.carrier := fun l q => c (e l (A q), L q)
  have hA : ∀ q, A q = (q.1 / (2 * π), q.2.im) := fun q => by simp [A, div_eq_inv_mul]
  have hAm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ × ℝ) ∞ A := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact A.contMDiff
  have hLm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E1) ∞ L := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact L.contMDiff
  have hQ : ∀ l, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ((𝓡 2).prod (𝓡 1)) ∞
      fun q : ℝ × ℂ => (e l (A q), L q) := fun l => ((he l).contMDiff.comp hAm).prodMk hLm
  have hK₀ : ∀ l, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (K₀ l) := fun l =>
    h.isLocalDiffeomorph.contMDiff.comp (hQ l)
  have hper : ∀ l t w, K₀ l (t + 2 * π, w) = K₀ l (t, w) := fun l t w => by
    show c (e l (A (t + 2 * π, w)), bandLine w) = c (e l (A (t, w)), bandLine w)
    rw [hA, hA, add_div, div_self Real.two_pi_pos.ne', (he l).periodic]
  have hcore₀ : ∀ l t, K₀ l (t, 0) = c (T.curve 2 l (Circle.exp t), 0) := fun l t => by
    show c (e l (A (t, 0)), bandLine 0) = _
    rw [hA, map_zero, ← hcurve]
    simp
  have hcores : IsCores K₀ := by
    refine ⟨hK₀, hper, fun l s => ?_, fun l l' s t est => ?_⟩
    · have hl := h.isLocalDiffeomorph (e l (A (s, 0)), L (s, 0))
      have dA : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ × ℝ) A (s, 0) A := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact A.hasFDerivAt.hasMFDerivAt
      have dL : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E1) L (s, 0) L := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact L.hasFDerivAt.hasMFDerivAt
      have dQ := ((((he l).contMDiff.mdifferentiableAt (x := A (s, 0)) (by simp)).hasMFDerivAt.comp
        ((s, 0) : ℝ × ℂ) dA).prodMk dL)
      have dK : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (K₀ l) (s, 0) = _ :=
        ((hl.mdifferentiableAt (by simp)).hasMFDerivAt.comp ((s, 0) : ℝ × ℂ) dQ).mfderiv
      have hinj : Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (K₀ l) (s, 0)) := by
        rw [dK]
        intro u v huv
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((Canon.bijective_differential hl (by simp)).1 huv)
        have h4 : A u = A v := ((he l).bijective_mfderiv (A (s, 0))).1 h1
        replace h4 := Prod.ext_iff.1 ((hA u).symm.trans (h4.trans (hA v)))
        refine Prod.ext (by simpa [Real.pi_ne_zero] using h4.1) (Complex.ext ?_ h4.2)
        have h5 : L u = L v := h2
        have h6 := congrArg (fun w : E1 => w 0) h5
        have hL : ∀ q : ℝ × ℂ, L q 0 = q.2.re := fun q => by simp [L, bandLine]
        exact (hL u).symm.trans (h6.trans (hL v))
      let D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (K₀ l) (s, 0)
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := D.toLinearMap) (by simp [Complex.finrank_real_complex])).1 hinj⟩
    · rw [hcore₀, hcore₀] at est
      have hx := congrArg Prod.fst (h.isOpenEmbedding.injective est)
      have hll : l = l' := by
        by_contra hne
        exact disjoint_left.1 ((curve_two_cutSystem T).1 hne) ⟨_, rfl⟩ ⟨_, hx.symm⟩
      subst hll
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1
        ((T.isSmoothEmbedding 2 l).isEmbedding.injective hx)
      exact ⟨rfl, n, by linarith⟩
  obtain ⟨U, -, hU, r, hr, hrad⟩ := exists_radius (P := ℝ) (K := fun _ => K₀)
    (fun l => (hK₀ l).comp contMDiff_snd) (fun _ => hper) isCompact_singleton
    (S := {(0 : ℝ)}) (fun _ _ => hcores)
  obtain ⟨hrb, hri⟩ := hrad 0 (hU rfl)
  refine ⟨Cerf.shrink (r / 2) K₀, isTubes_squeezeMix hK₀ hper hrb hri le_rfl (by positivity)
    (by linarith) (fun w => mem_ball_zero_iff.2
      ((norm_squeezeMix_zero_lt (by positivity) w).trans_le (by linarith))),
    fun l s => ?_, fun l t a y => ?_⟩
  · show K₀ l (s, squeezeMix 0 (r / 2) 0) = _
    rw [show squeezeMix 0 (r / 2) 0 = (0 : ℂ) by simp [squeezeMix], hcore₀]
  · -- the imaginary line runs in the surface
    set K := Cerf.shrink (r / 2) K₀
    set ι : ℝ × ℝ →L[ℝ] ℝ × ℂ :=
      (ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.toSpanSingleton ℝ I)
    set ρ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 / (2 * π),
      (squeezeMix 0 (r / 2) (q.2 • I)).im)
    have hρ : ContDiff ℝ ∞ ρ :=
      (contDiff_fst.div_const _).prodMk (Complex.imCLM.contDiff.comp
        (contDiff_squeezeMix.comp ((contDiff_const (c := ((0 : ℝ), r / 2))).prodMk
          (contDiff_snd.smul contDiff_const))))
    have hKι : K l ∘ ι = (fun x => c (x, 0)) ∘ (e l ∘ ρ) := funext fun q => by
      show c (e l (A (q.1, squeezeMix 0 (r / 2) (q.2 • I))),
        bandLine (squeezeMix 0 (r / 2) (q.2 • I))) = c (e l (ρ q), 0)
      rw [hA]
      congr 2
      refine PiLp.ext fun i => ?_
      simp [bandLine, squeezeMix]
    have hKm : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (K l) (ι (t, 0)) :=
      ((hK₀ l).comp (contMDiff_prod_of_contDiff (contDiff_fst.prodMk
        (contDiff_squeezeMix.comp ((contDiff_const (c := ((0 : ℝ), r / 2))).prodMk
          contDiff_snd))))).mdifferentiableAt (by simp)
    have hιm : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ι (t, 0) ι := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact ι.hasFDerivAt.hasMFDerivAt
    have hcm : MDifferentiableAt (𝓡 2) (𝓡 3) (fun x => c (x, 0)) (e l (ρ (t, 0))) :=
      (h.isLocalDiffeomorph.contMDiff.comp
        (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
    have heρ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (e l ∘ ρ) (t, 0) :=
      ((he l).contMDiff.comp hρ.contMDiff).mdifferentiableAt (by simp)
    have hl := hKm.hasMFDerivAt.comp (t, (0 : ℝ)) hιm
    rw [hKι] at hl
    have hd := DFunLike.congr_fun
      (hl.mfderiv.symm.trans (hcm.hasMFDerivAt.comp (t, (0 : ℝ)) heρ.hasMFDerivAt).mfderiv) (a, y)
    have h0 : ρ (t, 0) = (t / (2 * π), 0) := by simp [ρ, squeezeMix]
    rw [show ι (t, 0) = (t, 0) by simp [ι]] at hd
    have hx : e l (ρ (t, 0)) = T.curve 2 l (Circle.exp t) := by rw [h0, hcurve]
    refine ⟨(mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (e l ∘ ρ) (t, 0) (a, y) : EuclideanSpace ℝ (Fin 2)),
      Eq.trans ?_ (hd.trans (by rw [← hx]; rfl))⟩
    show _ = mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (K l) (t, 0) (ι (a, y))
    simp [ι]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {N : Cerf.Node M} {o : Manifold.Orientation (𝓡 4) M}
  {j : Y.carrier → M}

/-- Tubes in the level about the curves which leave the surface give nodes with the handles of
those with the fixed tubes. -/
theorem haveSameHandles_surfaceTubes (hN : N.IsRegular) (hj : IsLevelCopy N o Y j)
    {K : Fin T.genus → ℝ × ℂ → Y.carrier} (hK : IsTubes K)
    (hK0 : ∀ l s, K l (s, 0) = c (T.curve 2 l (Circle.exp s), 0))
    (hKI : ∀ l (t a y : ℝ), ∃ v : EuclideanSpace ℝ (Fin 2),
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (K l) (t, 0) (a, y • I) :
          EuclideanSpace ℝ (Fin 3)) =
        mfderiv (𝓡 2) (𝓡 3) (fun x => c (x, 0)) (T.curve 2 l (Circle.exp t)) v)
    (σ : Fin N.count ≃ Fin T.genus) {S : Fin N.count → ℝ × ℂ → Y.carrier} (hS : IsTubes S)
    (hcirc : ∀ i, (∀ s, ∃ x ∈ range (T.curve 2 (σ i)), c (x, 0) = S i (s, 0)) ∧
      ∃ ξ : ℂ, ξ ≠ 0 ∧ ∀ (s : ℝ) (x : T.surface.carrier) (v : EuclideanSpace ℝ (Fin 2)),
        c (x, 0) = S i (s, 0) →
          (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (S i) (s, 0) ((0 : ℝ), ξ) :
              EuclideanSpace ℝ (Fin 3)) ≠
            mfderiv (𝓡 2) (𝓡 3) (fun y => c (y, 0)) x v) :
    HaveSameHandles (N.withTube fun i p => j (S i p))
      (N.withTube fun i p => j (K (σ i) p)) := by
  have hK' : IsTubes fun i => K (σ i) :=
    ⟨fun i => hK.contMDiff _, fun i => hK.periodic _, fun i => hK.mfderiv_bijective _,
      fun i l s t w w' e => (hK.injective _ _ s t w w' e).imp (fun h => σ.injective h) id⟩
  obtain ⟨ε, τ, hε, hτ, hT, hg⟩ := exists_reparam_isGermJoined
    (τ₀ := fun a : Fin 0 => a.elim0) hK' hS (fun i s => by
      obtain ⟨_, ⟨u, rfl⟩, hu⟩ := (hcirc i).1 s
      exact ⟨Complex.arg u, by rw [hK0, Circle.exp_arg, hu]⟩)
    fun i => by
      obtain ⟨ξ, hξ0, hξ⟩ := (hcirc i).2
      refine ⟨ξ, hξ0, fun s t a y e => ?_⟩
      obtain ⟨v, hv⟩ := hKI (σ i) t a y
      rw [hv]
      exact hξ s _ v ((hK0 _ _).symm.trans e.symm)
  obtain ⟨-, hre⟩ := hj.haveSameHandles_reparam hN hS 0 hε (σ := fun i => ⇑(τ i)) hτ
  simp only [Pi.zero_apply, zero_add] at hre
  exact hre.trans _ _ _ (hj.haveSameHandles_of_isGermJoined hN hT hK' hg)

/-- **The levels of the nodes of two manifolds of one diagram correspond** with the framed
cores. -/
theorem exists_areSlideRelated_of_isDiagramOf {X X' : Manifold.OrientedManifold.{0} (𝓡 4)}
    (hX : Trisection.IsDiagramOf T X) (hX' : Trisection.IsDiagramOf T X') :
    ∃ (f : X.carrier → ℝ) (N : Cerf.Node X.carrier) (f' : X'.carrier → ℝ)
      (N' : Cerf.Node X'.carrier), Canon.IsMorseFunction (𝓡 4) f ∧ Cerf.IsNodeOf f N ∧
        Canon.IsMorseFunction (𝓡 4) f' ∧ Cerf.IsNodeOf f' N' ∧
        AreSlideRelated N X.orientation N' X'.orientation := by
  obtain ⟨f, N, o, c, H, j, hf, hfN, hN, hcfg, hj, σ, hσ⟩ := exists_node_of_isDiagramOf_tubes hX
  obtain ⟨f', N', o', c', H', j', hf', hfN', hN', hcfg', hj', σ', hσ'⟩ :=
    exists_node_of_isDiagramOf_tubes hX'
  refine ⟨f, N, f', N', hf, hfN, hf', hfN', ?_⟩
  obtain ⟨K, hK, hK0, hKI⟩ := exists_surfaceTubes hcfg
  obtain ⟨φ, δ, hδ, hφo, hφ⟩ := hcfg.exists_levelDiffeomorph hcfg'
  have hφ0 : ∀ x, φ (c (x, 0)) = c' (x, 0) := fun x => hφ x 0 (by simpa using hδ)
  obtain ⟨S, hS, hjS⟩ := hj.exists_tubeLift hN
  obtain ⟨S', hS', hjS'⟩ := hj'.exists_tubeLift hN'
  have hSj : ∀ i p, j (S i p) = N.tube i p := fun i p => congrFun (congrFun hjS i) p
  have hS'j : ∀ i p, j' (S' i p) = N'.tube i p := fun i p => congrFun (congrFun hjS' i) p
  set ρ : Fin N.count ≃ Fin N'.count := σ.trans σ'.symm
  have hρ : ∀ i, σ' (ρ i) = σ i := fun i => by simp [ρ]
  set S'' : Fin N.count → ℝ × ℂ → (PieceSplitting.boundary (T.k 0)).carrier :=
    fun i p => φ.symm (S' (ρ i) p)
  have hφS : ∀ i, φ ∘ S'' i = S' (ρ i) := fun i => funext fun p => φ.apply_symm_apply _
  have hS''m : ∀ i p, HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (S'' i) p
      ((mfderiv (𝓡 3) (𝓡 3) φ.symm (S' (ρ i) p)).comp
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (S' (ρ i)) p)) := fun i p =>
    (φ.symm.mdifferentiable (by simp) _).hasMFDerivAt.comp p
      ((hS'.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt
  have hS'' : IsTubes S'' :=
    { contMDiff := fun i => φ.symm.contMDiff.comp (hS'.contMDiff _)
      periodic := fun i t w => congrArg φ.symm (hS'.periodic _ t w)
      mfderiv_bijective := fun i p => by
        rw [(hS''m i p).mfderiv]
        exact (Canon.bijective_differential (φ.symm.isLocalDiffeomorph _) (by simp)).comp
          (hS'.mfderiv_bijective _ p)
      injective := fun i l s t w w' e =>
        (hS'.injective _ _ s t w w' (φ.symm.injective e)).imp (fun h => ρ.injective h) id }
  -- both systems have the germs of the fixed tubes
  have h₁ := haveSameHandles_surfaceTubes (Y := orientedBoundary (T.k 0) o) (c := c)
    hN hj hK hK0 hKI σ hS fun i => by
    refine ⟨fun s => ?_, ?_⟩
    · obtain ⟨x, hx, e⟩ := (hσ i).1 s
      exact ⟨x, hx, hj.2.1.injective (e.trans (hSj i _).symm)⟩
    · obtain ⟨ξ, hξ0, hξ⟩ := (hσ i).2
      refine ⟨ξ, hξ0, fun s x v e he => hξ s x v (by rw [e, hSj]) ?_⟩
      have h1 := mfderiv_comp (s, (0 : ℂ)) (hj.1.mdifferentiableAt (by simp))
        ((hS.contMDiff i).mdifferentiableAt (by simp))
      have h2 := mfderiv_comp x (hj.1.mdifferentiableAt (by simp))
        ((hcfg.isLocalDiffeomorph.contMDiff.comp
          (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp) :
            MDifferentiableAt (𝓡 2) (𝓡 3) (fun y => c (y, (0 : E1))) x)
      rw [show j ∘ S i = N.tube i from funext (hSj i), ← modelWithCornersSelf_prod,
        chartedSpaceSelf_prod] at h1
      refine (DFunLike.congr_fun h1 ((0 : ℝ), ξ)).trans (Eq.trans ?_ (DFunLike.congr_fun h2 v).symm)
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at he
      show mfderiv (𝓡 3) (𝓡 4) j (S i (s, 0)) _ = mfderiv (𝓡 3) (𝓡 4) j (c (x, 0)) _
      rw [e]
      exact congrArg (mfderiv (𝓡 3) (𝓡 4) j (S i (s, 0))) he
  have h₂ := haveSameHandles_surfaceTubes (Y := orientedBoundary (T.k 0) o) (c := c)
    hN hj hK hK0 hKI σ hS'' fun i => by
    refine ⟨fun s => ?_, ?_⟩
    · obtain ⟨x, hx, e⟩ := (hσ' (ρ i)).1 s
      rw [hρ] at hx
      exact ⟨x, hx, φ.injective ((hφ0 x).trans
        ((hj'.2.1.injective (e.trans (hS'j _ _).symm)).trans (congrFun (hφS i) _).symm))⟩
    · obtain ⟨ξ, hξ0, hξ⟩ := (hσ' (ρ i)).2
      refine ⟨ξ, hξ0, fun s x v e he => ?_⟩
      have e' : c' (x, 0) = S' (ρ i) (s, 0) := by
        rw [← hφ0, e]
        exact congrFun (hφS i) _
      refine hξ s x v (by rw [e', hS'j]) ?_
      have hc : ∀ {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
          (d : T.surface.carrier × E1 → Z), IsLocalDiffeomorph ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ d →
          MDifferentiableAt (𝓡 2) (𝓡 3) (fun y => d (y, (0 : E1))) x := fun d hd =>
        (hd.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
      have hS'd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (S' (ρ i)) (s, 0) :=
        (hS'.contMDiff _).mdifferentiableAt (by simp)
      have hS''d : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (S'' i) (s, 0) :=
        (hS''.contMDiff _).mdifferentiableAt (by simp)
      have h1 := mfderiv_comp (s, (0 : ℂ)) (hj'.1.mdifferentiableAt (by simp)) hS'd
      have h2 := mfderiv_comp x (hj'.1.mdifferentiableAt (by simp)) (hc c' hcfg'.isLocalDiffeomorph)
      have h3 := mfderiv_comp (s, (0 : ℂ)) (φ.mdifferentiable (by simp) _) hS''d
      have h4 := mfderiv_comp x (φ.mdifferentiable (by simp) _) (hc c hcfg.isLocalDiffeomorph)
      rw [hφS] at h3
      rw [show (φ ∘ fun y => c (y, (0 : E1))) = fun y => c' (y, 0) from funext hφ0] at h4
      rw [show j' ∘ S' (ρ i) = N'.tube (ρ i) from funext (hS'j _), ← modelWithCornersSelf_prod,
        chartedSpaceSelf_prod] at h1
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h3 he
      refine (DFunLike.congr_fun h1 ((0 : ℝ), ξ)).trans (Eq.trans ?_ (DFunLike.congr_fun h2 v).symm)
      have key : (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S' (ρ i)) (s, 0) ((0 : ℝ), ξ) :
            EuclideanSpace ℝ (Fin 3)) =
          mfderiv (𝓡 2) (𝓡 3) (fun y => c' (y, 0)) x v := by
        refine (DFunLike.congr_fun h3 ((0 : ℝ), ξ)).trans
          (Eq.trans ?_ (DFunLike.congr_fun h4 v).symm)
        show mfderiv (𝓡 3) (𝓡 3) φ (S'' i (s, 0)) _ = mfderiv (𝓡 3) (𝓡 3) φ (c (x, 0)) _
        rw [e]
        exact congrArg (mfderiv (𝓡 3) (𝓡 3) φ (S'' i (s, 0))) he
      show mfderiv (𝓡 3) (𝓡 4) j' (S' (ρ i) (s, 0)) _ = mfderiv (𝓡 3) (𝓡 4) j' (c' (x, 0)) _
      rw [e']
      exact congrArg (mfderiv (𝓡 3) (𝓡 4) j' (S' (ρ i) (s, 0))) key
  set N₃ : Cerf.Node X.carrier := N.withTube fun i p => j (S'' i p)
  have hN₃ : N₃.IsRegular := hN.withTube (hj.isTubeSystem hS'')
  have hsame : HaveSameHandles N N₃ := by
    have := h₁.trans _ _ _ (h₂.symm _ _)
    rwa [hjS] at this
  refine ⟨N₃, N₃, N₃, hsame, hN₃, hN₃, .inl rfl, .refl _, ?_⟩
  refine ⟨orientedBoundary (T.k 0) o, orientedBoundary (T.k 0) o', j, j', φ, ρ, fun i t =>
    tangentMap (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (S'' i) ⟨(2 * π * t, 0), ((0 : ℝ), (1 : ℂ))⟩,
    ⟨hj.1, hj.2.1, hj.2.2.1, hj.2.2.2⟩, hj', hφo, fun i t => ?_, fun i t => ?_⟩
  · rw [← tangentMap_comp_at _ (hj.1.mdifferentiableAt (by simp))
      ((hS''.contMDiff i).mdifferentiableAt (by simp))]
    rfl
  · rw [← tangentMap_comp_at _ (φ.mdifferentiable (by simp) _)
      ((hS''.contMDiff i).mdifferentiableAt (by simp))]
    refine (congrArg (fun F : ℝ × ℂ → (orientedBoundary (T.k 0) o').carrier => tangentMap (𝓡 3)
      (𝓡 4) j' (tangentMap (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) F _)) (hφS i)).trans ?_
    rw [← tangentMap_comp_at _ (hj'.1.mdifferentiableAt (by simp))
        ((hS'.contMDiff _).mdifferentiableAt (by simp)),
      show j' ∘ S' (ρ i) = N'.tube (ρ i) from funext (hS'j _)]
    rfl

end HandleCalculus

end
