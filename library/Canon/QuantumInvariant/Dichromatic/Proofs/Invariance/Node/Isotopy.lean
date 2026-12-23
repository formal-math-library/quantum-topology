/-
Presentations of nodes with isotopic tubes.
-/
import Canon.Bridge.Proofs.SpinModular.Pair.DualReading
import Canon.Lemmas.HandleCalculus.Proofs.Isotopy.Extension
import Canon.Lemmas.Manifold.CircleExp
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Level
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.LevelMap
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Node.Transport

/-!
# Nodes with isotopic tubes

An isotopy of the tubes in the level lifts to a copy of the level and there extends to an isotopy
of the copy, which carries a surgery link with the circles read off it to one for the moved
circles.

## Main results

* `HandleCalculus.exists_diffeomorph_of_tubeFamily`: isotopy extension for families of tubes.
* `HandleCalculus.IsPairPresentation.exists_of_isTubeIsotopy`: presentations follow isotopies.
* `HandleCalculus.Cerf.Node.IsTubeIsotopy.symm`: tube isotopies run backwards.
-/

noncomputable section

open Set Function Metric Filter
open scoped Manifold ContDiff Topology
open Canon (ClosedOrientedManifold)

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A family of disjoint tubes of period `2π` in a closed three-manifold is followed on the
closed tubes of radius one by an orientation preserving diffeomorphism. -/
theorem exists_diffeomorph_of_tubeFamily {Y : ClosedOrientedManifold 3} {m : ℕ}
    (H : ℝ → Fin m → ℝ × ℂ → Y.carrier)
    (hH : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => H q.1 i q.2)
    (hper : ∀ t i w, Periodic (fun s => H t i (s, w)) (2 * Real.pi))
    (himm : ∀ t i p, Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (H t i) p))
    (hinj : ∀ t i l s s' v v', H t i (s, v) = H t l (s', v') →
      i = l ∧ v = v' ∧ ∃ k : ℤ, s - s' = k * (2 * Real.pi)) :
    ∃ φ : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier,
      (Manifold.Orientation.ofOther Y.orientation).Preserves
        (Manifold.Orientation.ofOther Y.orientation) φ ∧
      ∀ i s w, ‖w‖ ≤ 1 → φ (H 0 i (s, w)) = H 1 i (s, w) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨Diffeomorph.refl _ _ _, fun x => Manifold.Orientation.preservesAt_id _ x,
      fun i => i.elim0⟩
  let c : Fin m → ℂ := fun i => ((3 * i.val : ℝ) : ℂ)
  have hsep : ∀ {i l w}, w ∈ ball (c i) (3 / 2) → w ∈ ball (c l) (3 / 2) → i = l := by
    intro i l w hi hl
    rw [mem_ball] at hi hl
    have h : dist (c i) (c l) < 3 := by
      have := dist_triangle_left (c i) (c l) w
      linarith
    rw [dist_eq_norm, show c i - c l = (((3 * ((i.val : ℤ) - l.val) : ℤ) : ℝ) : ℂ) by
      simp [c]; ring, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs] at h
    have h' : |3 * ((i.val : ℤ) - l.val)| < 3 := by exact_mod_cast h
    rw [abs_lt] at h'
    exact Fin.ext (by omega)
  let F : ℝ × (Circle × ℂ) → Y.carrier := fun p =>
    if h : ∃ i, p.2.2 ∈ ball (c i) (3 / 2) then
      H p.1 h.choose (Complex.arg p.2.1, p.2.2 - c h.choose) else H 0 ⟨0, hm⟩ (0, 0)
  have hF : ∀ (t s : ℝ) (w : ℂ) (i : Fin m), w ∈ ball (c i) (3 / 2) →
      F (t, (Circle.exp s, w)) = H t i (s, w - c i) := fun t s w i hw => by
    have h : ∃ i, w ∈ ball (c i) (3 / 2) := ⟨i, hw⟩
    simp only [F, dif_pos h]
    rw [hsep h.choose_spec hw]
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp s))
    rw [hk]
    exact (hper t i (w - c i)).int_mul k s
  let N : Set (Circle × ℂ) := univ ×ˢ ⋃ i, ball (c i) (3 / 2)
  let K : Set (Circle × ℂ) := univ ×ˢ ⋃ i, closedBall (c i) 1
  have hN : IsOpen N := isOpen_univ.prod (isOpen_iUnion fun _ => isOpen_ball)
  have hKc : IsCompact K :=
    isCompact_univ.prod (isCompact_iUnion fun _ => isCompact_closedBall _ _)
  have hKN : K ⊆ N := prod_mono subset_rfl
    (iUnion_mono fun i => closedBall_subset_ball (by norm_num))
  -- through the exponential the family is the given one
  let g : ℝ × ℂ → Circle × ℂ := fun p => (Circle.exp p.1, p.2)
  have hg : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ g := fun p =>
    (Manifold.isLocalDiffeomorph_circleExp p.1).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph p.2)
  have hev : ∀ (t : ℝ) (s : ℝ) (w : ℂ) (i : Fin m), w ∈ ball (c i) (3 / 2) →
      (fun q : ℝ × (ℝ × ℂ) => F (q.1, g q.2)) =ᶠ[𝓝 (t, (s, w))]
        fun q => H q.1 i (q.2.1, q.2.2 - c i) := fun t s w i hw => by
    filter_upwards [(continuous_snd.comp continuous_snd).continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds (show w ∈ ball (c i) (3 / 2) from hw))] with q hq
    exact hF q.1 q.2.1 q.2.2 i hq
  have hsm : ContMDiffOn (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞ F
      (univ ×ˢ N) := by
    rintro ⟨t, z, w⟩ ⟨-, -, hw⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hw
    obtain ⟨s, rfl⟩ : ∃ s, Circle.exp s = z := ⟨_, Circle.exp_arg z⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hG : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)))
        (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) ∞ (Prod.map id g) (t, (s, w)) :=
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph t).prodMap (hg (s, w))
    refine hG.contMDiffAt_comp_iff_o.1 ?_
    refine ContMDiffAt.congr_of_eventuallyEq ?_ (hev t s w i hi)
    exact ((hH i).comp (contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk
      ((contMDiff_snd.comp contMDiff_snd).sub contMDiff_const)))).contMDiffAt
  have hi' : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (fun x => F (t, x)) K := by
    rintro t - ⟨z, w⟩ ⟨-, hw⟩ ⟨z', w'⟩ ⟨-, hw'⟩ e
    obtain ⟨i, hi⟩ := mem_iUnion.1 hw
    obtain ⟨l, hl⟩ := mem_iUnion.1 hw'
    obtain ⟨s, rfl⟩ : ∃ s, Circle.exp s = z := ⟨_, Circle.exp_arg z⟩
    obtain ⟨s', rfl⟩ : ∃ s, Circle.exp s = z' := ⟨_, Circle.exp_arg z'⟩
    simp only [hF t s w i (closedBall_subset_ball (by norm_num) hi),
      hF t s' w' l (closedBall_subset_ball (by norm_num) hl)] at e
    obtain ⟨rfl, hv, k, hk⟩ := hinj t i l _ _ _ _ e
    exact Prod.ext (Circle.exp_eq_exp.2 ⟨k, by linarith⟩) (sub_left_inj.1 hv)
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K,
      Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (fun x => F (t, x)) x) := by
    rintro t ht ⟨z, w⟩ ⟨hz, hw⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hw
    have hi' : w ∈ ball (c i) (3 / 2) := closedBall_subset_ball (by norm_num) hi
    obtain ⟨s, rfl⟩ : ∃ s, Circle.exp s = z := ⟨_, Circle.exp_arg z⟩
    have hev' : (fun p => F (t, g p)) =ᶠ[𝓝 (s, w)] fun p => H t i (p.1, p.2 - c i) :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually (hev t s w i hi')
    have hsl : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) ∞
        fun x : Circle × ℂ => (t, x) := contMDiff_const.prodMk contMDiff_id
    have hFd : MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (fun x => F (t, x))
        (g (s, w)) :=
      (((hsm (t, g (s, w)) ⟨mem_univ _, hKN ⟨mem_univ _, hw⟩⟩).contMDiffAt
        ((isOpen_univ.prod hN).mem_nhds ⟨mem_univ _, hKN ⟨mem_univ _, hw⟩⟩)).comp
          (g (s, w)) hsl.contMDiffAt).mdifferentiableAt (by simp)
    have hsh : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
        (fun p : ℝ × ℂ => (p.1, p.2 - c i)) (s, w) (ContinuousLinearMap.id ℝ (ℝ × ℂ)) :=
      (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℂ)) (s, w)).prodMk
        ((((hasFDerivAt_id w).sub_const (c i)).hasMFDerivAt).comp (s, w)
          (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℂ)) (s, w)))
    have hHd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (H t i) (s, w - c i) :=
      ((hH i).comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp (s, w) hFd ((hg (s, w)).mdifferentiableAt (by simp))
    rw [show ((fun x => F (t, x)) ∘ g) = fun p => F (t, g p) from rfl, hev'.mfderiv_eq,
      show (fun p : ℝ × ℂ => H t i (p.1, p.2 - c i)) =
        H t i ∘ fun p : ℝ × ℂ => (p.1, p.2 - c i) from rfl,
      mfderiv_comp (s, w) hHd hsh.mdifferentiableAt, hsh.mfderiv] at h1
    intro a b e
    obtain ⟨a', rfl⟩ := (Canon.bijective_differential (hg (s, w)) (by simp)).2 a
    obtain ⟨b', rfl⟩ := (Canon.bijective_differential (hg (s, w)) (by simp)).2 b
    refine congrArg _ (himm t i (s, w - c i) ?_)
    exact (DFunLike.congr_fun h1 a').trans (e.trans (DFunLike.congr_fun h1 b').symm)
  obtain ⟨Φ, σ, hΦ, hΦ', hΦ0, -, -, hσ0, hσ1, -, hfol⟩ :=
    Isotopy.exists_isotopy_of_family hN (hsm.mono (prod_mono (subset_univ _) subset_rfl)) hKc
      hKN hi' hd isOpen_univ fun _ _ _ _ => mem_univ _
  have hiso : Canon.IsIsotopicToIdIn (𝓡 3) univ (Φ 1) :=
    ⟨Φ, hΦ, hΦ', hΦ0, rfl, univ, isCompact_univ, subset_rfl, fun _ x hx =>
      absurd (mem_univ x) hx⟩
  refine ⟨Φ 1, fun x => (Manifold.Orientation.preservesAt_iff_other _ _ _ x).2
    (hiso.isOrientationPreserving Y.orientation x), fun i s w hw => ?_⟩
  have hmem : w + c i ∈ ball (c i) (3 / 2) := by
    rw [mem_ball, dist_add_self_left]
    linarith
  have h := hfol 1 (Circle.exp s, w + c i) ⟨mem_univ _, mem_iUnion.2 ⟨i, by
    rw [mem_closedBall, dist_add_self_left]
    exact hw⟩⟩
  rwa [hσ1, hF _ _ _ i hmem, hF _ _ _ i hmem, add_sub_cancel_right] at h

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]

/-- A presentation of the level with the tubes of a node follows an isotopy of the tubes. -/
theorem IsPairPresentation.exists_of_isTubeIsotopy {N N' : Cerf.Node M} (hN : N.IsRegular)
    (hN' : N'.IsRegular) {o : Manifold.Orientation (𝓡 4) M} {Y : ClosedOrientedManifold 3}
    {j : Y.carrier → M} {T : Fin N.count → ℝ → TangentBundle (𝓡 3) Y.carrier}
    {F K : Canon.SpatialFramedLink} {e : Fin N.count ≃ Fin K.numComponents}
    (hj : IsLevelCopy N o Y j)
    (hT : ∀ i t, tangentMap (𝓡 3) (𝓡 4) j (T i t) = nodeBand N i t)
    (hP : IsPairPresentation Y T F K e) (hI : N.IsTubeIsotopy N') :
    ∃ (T' : Fin N'.count → ℝ → TangentBundle (𝓡 3) Y.carrier)
      (e' : Fin N'.count ≃ Fin K.numComponents), IsLevelCopy N' o Y j ∧
        (∀ i t, tangentMap (𝓡 3) (𝓡 4) j (T' i t) = nodeBand N' i t) ∧
        IsPairPresentation Y T' F K e' := by
  obtain ⟨hlow, hlevel, σ, H, hH, hsys, hH0, hH1⟩ := hI
  have hj' := hj.of_low_eq hN hN' hlow hlevel
  -- the isotopy in the copy
  choose S hS hjS using fun i => hj.exists_lift hN
    (J := 𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (hH i) fun q => (hsys q.1).mem i q.2
  have hSd : ∀ u i p, MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (fun q => S i (u, q)) p :=
    fun u i p => ((hS i).comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
  have hjd : ∀ y, MDifferentiableAt (𝓡 3) (𝓡 4) j y := fun y => hj.1.mdifferentiableAt (by simp)
  obtain ⟨φ, hφ, hφS⟩ := exists_diffeomorph_of_tubeFamily (fun u i q => S i (u, q))
    (fun i => hS i) (fun u i w s => hj.2.1.injective (by
      show j (S i (u, (s + 2 * Real.pi, w))) = j (S i (u, (s, w)))
      rw [hjS, hjS]
      exact (hsys u).periodic i s w))
    (fun u i p a b e => (hsys u).mfderiv_injective i p (by
      rw [show H u i = j ∘ fun q => S i (u, q) from funext fun q => (hjS i (u, q)).symm,
        mfderiv_comp p (hjd _) (hSd u i p)]
      exact congrArg (mfderiv (𝓡 3) (𝓡 4) j _) e))
    fun u i l s s' v v' e => (hsys u).injective i l s s' v v' (by
      simpa only [hjS] using congrArg j e)
  let vec : ℝ → TangentBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (ℝ × ℂ) := fun t =>
    ⟨(2 * Real.pi * t, 0), ((0 : ℝ), (1 : ℂ))⟩
  have hT0 : ∀ i t, T i t =
      tangentMap (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (fun q => S i (0, q)) (vec t) := fun i t => by
    refine hj.tangentMap_injective ?_
    rw [hT i t, ← tangentMap_comp_at _ (hjd _) (hSd 0 i _),
      show (j ∘ fun q => S i (0, q)) = N.tube i from
        funext fun q => (hjS i (0, q)).trans (congrFun (congrFun hH0 i) q)]
    rfl
  have hφd : ∀ y, MDifferentiableAt (𝓡 3) (𝓡 3) φ y := fun y =>
    φ.contMDiff.mdifferentiableAt (by simp)
  obtain ⟨hd, τ, χ, ρ, hτ, g, hK⟩ := hP.map φ hφ fun _ _ => rfl
  refine ⟨fun l t => tangentMap (𝓡 3) (𝓡 3) φ (T (σ.symm l) t), σ.symm.trans e,
    hj', fun l t => ?_, ⟨hd, τ, χ, ρ, hτ, g, fun l t => hK (σ.symm l) t⟩⟩
  obtain ⟨i, rfl⟩ := σ.surjective l
  show tangentMap (𝓡 3) (𝓡 4) j (tangentMap (𝓡 3) (𝓡 3) φ (T (σ.symm (σ i)) t)) = _
  rw [σ.symm_apply_apply, hT0, ← tangentMap_comp_at _ (hφd _) (hSd 0 i _),
    ← tangentMap_comp_at _ (hjd _) ((hφd _).comp _ (hSd 0 i _))]
  refine (Canon.RibbonValue.tangentMap_congr_nhds (g := N'.tube (σ i)) ?_).trans rfl
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
    (closedBall_mem_nhds (0 : ℂ) one_pos)] with q hq
  show j (φ (S i (0, q))) = _
  rw [hφS i q.1 q.2 (mem_closedBall_zero_iff.1 hq), hjS, ← hH1 i]

omit [IsManifold (𝓡 4) ∞ M] [T2Space M] in
/-- Tube isotopies run backwards. -/
theorem Cerf.Node.IsTubeIsotopy.symm {N N' : Cerf.Node M} (h : N.IsTubeIsotopy N') :
    N'.IsTubeIsotopy N := by
  obtain ⟨hlow, hlevel, e, H, hH, hsys, hH0, hH1⟩ := h
  refine ⟨hlow.symm, hlevel.symm, e.symm, fun u i => H (1 - u) (e.symm i), fun i => ?_,
    fun u => ?_, funext fun i => ?_, fun i => ?_⟩
  · exact (hH (e.symm i)).comp
      (((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  · rw [hlevel]
    exact
      { contMDiff := fun i => (hsys (1 - u)).contMDiff (e.symm i)
        periodic := fun i => (hsys (1 - u)).periodic (e.symm i)
        mfderiv_injective := fun i => (hsys (1 - u)).mfderiv_injective (e.symm i)
        injective := fun i l s t w w' he => by
          obtain ⟨h1, h2⟩ := (hsys (1 - u)).injective (e.symm i) (e.symm l) s t w w' he
          exact ⟨e.symm.injective h1, h2⟩
        mem := fun i => (hsys (1 - u)).mem (e.symm i) }
  · show H (1 - 0) (e.symm i) = N'.tube i
    rw [sub_zero, hH1, e.apply_symm_apply]
  · show H (1 - 1) (e.symm i) = N.tube (e.symm i)
    rw [sub_self, hH0]

end HandleCalculus

end
