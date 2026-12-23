/-
The frames of a comb of pants exist.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.BlockCut
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.BlockModel
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.BlockModelLifts

/-!
# The block frames exist

The legs and placements of the model give glueing data along the standard seam: `P m` by the
placement of size `m`, `Q m` by that of size `m + 1` behind the pants turn, `R m` by a placement
of the places of the first piece alone.  The pants turn sends what is outside the cap of the seam
into it, so the two orders of double glueing have the same collapse.

## Main results

* `FarTopology.ConformalBlocks.hasBlockFrames`: the frames exist.
-/

open BordismB BordismB.MarkedSurface
open scoped Manifold ContDiff Topology
open Filter Set Metric
open FarTopology.ConformalBlocks.BlockModel

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace FarTopology.ConformalBlocks

/-- A real place near the antipode is in the cap of the seam. -/
theorem mem_farCap_of_mem {v : ℝ} (hv : v ∈ Ioc (-(1 / 4) : ℝ) 0) :
    equatorChart Real.pi (v : ℂ) ∈ farCap (1 / 2) :=
  ⟨_, mem_ball_zero_iff.2 (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩), rfl⟩

/-- A far place is a turned point of the cap. -/
theorem chartPi_farPlace {a : ℝ} (ha : |a| = farPlace) :
    equatorChart Real.pi (a : ℂ) ∉ farCap (1 / 2) ∧
      polarTurn Real.pi (equatorChart Real.pi (a : ℂ)) ∈ farCap (1 / 2) := by
  have h8 := eight_le_farPlace
  have hn : ‖(a : ℂ)‖ = farPlace := by rw [Complex.norm_real, Real.norm_eq_abs, ha]
  constructor
  · rintro ⟨u, hu, he⟩
    rw [mem_ball_zero_iff, injective_equatorChart _ he, hn] at hu
    linarith
  · rw [polarTurn_pi_pi]
    exact equatorChart_zero_mem_farCap (by norm_num) (by rw [hn]; norm_num; linarith)

/-- **The two orders of double glueing collapse alike**: the identity of the two composed seam
maps, for a turn sending the outside of the cap into it. -/
theorem seam_commute {κ : (ClosedOrientedManifold.sphere 2).carrier →
      (ClosedOrientedManifold.sphere 2).carrier ⊕ (ClosedOrientedManifold.sphere 2).carrier}
    (hκ : IsSeamMap κ) (T : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier)
    (hT : ∀ p ∉ farCap (1 / 2), T p ∈ farCap (1 / 2)) {α β γ : Type*}
    (A : (ClosedOrientedManifold.sphere 2).carrier → α)
    (B : (ClosedOrientedManifold.sphere 2).carrier → β)
    (C : (ClosedOrientedManifold.sphere 2).carrier → γ)
    {x : (ClosedOrientedManifold.sphere 2).carrier} (hx : x ∉ equatorChart 0 '' sphere 0 1) :
    _root_.Equiv.sumAssoc α β γ ((κ x).elim
        (fun q => Sum.inl (Sum.map A B (κ (polarTurn Real.pi (T q)))))
        (fun q => Sum.inr (C q))) =
      (κ (polarTurn Real.pi (T x))).elim (fun q => Sum.inl (A q))
        (fun q => Sum.inr (Sum.map (fun a => B (T a)) C (κ (T.symm q)))) := by
  have hback : ∀ v ∉ farCap (1 / 2), T.symm v ∈ farCap (1 / 2) := fun v hv => by
    by_contra h
    have h' := hT _ h
    rw [T.apply_symm_apply] at h'
    exact hv h'
  cases hκx : κ x with
  | inr q =>
    -- the inner disc
    have hxf : x ∉ farCap (1 / 2) := fun h => by
      rw [hκ.far_left x h] at hκx
      exact Sum.inl_ne_inr hκx
    rw [hκ.far_right _ (hT x hxf)]
    simp [hκx]
  | inl q =>
    rcases hκ.left_cases x q hκx with ⟨hf, rfl⟩ | ⟨hf, hq⟩
    · -- the cap
      cases hκW : κ (polarTurn Real.pi (T q)) with
      | inl v => simp [hκW]
      | inr v =>
        have hTv : T.symm v ∈ farCap (1 / 2) := by
          rcases hκ.right_cases _ v hκW with ⟨-, rfl⟩ | ⟨-, h2⟩
          · rwa [T.symm_apply_apply]
          · exact hback v h2
        simp [hκW, hκ.far_left _ hTv]
    · rw [hκ.far_right _ (hT x hf)]
      simp [hκx, hκ.far_right _ (hT q hq)]

/-- Standard angles of equal numbers are equal. -/
theorem standardAngle_congr {N N' : ℕ} (h : N = N') (a : Fin N) (b : Fin N')
    (hab : (a : ℕ) = b) : standardAngle N a = standardAngle N' b := by
  subst h
  rw [Fin.ext hab]

/-- Standard points of equal numbers are equal. -/
theorem standardPoint_congr {N N' : ℕ} (h : N = N') (a : Fin N) (b : Fin N')
    (hab : (a : ℕ) = b) : standardPoint N a = standardPoint N' b := by
  subst h
  rw [Fin.ext hab]

section Frames

variable {κ : (ClosedOrientedManifold.sphere 2).carrier →
    (ClosedOrientedManifold.sphere 2).carrier ⊕ (ClosedOrientedManifold.sphere 2).carrier}
  {A f : ℕ → (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
    (ClosedOrientedManifold.sphere 2).carrier}
  {u : ∀ m, Fin m → ℝ}

/-- **The pairs of pants of the comb.** -/
theorem exists_frame_pants (hκ : IsSeamMap κ)
    (hAf : ∀ m, IsLeg m (A m) (u m) ∧ IsPlaced m (u m) (f m)) (m : ℕ) :
    ∃ (c : BlockMap m 2) (G : BlockGlueing m 2 c),
      G.collapse = (fun y => Sum.map (A m) ((polarTurn Real.pi).trans (f 1)) (κ ((f m).symm y))) ∧
      range G.seam = f m '' (equatorChart 0 '' sphere 0 1) ∧ IsBlockNumbered G ∧ LiftsLeft G := by
  have hB0e : (polarTurn Real.pi).trans (f 1) (equatorChart 0 0) = standardPoint 3 0 := by
    show f 1 (polarTurn Real.pi (equatorChart 0 0)) = _
    have h := (hAf 1).2.left 0
    rw [(hAf 1).1.last 0 rfl, Complex.ofReal_zero] at h
    rw [polarTurn_pi_zero, h]
    exact standardPoint_congr rfl _ _ rfl
  have hB0a : ∀ (j : Fin 2) (a : ℝ),
      f 1 (equatorChart Real.pi (a : ℂ)) = standardPoint (1 + 2) (Fin.natAdd 1 j) →
      (polarTurn Real.pi).trans (f 1) (polarTurn Real.pi (equatorChart Real.pi (a : ℂ))) =
        standardPoint 3 j.succ := by
    intro j a h
    show f 1 (polarTurn Real.pi (polarTurn Real.pi _)) = _
    rw [polarTurn_pi_polarTurn_pi, h]
    exact standardPoint_congr rfl _ _ (by simp [add_comm])
  have hl : ∀ j : Fin m, ∃ q ∈ farCap (1 / 2), A m q = standardPoint (m + 1) j.castSucc ∧
      f m q = standardPoint (m + 2) (Fin.castAdd 2 j) := fun j =>
    ⟨_, mem_farCap_of_mem ((hAf m).1.mem j), (hAf m).1.point j, (hAf m).2.left j⟩
  have hr : ∀ j : Fin 2, ∃ q ∈ farCap (1 / 2),
      (polarTurn Real.pi).trans (f 1) q = standardPoint (2 + 1) j.succ ∧
      f m (polarTurn Real.pi q) = standardPoint (m + 2) (Fin.natAdd m j) := by
    rw [Fin.forall_fin_two]
    refine ⟨⟨_, (chartPi_farPlace (abs_of_pos farPlace_pos)).2, hB0a 0 _ (hAf 1).2.right₀, ?_⟩,
      ⟨_, (chartPi_farPlace ((abs_neg _).trans (abs_of_pos farPlace_pos))).2,
        hB0a 1 _ (hAf 1).2.right₁, ?_⟩⟩
    · rw [polarTurn_pi_polarTurn_pi]
      exact (hAf m).2.right₀
    · rw [polarTurn_pi_polarTurn_pi]
      exact (hAf m).2.right₁
  obtain ⟨c, G, hG, hGs, hGn⟩ := exists_blockGlueing hκ (hAf m).1.upright
    ((isUpright_polarTurn _).trans (hAf 1).2.upright) (hAf m).2.upright_symm (hAf m).1.centre
    hB0e hl hr
  refine ⟨c, G, hG, hGs, hGn, liftsLeft_of_seam hκ G (hAf m).1.upright (hAf m).2.upright_symm hG
    hGn hGs fun i hi θ hθ => ?_⟩
  obtain ⟨v, hv, he⟩ := (hAf m).2.arc_left ⟨i, by omega⟩ ⟨i + 1, hi⟩
    (Fin.le_def.2 (by simp)) θ hθ
  rw [he]
  exact mem_farCap_of_mem ⟨((hAf m).1.mem _).1.trans_le hv.1, hv.2.trans ((hAf m).1.mem _).2⟩

/-- **The four-pointed spheres of the comb.** -/
theorem exists_frame_four (hκ : IsSeamMap κ)
    (hAf : ∀ m, IsLeg m (A m) (u m) ∧ IsPlaced m (u m) (f m))
    (hu : ∀ m, u (m + 1) = Fin.snoc (fun j => pantsPlace (u m j)) 0) (m : ℕ) :
    ∃ (c : BlockMap m 3) (G : BlockGlueing m 3 c),
      G.collapse = (fun y => Sum.map (A m) (pantsTurn.symm.trans (f 2))
        (κ (polarTurn Real.pi (pantsTurn ((f (m + 1)).symm y))))) ∧
      IsBlockNumbered G ∧ LiftsLeft G ∧ LiftsRight G := by
  have h8 := eight_le_farPlace
  have hB2e : pantsTurn.symm.trans (f 2) (equatorChart 0 0) = standardPoint 4 0 := by
    show f 2 (pantsTurn.symm (equatorChart 0 0)) = _
    have h := (hAf 2).2.left 0
    rw [show u 2 0 = pantsPlace 0 by
      rw [hu 1, show (0 : Fin 2) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc,
        (hAf 1).1.last 0 rfl]] at h
    rw [show equatorChart 0 0 = pantsTurn (equatorChart Real.pi (pantsPlace 0 : ℂ)) by
      rw [pantsTurn_pantsPlace (by linarith), Complex.ofReal_zero],
      pantsTurn.symm_apply_apply, h]
    exact standardPoint_congr rfl _ _ rfl
  set W := pantsTurn.trans (polarTurn Real.pi) with hW
  set g := W.symm.trans (f (m + 1)) with hg
  have hgW : ∀ q, g (W q) = f (m + 1) q := fun q =>
    congrArg (f (m + 1)) (W.symm_apply_apply q)
  have hgsymm : ∀ p, g.symm p = polarTurn Real.pi (pantsTurn ((f (m + 1)).symm p)) := fun p => by
    have h : W ((f (m + 1)).symm p) = polarTurn Real.pi (pantsTurn ((f (m + 1)).symm p)) := by
      rw [hW, Diffeomorph.coe_trans, Function.comp_apply]
    rw [← h]
    apply EquivLike.injective g
    rw [hgW, (f (m + 1)).apply_symm_apply, g.apply_symm_apply]
  have hl : ∀ j : Fin m, ∃ q ∈ farCap (1 / 2), A m q = standardPoint (m + 1) j.castSucc ∧
      g q = standardPoint (m + 3) (Fin.castAdd 3 j) := fun j => by
    refine ⟨_, mem_farCap_of_mem ((hAf m).1.mem j), (hAf m).1.point j, ?_⟩
    have hv : -farPlace < u m j := by linarith [((hAf m).1.mem j).1]
    have e : equatorChart Real.pi (u m j : ℂ) =
        W (equatorChart Real.pi (pantsPlace (u m j) : ℂ)) := by
      show _ = polarTurn Real.pi (pantsTurn _)
      rw [pantsTurn_pantsPlace hv, polarTurn_pi_zero]
    rw [e, hgW, show pantsPlace (u m j) = u (m + 1) j.castSucc by rw [hu m, Fin.snoc_castSucc],
      (hAf (m + 1)).2.left]
    exact standardPoint_congr (by omega) _ _ rfl
  have hr0 : ∀ (j : Fin 3) (a : ℝ), pantsTurn (equatorChart Real.pi (a : ℂ)) ∈ farCap (1 / 2) →
      ∀ (b : Fin (2 + 2)) (b' : Fin (m + 1 + 2)), (b : ℕ) = (j : ℕ) + 1 → (b' : ℕ) = m + j →
      f 2 (equatorChart Real.pi (a : ℂ)) = standardPoint (2 + 2) b →
      f (m + 1) (equatorChart Real.pi (a : ℂ)) = standardPoint (m + 1 + 2) b' →
      ∃ q ∈ farCap (1 / 2), pantsTurn.symm.trans (f 2) q = standardPoint (3 + 1) j.succ ∧
        g (polarTurn Real.pi q) = standardPoint (m + 3) (Fin.natAdd m j) := by
    intro j a ha b b' hb hb' h2 hm
    refine ⟨_, ha, ?_, (hgW _).trans (hm.trans ?_)⟩
    · show f 2 (pantsTurn.symm (pantsTurn _)) = _
      rw [pantsTurn.symm_apply_apply, h2]
      exact standardPoint_congr rfl _ _ (by simp [hb])
    · exact standardPoint_congr (by omega) _ _ (by simp [hb'])
  have hlast : ∀ M (j : Fin M), (j : ℕ) + 1 = M →
      f M (equatorChart Real.pi ((0 : ℝ) : ℂ)) = standardPoint (M + 2) (Fin.castAdd 2 j) :=
    fun M j hj => by rw [← (hAf M).1.last j hj, (hAf M).2.left]
  have hr : ∀ j : Fin 3, ∃ q ∈ farCap (1 / 2),
      pantsTurn.symm.trans (f 2) q = standardPoint (3 + 1) j.succ ∧
      g (polarTurn Real.pi q) = standardPoint (m + 3) (Fin.natAdd m j) := by
    intro j
    fin_cases j
    · exact hr0 0 0 (pantsTurn_pi_mem le_rfl) _ _ rfl (by simp) (hlast 2 1 rfl)
        (hlast (m + 1) (Fin.last m) rfl)
    · exact hr0 1 farPlace (pantsTurn_mem (chartPi_farPlace (abs_of_pos farPlace_pos)).1) _ _
        rfl (by simp) (hAf 2).2.right₀ (hAf (m + 1)).2.right₀
    · exact hr0 2 (-farPlace)
        (pantsTurn_mem (chartPi_farPlace ((abs_neg _).trans (abs_of_pos farPlace_pos))).1) _ _
        rfl (by simp) (hAf 2).2.right₁ (hAf (m + 1)).2.right₁
  have hgs : IsUpright g.symm :=
    (hAf (m + 1)).2.upright_symm.trans (isUpright_pantsTurn.trans (isUpright_polarTurn _))
  have hB : IsUpright (pantsTurn.symm.trans (f 2)) :=
    isUpright_pantsTurn_symm.trans (hAf 2).2.upright
  obtain ⟨c, G, hG, hGs, hGn⟩ :=
    exists_blockGlueing hκ (hAf m).1.upright hB hgs (hAf m).1.centre hB2e hl hr
  refine ⟨c, G, hG.trans (funext fun y => by rw [hgsymm]), hGn,
    liftsLeft_of_seam hκ G (hAf m).1.upright hgs hG hGn hGs
    fun i hi θ hθ => ?_, liftsRight_of_seam hκ G hB hgs hG hGn hGs fun i hi θ hθ => ?_⟩
  · rw [standardAngle_congr (show m + 3 = m + 1 + 2 by omega) (⟨i, by omega⟩ : Fin (m + 3))
      (Fin.castAdd 2 (Fin.castSucc (⟨i, by omega⟩ : Fin m))) rfl,
      standardAngle_congr (show m + 3 = m + 1 + 2 by omega) (⟨i + 1, by omega⟩ : Fin (m + 3))
      (Fin.castAdd 2 (Fin.castSucc (⟨i + 1, hi⟩ : Fin m))) rfl] at hθ
    obtain ⟨x, hx, he⟩ := (hAf (m + 1)).2.arc_left _ _ (Fin.le_def.2 (by simp)) θ hθ
    rw [hu m, Fin.snoc_castSucc, Fin.snoc_castSucc] at hx
    have hsub : Icc (u m ⟨i, by omega⟩) (u m ⟨i + 1, hi⟩) ⊆ Ioi (-farPlace) := fun v hv => by
      rw [mem_Ioi]
      linarith [((hAf m).1.mem ⟨i, by omega⟩).1, hv.1]
    obtain ⟨v, hv, rfl⟩ := intermediate_value_Icc
      ((hAf m).1.strictMono.monotone (Fin.le_def.2 (by simp)))
      (continuousOn_pantsPlace.mono hsub) hx
    rw [hgsymm, he, pantsTurn_pantsPlace (hsub hv), polarTurn_pi_zero]
    exact mem_farCap_of_mem ⟨((hAf m).1.mem _).1.trans_le hv.1, hv.2.trans ((hAf m).1.mem _).2⟩
  · rw [standardAngle_congr (show m + 3 = m + 1 + 2 by omega) (⟨m + i, by omega⟩ : Fin (m + 3))
      (⟨m + i, by omega⟩ : Fin (m + 1 + 2)) rfl,
      standardAngle_congr (show m + 3 = m + 1 + 2 by omega) (⟨m + i + 1, by omega⟩ : Fin (m + 3))
      (⟨m + i + 1, by omega⟩ : Fin (m + 1 + 2)) rfl] at hθ
    rw [hgsymm, polarTurn_pi_polarTurn_pi]
    exact (hAf (m + 1)).2.arc_right ⟨m + i, by omega⟩ ⟨m + i + 1, by omega⟩ (by simp)
      (Fin.le_def.2 (by simp)) θ hθ

/-- **The discs of the comb.** -/
theorem exists_frame_disc (hκ : IsSeamMap κ)
    (hAf : ∀ m, IsLeg m (A m) (u m) ∧ IsPlaced m (u m) (f m)) (m : ℕ) :
    ∃ (c : BlockMap m 0) (G : BlockGlueing m 0 c), IsBlockNumbered G ∧ LiftsLeft G := by
  obtain ⟨h, -, hh', hp, ha⟩ := exists_placement Real.pi (u m) (hAf m).1.strictMono
  obtain ⟨c, G, hG, hGs, hGn⟩ := exists_blockGlueing hκ (n := 0) (hAf m).1.upright isUpright_refl
    hh' (hAf m).1.centre equatorChart_zero_zero
    (fun j => ⟨_, mem_farCap_of_mem ((hAf m).1.mem j), (hAf m).1.point j,
      (hp j).trans (standardPoint_congr (by omega) _ _ rfl)⟩) fun j => j.elim0
  refine ⟨c, G, hGn, liftsLeft_of_seam hκ G (hAf m).1.upright hh' hG hGn hGs fun i hi θ hθ => ?_⟩
  rw [standardAngle_congr (show m + 0 = m by omega) _ ⟨i, by omega⟩ rfl,
    standardAngle_congr (show m + 0 = m by omega) _ ⟨i + 1, hi⟩ rfl] at hθ
  obtain ⟨x, hx, hxθ⟩ := ha _ _ (Fin.le_def.2 (by simp)) θ hθ
  rw [← hxθ, h.symm_apply_apply]
  exact mem_farCap_of_mem ⟨((hAf m).1.mem _).1.trans_le hx.1, hx.2.trans ((hAf m).1.mem _).2⟩

end Frames

/-- **The frames of a comb of pants exist.** -/
theorem hasBlockFrames : HasBlockFrames := by
  obtain ⟨κ, hκ⟩ := exists_isSeamMap
  obtain ⟨A, f, u, hAf, hnext⟩ := exists_legs
  choose cP P hPc hPs hPn hPl using exists_frame_pants hκ hAf
  choose cQ Q hQc hQn hQl hQr using exists_frame_four hκ hAf fun m => (hnext m).2
  choose cR R hRn hRl using exists_frame_disc hκ hAf
  refine ⟨cP, P, cQ, Q, cR, R, fun m => ⟨hPn m, hQn m, hRn m⟩,
    fun m => ⟨hPl m, hQl m, hQr m, hRl m⟩, fun m y hy _ => ?_⟩
  have hx : (f (m + 1)).symm y ∉ equatorChart 0 '' sphere 0 1 := fun hx => hy <| by
    rw [hPs (m + 1)]
    exact ⟨_, hx, (f (m + 1)).apply_symm_apply y⟩
  have hA : ∀ q, (f m).symm (A (m + 1) q) = polarTurn Real.pi (pantsTurn q) := fun q => by
    rw [(hnext m).1]
    exact (f m).symm_apply_apply _
  have hA2 : (fun a => (polarTurn Real.pi).trans (f 1) (pantsTurn a)) = A 2 := by
    rw [(hnext 1).1]
    rfl
  have h2 : ∀ q, (f 2).symm (pantsTurn.symm.trans (f 2) q) = pantsTurn.symm q := fun q =>
    (f 2).symm_apply_apply _
  have key := seam_commute hκ pantsTurn (fun p hp => pantsTurn_mem hp) (A m)
    ((polarTurn Real.pi).trans (f 1)) ((polarTurn Real.pi).trans (f 1)) hx
  rw [hA2] at key
  rw [hPc (m + 1), hQc m, hPc m, hPc 2]
  dsimp only
  refine Eq.trans ?_ (key.trans ?_)
  · congr 1
    cases κ ((f (m + 1)).symm y) with
    | inl q => exact congrArg (fun z => Sum.inl (Sum.map (A m) _ (κ z))) (hA q)
    | inr q => rfl
  · cases κ (polarTurn Real.pi (pantsTurn ((f (m + 1)).symm y))) with
    | inl q => rfl
    | inr q => exact congrArg (fun z => Sum.inr (Sum.map (A 2) _ (κ z))) (h2 q).symm

end FarTopology.ConformalBlocks

end
