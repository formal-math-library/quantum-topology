/-
The boundary of two balls and a handle under the map onto a fused ball.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.Composite
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.Halves

/-!
# The boundary of two balls and a handle

The map of two balls and a handle onto the fused ball carries the outgoing end onto the sphere.
Read at the placement of the fused row it keeps both halves about the plane of the rows and is
the identity near the places of the row, where also the collars correspond.

## Main results

* `BordismPresentation.ModularFunctor.exists_endHomeo`: the map of the outgoing end.
* `BordismPresentation.ModularFunctor.end_nonneg`: it keeps the halves.
* `BordismPresentation.ModularFunctor.eventually_end_disc`: near the places of the row it
  respects the collars.
* `BordismPresentation.ModularFunctor.end_eq_near_back`: on the back it is the placement of the
  left sphere.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Manifold BordismB BordismB.ParametrizedSurface
open CategoryTheory MonoidalCategory RibbonGraphB DGGPR DGGPR.Spanning

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : CGP.UnitBall.Model} {n m : ℕ} {π : BallPair n m} {S S' X T : ParametrizedSurface}
  {P : StandardSphere S (n + 1)} {P' : StandardSphere S' (m + 1)} {U : Union S S' X}
  {G : Gluing X (leftFoot P U) (rightFoot P' U) T} {Y : SmoothModel T} {lS : S.index → C}
  {lS' : S'.index → C} {lX : X.index → C} {hn : lX = unionLab U lS lS'} {E₁ E₂ : Boundary C}
  {D₁ : Diagram (Boundary.empty : Boundary C) E₁} {D₂ : Diagram (Boundary.empty : Boundary C) E₂}
  {h₁ : E₁.pts = range fun k : Fin (n + 1) =>
    ((((1 / 2 : ℝ), (leftPlacement n).pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), lS (P.order k), true) :
      (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)}
  {h₂ : E₂.pts = range fun k : Fin (m + 1) =>
    ((((1 / 2 : ℝ), (wordPlacement (m + 1)).pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)),
      lS' (P'.order k), true) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)}
  {B : BordismB (fusionModel P P' U).surface Y.surface}
  {q : (fusionModel P P' U).surface.carrier × ℝ → B.carrier}
  {Z : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface Y.surface}
  {j₁ : (twoBalls M D₁ D₂ (fusionIso P P' U hn h₁ h₂)).toBordismB.carrier → Z.carrier}
  {j₂ : B.carrier → Z.carrier} {δ : ℝ} {F : Z.carrier → M.W.carrier}
  (hg : BordismB.IsGluing (twoBalls M D₁ D₂ (fusionIso P P' U hn h₁ h₂)).toBordismB B Z j₁ j₂)
  (hq : IsHandleMap G (fusionModel P P' U) Y B q (1 / 4)) (hδ : 0 < δ)
  (hF : ∀ w : M.W.carrier ⊕ M.W.carrier,
    F (absorb (twoBalls M D₁ D₂ (fusionIso P P' U hn h₁ h₂)).toBordismB j₁ (j₂ ∘ q) δ w) =
      pairMap M π w)

variable (M π) in
/-- The place in the ball of a point of the two spheres at the depth `s`. -/
def endPlace (s : ℝ) : (ClosedOrientedManifold.sphere 2).carrier ⊕
    (ClosedOrientedManifold.sphere 2).carrier → ℝ × ℝ × ℝ :=
  Sum.elim (fun v => π.left ((1 - s) • spacePoint v)) fun v => π.right ((1 - s) • spacePoint v)

include hδ hF in
/-- Just below the top of the handle the map is the two maps near the spheres. -/
theorem apply_top (u : (fusionModel P P' U).surface.carrier) {s : ℝ} (hs : 0 ≤ s)
    (hs' : s ≤ δ / 4) (hs'' : s < 1 / 8) :
    F (j₂ (q (u, 1 - s))) = M.σ (endPlace π s u) := by
  have hw := hF ((twoBalls M D₁ D₂ (fusionIso P P' U hn h₁ h₂)).toBordismB.outCollar
    (halfLineMk s, u))
  erw [absorb_outCollar] at hw
  rw [halfLineCoord_mk_of_nonneg hs, topShift_of_ge hδ (by linarith),
    concatLine_of_gt (by linarith), add_sub_cancel_right] at hw
  refine hw.trans ?_
  rcases u with v | v
  · exact congrArg (fun x => M.σ (π.left x)) (ι_outCollar_halfLineMk M hs hs'' v)
  · exact congrArg (fun x => M.σ (π.right x)) (ι_outCollar_halfLineMk M hs hs'' v)

include hg hδ hF in
/-- A point of the top which is in the outgoing end goes to the image of its sphere point. -/
theorem apply_outEnd {u : (fusionModel P P' U).surface.carrier} {y : Y.surface.carrier}
    (hu : q (u, 1) = B.outEnd y) : F (Z.outEnd y) = M.σ (endPlace π 0 u) := by
  obtain ⟨ε, hε, he⟩ := hg.exists_outCollar
  have h0 : (halfLineMk 0).1 0 = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have h : j₂ (B.outEnd y) = Z.outEnd y := he (halfLineMk 0, y) (by rw [h0]; exact hε)
  rw [← h, ← hu]
  simpa using apply_top (F := F) hδ hF u le_rfl (by positivity) (by norm_num)

include hq in
/-- Every point of the outgoing end of the handle is on its top off the glued open discs. -/
theorem exists_top (y : Y.surface.carrier) :
    ∃ u, q (u, 1) = B.outEnd y ∧ ∀ z ∈ ball (0 : ℂ) 1,
      u ≠ (fusionModel P P' U).disc (leftFoot P U) z ∧
      u ≠ (fusionModel P P' U).disc (rightFoot P' U) z := by
  obtain ⟨t, rfl⟩ := Y.homeo.surjective y
  by_cases ht : t ∈ T.body
  · rw [← G.image_body] at ht
    obtain ⟨x, hx, rfl⟩ := ht
    exact ⟨_, hq.top_body x hx, fun z hz => ⟨fun h => hx (mem_iUnion.2 ⟨_, z, hz,
      ((fusionModel P P' U).homeo.injective h).symm⟩), fun h => hx (mem_iUnion.2 ⟨_, z, hz,
      ((fusionModel P P' U).homeo.injective h).symm⟩)⟩⟩
  · obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 (not_not.1 ht)
    obtain ⟨ha, hb⟩ := keep_ne_glued G j
    exact ⟨_, hq.top_disc j z (ball_subset_closedBall hz), fun w hw =>
      ⟨fun h => ha (((fusionModel P P' U).disc_eq_iff (ball_subset_closedBall hz)
          (ball_subset_closedBall hw)).1 h).1,
        fun h => hb (((fusionModel P P' U).disc_eq_iff (ball_subset_closedBall hz)
          (ball_subset_closedBall hw)).1 h).1⟩⟩

include hq in
/-- A point of the top off the glued open discs is in the outgoing end. -/
theorem exists_outEnd_of_top {u : (fusionModel P P' U).surface.carrier}
    (hu : ∀ z ∈ ball (0 : ℂ) 1, u ≠ (fusionModel P P' U).disc (leftFoot P U) z ∧
      u ≠ (fusionModel P P' U).disc (rightFoot P' U) z) :
    ∃ y, q (u, 1) = B.outEnd y := by
  obtain ⟨x, rfl⟩ := (fusionModel P P' U).homeo.surjective u
  by_cases hx : x ∈ X.body
  · exact ⟨_, hq.top_body x hx⟩
  · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 (not_not.1 hx)
    obtain ⟨j, rfl⟩ : i ∈ range G.keep := by
      rw [G.range_keep]
      rintro (rfl | rfl)
      exacts [(hu z hz).1 rfl, (hu z hz).2 rfl]
    exact ⟨_, hq.top_disc j z (ball_subset_closedBall hz)⟩

/-- The discs to be glued in the two spheres. -/
theorem fusionModel_disc_foot {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    (fusionModel P P' U).disc (leftFoot P U) z =
        .inl (spherePoint ((leftPlacement n).discMap (Nat.lt_succ_self n) z)) ∧
      (fusionModel P P' U).disc (rightFoot P' U) z =
        .inr (spherePoint ((wordPlacement (m + 1)).discMap (Nat.succ_pos m) z)) :=
  ⟨(unionHomeo_disc_inl U _ _ _ hz).trans (congrArg Sum.inl
      ((leftPlacement n).model_disc P (Fin.last n) (mem_closedBall_zero_iff.1 hz))),
    (unionHomeo_disc_inr U _ _ _ hz).trans (congrArg Sum.inr
      ((wordPlacement (m + 1)).model_disc P' 0 (mem_closedBall_zero_iff.1 hz)))⟩

/-- A point of the sphere is in the ball. -/
theorem spacePoint_mem_spaceBall (v : (ClosedOrientedManifold.sphere 2).carrier) :
    spacePoint v ∈ spaceBall 1 := by
  simp [spaceBall, sqRadius_spacePoint]

/-- A point off the glued open discs has its place on the sphere. -/
theorem sqRadius_endPlace {u : (fusionModel P P' U).surface.carrier}
    (hu : ∀ z ∈ ball (0 : ℂ) 1, u ≠ (fusionModel P P' U).disc (leftFoot P U) z ∧
      u ≠ (fusionModel P P' U).disc (rightFoot P' U) z) :
    sqRadius (endPlace π 0 u) = 1 := by
  rcases u with v | v
  · show sqRadius (π.left ((1 - 0 : ℝ) • spacePoint v)) = 1
    rw [sub_zero, one_smul]
    refine (π.left_sphere _ (spacePoint_mem_spaceBall v)).2 ⟨sqRadius_spacePoint v, ?_⟩
    rintro ⟨z, hz, h⟩
    refine (hu z hz).1 ?_
    rw [(fusionModel_disc_foot (ball_subset_closedBall hz)).1, injective_spacePoint h]
  · show sqRadius (π.right ((1 - 0 : ℝ) • spacePoint v)) = 1
    rw [sub_zero, one_smul]
    refine (π.right_sphere _ (spacePoint_mem_spaceBall v)).2 ⟨sqRadius_spacePoint v, ?_⟩
    rintro ⟨z, hz, h⟩
    refine (hu z hz).2 ?_
    rw [(fusionModel_disc_foot (ball_subset_closedBall hz)).2, injective_spacePoint h]

include hg hq hδ hF in
/-- **The outgoing end goes onto the sphere.** -/
theorem exists_endHomeo (hFc : Continuous F) (hFi : Injective F) :
    ∃ h : Y.surface.carrier ≃ₜ (ClosedOrientedManifold.sphere 2).carrier,
      ∀ y, F (Z.outEnd y) = M.W.outEnd (h y) := by
  have key : ∀ y, ∃ y', F (Z.outEnd y) = M.W.outEnd y' := fun y => by
    obtain ⟨u, hu, hoff⟩ := exists_top hq y
    obtain ⟨y', hy'⟩ := exists_spacePoint_eq (sqRadius_endPlace (π := π) hoff)
    refine ⟨y', (ι_eq_spacePoint_iff M _ y').1 ?_⟩
    rw [apply_outEnd hg hδ hF hu, ← hy', M.ι_σ (sqSum_spacePoint y').le]
  choose f hf using key
  have hM : Topology.IsClosedEmbedding M.W.outEnd := M.W.outEnd.continuous.isClosedEmbedding
    fun a b h => (Prod.ext_iff.1 (M.W.injective_outCollar h)).2
  have hfc : Continuous f := hM.isInducing.continuous_iff.2
    ((hFc.comp Z.outEnd.continuous).congr hf)
  have hfi : Injective f := fun a b h => (Prod.ext_iff.1 (Z.injective_outCollar
    (hFi (((hf a).trans (congrArg M.W.outEnd h)).trans (hf b).symm)))).2
  have hfs : Surjective f := fun y' => by
    obtain ⟨u, hu, hoff⟩ : ∃ u : (fusionModel P P' U).surface.carrier,
        endPlace π 0 u = spacePoint y' ∧ ∀ z ∈ ball (0 : ℂ) 1,
          u ≠ (fusionModel P P' U).disc (leftFoot P U) z ∧
          u ≠ (fusionModel P P' U).disc (rightFoot P' U) z := by
      rcases π.cover.ge (spacePoint_mem_spaceBall y') with ⟨v, hv, e⟩ | ⟨v, hv, e⟩
      · obtain ⟨h1, h2⟩ := (π.left_sphere v hv).1 (by rw [e, sqRadius_spacePoint])
        obtain ⟨v', rfl⟩ := exists_spacePoint_eq h1
        refine ⟨.inl v', ?_, fun z hz => ?_⟩
        · show π.left ((1 - 0 : ℝ) • spacePoint v') = _
          rwa [sub_zero, one_smul]
        obtain ⟨e₁, e₂⟩ := fusionModel_disc_foot (P := P) (P' := P') (U := U)
          (ball_subset_closedBall hz)
        rw [e₁, e₂]
        exact ⟨fun h => h2 ⟨z, hz, congrArg spacePoint (Sum.inl_injective h).symm⟩,
          Sum.inl_ne_inr⟩
      · obtain ⟨h1, h2⟩ := (π.right_sphere v hv).1 (by rw [e, sqRadius_spacePoint])
        obtain ⟨v', rfl⟩ := exists_spacePoint_eq h1
        refine ⟨.inr v', ?_, fun z hz => ?_⟩
        · show π.right ((1 - 0 : ℝ) • spacePoint v') = _
          rwa [sub_zero, one_smul]
        obtain ⟨e₁, e₂⟩ := fusionModel_disc_foot (P := P) (P' := P') (U := U)
          (ball_subset_closedBall hz)
        rw [e₁, e₂]
        exact ⟨Sum.inr_ne_inl,
          fun h => h2 ⟨z, hz, congrArg spacePoint (Sum.inr_injective h).symm⟩⟩
    obtain ⟨y, hy⟩ := exists_outEnd_of_top hq hoff
    refine ⟨y, injective_spacePoint ?_⟩
    refine (M.ι_outEnd (f y)).symm.trans ?_
    rw [← hf, apply_outEnd hg hδ hF hy, hu, M.ι_σ (sqSum_spacePoint y').le]
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hfi, hfs⟩) hfc, hf⟩

variable {h : Y.surface.carrier → (ClosedOrientedManifold.sphere 2).carrier}
  (hh : ∀ y, F (Z.outEnd y) = M.W.outEnd (h y))

include hg hδ hF hh in
/-- The place of a point of the top is the image of its point of the end. -/
theorem spacePoint_end {u : (fusionModel P P' U).surface.carrier} {y : Y.surface.carrier}
    (hu : q (u, 1) = B.outEnd y) : spacePoint (h y) = endPlace π 0 u := by
  have hmem : endPlace π 0 u ∈ spaceBall 1 := by
    rcases u with v | v
    · exact BallPair.left_mem (by rw [sub_zero, one_smul]; exact spacePoint_mem_spaceBall v)
    · exact BallPair.right_mem (by rw [sub_zero, one_smul]; exact spacePoint_mem_spaceBall v)
  have he := congrArg M.ι ((hh y).symm.trans (apply_outEnd hg hδ hF hu))
  rwa [M.ι_outEnd, M.ι_σ (by simpa [spaceBall, sqRadius] using hmem)] at he

/-- The sign of a point of the two spheres about the plane of the rows. -/
theorem endPlace_side {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (u : (ClosedOrientedManifold.sphere 2).carrier ⊕ (ClosedOrientedManifold.sphere 2).carrier)
    (hu : 0 ≤ ε * (Sum.elim spacePoint spacePoint u).2.2) :
    0 ≤ ε * (endPlace π 0 u).2.2 := by
  rcases u with v | v
  · have hs := π.left_side _ (spacePoint_mem_spaceBall v) (sqRadius_spacePoint v)
    rcases hε with rfl | rfl <;> simp [endPlace] at hu ⊢
    exacts [hs.1 hu, hs.2 hu]
  · have hs := π.right_side _ (spacePoint_mem_spaceBall v) (sqRadius_spacePoint v)
    rcases hε with rfl | rfl <;> simp [endPlace] at hu ⊢
    exacts [hs.1 hu, hs.2 hu]

/-- A point of a disc of a placed row has the sign of the imaginary part of its parameter. -/
theorem Placement.exists_side_disc {k : ℕ} (ρ : Placement k) {R : ParametrizedSurface}
    (Q : StandardSphere R k) (i : R.index) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∃ c > (0 : ℝ), (spacePoint ((ρ.model Q).disc i z)).2.2 = c * z.im := by
  obtain ⟨a, rfl⟩ := Q.order.surjective i
  obtain ⟨c, hc, e⟩ := exists_spacePoint_spherePoint_snd_snd (ρ.discMap a.2 z)
  exact ⟨c, hc, by rw [ρ.model_disc Q a hz, e, Placement.discMap_apply]⟩

include hg hq hδ hF hh in
/-- **The end map keeps a half** when the gluing keeps the other one. -/
theorem end_nonneg (Q : StandardSphere T (n + m)) (hc : Continuous h) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1)
    (hG : ∀ x ∈ X.body, 0 ≤ -ε * (Sum.elim spacePoint spacePoint
        ((fusionModel P P' U).homeo x)).2.2 →
      0 ≤ -ε * (spacePoint ((fusedPlacement n m).homeo Q (G.toFun x))).2.2)
    (y : (ClosedOrientedManifold.sphere 2).carrier) (hy : 0 ≤ ε * (spacePoint y).2.2) :
    0 ≤ ε * (spacePoint (h (Y.homeo (((fusedPlacement n m).homeo Q).symm y)))).2.2 := by
  refine half_subset_of_strict (ε := ε) (by rcases hε with rfl | rfl <;> norm_num)
    (A := {y | 0 ≤ ε * (spacePoint (h (Y.homeo (((fusedPlacement n m).homeo Q).symm y)))).2.2})
    (isClosed_le continuous_const (continuous_const.mul (continuous_spacePoint.comp (hc.comp
      (Y.homeo.continuous.comp ((fusedPlacement n m).homeo Q).symm.continuous))).snd.snd))
    (fun y hy => ?_) hy
  obtain ⟨t, rfl⟩ := ((fusedPlacement n m).homeo Q).surjective y
  show 0 ≤ ε * (spacePoint (h (Y.homeo (((fusedPlacement n m).homeo Q).symm _)))).2.2
  rw [Homeomorph.symm_apply_apply]
  by_cases ht : t ∈ T.body
  · rw [← G.image_body] at ht
    obtain ⟨x, hx, rfl⟩ := ht
    rw [spacePoint_end hg hδ hF hh (hq.top_body x hx)]
    refine endPlace_side hε _ (le_of_not_gt fun hlt => ?_)
    nlinarith [hG x hx (by linarith)]
  · obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 (not_not.1 ht)
    have hz' := ball_subset_closedBall hz
    show 0 ≤ ε * (spacePoint (h (Y.disc j z))).2.2
    rw [spacePoint_end hg hδ hF hh (hq.top_disc j z hz')]
    refine endPlace_side hε _ ?_
    obtain ⟨c, hc', e⟩ := (fusedPlacement n m).exists_side_disc Q j (mem_closedBall_zero_iff.1 hz')
    change 0 < ε * (spacePoint (((fusedPlacement n m).model Q).disc j z)).2.2 at hy
    rw [e] at hy
    have hsign : 0 ≤ ε * z.im := by nlinarith
    obtain ⟨i | i, hi⟩ := U.indexEquiv.symm.surjective (G.keep j)
    · obtain ⟨c', hc'', e'⟩ := (leftPlacement n).exists_side_disc P i
        (mem_closedBall_zero_iff.1 hz')
      rw [← hi, show (fusionModel P P' U).disc (U.indexEquiv.symm (.inl i)) z = _ from
        unionHomeo_disc_inl U _ _ i hz']
      show 0 ≤ ε * (spacePoint _).2.2
      rw [e']
      nlinarith
    · obtain ⟨c', hc'', e'⟩ := (wordPlacement (m + 1)).exists_side_disc P' i
        (mem_closedBall_zero_iff.1 hz')
      rw [← hi, show (fusionModel P P' U).disc (U.indexEquiv.symm (.inr i)) z = _ from
        unionHomeo_disc_inr U _ _ i hz']
      show 0 ≤ ε * (spacePoint _).2.2
      rw [e']
      nlinarith

/-- The disc of the fused row at a place on the left is that of the left row. -/
theorem discMap_fused_left (k : Fin n) (z : ℂ) :
    (fusedPlacement n m).discMap (Fin.castAdd m k).2 z =
      (leftPlacement n).discMap k.castSucc.2 z := by
  rw [Placement.discMap_apply, Placement.discMap_apply]
  simp [fusedPlacement, leftPlacement, fusedPos]

/-- The disc of the fused row at a place on the right is that of the right row. -/
theorem discMap_fused_right (k : Fin m) (z : ℂ) :
    (fusedPlacement n m).discMap (Fin.natAdd n k).2 z =
      (wordPlacement (m + 1)).discMap k.succ.2 z := by
  rw [Placement.discMap_apply, Placement.discMap_apply]
  simp [fusedPlacement, wordPlacement, fusedPos, fusedSlope, wordPos_succ, pow_succ]
  exact Or.inl (by ring)

/-- The places of a row under a radial push are near the mark, in the ball. -/
theorem tendsto_smul_disc {k : ℕ} (ρ : Placement k) {i : ℕ} (hi : i < k) :
    Tendsto (fun p : ℂ × ℝ => (1 - p.2) • spacePoint (spherePoint (ρ.discMap hi p.1)))
      (𝓝[univ ×ˢ Ico (0 : ℝ) 1] ((0 : ℂ), (0 : ℝ)))
      (𝓝[spaceBall 1] spacePoint (spherePoint (ρ.pos i : ℂ))) := by
  have hd0 : ρ.discMap hi (0 : ℂ) = (ρ.pos i : ℂ) := by
    apply Complex.ext <;> simp [Placement.discMap_apply]
  have hc : Continuous fun p : ℂ × ℝ => (1 - p.2) • spacePoint (spherePoint (ρ.discMap hi p.1)) :=
    (continuous_const.sub continuous_snd).smul (continuous_spacePoint.comp
      (isOpenEmbedding_spherePoint.continuous.comp
        ((ρ.discMap hi).continuous.comp continuous_fst)))
  refine tendsto_nhdsWithin_iff.2 ⟨(hc.tendsto' _ _ (by rw [hd0]; simp)).mono_left
    nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun p hp => ?_⟩
  show sqRadius _ ≤ (1 : ℝ) ^ 2
  rw [sqRadius_smul_spacePoint]
  nlinarith [hp.2.1, hp.2.2]

include hg hq hδ hF in
/-- **Near the places of the fused row the map respects the collars.** -/
theorem eventually_end_disc (Q : StandardSphere T (n + m))
    (hleft : ∀ k, U.indexEquiv (G.keep (Q.order (Fin.castAdd m k))) = .inl (P.order k.castSucc))
    (hright : ∀ k, U.indexEquiv (G.keep (Q.order (Fin.natAdd n k))) = .inr (P'.order k.succ))
    (j : T.index) :
    ∀ᶠ p : ℂ × ℝ in 𝓝[univ ×ˢ Ico (0 : ℝ) 1] (0, 0),
      F (Z.outCollar (halfLineMk p.2, Y.disc j p.1)) =
        M.W.outCollar (halfLineMk p.2, ((fusedPlacement n m).model Q).disc j p.1) := by
  obtain ⟨k, rfl⟩ := Q.order.surjective j
  obtain ⟨η, hη, he⟩ := hq.eq_outCollar
  obtain ⟨ε, hε, he'⟩ := hg.exists_outCollar
  have hb : ∀ᶠ p : ℂ × ℝ in 𝓝[univ ×ˢ Ico (0 : ℝ) 1] (0, 0),
      p.1 ∈ ball (0 : ℂ) (1 / 4) ∧ 0 ≤ p.2 ∧ p.2 < min (min η ε) (min (δ / 4) (1 / 8)) :=
    eventually_nhdsWithin_iff.2 (eventually_of_mem ((isOpen_ball.prod isOpen_Iio).mem_nhds
      (show ((0 : ℂ), (0 : ℝ)) ∈ ball (0 : ℂ) (1 / 4) ×ˢ
          Iio (min (min η ε) (min (δ / 4) (1 / 8))) from
        ⟨mem_ball_self (by norm_num), show (0 : ℝ) < _ by positivity⟩))
      fun p hp hp' => ⟨hp.1, hp'.2.1, hp.2⟩)
  have hev : ∀ᶠ p : ℂ × ℝ in 𝓝[univ ×ˢ Ico (0 : ℝ) 1] (0, 0),
      endPlace π p.2 ((fusionModel P P' U).disc (G.keep (Q.order k)) p.1) =
        (1 - p.2) • spacePoint (spherePoint ((fusedPlacement n m).discMap k.2 p.1)) := by
    refine Fin.addCases (fun a => ?_) (fun a => ?_) k
    · have hpos : (leftPlacement n).pos a.castSucc = frontPos a := if_pos a.2
      have hid := π.left_mark a a.2
      rw [← hpos] at hid
      filter_upwards [hb, (tendsto_smul_disc (leftPlacement n) a.castSucc.2).eventually hid]
        with p hp hp'
      have hp1 : p.1 ∈ closedBall (0 : ℂ) 1 :=
        ball_subset_closedBall (ball_subset_ball (by norm_num) hp.1)
      rw [show G.keep (Q.order (Fin.castAdd m a)) = U.indexEquiv.symm (.inl (P.order a.castSucc))
          from (U.indexEquiv.eq_symm_apply).2 (hleft a),
        show (fusionModel P P' U).disc (U.indexEquiv.symm (.inl (P.order a.castSucc))) p.1 = _ from
          unionHomeo_disc_inl U _ _ _ hp1,
        (leftPlacement n).model_disc P _ (mem_closedBall_zero_iff.1 hp1), discMap_fused_left]
      exact hp'
    · have hid := π.right_mark a a.2
      filter_upwards [hb, (tendsto_smul_disc (wordPlacement (m + 1)) a.succ.2).eventually hid]
        with p hp hp'
      have hp1 : p.1 ∈ closedBall (0 : ℂ) 1 :=
        ball_subset_closedBall (ball_subset_ball (by norm_num) hp.1)
      rw [show G.keep (Q.order (Fin.natAdd n a)) = U.indexEquiv.symm (.inr (P'.order a.succ))
          from (U.indexEquiv.eq_symm_apply).2 (hright a),
        show (fusionModel P P' U).disc (U.indexEquiv.symm (.inr (P'.order a.succ))) p.1 = _ from
          unionHomeo_disc_inr U _ _ _ hp1,
        (wordPlacement (m + 1)).model_disc P' _ (mem_closedBall_zero_iff.1 hp1),
        discMap_fused_right]
      exact hp'
  filter_upwards [hb, hev] with p ⟨hz, h0, hlt⟩ hp
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ : (p.2 < η ∧ p.2 < ε) ∧ p.2 < δ / 4 ∧ p.2 < 1 / 8 := by
    simpa [lt_min_iff] using hlt
  have hp1 : ‖p.1‖ ≤ 1 := (mem_ball_zero_iff.1 hz).le.trans (by norm_num)
  have e := he' (halfLineMk p.2, Y.disc (Q.order k) p.1)
    (show halfLineCoord (halfLineMk p.2) < ε by rwa [halfLineCoord_mk_of_nonneg h0])
  rw [← e, ← he _ _ hz p.2 ⟨h0, h1⟩, apply_top hδ hF _ h0 h3.le h4, hp,
    ← ι_outCollar_halfLineMk M h0 h4, M.σ_ι, (fusedPlacement n m).model_disc Q k hp1]

include hg hq hδ hF hh in
/-- **Far out on the left sphere the end map is its placement.** -/
theorem end_eq_near_back : ∀ᶠ z : ℂ in cocompact ℂ,
    U.homeo.symm (.inl (P.model (z : OnePoint ℂ))) ∈ X.openBody ∧
      h (Y.homeo (G.toFun (U.homeo.symm (.inl (P.model (z : OnePoint ℂ)))))) =
        (leftPlacement n).homeo P (P.model (z : OnePoint ℂ)) := by
  have hplane : Tendsto (leftPlacement n).planeHomeo (cocompact ℂ) (cocompact ℂ) :=
    (leftPlacement n).planeHomeo.isClosedEmbedding.tendsto_cocompact
  filter_upwards [hplane.eventually eventually_back,
    (tendsto_norm_cocompact_atTop (E := ℂ)).eventually (eventually_gt_atTop (2 * (n : ℝ) + 2))]
    with z hback hz
  have hopen : U.homeo.symm (.inl (P.model (z : OnePoint ℂ))) ∈ X.openBody := by
    intro hmem
    obtain ⟨i, w, hw, he⟩ := mem_iUnion.1 hmem
    have he' : U.homeo (X.disc i w) = .inl (P.model (z : OnePoint ℂ)) :=
      (congrArg U.homeo he).trans (U.homeo.apply_symm_apply _)
    obtain ⟨a | a, rfl⟩ := U.indexEquiv.symm.surjective i
    · obtain ⟨k, rfl⟩ := P.order.surjective a
      rw [U.disc_inl _ w hw, P.disc_eq k w hw] at he'
      have e := OnePoint.coe_injective (P.model.injective (Sum.inl_injective he'))
      have hk : (k : ℕ) ≤ n := Nat.lt_succ_iff.1 k.2
      have hkr : ((k : ℕ) : ℝ) ≤ n := Nat.cast_le.2 hk
      have h2 := norm_add_le (2 * ((k : ℕ) : ℂ)) (w / 2)
      rw [e, norm_mul, norm_div, Complex.norm_two, Complex.norm_natCast] at h2
      linarith [mem_closedBall_zero_iff.1 hw]
    · rw [U.disc_inr _ w hw] at he'
      exact Sum.inr_ne_inl he'
  refine ⟨hopen, injective_spacePoint ?_⟩
  have hbody : U.homeo.symm (.inl (P.model (z : OnePoint ℂ))) ∈ X.body := fun hmem => hopen <| by
    obtain ⟨i, w, hw, he⟩ := mem_iUnion.1 hmem
    exact mem_iUnion.2 ⟨i, w, ball_subset_closedBall hw, he⟩
  rw [spacePoint_end hg hδ hF hh (hq.top_body _ hbody)]
  show endPlace π 0 (unionHomeo U ((leftPlacement n).model P) (wordModel P') _) = _
  rw [show unionHomeo U ((leftPlacement n).model P) (wordModel P')
      (U.homeo.symm (.inl (P.model (z : OnePoint ℂ)))) = .inl
        ((leftPlacement n).homeo P (P.model (z : OnePoint ℂ))) by
    exact congrArg (Homeomorph.sumCongr _ _) (U.homeo.apply_symm_apply _)]
  show π.left ((1 - 0 : ℝ) • spacePoint _) = _
  rw [sub_zero, one_smul, π.left_back _ (spacePoint_mem_spaceBall _)
    (by rw [(leftPlacement n).homeo_model P]; exact hback)]

end BordismPresentation.ModularFunctor

end
