/-
The domes over the Seifert circles are closed discs with the circles as boundary.
-/
import Canon.Bridge.Proofs.Knot.SeifertCircleSurface

/-!
# The domes are discs

The closed domain inside a Seifert circle is an embedded closed disc, by the theorem of Jordan and
Schoenflies.  The cap of the dome is a graph over it and the wall is a collar of it, so the dome
is an embedded closed disc of the upper half-space which meets the plane exactly in its boundary.

## Main results

* `StandardForms.AlexanderBreadth.exists_levelDisc`: the disc inside a Jordan curve.
* `StandardForms.AlexanderBreadth.exists_domeDisc`: the dome as a disc.
-/

noncomputable section

open Set Metric Function Topology
open scoped ContDiff

namespace StandardForms.AlexanderBreadth

open Canon (IsSmoothJordanCurve IsJordanLevel)

/-- The closed domain of a level function of a Jordan curve is the image of the closed unit disc,
the circle going onto the curve. -/
theorem exists_levelDisc {γ : ℝ → ℝ × ℝ} {g : ℝ × ℝ → ℝ} {σ : ℝ} (hγ : IsSmoothJordanCurve γ)
    (h : IsJordanLevel γ g σ) :
    ∃ φ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ, ContinuousOn φ (closedBall 0 1) ∧
      InjOn φ (closedBall 0 1) ∧ φ '' sphere 0 1 = range γ ∧
      φ '' closedBall 0 1 = {x | 0 ≤ g x} := by
  obtain ⟨c, hc, hci, hcr⟩ := hγ.exists_circle
  let e := Complex.equivRealProdCLM.toHomeomorph
  have hgc : range c = e.symm '' range γ := hcr
  set P := e.symm '' {x | 0 < g x} with hP
  have hPo : IsOpen P :=
    e.symm.isOpenMap _ (isOpen_lt continuous_const h.smooth.continuous)
  have hPb : Bornology.IsBounded P :=
    Complex.equivRealProdCLM.symm.lipschitz.isBounded_image h.isBounded_pos
  have hsub : P ⊆ (range c)ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ hmem
    rw [hgc] at hmem
    obtain ⟨y, hy, hyx⟩ := hmem
    obtain rfl := e.symm.injective hyx
    exact (show (0 : ℝ) < g y from hx).ne' ((h.eq_zero_iff y).2 hy)
  obtain ⟨_, a₀, ha₀, rfl⟩ : P.Nonempty := h.nonempty_pos.image _
  have hcomp : connectedComponentIn (range c)ᶜ (e.symm a₀) = P := by
    refine subset_antisymm ?_ ((h.isPreconnected_pos.image _ e.symm.continuous.continuousOn
      ).subset_connectedComponentIn (mem_image_of_mem _ ha₀) hsub)
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hPo
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) ?_
      ⟨_, mem_connectedComponentIn (hsub (mem_image_of_mem _ ha₀)), mem_image_of_mem _ ha₀⟩
    intro y hy
    by_contra hne
    rw [mem_union, mem_compl_iff, not_or, not_not] at hne
    refine connectedComponentIn_subset _ _ hy ?_
    have : y ∈ frontier P := hPo.frontier_eq ▸ ⟨hne.2, hne.1⟩
    rwa [hP, ← e.symm.image_frontier, h.frontier_pos, ← hgc] at this
  obtain ⟨F, hF, hFi, hS, hB, -⟩ := Canon.exists_jordan_disc_of_isBounded hc hci
    (hsub (mem_image_of_mem _ ha₀)) (hcomp.symm ▸ hPb)
  rw [hcomp] at hB
  let u := Complex.orthonormalBasisOneI.repr.symm
  have hu : ∀ s : ℝ, u '' closedBall 0 s = closedBall 0 s ∧ u '' sphere 0 s = sphere 0 s :=
    fun s => ⟨by simp, by simp⟩
  refine ⟨e ∘ F ∘ u, e.continuous.comp_continuousOn (hF.comp u.continuous.continuousOn
    (mapsTo_iff_image_subset.2 (hu 1).1.le)), ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    exact u.injective (hFi ((hu 1).1 ▸ mem_image_of_mem _ hx) ((hu 1).1 ▸ mem_image_of_mem _ hy)
      (e.injective hxy))
  · rw [image_comp, image_comp, (hu 1).2, hS, hgc, e.image_symm, e.image_preimage]
  · rw [image_comp, image_comp, (hu 1).1, ← ball_union_sphere, image_union, hS, hB, image_union,
      hgc, hP, e.image_symm, e.image_preimage, e.image_preimage]
    ext x
    rw [mem_union, ← h.eq_zero_iff]
    exact ⟨fun hx => hx.elim (fun hx => (show (0 : ℝ) < g x from hx).le) ge_of_eq,
      fun hx => (show (0 : ℝ) ≤ g x from hx).lt_or_eq.imp id Eq.symm⟩

open Canon.LinkDiagram (ProjectionFrame)
open Canon.SeifertBand (ground spacePoint)

variable {C : Canon.LinkDiagram} {L : Canon.Link} (P : ProjectionFrame C L)

/-- **A dome is a disc.**  It is the image of the closed unit disc under an embedding, and its
points at height zero are the images of the circle. -/
theorem exists_domeDisc (k : P.SeifertCircle) :
    ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3),
      ContinuousOn f (closedBall 0 1) ∧ InjOn f (closedBall 0 1) ∧
      f '' closedBall 0 1 = P.dome k ∧ ∀ x ∈ closedBall 0 1, (f x 2 = 0 ↔ ‖x‖ = 1) := by
  obtain ⟨φ, hφ, hφi, hφS, hφB⟩ :=
    exists_levelDisc (P.isSmoothJordanCurve_loop k) (P.isJordanLevel k)
  set a := P.capStart k
  have ha : 0 < a := lt_of_lt_of_le one_pos (P.one_le_capStart k)
  -- the inverse of the projection of the cap
  set S := {x | 0 ≤ P.level k x}
  set inv := invFunOn ground (P.cap k)
  have hbij := P.bijOn_ground_cap k
  have hinv : ∀ x ∈ S, inv x ∈ P.cap k ∧ ground (inv x) = x := fun x hx => by
    obtain ⟨y, hy, hyx⟩ := hbij.surjOn hx
    exact ⟨invFunOn_mem ⟨y, hy, hyx⟩, invFunOn_eq ⟨y, hy, hyx⟩⟩
  have hinvc : ContinuousOn inv S := by
    have : CompactSpace (P.cap k) := isCompact_iff_compactSpace.1
      ((P.isCompact_dome k).inter_right
        (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))
    have hc : Continuous hbij.equiv :=
      (ground.continuous.comp continuous_subtype_val).subtype_mk _
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    refine ((continuous_subtype_val.comp hc.homeoOfEquivCompactToT2.symm.continuous).congr
      fun x => ?_)
    refine hbij.injOn (hc.homeoOfEquivCompactToT2.symm x).2 (hinv _ x.2).1 ?_
    show ground _ = ground (inv x)
    rw [(hinv _ x.2).2]
    exact congrArg Subtype.val (hc.homeoOfEquivCompactToT2.apply_symm_apply x)
  -- the two parts of the disc
  let inner : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun w => inv (φ ((2 : ℝ) • w))
  let outer : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    fun w => spacePoint (φ (‖w‖⁻¹ • w)) (a * (2 - 2 * ‖w‖))
  set A := closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)
  set B := {w : EuclideanSpace ℝ (Fin 2) | 1 / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 1}
  have hmemA : ∀ {w}, w ∈ A → (2 : ℝ) • w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro w hw
    rw [mem_closedBall_zero_iff] at hw ⊢
    rw [norm_smul, Real.norm_two]
    linarith
  have hmemB : ∀ {w}, w ∈ B → ‖w‖⁻¹ • w ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro w hw
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
    exact (lt_of_lt_of_le (by norm_num) hw.1).ne'
  have hlevel : ∀ {w}, w ∈ A → φ ((2 : ℝ) • w) ∈ S := fun hw => by
    rw [show S = φ '' closedBall 0 1 from hφB.symm]
    exact mem_image_of_mem _ (hmemA hw)
  have hloop : ∀ {w}, w ∈ B → φ (‖w‖⁻¹ • w) ∈ range (P.loop k) := fun hw =>
    hφS ▸ mem_image_of_mem _ (hmemB hw)
  have hwall : ∀ {p : ℝ × ℝ}, p ∈ range (P.loop k) → ∀ {z}, 0 ≤ z → z ≤ a →
      spacePoint p z ∈ P.dome k := fun hp z h0 hz => by
    rw [P.mem_dome_iff_of_le (by simpa using hz)]
    exact ⟨by simpa using h0, by rwa [Canon.SeifertBand.ground_spacePoint]⟩
  have hjoin : ∀ w, ‖w‖ = 1 / 2 → inner w = outer w := by
    intro w hw
    have hwA : w ∈ A := mem_closedBall_zero_iff.2 hw.le
    have hwB : w ∈ B := ⟨hw.ge, by rw [hw]; norm_num⟩
    have he : ‖w‖⁻¹ • w = (2 : ℝ) • w := by rw [hw]; norm_num
    refine hbij.injOn (hinv _ (hlevel hwA)).1 ⟨hwall (hloop hwB) ?_ ?_, ?_⟩ ?_
    · rw [hw]; linarith
    · rw [hw]; linarith
    · show a ≤ outer w 2
      simp only [outer, Canon.SeifertBand.spacePoint_two]
      rw [hw]
      linarith
    · simp only [outer, (hinv _ (hlevel hwA)).2, Canon.SeifertBand.ground_spacePoint, he]
  classical
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    fun w => if ‖w‖ ≤ 1 / 2 then inner w else outer w
  have hfA : ∀ w ∈ A, f w = inner w := fun w hw => if_pos (mem_closedBall_zero_iff.1 hw)
  have hfB : ∀ w ∈ B, f w = outer w := fun w hw => by
    by_cases h' : ‖w‖ ≤ 1 / 2
    · exact (if_pos h').trans (hjoin w (le_antisymm h' hw.1))
    · exact if_neg h'
  have hAB : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 = A ∪ B := by
    ext w
    simp only [A, B, mem_closedBall_zero_iff, mem_union, mem_ofPred_eq]
    constructor
    · intro hw
      exact (le_total ‖w‖ (1 / 2)).imp id fun h' => ⟨h', hw⟩
    · rintro (h' | ⟨-, h'⟩) <;> linarith
  have houter : ∀ {w}, w ∈ B → 0 ≤ a * (2 - 2 * ‖w‖) ∧ a * (2 - 2 * ‖w‖) ≤ a := fun hw =>
    ⟨mul_nonneg ha.le (by linarith [hw.2]), mul_le_of_le_one_right ha.le (by linarith [hw.1])⟩
  have hz : ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (‖w‖ ≤ 1 / 2 ∧ f w = inner w ∧ a ≤ f w 2) ∨
        (1 / 2 < ‖w‖ ∧ f w = outer w ∧ f w 2 = a * (2 - 2 * ‖w‖)) := by
    intro w hw
    rcases le_or_gt ‖w‖ (1 / 2) with h' | h'
    · have hA : w ∈ A := mem_closedBall_zero_iff.2 h'
      exact Or.inl ⟨h', hfA w hA, (hfA w hA).symm ▸ (hinv _ (hlevel hA)).1.2⟩
    · have hB : w ∈ B := ⟨h'.le, mem_closedBall_zero_iff.1 hw⟩
      exact Or.inr ⟨h', hfB w hB, by rw [hfB w hB]; exact Canon.SeifertBand.spacePoint_two _ _⟩
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · rw [hAB]
    refine (ContinuousOn.congr ?_ hfA).union_of_isClosed (ContinuousOn.congr ?_ hfB)
      isClosed_closedBall ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
    · exact hinvc.comp (hφ.comp (continuous_const_smul (2 : ℝ)).continuousOn fun w => hmemA)
        fun w => hlevel
    · refine Canon.SeifertBand.continuous_spacePoint.comp_continuousOn
        (ContinuousOn.prodMk ?_ (by fun_prop))
      refine hφ.comp ((continuous_norm.continuousOn.inv₀ fun w hw => ?_).smul continuousOn_id)
        fun w hw => sphere_subset_closedBall (hmemB hw)
      exact (lt_of_lt_of_le (by norm_num) hw.1).ne'
  · intro v hv w hw he
    rcases hz v hv with ⟨hv', hfv, hzv⟩ | ⟨hv', hfv, hzv⟩ <;>
      rcases hz w hw with ⟨hw', hfw, hzw⟩ | ⟨hw', hfw, hzw⟩
    · rw [hfv, hfw] at he
      have h1 := congrArg ground he
      simp only [inner, (hinv _ (hlevel (mem_closedBall_zero_iff.2 hv'))).2,
        (hinv _ (hlevel (mem_closedBall_zero_iff.2 hw'))).2] at h1
      exact smul_right_injective _ (two_ne_zero (α := ℝ))
        (hφi (hmemA (mem_closedBall_zero_iff.2 hv')) (hmemA (mem_closedBall_zero_iff.2 hw')) h1)
    · rw [← he] at hzw
      nlinarith [mul_pos ha (sub_pos.2 hw')]
    · rw [he] at hzv
      nlinarith [mul_pos ha (sub_pos.2 hv')]
    · have hn : ‖v‖ = ‖w‖ := by
        rw [he, hzw] at hzv
        have := mul_left_cancel₀ ha.ne' hzv
        linarith
      rw [hfv, hfw] at he
      have h1 := congrArg ground he
      simp only [outer, Canon.SeifertBand.ground_spacePoint] at h1
      have hvB : v ∈ B := ⟨hv'.le, mem_closedBall_zero_iff.1 hv⟩
      have hwB : w ∈ B := ⟨hw'.le, mem_closedBall_zero_iff.1 hw⟩
      have h2 := hφi (sphere_subset_closedBall (hmemB hvB))
        (sphere_subset_closedBall (hmemB hwB)) h1
      rw [hn] at h2
      exact smul_right_injective _ (inv_ne_zero (lt_trans (by norm_num) hw').ne') h2
  · refine subset_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨w, hw, rfl⟩
      rcases hz w hw with ⟨hw', hfw, -⟩ | ⟨hw', hfw, -⟩ <;> rw [hfw]
      · exact (hinv _ (hlevel (mem_closedBall_zero_iff.2 hw'))).1.1
      · have hB : w ∈ B := ⟨hw'.le, mem_closedBall_zero_iff.1 hw⟩
        exact hwall (hloop hB) (houter hB).1 (houter hB).2
    · rcases le_or_gt a (y 2) with h' | h'
      · obtain ⟨x, hx, hxy⟩ : ground y ∈ φ '' closedBall 0 1 := by
          rw [hφB]; exact (P.dome_bounds hy).2
        have hA : (1 / 2 : ℝ) • x ∈ A := by
          rw [mem_closedBall_zero_iff] at hx ⊢
          rw [norm_smul]
          norm_num
          linarith
        refine ⟨(1 / 2 : ℝ) • x, hAB ▸ Or.inl hA, ?_⟩
        rw [hfA _ hA]
        refine hbij.injOn (hinv _ (hlevel hA)).1 ⟨hy, h'⟩ ?_
        rw [(hinv _ (hlevel hA)).2, smul_smul]
        norm_num
        exact hxy
      · obtain ⟨hy0, hyl⟩ := (P.mem_dome_iff_of_le h'.le).1 hy
        rw [← hφS] at hyl
        obtain ⟨x, hx, hxy⟩ := hyl
        rw [mem_sphere_zero_iff_norm] at hx
        set r := 1 - y 2 / (2 * a) with hr
        have h2 : y 2 / (2 * a) < 1 / 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
        have h3 : 0 ≤ y 2 / (2 * a) := by positivity
        have hn : ‖r • x‖ = r := by
          rw [norm_smul, hx, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
        have hB : r • x ∈ B := ⟨hn.symm ▸ by linarith, hn.symm ▸ by linarith⟩
        refine ⟨r • x, hAB ▸ Or.inr hB, ?_⟩
        rw [hfB _ hB]
        simp only [outer, hn, smul_smul]
        rw [inv_mul_cancel₀ (by linarith : r ≠ 0), one_smul, hxy,
          show a * (2 - 2 * r) = y 2 by rw [hr]; field_simp; ring,
          Canon.SeifertBand.spacePoint_ground]
  · intro w hw
    rcases hz w hw with ⟨hw', -, hzw⟩ | ⟨hw', -, hzw⟩
    · exact iff_of_false (by linarith) (by linarith)
    · rw [hzw, mul_eq_zero, or_iff_right ha.ne']
      constructor <;> intro <;> linarith

end StandardForms.AlexanderBreadth
