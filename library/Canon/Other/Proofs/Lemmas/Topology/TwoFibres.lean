import Canon.Other.Proofs.Lemmas.Topology.Shrinking

/-!
# Brown's lemma on maps with two non-trivial fibres

If a closed map of Euclidean space to itself is one to one except over two points, then each of
the two fibres, when compact, is made arbitrarily small by homeomorphisms supported near it.
-/

noncomputable section

open Set Metric Filter Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- A closed continuous self-map with inverse `Finv` away from the fibres `A`, `B` of `a`, `b`. -/
structure IsTwoFibreMap (F Finv : X → X) (A B : Set X) (a b : X) : Prop where
  continuous : Continuous F
  isClosedMap : IsClosedMap F
  ne : a ≠ b
  mem_left : ∀ x, F x = a ↔ x ∈ A
  mem_right : ∀ x, F x = b ↔ x ∈ B
  continuousOn_inv : ContinuousOn Finv {a, b}ᶜ
  inv_apply : ∀ x, x ∉ A → x ∉ B → Finv (F x) = x
  apply_inv : ∀ w, w ≠ a → w ≠ b → F (Finv w) = w

open Classical in
/-- The conjugate of `h` by `π`, with the inverse `σ` off `Z`, and the identity on `Z`. -/
def conjugateOff (π σ : X → X) (Z : Set X) (h : X → X) (y : X) : X :=
  if y ∈ Z then y else σ (h (π y))

omit [TopologicalSpace X] in
theorem conjugateOff_of_mem {π σ : X → X} {Z : Set X} {h : X → X} {y : X} (hy : y ∈ Z) :
    conjugateOff π σ Z h y = y :=
  if_pos hy

omit [TopologicalSpace X] in
theorem conjugateOff_of_notMem {π σ : X → X} {Z : Set X} {h : X → X} {y : X} (hy : y ∉ Z) :
    conjugateOff π σ Z h y = σ (h (π y)) :=
  if_neg hy

theorem continuousAt_conjugateOff {π σ : X → X} {Z : Set X} {h : X → X} {y : X}
    (hZ : ∀ᶠ x in 𝓝 y, x ∉ Z) (hπ : ContinuousAt π y) (hh : Continuous h)
    (hσ : ContinuousAt σ (h (π y))) : ContinuousAt (conjugateOff π σ Z h) y :=
  (show ContinuousAt (σ ∘ (h ∘ π)) y from
    ContinuousAt.comp (g := σ) (f := h ∘ π) hσ (hh.continuousAt.comp hπ)).congr
    (hZ.mono fun _ hx ↦ (conjugateOff_of_notMem hx).symm)

namespace IsTwoFibreMap

variable [T1Space X] {F Finv : X → X} {A B : Set X} {a b : X}

theorem isClosed_left (h : IsTwoFibreMap F Finv A B a b) : IsClosed A := by
  have : A = F ⁻¹' {a} := Set.ext fun x ↦ (h.mem_left x).symm
  exact this ▸ isClosed_singleton.preimage h.continuous

theorem isClosed_right (h : IsTwoFibreMap F Finv A B a b) : IsClosed B := by
  have : B = F ⁻¹' {b} := Set.ext fun x ↦ (h.mem_right x).symm
  exact this ▸ isClosed_singleton.preimage h.continuous

omit [T1Space X] in
theorem notMem_right (h : IsTwoFibreMap F Finv A B a b) {x : X} (hx : x ∈ A) : x ∉ B := fun hB ↦
  h.ne (((h.mem_left x).2 hx).symm.trans ((h.mem_right x).2 hB))

theorem continuousAt_inv (h : IsTwoFibreMap F Finv A B a b) {w : X} (ha : w ≠ a) (hb : w ≠ b) :
    ContinuousAt Finv w :=
  h.continuousOn_inv.continuousAt
    (((finite_singleton b).insert a).isClosed.isOpen_compl.mem_nhds (by simp [ha, hb]))

omit [T1Space X] in
theorem inv_notMem (h : IsTwoFibreMap F Finv A B a b) {w : X} (ha : w ≠ a) (hb : w ≠ b) :
    Finv w ∉ A ∧ Finv w ∉ B :=
  ⟨fun hA ↦ ha (h.apply_inv w ha hb ▸ (h.mem_left _).2 hA),
    fun hB ↦ hb (h.apply_inv w ha hb ▸ (h.mem_right _).2 hB)⟩

/-- Brown's lemma: the compact fibre is shrunk to any small size by homeomorphisms supported
arbitrarily near it. -/
theorem exists_shrink {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F Finv : E → E} {A B : Set E} {a b : E}
    (hF : IsTwoFibreMap F Finv A B a b) (hA : IsCompact A) {U : Set E}
    (hU : IsOpen U) (hAU : A ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : E ≃ₜ E, (∀ x ∉ U, ψ x = x) ∧ ∀ x ∈ A, ∀ y ∈ A, dist (ψ x) (ψ y) < ε := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · exact ⟨Homeomorph.refl E, fun _ _ ↦ rfl, fun _ hx ↦ hx.elim⟩
  obtain ⟨M₀, hM₀⟩ := hA.isBounded.subset_closedBall (0 : E)
  set M := |M₀| + 1
  have hMpos : 0 < M := by positivity
  set D := closedBall (0 : E) (3 * M)
  have hAM : A ⊆ closedBall 0 M := hM₀.trans (closedBall_subset_closedBall
    ((le_abs_self M₀).trans (le_add_of_nonneg_right zero_le_one)))
  have hAD : A ⊆ ball 0 (3 * M) := hAM.trans (closedBall_subset_ball (by linarith))
  -- a squeeze of the image of the ball towards `b`
  obtain ⟨M₁, hM₁⟩ := ((isCompact_closedBall (0 : E) (3 * M)).image hF.continuous).isBounded
    |>.subset_closedBall b
  set ρ := dist a b / 2 with hρ_def
  have hab : 0 < dist a b := dist_pos.2 hF.ne
  have hρ : 0 < ρ := half_pos hab
  obtain ⟨h, hnear, -, hsq⟩ :=
    exists_squeeze b hρ (lt_max_of_lt_right (half_lt_self hab) : ρ < max M₁ (dist a b))
  have hsq' : ∀ y ∈ D, h (F y) ∈ closedBall b ρ := fun y hy ↦
    hsq _ (closedBall_subset_closedBall (le_max_left _ _) (hM₁ (mem_image_of_mem F hy)))
  have hball_a : a ∉ closedBall b ρ := fun ha ↦ by
    rw [mem_closedBall] at ha
    linarith
  have hhb : h b = b := hnear b (mem_ball_self (half_pos hρ))
  have hha_ne_a : h a ≠ a := fun e ↦
    hball_a (e ▸ hsq a (mem_closedBall.2 (le_max_right _ _)))
  have hha_ne_b : h a ≠ b := fun e ↦ hF.ne (h.injective (e.trans hhb.symm))
  set g := conjugateOff F Finv B h with hg_def
  set g' := conjugateOff F Finv B h.symm with hg'_def
  have hcond : ∀ y ∈ D, y ∉ B → h (F y) ≠ a ∧ h (F y) ≠ b := fun y hy hyB ↦
    ⟨fun e ↦ hball_a (e ▸ hsq' y hy),
      fun e ↦ hyB ((hF.mem_right y).1 (h.injective (e.trans hhb.symm)))⟩
  set p := Finv (h a)
  have hFp : F p = h a := hF.apply_inv _ hha_ne_a hha_ne_b
  have hp := hF.inv_notMem hha_ne_a hha_ne_b
  have hgA : ∀ y ∈ A, g y = p := fun y hy ↦ by
    rw [hg_def, conjugateOff_of_notMem (hF.notMem_right hy), (hF.mem_left y).2 hy]
  have hnear' : ∀ w ∈ ball b (ρ / 2), h.symm w = w := fun w hw ↦
    h.injective (by rw [h.apply_symm_apply, hnear w hw])
  -- both conjugates are the identity near `B`
  have hgB : ∀ y ∈ B, ∀ᶠ x in 𝓝 y, g x = x ∧ g' x = x ∧
      (x ∈ B ∨ (x ∉ A ∧ x ∉ B ∧ h.symm (F x) ≠ a ∧ h.symm (F x) ≠ b)) := by
    intro y hy
    have hFy : F y ∈ ball b (ρ / 2) := (hF.mem_right y).2 hy ▸ mem_ball_self (half_pos hρ)
    filter_upwards [(hF.continuous.tendsto y).eventually (isOpen_ball.mem_nhds hFy)] with x hx
    by_cases hxB : x ∈ B
    · exact ⟨conjugateOff_of_mem hxB, conjugateOff_of_mem hxB, Or.inl hxB⟩
    have hxA : x ∉ A := fun hxA ↦ hball_a
      ((hF.mem_left x).2 hxA ▸ ball_subset_closedBall (ball_subset_ball (by linarith) hx))
    refine ⟨?_, ?_, Or.inr ⟨hxA, hxB, ?_, ?_⟩⟩
    · rw [hg_def, conjugateOff_of_notMem hxB, hnear _ hx, hF.inv_apply x hxA hxB]
    · rw [hg'_def, conjugateOff_of_notMem hxB, hnear' _ hx, hF.inv_apply x hxA hxB]
    · exact fun e ↦ hxA ((hF.mem_left x).1 (hnear' _ hx ▸ e))
    · exact fun e ↦ hxB ((hF.mem_right x).1 (hnear' _ hx ▸ e))
  have hgcont : ∀ y, y ∈ B ∨ (h (F y) ≠ a ∧ h (F y) ≠ b) → ContinuousAt g y := by
    intro y hy
    by_cases hyB : y ∈ B
    · exact continuousAt_id.congr ((hgB y hyB).mono fun x hx ↦ hx.1.symm)
    · obtain ⟨h₁, h₂⟩ := hy.resolve_left hyB
      exact continuousAt_conjugateOff (hF.isClosed_right.isOpen_compl.mem_nhds hyB)
        hF.continuous.continuousAt h.continuous (hF.continuousAt_inv h₁ h₂)
  have hgD : ∀ y ∈ D, ContinuousAt g y := fun y hy ↦
    hgcont y ((em (y ∈ B)).imp id fun hyB ↦ hcond y hy hyB)
  have hg'cont : ∀ z, z ∈ B ∨ (h.symm (F z) ≠ a ∧ h.symm (F z) ≠ b) → ContinuousAt g' z := by
    intro z hz
    by_cases hzB : z ∈ B
    · exact continuousAt_id.congr ((hgB z hzB).mono fun x hx ↦ hx.2.1.symm)
    · obtain ⟨h₁, h₂⟩ := hz.resolve_left hzB
      exact continuousAt_conjugateOff (hF.isClosed_right.isOpen_compl.mem_nhds hzB)
        hF.continuous.continuousAt h.symm.continuous (hF.continuousAt_inv h₁ h₂)
  have hg'g : ∀ y, y ∉ A → (y ∈ B ∨ (h (F y) ≠ a ∧ h (F y) ≠ b)) → g' (g y) = y := by
    intro y hyA hy
    by_cases hyB : y ∈ B
    · rw [hg_def, conjugateOff_of_mem hyB, hg'_def, conjugateOff_of_mem hyB]
    · obtain ⟨h₁, h₂⟩ := hy.resolve_left hyB
      rw [hg_def, conjugateOff_of_notMem hyB, hg'_def,
        conjugateOff_of_notMem (hF.inv_notMem h₁ h₂).2, hF.apply_inv _ h₁ h₂, h.symm_apply_apply,
        hF.inv_apply y hyA hyB]
  have hgg' : ∀ z, z ∈ B ∨ (z ∉ A ∧ z ∉ B ∧ h.symm (F z) ≠ a ∧ h.symm (F z) ≠ b) →
      g (g' z) = z := by
    rintro z (hzB | ⟨hzA, hzB, h₁, h₂⟩)
    · rw [hg'_def, conjugateOff_of_mem hzB, hg_def, conjugateOff_of_mem hzB]
    · rw [hg'_def, conjugateOff_of_notMem hzB, hg_def,
        conjugateOff_of_notMem (hF.inv_notMem h₁ h₂).2, hF.apply_inv _ h₁ h₂, h.apply_symm_apply,
        hF.inv_apply z hzA hzB]
  -- a neighbourhood of `p` whose points come from `U`
  obtain ⟨η, hη, hηU⟩ : ∃ η > 0, η ≤ dist a b ∧ F ⁻¹' ball a η ⊆ U := by
    have hcl := hF.isClosedMap Uᶜ hU.isClosed_compl
    have ha : a ∉ F '' Uᶜ := fun ⟨x, hx, hxa⟩ ↦ hx (hAU ((hF.mem_left x).1 hxa))
    obtain ⟨η, hη, hsub⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl a ha
    exact ⟨min η (dist a b), lt_min hη hab, min_le_right _ _, fun x hx ↦ by_contra fun hxU ↦
      hsub (ball_subset_ball (min_le_left _ _) hx) (mem_image_of_mem F hxU)⟩
  have hb_ball : b ∉ ball a η := fun hb ↦ by
    rw [mem_ball, dist_comm] at hb
    linarith [hηU.1]
  set V := {z | z ∉ A ∧ z ∉ B ∧ h.symm (F z) ∈ ball a η}
  have hV : IsOpen V := hF.isClosed_left.isOpen_compl.inter (hF.isClosed_right.isOpen_compl.inter
    (isOpen_ball.preimage (h.symm.continuous.comp hF.continuous)))
  have hpV : p ∈ V := ⟨hp.1, hp.2, by rw [hFp, h.symm_apply_apply]; exact mem_ball_self hη⟩
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 hV p hpV
  obtain ⟨M₂, hM₂⟩ := ((isCompact_closedBall (0 : E) (3 * M)).image_of_continuousOn
    (fun y hy ↦ (hgD y hy).continuousWithinAt)).isBounded.subset_closedBall p
  obtain ⟨k, hknear, -, hksq⟩ := exists_squeeze p (half_pos hδ)
    (lt_max_of_lt_right (half_lt_self hδ) : δ / 2 < max M₂ δ)
  have hkp : k p = p := hknear p (mem_ball_self (by positivity))
  have hkV : ∀ y ∈ D, k (g y) ∈ V := fun y hy ↦ hδV (closedBall_subset_ball (half_lt_self hδ)
    (hksq _ (closedBall_subset_closedBall (le_max_left _ _) (hM₂ (mem_image_of_mem g hy)))))
  set G := conjugateOff g g' A k with hG_def
  set G' := conjugateOff g g' A k.symm with hG'_def
  have hgp : ∀ y ∈ D, y ∉ A → g y ≠ p := by
    intro y hy hyA e
    by_cases hyB : y ∈ B
    · rw [hg_def, conjugateOff_of_mem hyB] at e
      exact hp.2 (show p ∈ B by rwa [← e])
    · obtain ⟨h₁, h₂⟩ := hcond y hy hyB
      rw [hg_def, conjugateOff_of_notMem hyB] at e
      have := congrArg F e
      rw [hF.apply_inv _ h₁ h₂, hFp] at this
      exact hyA ((hF.mem_left y).1 (h.injective this))
  -- the point over which `G y` lies
  have hz : ∀ y ∈ D, y ∉ A → h.symm (F (k (g y))) ∈ ball a η ∧ h.symm (F (k (g y))) ≠ a ∧
      h.symm (F (k (g y))) ≠ b := by
    intro y hy hyA
    obtain ⟨hzA, hzB, hzball⟩ := hkV y hy
    refine ⟨hzball, fun e ↦ hgp y hy hyA (k.injective (?_ : k (g y) = k p)), fun e ↦ hb_ball
      (e ▸ hzball)⟩
    rw [hkp, ← hF.inv_apply _ hzA hzB, show F (k (g y)) = h a by rw [← e, h.apply_symm_apply]]
  have hGval : ∀ y ∈ D, y ∉ A → G y = Finv (h.symm (F (k (g y)))) := fun y hy hyA ↦ by
    rw [hG_def, conjugateOff_of_notMem hyA, hg'_def, conjugateOff_of_notMem (hkV y hy).2.1]
  have hGU : ∀ y ∈ D, G y ∈ U := by
    intro y hy
    by_cases hyA : y ∈ A
    · rw [hG_def, conjugateOff_of_mem hyA]
      exact hAU hyA
    · obtain ⟨h₀, h₁, h₂⟩ := hz y hy hyA
      refine hηU.2 ?_
      rw [mem_preimage, hGval y hy hyA, hF.apply_inv _ h₁ h₂]
      exact h₀
  have hGnot : ∀ y ∈ D, y ∉ A → G y ∉ A ∧ G y ∉ B := fun y hy hyA ↦ by
    obtain ⟨-, h₁, h₂⟩ := hz y hy hyA
    rw [hGval y hy hyA]
    exact hF.inv_notMem h₁ h₂
  have hgG : ∀ y ∈ D, y ∉ A → g (G y) = k (g y) := fun y hy hyA ↦ by
    rw [hG_def, conjugateOff_of_notMem hyA]
    exact hgg' _ (Or.inr ⟨(hkV y hy).1, (hkV y hy).2.1, (hz y hy hyA).2.1, (hz y hy hyA).2.2⟩)
  have hGleft : ∀ y ∈ D, G' (G y) = y := by
    intro y hy
    by_cases hyA : y ∈ A
    · rw [hG_def, conjugateOff_of_mem hyA, hG'_def, conjugateOff_of_mem hyA]
    · rw [hG'_def, conjugateOff_of_notMem (hGnot y hy hyA).1, hgG y hy hyA, k.symm_apply_apply]
      exact hg'g y hyA ((em (y ∈ B)).imp id (hcond y hy))
  -- near `A` the map `G` is the identity
  have hGA : ∀ y ∈ A, ∀ᶠ x in 𝓝 y, G x = x := by
    intro y hy
    have hyD : y ∈ D := ball_subset_closedBall (hAD hy)
    have hgy : g y ∈ ball p (δ / 2 / 2) := hgA y hy ▸ mem_ball_self (by positivity)
    filter_upwards [(hgD y hyD).eventually_mem (isOpen_ball.mem_nhds hgy),
      isOpen_ball.mem_nhds (hAD hy),
      hF.isClosed_right.isOpen_compl.mem_nhds (hF.notMem_right hy)] with x hx hxD hxB
    by_cases hxA : x ∈ A
    · exact conjugateOff_of_mem hxA
    · rw [hG_def, conjugateOff_of_notMem hxA, hknear _ hx]
      exact hg'g x hxA (Or.inr (hcond x (ball_subset_closedBall hxD) hxB))
  have hGcont : ∀ y ∈ D, ContinuousAt G y := by
    intro y hy
    by_cases hyA : y ∈ A
    · exact continuousAt_id.congr ((hGA y hyA).mono fun x hx ↦ hx.symm)
    · exact continuousAt_conjugateOff (hF.isClosed_left.isOpen_compl.mem_nhds hyA) (hgD y hy)
        k.continuous (hg'cont _ (Or.inr (hz y hy hyA).2))
  let j : ball (0 : E) (3 * M) → E := fun y ↦ G y.1
  have hjc : Continuous j := continuous_iff_continuousAt.2 fun y ↦
    (hGcont y.1 (ball_subset_closedBall y.2)).comp continuousAt_subtype_val
  have hjinj : Function.Injective j := fun y z e ↦ Subtype.ext (by
    rw [← hGleft y.1 (ball_subset_closedBall y.2), ← hGleft z.1 (ball_subset_closedBall z.2)]
    exact congrArg G' e)
  have hGopen : ∀ y ∈ ball (0 : E) (3 * M), ∀ s ∈ 𝓝 y, G '' s ∈ 𝓝 (G y) := by
    intro y hy s hs
    have hyD : y ∈ D := ball_subset_closedBall hy
    by_cases hyA : y ∈ A
    · rw [show G y = y from conjugateOff_of_mem hyA]
      filter_upwards [hs, hGA y hyA] with x hx hx'
      exact ⟨x, hx, hx'⟩
    set w := G y
    obtain ⟨hwA, hwB⟩ := hGnot y hyD hyA
    have hgw : g w = k (g y) := hgG y hyD hyA
    have hFw : h (F w) = F (k (g y)) := by
      rw [show w = _ from hGval y hyD hyA, hF.apply_inv _ (hz y hyD hyA).2.1 (hz y hyD hyA).2.2,
        h.apply_symm_apply]
    have hFw₁ : h (F w) ≠ a ∧ h (F w) ≠ b := by
      rw [hFw]
      exact ⟨fun e ↦ (hkV y hyD).1 ((hF.mem_left _).1 e),
        fun e ↦ (hkV y hyD).2.1 ((hF.mem_right _).1 e)⟩
    have hu : k.symm (g w) = g y := by rw [hgw, k.symm_apply_apply]
    have hgyB : g y ∈ B ∨ (g y ∉ A ∧ g y ∉ B ∧ h.symm (F (g y)) ≠ a ∧ h.symm (F (g y)) ≠ b) := by
      by_cases hyB : y ∈ B
      · exact Or.inl (by rwa [hg_def, conjugateOff_of_mem hyB])
      · obtain ⟨h₁, h₂⟩ := hcond y hyD hyB
        have hmem := hF.inv_notMem h₁ h₂
        refine Or.inr ⟨by rw [hg_def, conjugateOff_of_notMem hyB]; exact hmem.1,
          by rw [hg_def, conjugateOff_of_notMem hyB]; exact hmem.2, ?_, ?_⟩ <;>
        · rw [hg_def, conjugateOff_of_notMem hyB, hF.apply_inv _ h₁ h₂, h.symm_apply_apply]
          first
            | exact fun e ↦ hyA ((hF.mem_left _).1 e)
            | exact fun e ↦ hyB ((hF.mem_right _).1 e)
    have hg'u : ContinuousAt g' (k.symm (g w)) :=
      hu ▸ hg'cont _ (hgyB.imp id fun h ↦ h.2.2)
    have hgwc : ContinuousAt g w := hgcont w (Or.inr hFw₁)
    have hG'c : ContinuousAt G' w :=
      continuousAt_conjugateOff (hF.isClosed_left.isOpen_compl.mem_nhds hwA) hgwc
        k.symm.continuous hg'u
    have hG'w : G' w = y := hGleft y hyD
    have hev₁ : ∀ᶠ v in 𝓝 w, k.symm (g v) ∈ B ∨ (k.symm (g v) ∉ A ∧ k.symm (g v) ∉ B ∧
        h.symm (F (k.symm (g v))) ≠ a ∧ h.symm (F (k.symm (g v))) ≠ b) := by
      refine (k.symm.continuous.continuousAt.comp hgwc).eventually (p := fun u ↦ u ∈ B ∨
        (u ∉ A ∧ u ∉ B ∧ h.symm (F u) ≠ a ∧ h.symm (F u) ≠ b)) ?_
      rw [Function.comp_apply, hu]
      rcases hgyB with hB | ⟨h₁, h₂, h₃, h₄⟩
      · exact (hgB _ hB).mono fun _ hx ↦ hx.2.2
      · have hc : ContinuousAt (fun u ↦ h.symm (F u)) (g y) :=
          (h.symm.continuous.comp hF.continuous).continuousAt
        filter_upwards [hF.isClosed_left.isOpen_compl.mem_nhds h₁,
          hF.isClosed_right.isOpen_compl.mem_nhds h₂, hc.eventually_ne h₃, hc.eventually_ne h₄]
          with u u₁ u₂ u₃ u₄
        exact Or.inr ⟨u₁, u₂, u₃, u₄⟩
    have hev₂ : ∀ᶠ v in 𝓝 w, h (F v) ≠ a ∧ h (F v) ≠ b :=
      ((h.continuous.comp hF.continuous).continuousAt.eventually_ne hFw₁.1).and
        ((h.continuous.comp hF.continuous).continuousAt.eventually_ne hFw₁.2)
    filter_upwards [hev₁, hev₂, hF.isClosed_left.isOpen_compl.mem_nhds hwA,
      hG'c.tendsto (hG'w.symm ▸ hs), hG'c.tendsto (hG'w.symm ▸ hF.isClosed_left.isOpen_compl.mem_nhds hyA)]
      with v hv₁ hv₂ hvA hvs hvA'
    refine ⟨G' v, hvs, ?_⟩
    have hgG' : g (G' v) = k.symm (g v) := by
      rw [hG'_def, conjugateOff_of_notMem hvA]
      exact hgg' _ hv₁
    rw [hG_def, conjugateOff_of_notMem hvA', hgG', k.apply_symm_apply]
    exact hg'g v hvA (Or.inr hv₂)
  have hjopen : IsOpenMap j := IsOpenMap.of_nhds_le fun y ↦ by
    refine Filter.le_map fun s hs ↦ ?_
    rw [nhds_subtype_eq_comap, Filter.mem_comap] at hs
    obtain ⟨t, ht, hts⟩ := hs
    refine Filter.mem_of_superset
      (hGopen y.1 y.2 _ (Filter.inter_mem ht (isOpen_ball.mem_nhds y.2))) ?_
    rintro _ ⟨x, ⟨hxt, hxb⟩, rfl⟩
    exact ⟨⟨x, hxb⟩, hts hxt, rfl⟩
  have hj : IsOpenEmbedding j := .of_continuous_injective_isOpenMap hjc hjinj hjopen
  -- squeeze inside the cell
  obtain ⟨ρ₀, hρ₀, hρ₀G⟩ := Metric.continuousAt_iff.1
    (hGcont 0 (mem_closedBall_self (by positivity))) _ (half_pos hε)
  obtain ⟨r, -, hrfar, hrsq⟩ := exists_squeeze (0 : E)
    (lt_min (half_pos hρ₀) (half_pos hMpos)) ((min_le_right _ _).trans_lt (half_lt_self hMpos))
  have hrball : ∀ x : E, x ∈ ball (0 : E) (3 * M) ↔ r x ∈ ball (0 : E) (3 * M) := by
    have key : ∀ x, 2 * M < ‖x‖ → r x = x := fun x hx ↦ hrfar x (by rw [sub_zero]; exact hx.le)
    intro x
    simp only [mem_ball, dist_zero_right]
    constructor <;> intro hx <;> by_contra hn
    · rw [r.injective (key (r x) (by linarith))] at hn
      exact hn hx
    · rw [key x (by linarith)] at hx
      exact hn hx
  let r' : ball (0 : E) (3 * M) ≃ₜ ball (0 : E) (3 * M) :=
    r.subtype hrball
  have hK : IsCompact {x : ball (0 : E) (3 * M) | x.1 ∈ closedBall (0 : E) (2 * M)} := by
    rw [Subtype.isCompact_iff]
    convert isCompact_closedBall (0 : E) (2 * M)
    ext x
    simpa using fun hx ↦ by linarith
  obtain ⟨ψ, hψj, hψoff⟩ := exists_homeomorph_extend hj r' hK fun x hx ↦ Subtype.ext
    (hrfar x.1 (by
      simp only [mem_ofPred_eq, mem_closedBall, dist_zero_right, not_le] at hx
      rw [sub_zero]; exact hx.le))
  refine ⟨ψ, fun x hx ↦ hψoff x ?_, fun x hx y hy ↦ ?_⟩
  · rintro ⟨z, -, rfl⟩
    exact hx (hGU z.1 (ball_subset_closedBall z.2))
  · have hval : ∀ z ∈ A, dist (ψ z) (G 0) < ε / 2 := fun z hz ↦ by
      have := hψj ⟨z, hAD hz⟩
      rw [show j ⟨z, hAD hz⟩ = z from conjugateOff_of_mem hz] at this
      rw [this]
      refine hρ₀G ((mem_closedBall.1 (hrsq z (hAM hz))).trans_lt ?_)
      exact (min_le_left _ _).trans_lt (half_lt_self hρ₀)
    calc dist (ψ x) (ψ y) ≤ dist (ψ x) (G 0) + dist (ψ y) (G 0) := dist_triangle_right _ _ _
      _ < ε := by linarith [hval x hx, hval y hy]

end IsTwoFibreMap

end Canon
