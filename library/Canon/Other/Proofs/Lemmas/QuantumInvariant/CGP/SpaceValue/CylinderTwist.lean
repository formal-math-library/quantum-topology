import Canon.Other.Proofs.Lemmas.Manifold.CylinderTwist
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.BlowUpSubstitution
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.MeridianBundle

/-!
# The value of a graph twisted along a disc

A graph that meets a copy of space in the axis, along one strand of projective colour with twist
scalar `θ`, takes up the factor `θ ^ n` when the cylinder of the copy is given `n` full twists.

## Main results

* `Canon.SpaceRibbonGraph.value_cylinderTwist`
-/

noncomputable section

open CategoryTheory Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.SpaceRibbonGraph

open UnrolledWeightModule Skein

variable {r : ℕ} [r.AtLeastTwo]
  {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  (hφ : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x) (hinj : Injective φ)

include hinj in
/-- A graph in the axis of the copy is fixed by the twist. -/
private lemma cylinderTwist_image {T : SpaceRibbonGraph r}
    (haxis : ∀ x, φ x ∈ T.1.image ↔ x 0 = 0 ∧ x 1 = 0) (k : ℤ) :
    ∀ x ∈ T.1.image, cylinderTwist φ k x = x := fun x hx => by
  by_cases hr : x ∈ φ '' twistCylinder
  · obtain ⟨p, -, rfl⟩ := hr
    rw [cylinderTwist_apply hinj, fullTwist_of_axis k ((haxis p).1 hx).1 ((haxis p).1 hx).2]
  · exact cylinderTwist_of_notMem hinj k hr

/-- A graph in the axis of the copy misses the wall. -/
private lemma disjoint_wall {T : SpaceRibbonGraph r}
    (haxis : ∀ x, φ x ∈ T.1.image ↔ x 0 = 0 ∧ x 1 = 0) :
    Disjoint T.1.image (φ '' twistWall) := by
  refine disjoint_right.2 ?_
  rintro _ ⟨p, hp, rfl⟩ h
  have := hp.1
  rw [((haxis p).1 h).1, ((haxis p).1 h).2] at this
  norm_num at this

include hφ hinj in
/-- One twist either way. -/
private theorem value_cylinderTwist_single (o : Bool) {T T' : SpaceRibbonGraph r}
    {U : UnrolledWeightModule r} (e : T.1.Strand) (he : T.1.strandColour e = U)
    (ho : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) φ)
    (haxis : ∀ x, φ x ∈ T.1.image ↔ x 0 = 0 ∧ x 1 = 0) {s : ℝ → ℝ} (hs : StrictMono s)
    (hsc : Continuous s) (hsd : ∀ z, s z ∈ T.1.domain e)
    (hrun : ∀ z, φ !₂[0, 0, z] = T.1.curve e (s z))
    (hc : EmbeddedRibbonGraph.IsCarriedBy (cylinderTwist φ (bif o then 1 else -1)) T.1 T'.1)
    (hU : Projective U) {θ : ℂ} (hθ : (RibbonCategory.twist U).hom = θ • 𝟙 U) :
    T'.value = (bif o then θ else θ⁻¹) * T.value := by
  set k : ℤ := bif o then 1 else -1
  set B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall 0 4
  obtain ⟨ψ, hψ⟩ := exists_ambientIsotopy_eqOn_id
    (Skein.isPositiveEmbedding_of_isOrientationPreserving (fun x => (hφ x).contMDiffAt) hinj ho)
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 4)
  set h := ψ.toFun 1
  have hs' : ContMDiff (𝓡 3) (𝓡 3) ∞ h := (ψ.smooth_at 1).contMDiff
  set R₁ : SpaceRibbonGraph r :=
    ClosedEmbeddedRibbonGraph.map T hs' (ψ.injective_at 1) (ψ.injective_mfderiv_toFun 1)
  set R₁' : SpaceRibbonGraph r :=
    ClosedEmbeddedRibbonGraph.map T' hs' (ψ.injective_at 1) (ψ.injective_mfderiv_toFun 1)
  have hiso : ∀ G : SpaceRibbonGraph r, G.IsIsotopic
      (ClosedEmbeddedRibbonGraph.map G hs' (ψ.injective_at 1) (ψ.injective_mfderiv_toFun 1)) :=
    fun G => ClosedEmbeddedRibbonGraph.isIsotopic_map G
      (contMDiff_iff_contDiff.2 ψ.smooth |>.comp (contMDiff_fst.prodMk_space contMDiff_snd))
      ψ.injective_at ψ.injective_mfderiv_toFun ψ.map_zero
  have hnorm : ∀ z : ℝ, ‖(!₂[0, 0, z] : EuclideanSpace ℝ (Fin 3))‖ = |z| := fun z => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [Real.sqrt_sq_eq_abs]
  have hbundle : ∀ x ∈ bundleCylinder 2, ‖x‖ ≤ 3 := fun x hx => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have := sq_le_sq' (abs_le.1 hx.2).1 (abs_le.1 hx.2).2
    simp only [Real.norm_eq_abs, sq_abs]
    linarith [hx.1]
  have hcyl : twistCylinder ⊆ B := fun x hx => mem_closedBall_zero_iff.2 <|
    (hbundle x ⟨hx.1.trans (by norm_num), hx.2.trans one_le_two⟩).trans (by norm_num)
  have haxis' : ∀ x ∈ B, x ∈ R₁.1.image ↔ x 0 = 0 ∧ x 1 = 0 := fun x hx => by
    show x ∈ (T.1.map hs' (ψ.injective_at 1) (ψ.injective_mfderiv_toFun 1)).image ↔ _
    rw [EmbeddedRibbonGraph.image_map, ← haxis x]
    conv_lhs => rw [← hψ x hx, (ψ.injective_at 1).mem_set_image]
  obtain ⟨R, e', him, hcol, hcoupon, hstrand, hcar, -⟩ :=
    exists_straight_strand R₁ e (a := 3) (ρ := 4) (by norm_num) (by norm_num)
      (fun x hx hxR => (haxis' x (mem_closedBall_zero_iff.2 hx)).1 hxR) hs hsc
      (fun z => by rcases e with i | i <;> exact hsd z) fun z hz => by
        refine (T.1.curve_map hs' (ψ.injective_at 1) (ψ.injective_mfderiv_toFun 1) e (s z)).trans ?_
        rw [← hrun z]
        exact hψ _ (mem_closedBall_zero_iff.2 ((hnorm z).trans_le hz))
  have hlane : ∀ j : Fin [(U, true)].length, Skein.lanePlace [(U, true)].length j = 0 := fun j => by
    simp [Skein.lanePlace]
    norm_num
  have hB : R.1.IsDiscBundle 2 [(U, true)] := by
    refine ⟨one_lt_two, fun c p hp hpC => absurd (hbundle _ hpC) (not_le.2 (hcoupon c p hp)),
      fun a u hu huC => ?_, fun j z hz => ?_⟩
    · obtain ⟨rfl, ⟨z, hz⟩, -, ⟨v, hv, hvel⟩, hband⟩ := hstrand a u hu (hbundle _ huC)
      refine ⟨⟨0, Nat.zero_lt_one⟩, ?_, ?_,
        hcol.trans ((show R₁.1.strandColour e = T.1.strandColour e by
          rcases e with i | i <;> rfl).trans he), v, -1, by linarith, hv, hvel, hband⟩
      · rw [hlane, hz]; simp
      · rw [hz]; simp
    · have hz4 : |z| ≤ 4 := (abs_le.2 hz).trans (by norm_num)
      have hx : (!₂[0, 0, z] : EuclideanSpace ℝ (Fin 3)) ∈ R.1.image := by
        rw [him]
        exact (haxis' _ (mem_closedBall_zero_iff.2 ((hnorm z).trans_le hz4))).2
          ⟨by simp, by simp⟩
      rw [hlane]
      rcases hx with hx | hx
      · obtain ⟨a, u, hu, hau⟩ := mem_iUnion.1 hx
        exact ⟨a, u, hu, hau⟩
      · obtain ⟨c, p, hp, hcp⟩ := mem_iUnion.1 hx
        have := hcoupon c p hp
        rw [hcp, hnorm] at this
        linarith [abs_le.2 hz]
  -- the isotopy carries the twist of the copy to the twist of the standard cylinder
  have hconj : h ∘ cylinderTwist φ k = fullTwist k ∘ h := funext fun y => by
    by_cases hy : y ∈ φ '' twistCylinder
    · obtain ⟨p, hp, rfl⟩ := hy
      show h (cylinderTwist φ k (φ p)) = fullTwist k (h (φ p))
      rw [cylinderTwist_apply hinj, hψ p (hcyl hp)]
      exact hψ _ (hcyl ⟨by rw [fullTwist_radius]; exact hp.1,
        by rw [fullTwist_apply_two]; exact hp.2⟩)
    · show h (cylinderTwist φ k y) = fullTwist k (h y)
      rw [cylinderTwist_of_notMem hinj k hy, fullTwist_of_notMem_twistCylinder]
      exact fun hm => hy ⟨h y, hm, ψ.injective_at 1 (hψ _ (hcyl hm))⟩
  have hsm : ∀ x ∉ twistWall, ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fullTwist k) x :=
    fun x hx => (contDiffAt_fullTwist k hx).contMDiffAt
  have hR₁W : ∀ x ∈ R.1.image, x ∉ twistWall := fun x hx =>
    disjoint_left.1 hB.disjoint_twistWall hx
  have h₁ : EmbeddedRibbonGraph.IsCarriedBy (fullTwist k) R₁.1 R₁'.1 := by
    refine EmbeddedRibbonGraph.IsCarriedBy.map_source hs' (ψ.injective_at 1)
      (ψ.injective_mfderiv_toFun 1) (fun x hx => (hsm _ (hR₁W _ ?_)).mdifferentiableAt (by simp)) ?_
    · rw [him]
      show h x ∈ (T.1.map hs' (ψ.injective_at 1) (ψ.injective_mfderiv_toFun 1)).image
      rw [EmbeddedRibbonGraph.image_map]
      exact mem_image_of_mem _ hx
    · rw [← hconj]
      exact hc.comp_map hs' (ψ.injective_at 1) (ψ.injective_mfderiv_toFun 1) fun x hx =>
        (contMDiffAt_cylinderTwist hφ hinj k
          (disjoint_left.1 (disjoint_wall haxis) hx)).mdifferentiableAt (by simp)
  have hU' : IsOpen (twistWall : Set (EuclideanSpace ℝ (Fin 3)))ᶜ :=
    ((isClosed_eq
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x 0 ^ 2 + x 1 ^ 2)
      continuous_const).inter (isClosed_le
        (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) => |x 2|)
        continuous_const)).isOpen_compl
  have h₂ : EmbeddedRibbonGraph.IsCarriedBy (fullTwist k) R.1 R₁'.1 :=
    (hcar.symm_of_leftInverse (ψ := id) isOpen_univ (subset_univ _) contMDiff_id.contMDiffOn
      (fun y _ => by
        rw [differential, mfderiv_id]
        exact injective_id)
      fun x _ => ⟨mdifferentiableAt_id, .rfl⟩).trans_of_contMDiffOn
      (g := fullTwist k) (fun _ _ => mdifferentiableAt_id) hU'
      (fun x hx => hR₁W x (him.symm ▸ hx)) (fun x hx => (hsm x hx).contMDiffWithinAt)
      (fun y hy => by
        rw [differential, mfderiv_eq_fderiv]
        exact fderiv_fullTwist_injective k (hR₁W y (him.symm ▸ hy))) h₁
  rw [value_eq_of_isIsotopic (hiso T'), value_eq_of_isIsotopic (hiso T),
    value_eq_of_isIsotopic (isIsotopic_of_isCarriedBy_id hcar)]
  exact value_fullTwist_single o hB (fun a u hu huC =>
    ⟨-1, by simp, (hstrand a u hu (hbundle _ huC)).2.2.2.2⟩) h₂ hU hθ

include hφ hinj in
/-- **A strand twisted along its disc.** `n` full twists of a copy of space that the graph meets in
the axis, along one strand of projective colour with twist scalar `θ`, multiply the value by
`θ ^ n`. -/
theorem value_cylinderTwist (n : ℤ) {T T' : SpaceRibbonGraph r} {U : UnrolledWeightModule r}
    (e : T.1.Strand) (he : T.1.strandColour e = U)
    (ho : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) φ)
    (haxis : ∀ x, φ x ∈ T.1.image ↔ x 0 = 0 ∧ x 1 = 0)
    (hrun : ∃ s : ℝ → ℝ, StrictMono s ∧ Continuous s ∧
      ∀ z, s z ∈ T.1.domain e ∧ φ !₂[0, 0, z] = T.1.curve e (s z))
    (hc : EmbeddedRibbonGraph.IsCarriedBy (cylinderTwist φ n) T.1 T'.1)
    (hU : Projective U) {θ : ℂ} (hθ : (RibbonCategory.twist U).hom = θ • 𝟙 U) (hθ0 : θ ≠ 0) :
    T'.value = θ ^ n * T.value := by
  have hV := isOpen_compl_image_twistWall hφ
  have hl : ∀ j, ∀ x ∈ (φ '' twistWall)ᶜ,
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (cylinderTwist φ j) x :=
    fun j x hx => isLocalDiffeomorphAt_cylinderTwist hφ hinj j hx
  -- the graphs twisted by any number of turns cover the same points, along the same strand
  have himage : ∀ (j : ℤ) (G : SpaceRibbonGraph r),
      EmbeddedRibbonGraph.IsCarriedBy (cylinderTwist φ j) T.1 G.1 → G.1.image = T.1.image :=
    fun j G hG => hG.image_eq.symm.trans (by
      rw [image_congr (cylinderTwist_image hinj haxis j), image_id'])
  have hstrand : ∀ (j : ℤ) (G : SpaceRibbonGraph r),
      EmbeddedRibbonGraph.IsCarriedBy (cylinderTwist φ j) T.1 G.1 →
      ∃ (e₁ : G.1.Strand) (s : ℝ → ℝ), G.1.strandColour e₁ = U ∧ StrictMono s ∧ Continuous s ∧
        (∀ z, s z ∈ G.1.domain e₁) ∧ ∀ z, φ !₂[0, 0, z] = G.1.curve e₁ (s z) := by
    intro j G hG
    obtain ⟨s, hs, hsc, hsd⟩ := hrun
    have hfix : ∀ z, cylinderTwist φ j (T.1.curve e (s z)) = φ !₂[0, 0, z] := fun z => by
      rw [cylinderTwist_image hinj haxis j _ (.inl (mem_iUnion.2 ⟨e, _, (hsd z).1, rfl⟩)),
        (hsd z).2]
    obtain ⟨eL, eE, -, hL, hE, -, -, hl, hed⟩ := hG
    rcases e with i | i
    · obtain ⟨h, F, ⟨hcur, -⟩, -⟩ := hl i
      exact ⟨.inl (eL i), h.toFun ∘ s, (hL i).trans he,
        (strictMono_of_deriv_pos h.deriv_pos).comp hs, h.smooth.continuous.comp hsc,
        fun z => mem_univ _, fun z => (hfix z).symm.trans (hcur _ (hsd z).1)⟩
    · obtain ⟨h, F, ⟨hcur, -⟩⟩ := hed i
      have hm := strictMono_of_deriv_pos h.deriv_pos
      exact ⟨.inr (eE i), h.toFun ∘ s, (hE i).trans he, hm.comp hs,
        h.smooth.continuous.comp hsc,
        fun z => ⟨by simpa [h.map_zero] using hm.monotone (hsd z).1.1,
          by simpa [h.map_one] using hm.monotone (hsd z).1.2⟩,
        fun z => (hfix z).symm.trans (hcur _ (hsd z).1)⟩
  have hTW : ∀ G : SpaceRibbonGraph r, G.1.image = T.1.image →
      ∀ x ∈ G.1.image, x ∉ φ '' twistWall := fun G hG x hx =>
    disjoint_left.1 (disjoint_wall haxis) (hG ▸ hx)
  -- one more twist
  have step : ∀ (o : Bool) (j : ℤ),
      (∀ G : SpaceRibbonGraph r, EmbeddedRibbonGraph.IsCarriedBy (cylinderTwist φ j) T.1 G.1 →
        G.value = θ ^ j * T.value) →
      ∀ G' : SpaceRibbonGraph r,
        EmbeddedRibbonGraph.IsCarriedBy (cylinderTwist φ (j + bif o then 1 else -1)) T.1 G'.1 →
        G'.value = θ ^ (j + bif o then 1 else -1) * T.value := by
    intro o j ih G' hG'
    obtain ⟨G₀, hn, hG₀⟩ :=
      exists_isCarriedBy_cylinderTwist hφ hinj T.1 (disjoint_wall haxis) j
    let G : SpaceRibbonGraph r := ⟨G₀, hn.trans T.2⟩
    have hG : EmbeddedRibbonGraph.IsCarriedBy (cylinderTwist φ j) T.1 G.1 := hG₀
    obtain ⟨e₁, s, hcol, hs, hsc, hsd, hcur⟩ := hstrand j G hG
    have hW := hTW G (himage j G hG)
    have hback : EmbeddedRibbonGraph.IsCarriedBy (cylinderTwist φ (-j)) G.1 T.1 :=
      hG.symm_of_leftInverse hV hW
        (fun y hy => (contMDiffAt_cylinderTwist hφ hinj (-j) hy).contMDiffWithinAt)
        (fun y hy => (bijective_differential (hl (-j) y (hW y hy)) (by simp)).injective)
        fun x hx => ⟨(hl j x (hTW T rfl x hx)).mdifferentiableAt (by simp),
          .of_forall (leftInverse_cylinderTwist hinj j)⟩
    have hone := hback.trans_of_contMDiffOn
      (fun x hx => (hl (-j) x (hW x hx)).mdifferentiableAt (by simp)) hV (hTW T rfl)
      (fun y hy => (contMDiffAt_cylinderTwist hφ hinj _ hy).contMDiffWithinAt)
      (fun y hy => (bijective_differential (hl _ y (hTW T rfl y hy)) (by simp)).injective) hG'
    rw [show cylinderTwist φ (j + bif o then 1 else -1) ∘ cylinderTwist φ (-j) =
        cylinderTwist φ (bif o then 1 else -1) from funext fun x => by
      rw [comp_apply, cylinderTwist_cylinderTwist hinj]
      congr 1
      ring] at hone
    rw [value_cylinderTwist_single hφ hinj o e₁ hcol ho
      (fun x => by rw [himage j G hG]; exact haxis x) hs hsc hsd hcur hone hU hθ, ih G hG,
      zpow_add₀ hθ0]
    cases o <;> simp <;> ring
  revert T'
  induction n using Int.induction_on with
  | zero =>
    intro T' hc
    rw [show cylinderTwist φ 0 = id from funext (cylinderTwist_zero hinj)] at hc
    rw [zpow_zero, one_mul, value_eq_of_isIsotopic (isIsotopic_of_isCarriedBy_id hc)]
  | succ i ih => exact fun {T'} hc => step true i (fun G hG => ih hG) T' hc
  | pred i ih => exact fun {T'} hc => step false (-i) (fun G hG => ih hG) T' hc

end Canon.SpaceRibbonGraph
