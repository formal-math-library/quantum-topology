import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.Angles
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.Squeeze
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.CrossingSwitch
import Canon.Other.Proofs.Lemmas.Skein.IsotopyFamily
import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedSymmetry

/-!
# The diagrams with one crossing in the punctured torus

The crossing of longitude and meridian with either strand on top and its two smoothings, framed
vertically, agree outside the window at the origin and lie in the core of a plumbing. The two
crossings are joined to the stacks of longitude and meridian by families that keep the numbering,
the smoothings are isotopic to the flat lifts of the diagonals.
-/

noncomputable section

open Bundle Function Real Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein

namespace Torus

/-- Coordinates of a link reflected in the middle height. -/
lemma IsAngleLink.reflect {n : ℕ} {V : Fin n → ℝ → ℝ × ℝ} {Z : Fin n → ℝ → ℝ}
    (h : IsAngleLink V Z) : IsAngleLink V fun i t => 1 - Z i t :=
  ⟨h.smooth, fun i => contDiff_const.sub (h.smooth_height i),
    fun i t => ⟨by linarith [(h.height_mem i t).2], by linarith [(h.height_mem i t).1]⟩,
    h.periodic, fun i t => by rw [h.periodic_height],
    fun i j s t hv hz => h.injective i j s t hv (by linarith), h.immersion⟩

lemma mem_coverSet_reflect {n : ℕ} {V : Fin n → ℝ → ℝ × ℝ} {Z : Fin n → ℝ → ℝ} {v : ℝ × ℝ}
    {z : ℝ} : (v, z) ∈ coverSet V (fun i t => 1 - Z i t) ↔ (v, 1 - z) ∈ coverSet V Z := by
  simp only [coverSet, mem_ofPred_eq]
  exact exists₂_congr fun i t => and_congr_right fun _ => sub_eq_iff_eq_add.symm.trans
    ⟨fun h => by linarith, fun h => by linarith⟩

/-- The tangent map of the inclusion of the punctured torus on a flat lift. -/
lemma tangentMap_puncturedInclusion_flatBand (γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured)
    {t : ℝ} {v : ℝ × ℝ} (hv : (γ t : Torus) = angleMap 1 v) :
    tangentMap torusModel torusModel puncturedInclusion (γ.flatBand t) =
      framedPoint 1 v (1 / 2) := by
  simp only [tangentMap, SimpleClosedCurve.flatBand, framedPoint, equivTangentBundleProd]
  refine TotalSpace.ext (Prod.ext hv (Subtype.ext ?_)) (heq_of_eq ?_)
  · show (middleHeight : ℝ) = (toHeight (1 / 2) : ℝ)
    rw [coe_toHeight (by norm_num)]
    norm_num [middleHeight]
  rw [puncturedInclusion, mfderiv_prodMap ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt
    (by simp)) mdifferentiableAt_id, mfderiv_id]
  show (mfderiv ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) (Subtype.val : punctured → Torus)
    (γ t) 0, (1 : ℝ)) = ((0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)), (1 : ℝ))
  exact Prod.ext (map_zero _) rfl

/-- A flat lift pushed into a half of the heights. -/
lemma tangentMap_vmap_flatBand (J : Subinterval)
    (γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured) {t : ℝ} {v : ℝ × ℝ}
    (hv : (γ t : Torus) = angleMap 1 v) :
    tangentMap torusModel torusModel (J.vmap punctured) (γ.flatBand t) =
      puncturedPoint (J.hi - J.lo) v (J.lo + (J.hi - J.lo) * (1 / 2)) := by
  apply injective_tangentMap_puncturedInclusion
  have hd : MDifferentiable torusModel torusModel puncturedInclusion :=
    contMDiff_puncturedInclusion.mdifferentiable (by simp)
  have hJ : MDifferentiable torusModel torusModel (J.vmap punctured) :=
    (Subinterval.contMDiff_vmap _ J).mdifferentiable (by simp)
  have hJ' : MDifferentiable torusModel torusModel (J.vmap Torus) :=
    (Subinterval.contMDiff_vmap _ J).mdifferentiable (by simp)
  have hmem : angleMap 1 v ∈ punctured := hv ▸ (γ t).2
  rw [tangentMap_puncturedPoint _ _ hmem, ← tangentMap_comp_at _ (hd _) (hJ _),
    show puncturedInclusion ∘ J.vmap punctured = J.vmap Torus ∘ puncturedInclusion from rfl,
    tangentMap_comp_at _ (hJ' _) (hd _), tangentMap_puncturedInclusion_flatBand γ hv,
    tangentMap_vmap_framedPoint _ _ _ (by norm_num)]
  congr 1; ring

end Torus

namespace Plumbing

open Torus

/-- The height of the longitude passing under the meridian. -/
def dipHeight (t : ℝ) : ℝ := 1 - crossHeight t

lemma isAngleLink_crossingDiagram :
    IsAngleLink ![fun t => (2 * π * t, 0), fun t => (0, 2 * π * t)]
      ![crossHeight, fun _ => 1 / 2] := by
  convert isAngleLink_crossing (u := 1) (by norm_num) using 2 <;> funext t <;> simp

lemma isAngleLink_loweredDiagram :
    IsAngleLink ![fun t => (2 * π * t, 0), fun t => (0, 2 * π * t)]
      ![dipHeight, fun _ => 1 / 2] := by
  convert isAngleLink_crossingDiagram.reflect using 1
  funext i t
  fin_cases i <;> norm_num [dipHeight]

/-- The longitude above the meridian, framed vertically. -/
def crossingLink : FramedLink torusModel (punctured × openUnitInterval) :=
  puncturedLink (1 / 8) (by norm_num) isAngleLink_crossingDiagram
    fun i t => crossing_mem_punctured t i

/-- The longitude below the meridian, framed vertically. -/
def loweredLink : FramedLink torusModel (punctured × openUnitInterval) :=
  puncturedLink (1 / 8) (by norm_num) isAngleLink_loweredDiagram
    fun i t => crossing_mem_punctured t i

/-- The zigzag round the diagonal of slope one, framed vertically. -/
def smoothingLinkA : FramedLink torusModel (punctured × openUnitInterval) :=
  puncturedLink (1 / 8)
      (by norm_num) (isAngleLink_diagonal (e := 1) (a := 1) (.inl rfl) (by norm_num))
    fun _ => diagonal_mem_punctured (.inl rfl)

/-- The zigzag round the diagonal of slope minus one, framed vertically. -/
def smoothingLinkB : FramedLink torusModel (punctured × openUnitInterval) :=
  puncturedLink (1 / 8) (by norm_num)
    (isAngleLink_diagonal (e := -1) (a := 1) (.inr rfl) (by norm_num))
    fun _ => diagonal_mem_punctured (.inr rfl)

/-- The framed points outside the window that the four diagrams share. -/
def outsideWindow : Set (TangentBundle torusModel (punctured × openUnitInterval)) :=
  tangentMap torusModel torusModel puncturedInclusion ⁻¹'
    ((fun x : (ℝ × ℝ) × ℝ => framedPoint (1 / 8) x.1 x.2) ''
      {x | x ∈ grid ∧ x.2 ∈ Ioo (0 : ℝ) 1 ∧ x ∉ originWindow.boxSet})

lemma agreesWith_puncturedLink {n : ℕ} {V : Fin n → ℝ → ℝ × ℝ} {Z : Fin n → ℝ → ℝ}
    (h : IsAngleLink V Z) (hp : ∀ i t, angleMap 1 (V i t) ∈ punctured)
    {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hin : ∀ p ∈ modelBox,
      (originWindow.angles (p 0) (p 1), Window.height (p 2)) ∈ coverSet V Z ↔ p ∈ S)
    (hout : ∀ v, ∀ z ∈ Ioo (0 : ℝ) 1, (v, z) ∉ originWindow.boxSet →
      ((v, z) ∈ coverSet V Z ↔ (v, z) ∈ grid)) :
    AgreesWith puncturedChart outsideWindow S (puncturedLink (1 / 8) (by norm_num) h hp) := by
  have hK := Window.agreesWith_angleLink h hin hout
  rw [← puncturedInclusion_comp_puncturedChart] at hK
  exact hK.of_map contMDiff_puncturedChart contMDiff_puncturedInclusion puncturedInclusion_injective
    isOrientationPreserving_puncturedInclusion.injective_mfderiv
    (image_support_puncturedLink ..).symm

lemma agreesWith_crossingLink :
    AgreesWith puncturedChart outsideWindow crossingModel crossingLink :=
  agreesWith_puncturedLink _ _ (fun p hp => (coverSet_oneCrossing.1 p hp).1)
    fun v z hz hb => (coverSet_oneCrossing.2 v z hz hb).1

lemma agreesWith_smoothingLinkA :
    AgreesWith puncturedChart outsideWindow smoothingModelA smoothingLinkA :=
  agreesWith_puncturedLink _ _ (fun p hp => (coverSet_oneCrossing.1 p hp).2.1)
    fun v z hz hb => (coverSet_oneCrossing.2 v z hz hb).2.1

lemma agreesWith_smoothingLinkB :
    AgreesWith puncturedChart outsideWindow smoothingModelB smoothingLinkB :=
  agreesWith_puncturedLink _ _ (fun p hp => (coverSet_oneCrossing.1 p hp).2.2)
    fun v z hz hb => (coverSet_oneCrossing.2 v z hz hb).2.2

lemma agreesWith_loweredLink :
    AgreesWith puncturedChart outsideWindow loweredModel loweredLink := by
  have hZ : (![dipHeight, fun _ => 1 / 2] : Fin 2 → ℝ → ℝ) =
      fun i t => 1 - (![crossHeight, fun _ => 1 / 2] : Fin 2 → ℝ → ℝ) i t := by
    funext i t
    fin_cases i <;> norm_num [dipHeight]
  refine agreesWith_puncturedLink _ _ (fun p hp => ?_) fun v z hz hb => ?_
  · rw [hZ, mem_coverSet_reflect, show 1 - Window.height (p 2) = Window.height (-(p 2)) by
      simp [Window.height]; ring]
    have h := (coverSet_oneCrossing.1 (WithLp.toLp 2 ![p 0, p 1, -p 2])
      (fun k => by fin_cases k <;> simpa using hp _)).1
    refine (by simpa using h : _ ↔ _).trans ?_
    simp [crossingModel, loweredModel, neg_eq_iff_eq_neg]
  · rw [hZ, mem_coverSet_reflect]
    refine ((coverSet_oneCrossing.2 v (1 - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
      fun ⟨p, hp, hv, hz'⟩ => hb ⟨WithLp.toLp 2 ![p 0, p 1, -p 2],
        fun k => by fin_cases k <;> simpa using hp _, by simpa using hv, ?_⟩).1).trans ?_
    · simp [Window.height] at hz' ⊢
      linarith
    · simp only [grid, mem_ofPred_eq]
      exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩

/-- The window lies in the core. -/
lemma puncturedChart_mem_core {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ modelBox) :
    puncturedChart p ∈ core (cos (1 / 4)) (1 / 8) := by
  have hπ := two_le_pi
  have hsq := Window.mem_box_squash hp
  refine .inr ⟨?_, ?_⟩
  · show cos (1 / 4) ≤ (((toPunctured (originWindow.planeMap p).1 : punctured) : Torus).1 : ℂ).re ∧
      cos (1 / 4) ≤ (((toPunctured (originWindow.planeMap p).1 : punctured) : Torus).2 : ℂ).re
    rw [coe_toPunctured (planeMap_mem_punctured p)]
    simp only [Window.planeMap, originWindow_angles, hsq]
    have h : ∀ k, |angle (Circle.exp (p k * modelScale))| ≤ 1 / 4 := fun k => by
      have hk : |p k * modelScale| ≤ 1 / 4 := by
        rw [abs_mul, show |modelScale| = 1 / 4 by norm_num [modelScale]]
        linarith [hp k]
      rw [angle_exp (by linarith)]
      exact hk
    simp only [angleMap, Prod.fst_one, Prod.snd_one, one_mul]
    exact ⟨(cos_le_re_iff ⟨by norm_num, by linarith⟩).2 (h 0),
      (cos_le_re_iff ⟨by norm_num, by linarith⟩).2 (h 1)⟩
  · simp only [puncturedChart, Window.planeMap, hsq,
      coe_toHeight (Window.height_mem ((hp 2).trans (by norm_num)))]
    simp only [Window.height, add_sub_cancel_left, abs_div]
    norm_num
    linarith [hp 2]

/-- A crossing strand is at the middle height outside a quarter of an angle round the origin. -/
lemma puncturedPoint_mem_core {z : ℝ} {t : ℝ}
    (hz : z = crossHeight t ∨ z = 1 / 2) :
    (puncturedPoint (1 / 8) (2 * π * t, 0) z).proj ∈ core (cos (1 / 4)) (1 / 8) ∧
      (puncturedPoint (1 / 8) (0, 2 * π * t) (1 / 2)).proj ∈ core (cos (1 / 4)) (1 / 8) := by
  have hmid : toHeight (1 / 2) = middleHeight := Subtype.ext (by
    rw [coe_toHeight (by norm_num)]; norm_num [middleHeight])
  have h0 := coe_toPunctured
    (show angleMap 1 (2 * π * t, (0 : ℝ)) ∈ punctured from crossing_mem_punctured t 0)
  have h1 := coe_toPunctured
    (show angleMap 1 ((0 : ℝ), 2 * π * t) ∈ punctured from crossing_mem_punctured t 1)
  refine ⟨?_, .inl ⟨.inl ?_, hmid⟩⟩
  · show (toPunctured (2 * π * t, 0), toHeight z) ∈ core _ _
    by_cases hb : periodicBump Real.two_pi_pos (2 * π * t) = 0
    · refine .inl ⟨.inr (by simp [h0, angleMap]), ?_⟩
      rw [mem_singleton_iff]
      rcases hz with rfl | rfl
      · simpa [crossHeight, hb] using hmid
      · exact hmid
    · have hzm : z ∈ Ioo (0 : ℝ) 1 ∧ |z - 1 / 2| ≤ 1 / 8 := by
        obtain ⟨a, b⟩ := crossHeight_mem t
        rcases hz with rfl | rfl
        · exact ⟨⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
        · norm_num
      obtain ⟨n, hn⟩ : ∃ n : ℤ, |2 * π * t + n * (2 * π)| < 1 / 8 := by
        by_contra hc
        push Not at hc
        exact hb (periodicBump_eq_zero _ hc)
      refine .inr ⟨⟨?_, ?_⟩, by simpa [coe_toHeight hzm.1] using hzm.2⟩
      · simp only [h0, angleMap, Prod.fst_one, one_mul, Circle.coe_exp,
          Complex.exp_ofReal_mul_I_re]
        rw [← cos_add_int_mul_two_pi (2 * π * t) n, ← cos_abs (2 * π * t + n * (2 * π))]
        exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [two_le_pi])
          (by linarith)
      · simp [h0, angleMap, cos_le_one]
  · show (toPunctured (0, 2 * π * t) : Torus).1 = 1
    rw [h1]
    simp [angleMap]

/-- Every link that agrees with a model in the window and with the axes outside lies in the
core. -/
lemma image_subset_core {S : Set (EuclideanSpace ℝ (Fin 3))}
    {P : FramedLink torusModel (punctured × openUnitInterval)}
    (hP : AgreesWith puncturedChart outsideWindow S P) :
    P.image ⊆ core (cos (1 / 4)) (1 / 8) := by
  rintro _ ⟨q, hq, rfl⟩
  rw [hP.2] at hq
  rcases hq with hq | ⟨p, hp, rfl⟩
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 (show q ∈ crossingLink.support by
      rw [agreesWith_crossingLink.2]; exact .inl hq)
    fin_cases i
    · exact (puncturedPoint_mem_core (.inl rfl)).1
    · exact (puncturedPoint_mem_core (z := 1 / 2) (.inr rfl)).2
  · exact puncturedChart_mem_core hp.2

/-- Coordinates moving linearly in time give a family of links in the punctured torus. -/
lemma isSmoothFamily_puncturedPoint {n : ℕ} {V : Fin n → ℝ → ℝ × ℝ} (C : ℝ → ℝ)
    (Y : Fin n → ℝ × ℝ → ℝ) (hC : ContDiff ℝ ∞ C) (hV : ∀ i, ContDiff ℝ ∞ (V i))
    (hY : ∀ i, ContDiff ℝ ∞ (Y i)) (hC0 : ∀ u ∈ Icc (0 : ℝ) 1, C u ≠ 0)
    (hlink : ∀ u ∈ Icc (0 : ℝ) 1, IsAngleLink V fun i t => Y i (u, t))
    (hp : ∀ i t, angleMap 1 (V i t) ∈ punctured) :
    FramedLink.IsSmoothFamily fun i (p : ℝ × ℝ) =>
      puncturedPoint (C (smoothTransition p.1)) (V i p.2) (Y i (smoothTransition p.1, p.2)) := by
  have ha : ∀ s, smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩
  have ha' : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  refine ⟨fun i => ?_, fun s => isFramedLinkBand_puncturedPoint (hC0 _ (ha s)) (hlink _ (ha s)) hp⟩
  exact contMDiff_puncturedPoint (hC.comp ha').contMDiff ((hV i).comp contDiff_snd).contMDiff
    (fun p => hp i p.2) ((hY i).comp (ha'.prodMk contDiff_snd)).contMDiff
    fun p => (hlink _ (ha p.1)).height_mem i p.2

lemma stack_flatLift_band (γ δ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured) (t : ℝ)
    {v w : ℝ × ℝ} (hv : (γ t : Torus) = angleMap 1 v) (hw : (δ t : Torus) = angleMap 1 w) :
    (γ.flatLift.stack δ.flatLift).band (Fin.castAdd 1 (0 : Fin 1)) t =
        puncturedPoint (1 / 2) v (3 / 4) ∧
      (γ.flatLift.stack δ.flatLift).band (Fin.natAdd 1 (0 : Fin 1)) t =
        puncturedPoint (1 / 2) w (1 / 4) := by
  constructor
  · show Fin.append (fun i t => tangentMap torusModel torusModel raise (γ.flatLift.band i t))
      (fun i t => tangentMap torusModel torusModel lower (δ.flatLift.band i t))
      (Fin.castAdd 1 (0 : Fin 1)) t = _
    refine (congrFun (Fin.append_left (n := 1) (m := 1) _ _ _) t).trans ?_
    show tangentMap torusModel torusModel raise (γ.flatBand t) = _
    rw [raise_eq_vmap, tangentMap_vmap_flatBand upperHalf γ hv]
    norm_num [upperHalf]
  · show Fin.append (fun i t => tangentMap torusModel torusModel raise (γ.flatLift.band i t))
      (fun i t => tangentMap torusModel torusModel lower (δ.flatLift.band i t))
      (Fin.natAdd 1 (0 : Fin 1)) t = _
    refine (congrFun (Fin.append_right (n := 1) (m := 1) _ _ _) t).trans ?_
    show tangentMap torusModel torusModel lower (δ.flatBand t) = _
    rw [lower_eq_vmap, tangentMap_vmap_flatBand lowerHalf δ hw]
    norm_num [lowerHalf]

/-- The stack of longitude on meridian moves to the crossing, keeping the numbering. -/
theorem exists_family_crossingLink :
    ∃ Ψ : Fin 2 → ℝ × ℝ → TangentBundle torusModel (punctured × openUnitInterval),
      FramedLink.IsSmoothFamily Ψ ∧
      (∀ k t, Ψ k (0, t) = (x₁.flatLift.stack x₂.flatLift).band k t) ∧
      ∀ k t, Ψ k (1, t) = crossingLink.band k t := by
  refine ⟨_, isSmoothFamily_puncturedPoint
    (V := ![fun t => (2 * π * t, 0), fun t => (0, 2 * π * t)]) (fun u => (1 - u) / 2 + u / 8)
    ![fun p => (1 - p.1) * (3 / 4) + p.1 * crossHeight p.2, fun p => (1 - p.1) / 4 + p.1 / 2]
    (by fun_prop) isAngleLink_crossingDiagram.smooth (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    (fun u hu => by nlinarith [hu.1, hu.2]) (fun u hu => ?_)
    (fun i t => crossing_mem_punctured t i), fun k t => ?_, fun k t => ?_⟩
  · exact ((contDiff_const.sub contDiff_fst).mul contDiff_const).add
      (contDiff_fst.mul (contDiff_crossHeight.comp contDiff_snd))
  · exact ((contDiff_const.sub contDiff_fst).div_const 4).add (contDiff_fst.div_const 2)
  · convert isAngleLink_crossing hu using 1
    exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  · have h := stack_flatLift_band x₁ x₂ t (coe_x₁ t) (coe_x₂ t)
    fin_cases k
    · refine Eq.trans ?_ h.1.symm
      norm_num [smoothTransition.zero]
    · refine Eq.trans ?_ h.2.symm
      norm_num [smoothTransition.zero]
  · fin_cases k <;> simp [crossingLink, puncturedLink, smoothTransition.one]

/-- The stack of meridian on longitude moves to the lowered crossing, exchanging the numbering. -/
theorem exists_family_loweredLink :
    ∃ Ψ : Fin 2 → ℝ × ℝ → TangentBundle torusModel (punctured × openUnitInterval),
      FramedLink.IsSmoothFamily Ψ ∧
      (∀ k t, Ψ k (0, t) = (x₂.flatLift.stack x₁.flatLift).band (Fin.rev k) t) ∧
      ∀ k t, Ψ k (1, t) = loweredLink.band k t := by
  refine ⟨_, isSmoothFamily_puncturedPoint
    (V := ![fun t => (2 * π * t, 0), fun t => (0, 2 * π * t)]) (fun u => (1 - u) / 2 + u / 8)
    ![fun p => (1 - p.1) / 4 + p.1 * dipHeight p.2, fun p => (1 - p.1) * (3 / 4) + p.1 / 2]
    (by fun_prop) isAngleLink_crossingDiagram.smooth (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    (fun u hu => by nlinarith [hu.1, hu.2]) (fun u hu => ?_)
    (fun i t => crossing_mem_punctured t i), fun k t => ?_, fun k t => ?_⟩
  · exact ((contDiff_const.sub contDiff_fst).div_const 4).add
      (contDiff_fst.mul ((contDiff_const.sub contDiff_crossHeight).comp contDiff_snd))
  · exact ((contDiff_const.sub contDiff_fst).mul contDiff_const).add (contDiff_fst.div_const 2)
  · convert (isAngleLink_crossing hu).reflect using 1
    funext i t
    fin_cases i <;> simp [dipHeight] <;> ring
  · have h := stack_flatLift_band x₂ x₁ t (coe_x₂ t) (coe_x₁ t)
    fin_cases k
    · refine Eq.trans ?_ h.2.symm
      norm_num [smoothTransition.zero]
    · refine Eq.trans ?_ h.1.symm
      norm_num [smoothTransition.zero]
  · fin_cases k <;> simp [loweredLink, puncturedLink, smoothTransition.one]

lemma isIsotopic_smoothingLinkA : x₃.flatLift.IsIsotopic smoothingLinkA :=
  .symm _ _ (isIsotopic_puncturedLink_diagonal 1 1 (.inl rfl) (by simp))

lemma isIsotopic_smoothingLinkB : otherResolution.flatLift.IsIsotopic smoothingLinkB :=
  .symm _ _ (isIsotopic_puncturedLink_diagonal (-1) (-1) (.inr rfl) (by simp))

lemma isIsotopic_crossingLink : (x₁.flatLift.stack x₂.flatLift).IsIsotopic crossingLink := by
  obtain ⟨Ψ, hΨ, h0, h1⟩ := exists_family_crossingLink
  exact .rel _ _ ⟨Equiv.refl _, fun _ => false, Ψ, hΨ.1, hΨ.2, h0, h1⟩

end Plumbing

end Canon.Skein

end
