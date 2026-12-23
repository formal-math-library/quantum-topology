import Canon.Published3.SeifertAlgorithm.Picture
import Canon.Diagram.SeifertSmoothing
import Canon.Lemmas.Diagram.PlaneIsotopyLink
import Canon.Lemmas.Links3.SeifertAlgorithm.Window
import Canon.StandardForms.AlexanderBreadth.Witnesses.Kink

/-!
# Tests of the Seifert states

* The figure-eight diagram of the unknot has two Seifert circles, and never a single one.
* The discs of Seifert's algorithm are bounded by the circles of a Seifert state, one for each
  circle of the code of the diagram.
* A diagram without crossings consists of its Seifert circles.
* Off the windows the circles agree with the smoothed diagrams of the library.
-/

namespace Published3

open scoped Manifold
open Set Diagram
open Diagram.PlaneDiagram (lift square)
open StandardForms.AlexanderBreadth
open Published3.Window

variable {n : ℕ} {P : PlaneDiagram n} {ι : Type*}
  {φ : P.crossings → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {C : ι → Set (EuclideanSpace ℝ (Fin 2))}

/-- Property. Disjoint closed curves that make up the diagram off the windows and the arcs of the
smoothings in them are the Seifert circles. -/
theorem isSeifertState_of_iUnion_eq {w : P.crossings → ℝ → ℝ}
    (hw : ∀ x : P.crossings, IsWindow P x (φ x) (w x))
    (hd : Pairwise fun x y => Disjoint (φ x '' square) (φ y '' square))
    (hγ : ∀ i, ∃ γ : Circle → EuclideanSpace ℝ (Fin 2),
      Continuous γ ∧ Function.Injective γ ∧ range γ = C i)
    (hC : Pairwise fun i j => Disjoint (C i) (C j))
    (hU : ⋃ i, C i = ((⋃ i, range (P i)) \ ⋃ x, φ x '' square) ∪ ⋃ x, smoothingArcs (φ x) (w x)) :
    IsSeifertState P φ C := by
  have hwI : ∀ x, ∀ y ∈ Icc (-1 : ℝ) 1, 0 < w x y ∧ w x y ≤ 1 := by
    intro x y hy
    obtain ⟨-, -, -, -, -, -, wm, w1, hw'⟩ := hw x
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hy with rfl | rfl | h
    · simp [wm]
    · simp [w1]
    · exact ⟨(abs_nonneg y).trans_lt (hw' y h).1, (hw' y h).2⟩
  have harc : ∀ x, smoothingArcs (φ x) (w x) = φ x '' {p ∈ square | |p.1| = w x p.2} := by
    intro x
    refine Subset.antisymm (union_subset ?_ ?_) ?_
    · rintro _ ⟨y, hy, rfl⟩
      have := hwI x y hy
      exact ⟨_, ⟨⟨⟨by linarith, this.2⟩, hy⟩, abs_of_pos this.1⟩, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      have := hwI x y hy
      exact ⟨_, ⟨⟨⟨by linarith, by linarith⟩, hy⟩, by rw [abs_neg, abs_of_pos this.1]⟩, rfl⟩
    · rintro _ ⟨p, ⟨hp, e⟩, rfl⟩
      rcases abs_choice p.1 with h | h
      · exact Or.inl ⟨p.2, hp.2, congrArg (φ x) (Prod.ext (e.symm.trans h) rfl)⟩
      · exact Or.inr ⟨p.2, hp.2, congrArg (φ x) (Prod.ext (by simp [← e, h]) rfl)⟩
  have hsub : ∀ x, smoothingArcs (φ x) (w x) ⊆ φ x '' square := fun x => by
    rw [harc]; exact image_mono (sep_subset _ _)
  have hwc : ∀ x, Continuous fun y : Icc (-1 : ℝ) 1 => (⟨w x y, hwI x y y.2⟩ : Ioc (0 : ℝ) 1) :=
    fun x => (continuousOn_iff_continuous_domRestrict.1 (hw x).2.2.2.2.2.1).subtype_mk _
  let v : ∀ x : P.crossings, C(ℝ, Ioc (0 : ℝ) 1) := fun x =>
    ⟨IccExtend (by norm_num : (-1 : ℝ) ≤ 1) fun y => ⟨w x y, hwI x y y.2⟩, (hwc x).Icc_extend'⟩
  have hv : ∀ x, ∀ y ∈ Icc (-1 : ℝ) 1, (v x y : ℝ) = w x y := fun x y hy =>
    congrArg Subtype.val (IccExtend_of_mem _ _ hy)
  refine ⟨fun x => ⟨_, hw x⟩, hd, hγ, hC, ?_, fun x => ⟨v x, ?_⟩⟩
  · rw [hU, union_sdiff_distrib, Set.sdiff_sdiff, union_self, sdiff_eq_empty.2 (iUnion_mono hsub),
      union_empty]
  · rw [hU, show {p ∈ square | |p.1| = v x p.2} = {p ∈ square | |p.1| = w x p.2} from
      Set.ext fun p => and_congr_right fun hp => by rw [hv x _ hp.2], ← harc]
    refine Subset.antisymm ?_ fun q hq => ⟨Or.inr (mem_iUnion.2 ⟨x, hq⟩), hsub x hq⟩
    rintro q ⟨h | h, hq⟩
    · exact absurd (mem_iUnion.2 ⟨x, hq⟩) h.2
    · obtain ⟨y, hy⟩ := mem_iUnion.1 h
      by_cases hxy : y = x
      · exact hxy ▸ hy
      · exact absurd hq (disjoint_left.1 (hd hxy) (hsub y hy))

/-- Property. The rims of disjoint discs that end in the plane are Seifert circles if they make up
the diagram off the windows and the arcs of the smoothings. -/
theorem isSeifertState_of_discs {w : P.crossings → ℝ → ℝ} {Δ : ι → Metric.closedBall (0 : ℂ) 1 →
      EuclideanSpace ℝ (Fin 3)}
    (hw : ∀ x : P.crossings, IsWindow P x (φ x) (w x))
    (hd : Pairwise fun x y => Disjoint (φ x '' square) (φ y '' square))
    (hΔ : ∀ k, Topology.IsEmbedding (Δ k))
    (hdΔ : Pairwise fun k l => Disjoint (range (Δ k)) (range (Δ l)))
    (hz : ∀ k, ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → Δ k z 2 = 0)
    (hbd : (⋃ k, Δ k '' {z | ‖(z : ℂ)‖ = 1}) = (fun q => lift q 0) ''
      (((⋃ i, range (P i)) \ ⋃ x, φ x '' square) ∪ ⋃ x, smoothingArcs (φ x) (w x))) :
    IsSeifertState P φ (fun k => vertProj '' (Δ k '' {z | ‖(z : ℂ)‖ = 1})) ∧
      ∀ k, Δ k '' {z | ‖(z : ℂ)‖ = 1} =
        (fun q => lift q 0) '' (vertProj '' (Δ k '' {z | ‖(z : ℂ)‖ = 1})) := by
  have hC : ∀ k, (fun q => lift q 0) '' (vertProj '' (Δ k '' {z | ‖(z : ℂ)‖ = 1})) =
      Δ k '' {z | ‖(z : ℂ)‖ = 1} := by
    intro k
    rw [← image_comp]
    refine (image_congr ?_).trans (image_id _)
    rintro _ ⟨z, hz', rfl⟩
    rw [Function.comp_apply, ← hz k z hz', lift_vertProj, id]
  have hinj : Function.Injective fun q : EuclideanSpace ℝ (Fin 2) => lift q 0 := fun q q' h =>
    (lift_inj.1 h).1
  refine ⟨isSeifertState_of_iUnion_eq hw hd (fun k => ?_) (fun k l hkl => ?_) ?_,
    fun k => (hC k).symm⟩
  · have hm : ∀ z : Circle, (z : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := fun z =>
      mem_closedBall_zero_iff.2 z.norm_coe.le
    refine ⟨fun z => vertProj (Δ k ⟨z, hm z⟩), ?_, fun z z' h => ?_, ?_⟩
    · exact contDiff_vertProj.continuous.comp ((hΔ k).continuous.comp (by fun_prop))
    · have h0 : ∀ z : Circle, Δ k ⟨z, hm z⟩ 2 = 0 := fun z => hz k _ z.norm_coe
      have := (hΔ k).injective ((lift_vertProj _).symm.trans ((lift_inj.2 ⟨h, by
        rw [h0, h0]⟩).trans (lift_vertProj _)))
      exact Subtype.ext (congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ)) this)
    · ext q
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨_, ⟨⟨z, hm z⟩, z.norm_coe, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩
  · refine (disjoint_image_iff hinj).1 ?_
    rw [hC, hC]
    exact (hdΔ hkl).mono (image_subset_range _ _) (image_subset_range _ _)
  · rw [← hinj.image_injective.eq_iff, ← hbd, image_iUnion]
    exact iUnion_congr hC

/-- Property. Seifert's algorithm caps the circles of a Seifert state: the discs of a surface in
its position are bounded by the Seifert circles, one for each circle of the code. -/
theorem exists_isSeifertState {D : PD} {o : D.Orientation}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))} (h : IsDiscBandPosition D o P L F) :
    ∃ (φ : P.crossings → ℝ × ℝ → EuclideanSpace ℝ (Fin 2))
      (C : D.Circle (D.seifertResolution o) → Set (EuclideanSpace ℝ (Fin 2))),
      IsSeifertState P φ C ∧ ∀ k, (fun q => lift q 0) '' C k ⊆ F := by
  obtain ⟨ε, φ, w, Δ, β, -, hw, hd, -, hΔ, hdΔ, hz, hbd, -, rfl⟩ := h
  obtain ⟨h1, h2⟩ := isSeifertState_of_discs hw hd hΔ hdΔ (fun k z => (hz k z).2.2) hbd
  exact ⟨φ, _, h1, fun k => (h2 k).superset.trans fun p hp =>
    Or.inl (mem_iUnion.2 ⟨k, image_subset_range _ _ hp⟩)⟩

/-- Property. The circles of a diagram without crossings are its curves: a picture is a list of the
closed curves that make up the diagram. -/
theorem isSeifertState_iff_of_crossings_eq_empty {m : ℕ}
    {C : Fin m → Set (EuclideanSpace ℝ (Fin 2))} (hP : P.crossings = ∅) :
    IsSeifertState P φ C ↔ (∀ i, ∃ γ : Circle → EuclideanSpace ℝ (Fin 2),
      Continuous γ ∧ Function.Injective γ ∧ range γ = C i) ∧
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧ ⋃ i, C i = ⋃ i, range (P i) := by
  have : IsEmpty P.crossings := isEmpty_coe_sort.2 hP
  constructor
  · intro h
    exact ⟨h.2.2.1, h.2.2.2.1, by simpa using h.2.2.2.2.1⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨isEmptyElim, fun x => isEmptyElim x, h1, h2, by simpa using h3, isEmptyElim⟩

/-- Property. Off the windows the circles are the curves of every smoothed diagram in the sense of
`Diagram.PlaneDiagram.IsSeifertSmoothing`, off its discs. -/
theorem mem_iff_of_isSeifertSmoothing (h : IsSeifertState P φ C) {m : ℕ}
    {r : EuclideanSpace ℝ (Fin 2) → ℝ} {S : PlaneDiagram m} (hS : P.IsSeifertSmoothing r S)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : ∀ x, q ∉ φ x '' square)
    (hq' : ∀ x ∈ P.crossings, q ∉ Metric.ball x (r x)) : (∃ i, q ∈ C i) ↔ ∃ j t, S j t = q := by
  have h1 : (∃ i, q ∈ C i) ↔ ∃ i, q ∈ range (P i) := by
    have := Set.ext_iff.1 h.2.2.2.2.1 q
    simpa [hq] using this
  obtain ⟨-, -, -, -, -, h2, h3⟩ := hS
  rw [h1]
  constructor
  · rintro ⟨i, t, rfl⟩
    exact h3 i t hq'
  · rintro ⟨j, t, rfl⟩
    obtain ⟨i, u, -, -, e, -⟩ := h2 j t hq'
    exact ⟨i, u, e⟩

/-- Property. Different indices belong to different Seifert circles. -/
theorem injective_of_isSeifertState {m : ℕ} {C : Fin m → Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsSeifertState P φ C) : Function.Injective C := by
  intro i j e
  by_contra hne
  obtain ⟨γ, -, -, hγ⟩ := h.2.2.1 i
  exact disjoint_left.1 (h.2.2.2.1 hne) (hγ ▸ mem_range_self 1) (e ▸ hγ ▸ mem_range_self 1)

/-- Example. The figure-eight diagram of the unknot has two Seifert circles, the two lobes cut off
by the vertical sides of the window about the crossing. -/
theorem isSeifertState_kink :
    IsSeifertState Example.kinkPlane (fun _ => SeifertKink.window) fun j : Fin 2 =>
      {q ∈ (range (Example.kinkPlane 0) \ SeifertKink.window '' square) ∪
        smoothingArcs SeifertKink.window 1 | 0 < (-1) ^ (j : ℕ) * q 0} := by
  set U := (range (Example.kinkPlane 0) \ SeifertKink.window '' square) ∪
    smoothingArcs SeifertKink.window 1
  have hU : (⋃ j, SeifertKink.dome j '' {z | ‖(z : ℂ)‖ = 1}) = (fun q => lift q 0) '' U := by
    rw [SeifertKink.dome_boundary_eq, show (⋃ i, range (Example.kinkPlane i)) =
      range (Example.kinkPlane 0) from iSup_unique _]
    rfl
  have hs : ∀ j : Fin 2, (-1 : ℝ) ^ (j : ℕ) = StateKink.sign j := fun j => by
    fin_cases j <;> simp [StateKink.sign]
  have hmem : ∀ {q}, q ∈ U ↔ ∃ j, ∃ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 ∧
      SeifertKink.dome j z = lift q 0 := by
    intro q
    have hinj : Function.Injective fun q => lift q 0 := fun q q' h => (lift_inj.1 h).1
    rw [← hinj.mem_set_image, ← hU]
    simp only [mem_iUnion, mem_image, mem_ofPred_eq]
  have hpos : ∀ z, 0 < StateKink.dist' z := fun z =>
    StateKink.c_pos.trans_le (StateKink.c_le_dist' z)
  have h0 : ∀ {j z q}, SeifertKink.dome j z = lift q 0 →
      q 0 = StateKink.sign j * StateKink.dist' z :=
    fun h => (congrFun (congrArg WithLp.ofLp h) 0).symm
  have hne : Nonempty Example.kinkPlane.crossings := ⟨⟨0, by rw [Example.kinkPlane_crossings]; rfl⟩⟩
  refine isSeifertState_of_iUnion_eq (w := fun _ => 1) (fun x => ?_)
    (fun x y h => absurd (Subtype.ext ((SeifertKink.eq_zero_of_mem_crossings x).trans
      (SeifertKink.eq_zero_of_mem_crossings y).symm)) h) (fun j => ?_) (fun j k hjk => ?_) ?_
  · rw [SeifertKink.eq_zero_of_mem_crossings x]
    exact ⟨SeifertKink.continuous_window.continuousOn, SeifertKink.window_injOn,
      SeifertKink.window_zero, SeifertKink.range_inter_window,
      ⟨0, 0, fun y => y / 4, fun y => y / 4 + Real.pi, fun a _ b _ h => by linarith,
        fun a _ b _ h => by linarith, (by fun_prop), (by fun_prop),
        fun y _ => SeifertKink.kinkPlane_diagonals y⟩,
      continuousOn_const, rfl, rfl, fun y hy => ⟨abs_lt.2 hy, le_rfl⟩⟩
  · have hm : ∀ z : Circle, (z : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := fun z =>
      mem_closedBall_zero_iff.2 z.norm_coe.le
    have h2 : ∀ z : Circle, SeifertKink.dome j ⟨z, hm z⟩ =
        lift (vertProj (SeifertKink.dome j ⟨z, hm z⟩)) 0 := fun z => by
      conv_lhs => rw [← lift_vertProj (SeifertKink.dome j _)]
      rw [(SeifertKink.dome_height j _).2.2 z.norm_coe]
    refine ⟨fun z => vertProj (SeifertKink.dome j ⟨z, hm z⟩), ?_, fun z z' h => ?_, ?_⟩
    · exact contDiff_vertProj.continuous.comp
        ((SeifertKink.isEmbedding_dome j).continuous.comp (by fun_prop))
    · have := (SeifertKink.isEmbedding_dome j).injective
        ((h2 z).trans ((congrArg (fun q => lift q 0) h).trans (h2 z').symm))
      exact Subtype.ext (congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ)) this)
    · ext q
      constructor
      · rintro ⟨z, rfl⟩
        refine ⟨hmem.2 ⟨j, _, z.norm_coe, h2 z⟩, ?_⟩
        rw [h0 (h2 z), hs, ← mul_assoc, StateKink.sign_sq, one_mul]
        exact hpos _
      · rintro ⟨hq, hq'⟩
        obtain ⟨k, z, hz, e⟩ := hmem.1 hq
        rw [h0 e, hs, ← mul_assoc] at hq'
        obtain rfl : k = j := by
          by_contra hne
          have : StateKink.sign j * StateKink.sign k = -1 := by
            fin_cases j <;> fin_cases k <;> simp_all [StateKink.sign]
          rw [this] at hq'
          linarith [hpos z]
        exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, (congrArg vertProj e).trans (vertProj_lift q 0)⟩
  · refine disjoint_left.2 fun q hq hq' => ?_
    have h1 := hq.2
    have h2 := hq'.2
    fin_cases j <;> fin_cases k <;> simp_all <;> linarith
  · rw [show (⋃ i, range (Example.kinkPlane i)) = range (Example.kinkPlane 0) from iSup_unique _,
      iUnion_const, iUnion_const]
    ext q
    simp only [mem_iUnion]
    refine ⟨fun ⟨j, h⟩ => h.1, fun h => ?_⟩
    obtain ⟨k, z, hz, e⟩ := hmem.1 h
    exact ⟨k, h, by rw [h0 e, hs, ← mul_assoc, StateKink.sign_sq, one_mul]; exact hpos _⟩

/-- Non-example. Smoothing the crossing of the figure-eight diagram along the directions never
leaves a single circle. -/
theorem not_isSeifertState_kink_unit {K : Set (EuclideanSpace ℝ (Fin 2))} :
    ¬ IsSeifertState Example.kinkPlane (fun _ => SeifertKink.window) fun _ : Unit => K := by
  intro h
  have x : Example.kinkPlane.crossings := ⟨0, by rw [Example.kinkPlane_crossings]; rfl⟩
  have : Nonempty Example.kinkPlane.crossings := ⟨x⟩
  obtain ⟨-, -, hγ, -, hd, h⟩ := h
  obtain ⟨w, hK⟩ := h x
  rw [iUnion_const] at hK hd
  rw [iUnion_const] at hd
  obtain ⟨γ, hγ, -, hr : range γ = K⟩ := hγ ()
  have hc : IsPreconnected ((fun q : EuclideanSpace ℝ (Fin 2) => q 0) '' K) := by
    rw [← hr]
    exact (isPreconnected_range hγ).image _ (((continuous_apply (0 : Fin 2)).comp
      (PiLp.continuous_ofLp 2 _)).continuousOn)
  have hpi := Real.pi_gt_three
  have hm : ∀ s : ℝ, |s| = w 0 → SeifertKink.window (s, 0) ∈ K := fun s hs =>
    (hK.superset ⟨_, ⟨⟨abs_le.1 (hs.trans_le (w 0).2.2), by norm_num⟩, hs⟩, rfl⟩).1
  have hw0 := (w 0).2.1
  have hw1 := (w 0).2.2
  have hpos : 0 < Real.sin (w 0 / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  obtain ⟨q, hq, hq0⟩ := hc.Icc_subset ⟨_, hm (-w 0) (by rw [abs_neg, abs_of_pos hw0]), rfl⟩
    ⟨_, hm (w 0) (abs_of_pos hw0), rfl⟩ (show (0 : ℝ) ∈ _ from ⟨by
      simpa [SeifertKink.window, neg_div] using hpos.le, by
      simpa [SeifertKink.window] using hpos.le⟩)
  simp only at hq0
  by_cases hqw : q ∈ SeifertKink.window '' square
  · obtain ⟨p, ⟨hp, e⟩, rfl⟩ := hK.subset ⟨hq, hqw⟩
    have h0 : Real.sin (p.1 / 4) = 0 := hq0
    have h1 : p.1 / 4 = 0 := Real.injOn_sin ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
      ⟨by linarith, by linarith⟩ (h0.trans Real.sin_zero.symm)
    rw [show p.1 = 0 by linarith, abs_zero] at e
    exact (w p.2).2.1.ne e
  · obtain ⟨hq1, -⟩ := hd.subset ⟨hq, hqw⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq1
    have h0 : Real.sin t = 0 := hq0
    refine hqw ⟨(0, 0), ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [SeifertKink.window_zero, Example.kinkPlane_apply]
    ext i
    fin_cases i <;> simp [kinkCurve, h0]

end Published3
