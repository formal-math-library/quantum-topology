import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.AxisMove
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.ClusterPaths
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Placement

/-!
# Clusters of events: standard positions and slides

A cluster with standard legs is moved to a standard one by making it small and moving the other
points and the centre onto the axis. Passing vertices and coupons have standard legs up to a path
of clusters. When a path of clusters between standard ones slides through the padded word, any two
words of one cluster are isotopic.

## Main results

* `Canon.Skein.RibbonLevel.Cluster.IsValid.joinedIn_isStandard`: standard legs suffice.
* `Canon.Skein.RibbonLevel.Cluster.wordIsotopic_slide_pass`: paths slide through a passing vertex.
* `Canon.Skein.RibbonLevel.Cluster.wordIsotopic_slide_coupon`: paths slide through a coupon.
* `Canon.Skein.RibbonLevel.Cluster.IsWord.wordIsotopic_of_slide`: uniqueness of the words.
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v w w'

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {ι : Type w}

section Levels

/-- The framing of a drawing is off the cut. -/
theorem frameArg_drawnFrame_ne_pi (a : TangleEnd κ) : frameArg a (drawnFrame a) ≠ Real.pi := by
  refine frameArg_ne_pi ?_
  cases h : a.2 <;> simp [drawnFrame, h]

namespace Event.IsShaped

variable {g : Event κ Coupon} {b : Level (Fin g.src.length)} {c : Level (Fin g.tgt.length)}

/-- Offsets scaled by a positive factor keep the shape. -/
theorem smul {r : ℝ} (hr : 0 < r) (h : g.IsShaped b c) :
    g.IsShaped (fun j => (r • (b j).1, (b j).2)) (fun j => (r • (c j).1, (c j).2)) := by
  have turn : ∀ {p q : (ℝ × ℝ) × (ℝ × ℝ)}, IsTurn p q →
      IsTurn (r • p.1, p.2) (r • q.1, q.2) := fun {p q} ⟨hne, hd, h'⟩ => by
    have e : ∀ v, planeDet (r • q.1 - r • p.1) v = r * planeDet (q.1 - p.1) v := fun v => by
      simp [planeDet]
      ring
    exact ⟨(smul_right_injective _ hr.ne').ne hne, by simp only [e, hd],
      h'.imp_left fun hn => by simpa [e, hr.ne'] using hn⟩
  cases g with
  | pass a => exact h
  | minimum a => exact turn h
  | maximum a => exact turn h
  | coupon x => exact ⟨h.1.const_mul hr, h.2.1.const_mul hr, h.2.2⟩

end Event.IsShaped

variable {ι' : Type w'} {o : Level ι} {c : ℝ × ℝ} {b : Level ι'}

/-- Points and legs nearer to a centre than all the points form a level. -/
theorem IsLevel.sumElim (ho : IsLevel o) (hb : IsLevel b)
    (hn : ∀ i j, ‖(b j).1‖ < ‖(o i).1 - c‖) :
    IsLevel (Sum.elim o fun j => (c + (b j).1, (b j).2)) := by
  refine ⟨?_, ?_⟩
  · rintro (i | i) (j | j) hij <;> simp only [Sum.elim_inl, Sum.elim_inr] at hij
    · exact congrArg Sum.inl (ho.1 hij)
    · exact absurd (hn i j) (by simp [hij])
    · exact absurd (hn j i) (by simp [← hij])
    · exact congrArg Sum.inr (hb.1 (add_left_cancel hij))
  · rintro (i | j)
    exacts [ho.2 i, hb.2 j]

end Levels

namespace Cluster

variable {g : Event κ Coupon} {C S : Cluster g ι} {e : ι → TangleEnd κ}

variable [Fintype ι]

/-- A valid cluster with standard legs moves to a standard one: first it shrinks, then the other
points and the centre move onto the axis. -/
theorem IsValid.joinedIn_isStandard (h : C.IsValid)
    (hb : ∀ j, (C.below j).1.2 = 0 ∧ (C.below j).2 = drawnFrame (g.src.get j))
    (hc : ∀ j, (C.above j).1.2 = 0 ∧ (C.above j).2 = drawnFrame (g.tgt.get j))
    (hbm : StrictMono fun j => (C.below j).1.1) (hcm : StrictMono fun j => (C.above j).1.1) :
    ∃ S : Cluster g ι, JoinedIn {D : Cluster g ι | D.IsValid} C S ∧ S.IsStandard e := by
  have hq : IsLevel (Sum.elim C.others fun _ : Unit => (C.centre, ((1, 0) : ℝ × ℝ))) := by
    refine ⟨?_, ?_⟩
    · rintro (i | i) (j | j) hij <;> simp only [Sum.elim_inl, Sum.elim_inr] at hij
      exacts [congrArg Sum.inl (h.isLevel_others.1 hij), absurd hij (h.ne_centre i),
        absurd hij.symm (h.ne_centre j), rfl]
    · rintro (i | i)
      exacts [h.isLevel_others.2 i, by simp]
  obtain ⟨γ, hγc, hγ0, hγl, hγ1⟩ := hq.exists_path_axis
    (f := Sum.elim (fun i => drawnFrame (e i)) fun _ => (1, 0)) <| by
      rintro (i | i)
      exacts [drawnFrame_ne_zero _, by simp]
  set o : ℝ → Level ι := fun s i => γ s (.inl i) with ho
  set c : ℝ → ℝ × ℝ := fun s => (γ s (.inr ())).1 with hcdef
  have hne : ∀ s i, (o s i).1 ≠ c s := fun s i hic =>
    Sum.inl_ne_inr ((hγl s).1 hic)
  have hmin : ∀ i, ∃ m : ℝ, 0 < m ∧ ∀ s ∈ Icc (0 : ℝ) 1, m ≤ ‖(o s i).1 - c s‖ := fun i =>
    isCompact_Icc.exists_forall_le' (by simp only [ho, hcdef]; fun_prop)
      fun s _ => norm_pos_iff.2 (sub_ne_zero.2 (hne s i))
  choose m hm hms using hmin
  have small : ∀ {x : ℝ × ℝ} {i}, ∀ᶠ r in 𝓝[>] (0 : ℝ), 4 * r * ‖x‖ < m i := fun {x i} =>
    (((by fun_prop : Continuous fun r : ℝ => 4 * r * ‖x‖).tendsto' 0 0
      (by simp)).eventually_lt_const (hm i)).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, hr, hr1, hrb, hrc⟩ := (Filter.Eventually.and
    (self_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioi (0 : ℝ))
    ((eventually_le_nhds (zero_lt_one (α := ℝ))).filter_mono nhdsWithin_le_nhds |>.and
      ((Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
          small (x := (C.below j).1) (i := i)).and
        (Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
          small (x := (C.above j).1) (i := i))))).exists
  replace hr : 0 < r := hr
  let scale : ℝ → Cluster g ι → Cluster g ι := fun t D =>
    (D.others, D.centre, fun j => (t • (D.below j).1, (D.below j).2),
      fun j => (t • (D.above j).1, (D.above j).2))
  have hscale : ∀ {D : Cluster g ι}, D.IsValid → ∀ {t : ℝ}, 0 < t → t ≤ 1 → (scale t D).IsValid :=
    fun {D} hD {t} ht ht1 => ⟨hD.isLevel_others, hD.ne_centre,
      fun i j => (mul_le_mul_of_nonneg_left ((norm_smul_le _ _).trans (mul_le_of_le_one_left
        (norm_nonneg _) (by rwa [Real.norm_eq_abs, abs_of_pos ht]))) zero_le_four).trans_lt
          (hD.near_below i j),
      fun i j => (mul_le_mul_of_nonneg_left ((norm_smul_le _ _).trans (mul_le_of_le_one_left
        (norm_nonneg _) (by rwa [Real.norm_eq_abs, abs_of_pos ht]))) zero_le_four).trans_lt
          (hD.near_above i j),
      hD.shaped.smul ht⟩
  let moved : ℝ → Cluster g ι := fun s =>
    (o s, c s, fun j => (r • (C.below j).1, (C.below j).2),
      fun j => (r • (C.above j).1, (C.above j).2))
  have hmoved : ∀ s ∈ Icc (0 : ℝ) 1, (moved s).IsValid := fun s hs =>
    ⟨⟨fun i j hij => Sum.inl_injective ((hγl s).1 hij), fun i => (hγl s).2 _⟩, hne s,
      fun i j => by
        show 4 * ‖r • (C.below j).1‖ < ‖(o s i).1 - c s‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, ← mul_assoc]
        exact (hrb i j).trans_le (hms i s hs),
      fun i j => by
        show 4 * ‖r • (C.above j).1‖ < ‖(o s i).1 - c s‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, ← mul_assoc]
        exact (hrc i j).trans_le (hms i s hs),
      h.shaped.smul hr⟩
  have j₁ : JoinedIn {D : Cluster g ι | D.IsValid} C (scale r C) := by
    refine JoinedIn.ofLine (f := fun s => scale (1 - s + s * r) C) ?_ (by simp [scale]; rfl)
      (by simp [scale]) ?_
    · simp only [scale]
      fun_prop
    · rintro _ ⟨s, hs, rfl⟩
      exact hscale h (by nlinarith [hs.1, hs.2]) (by nlinarith [hs.1, hs.2])
  have h0 : moved 0 = scale r C := by simp [moved, scale, ho, hcdef, hγ0]
  have j₂ : JoinedIn {D : Cluster g ι | D.IsValid} (scale r C) (moved 1) := by
    refine JoinedIn.ofLine (f := moved) ?_ h0 rfl ?_
    · simp only [moved, ho, hcdef]
      fun_prop
    · rintro _ ⟨s, hs, rfl⟩
      exact hmoved s hs
  refine ⟨moved 1, j₁.trans j₂,
    { toIsValid := hmoved 1 (right_mem_Icc.2 zero_le_one)
      others_axis := fun i => hγ1 (.inl i)
      centre_axis := (hγ1 (.inr ())).1
      below_axis := fun j => ⟨?_, (hb j).2⟩
      above_axis := fun j => ⟨?_, (hc j).2⟩
      strictMono_below := hbm.const_mul hr
      strictMono_above := hcm.const_mul hr }⟩
  · show (r • (C.below j).1).2 = 0
    simp [(hb j).1]
  · show (r • (C.above j).1).2 = 0
    simp [(hc j).1]

/-- A path to a standard cluster gives a word. -/
theorem exists_isWord_of_joinedIn (hj : JoinedIn {D : Cluster g ι | D.IsValid} C S)
    (hS : S.IsStandard e) : ∃ w, C.IsWord e w := by
  obtain ⟨γ, hγ⟩ := hj
  exact ⟨_, γ.extend, γ.continuous_extend.continuousOn, fun s _ => hγ _, γ.extend_zero,
    γ.extend_one.symm ▸ hS, rfl⟩

section Pass

variable {a : TangleEnd κ} {C : Cluster (Event.pass (Coupon := Coupon) a) ι}

omit [Fintype ι] in
/-- A passing vertex is shrunk to its point and its framings are turned to those of a drawing. -/
theorem IsValid.exists_joinedIn_legs_pass (h : C.IsValid) :
    ∃ D : Cluster (Event.pass (Coupon := Coupon) a) ι,
      JoinedIn {D : Cluster (Event.pass (Coupon := Coupon) a) ι | D.IsValid} C D ∧ D.IsValid ∧
        (∀ j, (D.below j).1.2 = 0 ∧ (D.below j).2 = drawnFrame a) ∧
          ∀ j, (D.above j).1.2 = 0 ∧ (D.above j).2 = drawnFrame a := by
  set fb : ℝ × ℝ := (C.below ⟨0, Nat.one_pos⟩).2 with hfb
  set fc : ℝ × ℝ := (C.above ⟨0, Nat.one_pos⟩).2 with hfc
  have hs : (0 : ℝ × ℝ) ∉ segment ℝ fb fc := h.shaped
  obtain ⟨f, hf, hf0, hf1, hfne⟩ := exists_path_ne_zero
    (u := fc) (fun h0 => hs (h0 ▸ right_mem_segment ℝ _ _)) (drawnFrame_ne_zero a)
  let shrink : ℝ → Cluster (Event.pass (Coupon := Coupon) a) ι := fun s =>
    (C.others, C.centre, fun j => ((1 - s) • (C.below j).1, (1 - s) • fb + s • fc),
      fun j => ((1 - s) • (C.above j).1, fc))
  let turn : ℝ → Cluster (Event.pass (Coupon := Coupon) a) ι := fun s =>
    (C.others, C.centre, fun _ => (0, f s), fun _ => (0, f s))
  have hturn : ∀ s, (turn s).IsValid := fun s => by
    have hpos : ∀ i, 4 * ‖(0 : ℝ × ℝ)‖ < ‖(C.others i).1 - C.centre‖ := fun i => by
      simpa [sub_eq_zero] using h.ne_centre i
    refine ⟨h.isLevel_others, h.ne_centre, fun i _ => hpos i, fun i _ => hpos i, ?_⟩
    show (0 : ℝ × ℝ) ∉ segment ℝ (f s) (f s)
    simpa [segment_same] using (hfne s).symm
  have hshrink : ∀ s ∈ Icc (0 : ℝ) 1, (shrink s).IsValid := fun s hs01 => by
    have hle : ∀ x : ℝ × ℝ, 4 * ‖(1 - s) • x‖ ≤ 4 * ‖x‖ := fun x =>
      mul_le_mul_of_nonneg_left ((norm_smul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
        (by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hs01.1, hs01.2])))
        zero_le_four
    refine ⟨h.isLevel_others, h.ne_centre, fun i j => (hle _).trans_lt (h.near_below i j),
      fun i j => (hle _).trans_lt (h.near_above i j), ?_⟩
    show (0 : ℝ × ℝ) ∉ segment ℝ ((1 - s) • fb + s • fc) fc
    exact fun h0 => hs ((convex_segment fb fc).segment_subset
      ⟨1 - s, s, by linarith [hs01.2], hs01.1, by ring, rfl⟩ (right_mem_segment ℝ _ _) h0)
  refine ⟨turn 1, .trans (y := turn 0) ?_ (JoinedIn.ofLine (f := turn) ?_ rfl rfl ?_), hturn 1,
    fun _ => ⟨rfl, hf1⟩, fun _ => ⟨rfl, hf1⟩⟩
  · refine JoinedIn.ofLine (f := shrink) ?_ ?_ ?_ ?_
    · simp only [shrink]
      fun_prop
    · refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)) <;> funext j <;>
        obtain rfl : j = ⟨0, Nat.one_pos⟩ := Subsingleton.elim (α := Fin 1) _ _ <;>
        simp [shrink, hfb, hfc] <;> rfl
    · simp [shrink, turn, hf0]
    · rintro _ ⟨s, hs01, rfl⟩
      exact hshrink s hs01
  · simp only [turn]
    fun_prop
  · rintro _ ⟨s, -, rfl⟩
    exact hturn s

/-- A passing vertex has a word. -/
theorem IsValid.exists_isWord_pass (h : C.IsValid) : ∃ w, C.IsWord e w := by
  obtain ⟨D, hCD, hD, hb, hc⟩ := h.exists_joinedIn_legs_pass
  have get : ∀ j, [a].get j = a := fun j => by simp
  obtain ⟨S, hDS, hS⟩ := hD.joinedIn_isStandard (e := e)
    (fun j => ⟨(hb j).1, (hb j).2.trans (congrArg drawnFrame (get j).symm)⟩)
    (fun j => ⟨(hc j).1, (hc j).2.trans (congrArg drawnFrame (get j).symm)⟩)
    (fun i j hij => absurd
      (Subsingleton.elim (α := Fin 1) i j) hij.ne)
    (fun i j hij => absurd
      (Subsingleton.elim (α := Fin 1) i j) hij.ne)
  exact exists_isWord_of_joinedIn (hCD.trans hDS) hS

/-- The level of a passing vertex with its leg between the one below and the one above. -/
private def passLevel (C : Cluster (Event.pass (Coupon := Coupon) a) ι) (u : ℝ) :
    Level (ι ⊕ Fin (Event.pass (Coupon := Coupon) a).src.length) :=
  Sum.elim C.others fun j => (C.centre + ((1 - u) • (C.below j).1 + u • (C.above j).1),
    (1 - u) • (C.below j).2 + u • (C.above j).2)

omit [Fintype ι] in
private theorem continuous_passLevel :
    Continuous fun x : Cluster (Event.pass (Coupon := Coupon) a) ι × ℝ => passLevel x.1 x.2 :=
  continuous_pi fun i => by
    rcases i with i | i <;> simp only [passLevel, others, centre, below, above, Sum.elim_inl,
      Sum.elim_inr] <;> fun_prop

omit [Fintype ι] in
private theorem passLevel_zero : passLevel C 0 = C.belowLevel := by
  simp [passLevel, belowLevel]

omit [Fintype ι] in
private theorem passLevel_one : passLevel C 1 = C.aboveLevel := by
  simp [passLevel, aboveLevel]
  rfl

omit [Fintype ι] in
private theorem IsValid.norm_passLeg_lt (h : C.IsValid) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (i : ι)
    (j : Fin (Event.pass (Coupon := Coupon) a).src.length) :
    ‖(1 - u) • (C.below j).1 + u • (C.above j).1‖ < ‖(C.others i).1 - C.centre‖ / 4 :=
  mem_ball_zero_iff.1 <| convex_ball (0 : ℝ × ℝ) _
    (mem_ball_zero_iff.2 (by linarith [h.near_below i j]))
    (mem_ball_zero_iff.2 (by linarith [h.near_above i j])) (by linarith [hu.2]) hu.1 (by ring)

omit [Fintype ι] in
private theorem IsValid.isLevel_passLevel (h : C.IsValid) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsLevel (passLevel C u) := by
  refine IsLevel.sumElim (c := C.centre)
    (b := fun j => ((1 - u) • (C.below j).1 + u • (C.above j).1,
    (1 - u) • (C.below j).2 + u • (C.above j).2)) h.isLevel_others
    ⟨fun i j _ => Subsingleton.elim (α := Fin 1) i j, fun j hz => ?_⟩ fun i j => ?_
  · obtain rfl : j = ⟨0, Nat.one_pos⟩ := Subsingleton.elim (α := Fin 1) _ _
    exact h.shaped ⟨1 - u, u, by linarith [hu.2], hu.1, by ring, hz⟩
  · linarith [h.norm_passLeg_lt hu i j, norm_nonneg ((C.others i).1 - C.centre)]

omit [Fintype ι] in
private theorem IsStandard.passLevel_snd (hS : C.IsStandard e) (u : ℝ) (x) :
    (passLevel C u x).2 = drawnFrame (belowEnd e (Event.pass a) x) := by
  rcases x with i | j
  · exact (hS.others_axis i).2
  · show (1 - u) • (C.below j).2 + u • (C.above j).2 = drawnFrame _
    have hc : (C.above j).2 = drawnFrame ([a].get j) := (hS.above_axis j).2
    have hb : (C.below j).2 = drawnFrame ([a].get j) := (hS.below_axis j).2
    erw [hc]
    rw [hb, ← add_smul, sub_add_cancel, one_smul]
    rfl

/-- At a standard passing vertex the leg may slide along the axis. -/
private theorem IsStandard.wordIsotopic_pass_side (hS : C.IsStandard e) :
    WordIsotopic (Coupon := Coupon) (levelEnds (belowEnd e _) (passLevel C 0))
      (levelEnds (belowEnd e _) (passLevel C 1))
      (levelWord (belowEnd e _) (passLevel C) 0 1) [] := by
  have hc : Continuous (passLevel C) := continuous_passLevel.comp (Continuous.prodMk_right C)
  refine (isLevelWord_levelWord zero_le_one hc.continuousOn fun u hu =>
    hS.isLevel_passLevel hu).wordIsotopic_nil hc.continuousOn
      (fun u hu => listing_congr fun x y => ?_) fun x u _ => by
        rw [hS.passLevel_snd]
        exact frameArg_drawnFrame_ne_pi _
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have key : ∀ v ∈ Icc (0 : ℝ) 1, ∀ i j, leftOf (passLevel C v) (.inl i) (.inr j) =
        decide ((C.others i).1.1 < C.centre.1) ∧
      leftOf (passLevel C v) (.inr j) (.inl i) = decide (C.centre.1 < (C.others i).1.1) := by
    intro v hv i j
    have h1 : |((1 - v) • (C.below j).1 + v • (C.above j).1).1| <
        |(C.others i).1.1 - C.centre.1| := by
      have h := hS.norm_passLeg_lt hv i j
      rw [Prod.norm_def ((C.others i).1 - C.centre), Prod.snd_sub, (hS.others_axis i).1,
        hS.centre_axis, sub_self, norm_zero, max_eq_left (norm_nonneg _), Prod.fst_sub,
        Real.norm_eq_abs] at h
      have h' := norm_fst_le ((1 - v) • (C.below j).1 + v • (C.above j).1)
      rw [Real.norm_eq_abs] at h'
      linarith [abs_nonneg ((C.others i).1.1 - C.centre.1)]
    rw [abs_lt, Prod.fst_add] at h1
    constructor <;> refine decide_eq_decide.2 ?_ <;> show (_ ∨ _) ↔ _ <;>
      simp only [passLevel, Sum.elim_inl, Sum.elim_inr, Prod.fst_add] <;>
      rcases abs_cases ((C.others i).1.1 - C.centre.1) with ⟨ea, sa⟩ | ⟨ea, sa⟩ <;>
      rw [ea] at h1 <;>
      exact ⟨fun hh => by rcases hh with hh | ⟨hh, -⟩ <;> linarith, fun hh => .inl (by linarith)⟩
  rcases x with i | i <;> rcases y with j | j
  · rfl
  · rw [(key u hu i j).1, (key 0 h0 i j).1]
  · rw [(key u hu j i).2, (key 0 h0 j i).2]
  · obtain rfl : i = j := Subsingleton.elim (α := Fin 1) _ _
    simp [leftOf]

/-- The level just below and the one just above along a path of passing vertices have the same
word when its ends are standard. -/
theorem wordIsotopic_slide_pass {γ : ℝ → Cluster (Event.pass (Coupon := Coupon) a) ι}
    (hγ : ContinuousOn γ (Icc 0 1)) (hv : ∀ s ∈ Icc (0 : ℝ) 1, (γ s).IsValid)
    (h0 : (γ 0).IsStandard e) (h1 : (γ 1).IsStandard e) :
    WordIsotopic (levelEnds (belowEnd e _) (γ 0).belowLevel)
      (levelEnds (aboveEnd e _) (γ 1).aboveLevel)
      (levelWord (belowEnd e _) (fun s => (γ s).belowLevel) 0 1 ++ (γ 1).paddedWord e)
      ((γ 0).paddedWord e ++ levelWord (aboveEnd e _) (fun s => (γ s).aboveLevel) 0 1) := by
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set H : ℝ × ℝ → Level (ι ⊕ Fin (Event.pass (Coupon := Coupon) a).src.length) := fun x =>
    passLevel (γ x.1) x.2
  have hHc : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) := continuous_passLevel.comp_continuousOn
    ((hγ.comp continuousOn_fst fun x hx => hx.1).prodMk continuousOn_snd)
  have side : ∀ s ∈ Icc (0 : ℝ) 1, IsLevelWord (Coupon := Coupon) (belowEnd e _)
      (fun u => H (s, u)) 0 1 (levelWord (belowEnd e _) (passLevel (γ s)) 0 1) := fun s hs =>
    isLevelWord_levelWord zero_le_one
      ((continuous_passLevel.comp (Continuous.prodMk_right (γ s))).continuousOn)
      fun _ hu => (hv s hs).isLevel_passLevel hu
  have wb := (isLevelWord_levelWord (Coupon := Coupon) (e := belowEnd e _) zero_le_one
    (γ := fun s => (γ s).belowLevel) (continuous_belowLevel.comp_continuousOn hγ)
    fun s hs => (hv s hs).isLevel_belowLevel).congr (γ' := fun s => H (s, 0))
      fun s _ => passLevel_zero.symm
  have wt := (isLevelWord_levelWord (Coupon := Coupon) (e := aboveEnd e _) zero_le_one
    (γ := fun s => (γ s).aboveLevel) (continuous_aboveLevel.comp_continuousOn hγ)
    fun s hs => (hv s hs).isLevel_aboveLevel).congr (γ' := fun s => H (s, 1))
      fun s _ => passLevel_one.symm
  have sq := wordIsotopic_square (H := H) zero_le_one zero_le_one hHc
    (fun x hx => (hv _ hx.1).isLevel_passLevel hx.2) wb (side 1 h1m) (side 0 h0m) wt
  have fin := ((h1.wordIsotopic_pass_side.symm.appendLeft wb.isPath).trans sq).trans
    (h0.wordIsotopic_pass_side.appendRight wt.isPath)
  simp only [H, passLevel_zero, passLevel_one, List.append_nil, List.nil_append] at fin
  simp only [paddedWord, Event.drawnWord, List.map_nil, List.append_nil, List.nil_append]
  exact fin

omit [Fintype ι] in
private theorem lineMap_eq_passLevel (u : ℝ) :
    AffineMap.lineMap C.belowLevel C.aboveLevel u = passLevel C u := funext fun i => by
  rw [← passLevel_zero, ← passLevel_one, AffineMap.lineMap_apply_module]
  rcases i with i | i
  · show (1 - u) • C.others i + u • C.others i = C.others i
    rw [← add_smul, sub_add_cancel, one_smul]
  · simp only [passLevel, Pi.add_apply, Pi.smul_apply, Sum.elim_inr, Prod.smul_mk, Prod.mk_add_mk,
      sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add]
    exact Prod.ext (by simp only; module) rfl

omit [Fintype ι] in
/-- The straight path from the level just below a passing vertex to that just above is one of
levels. -/
theorem IsValid.isLevel_lineMap_pass (h : C.IsValid) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsLevel (AffineMap.lineMap C.belowLevel C.aboveLevel u) := by
  rw [lineMap_eq_passLevel]
  exact h.isLevel_passLevel hu

/-- A word of a passing vertex is that of the straight path from the level just below to the one
just above. -/
theorem IsWord.wordIsotopic_pass {w : List (Slice κ Coupon)} (h : C.IsWord e w) :
    WordIsotopic (levelEnds (belowEnd e (Event.pass a)) C.belowLevel)
      (levelEnds (aboveEnd e (Event.pass a)) C.aboveLevel) w
      (levelWord (belowEnd e (Event.pass a))
        (fun u : ℝ => AffineMap.lineMap C.belowLevel C.aboveLevel u) 0 1) := by
  obtain ⟨γ, hγ, hv, rfl, h1, rfl⟩ := h
  rw [show (fun u : ℝ => AffineMap.lineMap (γ 0).belowLevel (γ 0).aboveLevel u) = passLevel (γ 0)
    from funext lineMap_eq_passLevel]
  have back : MapsTo (fun s : ℝ => 1 - s) (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hb : ContinuousOn (fun s => (γ s).belowLevel) (Icc 0 1) :=
    continuous_belowLevel.comp_continuousOn hγ
  have ha : ContinuousOn (fun s => (γ s).aboveLevel) (Icc 0 1) :=
    continuous_aboveLevel.comp_continuousOn hγ
  have hH : ContinuousOn (fun x : ℝ × ℝ => passLevel (γ x.1) x.2) (Icc 0 1 ×ˢ Icc 0 1) :=
    continuous_passLevel.comp_continuousOn
      ((hγ.comp continuousOn_fst fun x hx => hx.1).prodMk continuousOn_snd)
  have side : ∀ s ∈ Icc (0 : ℝ) 1, IsLevelWord (Coupon := Coupon) (belowEnd e _)
      (passLevel (γ s)) 0 1 (levelWord (belowEnd e _) (passLevel (γ s)) 0 1) := fun s hs =>
    isLevelWord_levelWord zero_le_one
      ((continuous_passLevel.comp (Continuous.prodMk_right (γ s))).continuousOn)
      fun _ hu => (hv s hs).isLevel_passLevel hu
  have wb := isLevelWord_levelWord (Coupon := Coupon) (e := belowEnd e (Event.pass a)) zero_le_one
    hb fun s hs => (hv s hs).isLevel_belowLevel
  have wt := isLevelWord_levelWord (Coupon := Coupon) (e := aboveEnd e (Event.pass a)) zero_le_one
    ha fun s hs => (hv s hs).isLevel_aboveLevel
  have sq := wordIsotopic_square zero_le_one zero_le_one hH
    (fun x hx => (hv _ hx.1).isLevel_passLevel hx.2)
    (wb.congr fun s _ => passLevel_zero.symm) (side 1 (right_mem_Icc.2 zero_le_one))
    (side 0 (left_mem_Icc.2 zero_le_one)) (wt.congr fun s _ => passLevel_one.symm)
  have rev := wordIsotopic_levelWord_reverse_append (Coupon := Coupon) (aboveEnd e (Event.pass a))
    zero_le_one (ha.comp (f := fun s => 1 - s) (by fun_prop) back)
    fun s hs => (hv _ (back hs)).isLevel_aboveLevel
  simp only [Function.comp_apply, zero_add, sub_self, sub_sub_cancel] at rev
  have wr := isLevelWord_levelWord (Coupon := Coupon) (e := aboveEnd e (Event.pass a)) zero_le_one
    (ha.comp (f := fun s => 1 - s) (by fun_prop) back)
    fun s hs => (hv _ (back hs)).isLevel_aboveLevel
  have hr := wr.isPath
  simp only [Function.comp_apply, sub_zero, sub_self] at hr
  have hn := h1.wordIsotopic_pass_side (Coupon := Coupon)
  simp only [passLevel_zero, passLevel_one] at hn sq
  have t1 := hn.symm.appendLeft wb.isPath
  simp only [List.append_nil] at t1
  have t2 := (t1.trans sq).appendRight hr
  have hs0 := (side 0 (left_mem_Icc.2 zero_le_one)).isPath
  simp only [passLevel_zero, passLevel_one] at hs0
  have t3 := rev.appendLeft hs0
  simp only [paddedWord, Event.drawnWord, List.map_nil, List.append_nil, List.append_assoc,
    Function.comp_def] at t2 t3 ⊢
  exact t2.trans t3

end Pass

section Coupon

variable {x : CouponLabel κ Coupon} {C : Cluster (Event.coupon x) ι}

/-- A coupon has a word. -/
theorem IsValid.exists_isWord_coupon (h : C.IsValid) : ∃ w, C.IsWord e w := by
  let flat : ℝ → Cluster (Event.coupon x) ι := fun s =>
    (C.others, C.centre, fun j => (((C.below j).1.1, (1 - s) * (C.below j).1.2), (C.below j).2),
      fun j => (((C.above j).1.1, (1 - s) * (C.above j).1.2), (C.above j).2))
  have hflat : ∀ s ∈ Icc (0 : ℝ) 1, (flat s).IsValid := fun s hs => by
    have hle : ∀ p : ℝ × ℝ, 4 * ‖((p.1, (1 - s) * p.2) : ℝ × ℝ)‖ ≤ 4 * ‖p‖ := fun p => by
      refine mul_le_mul_of_nonneg_left (max_le_max le_rfl ?_) zero_le_four
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hs.1, hs.2])
    exact ⟨h.isLevel_others, h.ne_centre, fun i j => (hle _).trans_lt (h.near_below i j),
      fun i j => (hle _).trans_lt (h.near_above i j), h.shaped⟩
  have hj : JoinedIn {D : Cluster (Event.coupon x) ι | D.IsValid} C (flat 1) := by
    refine JoinedIn.ofLine (f := flat) ?_ (by simp [flat]; rfl) rfl ?_
    · simp only [flat]
      fun_prop
    · rintro _ ⟨s, hs, rfl⟩
      exact hflat s hs
  obtain ⟨hbm, hcm, hbf, hcf⟩ := h.shaped
  obtain ⟨S, hDS, hS⟩ := (hflat 1 (right_mem_Icc.2 zero_le_one)).joinedIn_isStandard (e := e)
    (fun j => ⟨by show (1 - (1 : ℝ)) * _ = 0; simp, hbf j⟩)
    (fun j => ⟨by show (1 - (1 : ℝ)) * _ = 0; simp, hcf j⟩) hbm hcm
  exact exists_isWord_of_joinedIn (hj.trans hDS) hS

/-- Legs apart along `x` may be flattened onto the axis through their centre while the ends of
the path have them there. -/
theorem wordIsotopic_levelWord_flatten {n : ℕ} {f : ι ⊕ Fin n → TangleEnd κ} {o : ℝ → Level ι}
    {c : ℝ → ℝ × ℝ} {b : ℝ → Level (Fin n)} (ho : ContinuousOn o (Icc 0 1))
    (hc : ContinuousOn c (Icc 0 1)) (hb : ContinuousOn b (Icc 0 1))
    (hlev : ∀ s ∈ Icc (0 : ℝ) 1, IsLevel (o s))
    (hx : ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective fun j => (b s j).1.1)
    (hh : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, (b s j).2 ≠ 0)
    (hn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j, ‖(b s j).1‖ < ‖(o s i).1 - c s‖)
    (h0 : ∀ j, (b 0 j).1.2 = 0) (h1 : ∀ j, (b 1 j).1.2 = 0) :
    WordIsotopic (Coupon := Coupon)
      (levelEnds f (Sum.elim (o 0) fun j => (c 0 + (b 0 j).1, (b 0 j).2)))
      (levelEnds f (Sum.elim (o 1) fun j => (c 1 + (b 1 j).1, (b 1 j).2)))
      (levelWord f (fun s => Sum.elim (o s) fun j => (c s + (b s j).1, (b s j).2)) 0 1)
      (levelWord f (fun s => Sum.elim (o s) fun j => (c s + ((b s j).1.1, 0), (b s j).2)) 0 1) := by
  set H : ℝ × ℝ → Level (ι ⊕ Fin n) := fun x => Sum.elim (o x.1) fun j =>
    (c x.1 + ((b x.1 j).1.1, (1 - x.2) * (b x.1 j).1.2), (b x.1 j).2) with hH
  have hHc : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) := by
    have hd : Continuous fun y : (Level ι × (ℝ × ℝ) × Level (Fin n)) × ℝ =>
        (Sum.elim y.1.1 fun j => (y.1.2.1 + ((y.1.2.2 j).1.1, (1 - y.2) * (y.1.2.2 j).1.2),
          (y.1.2.2 j).2) : Level (ι ⊕ Fin n)) :=
      continuous_pi fun i => by rcases i with i | i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
        fun_prop
    exact hd.comp_continuousOn (((ho.prodMk (hc.prodMk hb)).comp continuousOn_fst
      fun x hx => hx.1).prodMk continuousOn_snd)
  have hHl : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, IsLevel (H x) := by
    rintro ⟨s, u⟩ ⟨hs, hu⟩
    refine IsLevel.sumElim (c := c s)
      (b := fun j => (((b s j).1.1, (1 - u) * (b s j).1.2), (b s j).2)) (hlev s hs)
      ⟨fun i j hij => hx s hs (Prod.mk.inj hij).1, hh s hs⟩
      fun i j => lt_of_le_of_lt ?_ (hn s hs i j)
    refine max_le_max le_rfl ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hu.1, hu.2])
  have hu0 : ∀ s, H (s, 0) = Sum.elim (o s) fun j => (c s + (b s j).1, (b s j).2) := fun s => by
    simp [hH]
  have hu1 : ∀ s, H (s, 1) = Sum.elim (o s) fun j => (c s + ((b s j).1.1, 0), (b s j).2) :=
    fun s => by simp [hH]
  have word : ∀ u ∈ Icc (0 : ℝ) 1, IsLevelWord (Coupon := Coupon) f (fun s => H (s, u)) 0 1
      (levelWord f (fun s => H (s, u)) 0 1) := fun u hu =>
    isLevelWord_levelWord zero_le_one
      (hHc.comp (Continuous.prodMk_left u).continuousOn fun _ hs => ⟨hs, hu⟩)
      fun _ hs => hHl _ ⟨hs, hu⟩
  have := wordIsotopic_homotopy zero_le_one zero_le_one hHc hHl
    (fun u _ => by simp [hH, h0]) (fun u _ => by simp [hH, h1])
    (word 0 (left_mem_Icc.2 zero_le_one)) (word 1 (right_mem_Icc.2 zero_le_one))
  simpa only [hu0, hu1] using this

/-- A path of coupons between standard ones slides through the coupon. -/
theorem wordIsotopic_slide_coupon {γ : ℝ → Cluster (Event.coupon x) ι}
    (hγ : ContinuousOn γ (Icc 0 1)) (hv : ∀ s ∈ Icc (0 : ℝ) 1, (γ s).IsValid)
    (h0 : (γ 0).IsStandard e) (h1 : (γ 1).IsStandard e) :
    WordIsotopic (levelEnds (belowEnd e _) (γ 0).belowLevel)
      (levelEnds (aboveEnd e _) (γ 1).aboveLevel)
      (levelWord (belowEnd e _) (fun s => (γ s).belowLevel) 0 1 ++ (γ 1).paddedWord e)
      ((γ 0).paddedWord e ++ levelWord (aboveEnd e _) (fun s => (γ s).aboveLevel) 0 1) := by
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have ho : ContinuousOn (fun s => (γ s).others) (Icc 0 1) := continuous_fst.comp_continuousOn hγ
  have hc : ContinuousOn (fun s => (γ s).centre) (Icc 0 1) :=
    (continuous_fst.comp continuous_snd).comp_continuousOn hγ
  have hbc : ContinuousOn (fun s => (γ s).below) (Icc 0 1) :=
    ((continuous_fst.comp continuous_snd).comp continuous_snd).comp_continuousOn hγ
  have htc : ContinuousOn (fun s => (γ s).above) (Icc 0 1) :=
    ((continuous_snd.comp continuous_snd).comp continuous_snd).comp_continuousOn hγ
  set fb : ℝ → Level (Fin x.bottom.length) :=
    fun s j => ((((γ s).below j).1.1, 0), ((γ s).below j).2) with hfb
  set ft : ℝ → Level (Fin x.top.length) :=
    fun s j => ((((γ s).above j).1.1, 0), ((γ s).above j).2) with hft
  have hle : ∀ p : ℝ × ℝ, ‖((p.1, 0) : ℝ × ℝ)‖ ≤ ‖p‖ := fun p =>
    max_le_max le_rfl (by simp)
  have hflat : ∀ s ∈ Icc (0 : ℝ) 1,
      IsFlatBundle (γ s).others (γ s).centre x.bottom.get (fb s) ∧
        IsFlatBundle (γ s).others (γ s).centre x.top.get (ft s) := fun s hs =>
    ⟨⟨(hv s hs).isLevel_others, (hv s hs).ne_centre,
        fun i j => (mul_le_mul_of_nonneg_left (hle _) zero_le_four).trans_lt
          ((hv s hs).near_below i j),
        fun j => ⟨rfl, (hv s hs).shaped.2.2.1 j⟩, (hv s hs).shaped.1⟩,
      ⟨(hv s hs).isLevel_others, (hv s hs).ne_centre,
        fun i j => (mul_le_mul_of_nonneg_left (hle _) zero_le_four).trans_lt
          ((hv s hs).near_above i j),
        fun j => ⟨rfl, (hv s hs).shaped.2.2.2 j⟩, (hv s hs).shaped.2.1⟩⟩
  have beside : ∀ {D : Cluster (Event.coupon x) ι}, D.IsStandard e → ∀ {n : ℕ} (b : Level (Fin n)),
      (∀ i j, 4 * ‖(b j).1‖ < ‖(D.others i).1 - D.centre‖) →
      IsBeside D.others D.centre.1 (placed D.centre b) := fun {D} hD {n} b hn => by
    have hx : ∀ i, ‖(D.others i).1 - D.centre‖ = |(D.others i).1.1 - D.centre.1| := fun i => by
      rw [Prod.norm_def, Prod.snd_sub, (hD.others_axis i).1, hD.centre_axis, sub_self, norm_zero,
        max_eq_left (norm_nonneg _), Prod.fst_sub, Real.norm_eq_abs]
    refine isBeside_of_lt (fun i h => hD.ne_centre i
      (Prod.ext h ((hD.others_axis i).1.trans hD.centre_axis.symm))) fun i j => ?_
    have h' := norm_fst_le (b j).1
    rw [Real.norm_eq_abs] at h'
    simp only [placed, Prod.fst_add, add_sub_cancel_left]
    linarith [hn i j, hx i, abs_nonneg (b j).1.1]
  have flatB := wordIsotopic_levelWord_flatten (Coupon := Coupon)
    (f := belowEnd e (Event.coupon x)) ho hc hbc (fun s hs => (hv s hs).isLevel_others)
    (fun s hs => (hv s hs).shaped.1.injective)
    (fun s hs => (hv s hs).shaped.isLevel.1.2)
    (fun s hs i j => by linarith [(hv s hs).near_below i j, norm_nonneg ((γ s).below j).1])
    (fun j => (h0.below_axis j).1) (fun j => (h1.below_axis j).1)
  have flatT := wordIsotopic_levelWord_flatten (Coupon := Coupon)
    (f := aboveEnd e (Event.coupon x)) ho hc htc (fun s hs => (hv s hs).isLevel_others)
    (fun s hs => (hv s hs).shaped.2.1.injective)
    (fun s hs => (hv s hs).shaped.isLevel.2.2)
    (fun s hs i j => by linarith [(hv s hs).near_above i j, norm_nonneg ((γ s).above j).1])
    (fun j => (h0.above_axis j).1) (fun j => (h1.above_axis j).1)
  have carried := wordIsotopic_levelWord_carried (e := e) (Event.coupon x).isPath_drawnWord
    zero_le_one ho hc (b := fb) (b' := ft) (by rw [hfb]; fun_prop) (by rw [hft]; fun_prop)
    (fun s hs => (hflat s hs).1) (fun s hs => (hflat s hs).2)
    (beside h0 _ (hflat 0 h0m).1.near) (beside h1 _ (hflat 1 h1m).1.near)
    (beside h0 _ (hflat 0 h0m).2.near) (beside h1 _ (hflat 1 h1m).2.near)
  have c' := carried.cast
    (s' := levelEnds (belowEnd e (Event.coupon x)) (γ 0).belowLevel)
    (t' := levelEnds (aboveEnd e (Event.coupon x)) (γ 1).aboveLevel)
    (by rw [h0.levelEnds_belowLevel, List.append_assoc]; rfl)
    (by rw [h1.levelEnds_aboveLevel, List.append_assoc]; rfl)
  have eB := flatB.appendRight h1.isPath_paddedWord
  have eT := flatT.appendLeft h0.isPath_paddedWord
  exact (eB.trans c').trans eT.symm

end Coupon

/-- If every path of valid clusters between standard ones slides through the padded word, two
words of one cluster are isotopic. -/
theorem IsWord.wordIsotopic_of_slide
    (slide : ∀ δ : ℝ → Cluster g ι, ContinuousOn δ (Icc 0 1) →
      (∀ s ∈ Icc (0 : ℝ) 1, (δ s).IsValid) → (δ 0).IsStandard e → (δ 1).IsStandard e →
      WordIsotopic (levelEnds (belowEnd e g) (δ 0).belowLevel)
        (levelEnds (aboveEnd e g) (δ 1).aboveLevel)
        (levelWord (belowEnd e g) (fun s => (δ s).belowLevel) 0 1 ++ (δ 1).paddedWord e)
        ((δ 0).paddedWord e ++ levelWord (aboveEnd e g) (fun s => (δ s).aboveLevel) 0 1))
    {w w' : List (Slice κ Coupon)} (hw : C.IsWord e w) (hw' : C.IsWord e w') :
    WordIsotopic (levelEnds (belowEnd e g) C.belowLevel) (levelEnds (aboveEnd e g) C.aboveLevel)
      w w' := by
  obtain ⟨γ, hγc, hγv, rfl, hγ1, rfl⟩ := hw
  obtain ⟨γ', hγc', hγv', hC, hγ1', rfl⟩ := hw'
  have back : MapsTo (fun s : ℝ => 1 - s) (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set δ : ℝ → Cluster g ι := fun s => if s ≤ 1 / 2 then γ (1 - 2 * s) else γ' (2 * s - 1) with hδ
  have eq₂ : ∀ s ∈ Icc (1 / 2 : ℝ) 1, δ s = γ' (2 * s - 1) := fun s hs => by
    rcases hs.1.eq_or_lt with rfl | hlt
    · norm_num [hδ, hC]
    · rw [hδ]
      exact if_neg (by linarith)
  have eq₁ : ∀ s ∈ Icc (0 : ℝ) (1 / 2), δ s = γ (1 - 2 * s) := fun s hs => if_pos hs.2
  have hδc : ContinuousOn δ (Icc 0 1) := by
    rw [← Icc_union_Icc_eq_Icc (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num)]
    exact ((hγc.comp (f := fun s => 1 - 2 * s) (by fun_prop) fun s hs =>
        ⟨by linarith [hs.2], by linarith [hs.1]⟩).congr eq₁).union_of_isClosed
      ((hγc'.comp (f := fun s => 2 * s - 1) (by fun_prop) fun s hs =>
        ⟨by linarith [hs.1], by linarith [hs.2]⟩).congr eq₂) isClosed_Icc isClosed_Icc
  have hδv : ∀ s ∈ Icc (0 : ℝ) 1, (δ s).IsValid := fun s hs => by
    by_cases hle : s ≤ 1 / 2
    · rw [eq₁ s ⟨hs.1, hle⟩]
      exact hγv _ ⟨by linarith, by linarith [hs.1]⟩
    · rw [eq₂ s ⟨(not_le.1 hle).le, hs.2⟩]
      exact hγv' _ ⟨by linarith, by linarith [hs.2]⟩
  have hδ0 : δ 0 = γ 1 := by norm_num [eq₁ 0 ⟨le_rfl, by norm_num⟩]
  have hδ1 : δ 1 = γ' 1 := by norm_num [eq₂ 1 ⟨by norm_num, le_rfl⟩]
  have hγr := hγc.comp (f := fun s : ℝ => 1 - s) (by fun_prop) back
  have split : ∀ {ι₀ : Type w} [Fintype ι₀] (e₀ : ι₀ → TangleEnd κ)
      (F : Cluster g ι → Level ι₀), Continuous F → (∀ D, D.IsValid → IsLevel (F D)) →
      WordIsotopic (Coupon := Coupon) (levelEnds e₀ (F (γ 1))) (levelEnds e₀ (F (γ' 1)))
        (levelWord e₀ (fun s => F (δ s)) 0 1)
        (levelWord e₀ (fun s => F (γ (1 - s))) 0 1 ++ levelWord e₀ (fun s => F (γ' s)) 0 1) := by
    intro ι₀ _ e₀ F hF hl
    have := wordIsotopic_levelWord_halves (Coupon := Coupon) e₀
      (γ := fun s => F (γ (1 - s))) (η := fun s => F (γ' s)) (ζ := fun s => F (δ s))
      (hF.comp_continuousOn hγr) (fun s hs => hl _ (hγv _ (back hs)))
      (hF.comp_continuousOn hγc') (fun s hs => hl _ (hγv' s hs))
      (fun s hs => congrArg F (eq₁ s hs)) fun s hs => congrArg F (eq₂ s hs)
    simpa using this
  have cancel : ∀ {ι₀ : Type w} [Fintype ι₀] (e₀ : ι₀ → TangleEnd κ)
      (F : ℝ → Level ι₀), ContinuousOn F (Icc 0 1) → (∀ s ∈ Icc (0 : ℝ) 1, IsLevel (F s)) →
      WordIsotopic (Coupon := Coupon) (levelEnds e₀ (F 0)) (levelEnds e₀ (F 0))
        (levelWord e₀ F 0 1 ++ levelWord e₀ (fun s => F (1 - s)) 0 1) [] := by
    intro ι₀ _ e₀ F hF hl
    simpa using wordIsotopic_levelWord_reverse_append (Coupon := Coupon) e₀ zero_le_one
      (γ := fun s => F (1 - s)) (hF.comp (by fun_prop) back) fun s hs => hl _ (back hs)
  have cB := continuous_belowLevel (g := g) (ι := ι)
  have cA := continuous_aboveLevel (g := g) (ι := ι)
  have pP : ∀ {D : Cluster g ι}, D.IsStandard e → IsPath (levelEnds (belowEnd e g) D.belowLevel)
      (D.paddedWord e) (levelEnds (aboveEnd e g) D.aboveLevel) := IsStandard.isPath_paddedWord
  have pB := isPath_levelWord (Coupon := Coupon) (e := belowEnd e g) zero_le_one
    (cB.comp_continuousOn hγc) fun s hs => (hγv s hs).isLevel_belowLevel
  have pB' := isPath_levelWord (Coupon := Coupon) (e := belowEnd e g) zero_le_one
    (cB.comp_continuousOn hγc') fun s hs => (hγv' s hs).isLevel_belowLevel
  have pA := isPath_levelWord (Coupon := Coupon) (e := aboveEnd e g) zero_le_one
    (cA.comp_continuousOn (hγc.comp (by fun_prop) back))
    fun s hs => (hγv _ (back hs)).isLevel_aboveLevel
  have pA' := isPath_levelWord (Coupon := Coupon) (e := aboveEnd e g) zero_le_one
    (cA.comp_continuousOn (hγc'.comp (by fun_prop) back))
    fun s hs => (hγv' _ (back hs)).isLevel_aboveLevel
  simp only [Function.comp_def, sub_zero, sub_self] at pB pB' pA pA'
  have zB := cancel (belowEnd e g) _ (cB.comp_continuousOn hγc)
    fun s hs => (hγv s hs).isLevel_belowLevel
  have zA := cancel (aboveEnd e g) _ (cA.comp_continuousOn hγc')
    fun s hs => (hγv' s hs).isLevel_aboveLevel
  simp only [Function.comp_def] at zB zA
  rw [hC] at pB' pA' zA
  have sl := slide δ hδc hδv (hδ0 ▸ hγ1) (hδ1 ▸ hγ1')
  rw [hδ0, hδ1] at sl
  have sB := split (belowEnd e g) belowLevel cB fun D hD => hD.isLevel_belowLevel
  have sA := split (aboveEnd e g) aboveLevel cA fun D hD => hD.isLevel_aboveLevel
  have t₁ := (zB.symm.appendRight pB').appendRight ((pP hγ1').append pA')
  have t₂ := ((sB.symm.appendRight (pP hγ1')).trans sl).appendLeft pB |>.appendRight pA'
  have t₃ := ((sA.appendLeft (pP hγ1)).appendRight pA').appendLeft pB
  have t₄ := zA.appendLeft ((pB.append (pP hγ1)).append pA)
  simp only [List.append_assoc, List.nil_append, List.append_nil] at t₁ t₂ t₃ t₄
  simp only [List.append_assoc]
  exact (((t₁.trans t₂).trans t₃).trans t₄).symm

end Cluster

end Canon.Skein.RibbonLevel

end
