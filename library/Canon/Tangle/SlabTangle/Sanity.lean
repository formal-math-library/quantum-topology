/-
Tests for (1,1)-tangles in the slab and their isotopy.
-/
import Canon.Tangle.SlabTangle
import Canon.Tangle.OneOneTangle
import Canon.Lemmas.Tangle.SlabTangle
import Canon.Lemmas.Tangle.SlabCurves

/-!
# Tests for (1,1)-tangles in the slab

* Examples: the arcs `t ↦ (u t, v t, t)`, anywhere in the slab; such an arc beside the two circles
  of a Hopf link, and beside two circles lying apart.
* A tangle meets each boundary plane in one point, and distinct circles are disjoint.
* Isotopy is an equivalence relation; two arcs with the same ends are isotopic; arcs with
  different ends are not; a change of parametrisation, in particular the reversal of a circle,
  gives an isotopic tangle, and every diffeomorphism of the interval fixing its ends is one; the
  linked circles beside the strand are not isotopic to the circles lying apart.
* A (1,1)-tangle in a box is one in the slab, and a fixed-end isotopy in the box is an isotopy;
  conversely the tangles of the slab with their ends over the middle of a box that contains them
  are exactly the (1,1)-tangles of that box.
-/

namespace SlabTangle

open Set
open scoped ContDiff

namespace SlabTangleSanity

open GaussLinking TangleB

variable {c : ℕ}

/-- The arc `t ↦ (u t, v t, t)`, a (1,1)-tangle without circles. -/
noncomputable def graph (u v : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    SlabTangle 0 where
  arc := SlabCurve.graph u v
  circle j := j.elim0
  arc_contDiff := SlabCurve.contDiff_graph hu hv
  circle_contDiff j := j.elim0
  circle_periodic j := j.elim0
  arc_deriv_ne_zero t _ := SlabCurve.deriv_graph_ne_zero hu hv t
  circle_deriv_ne_zero j := j.elim0
  arc_injOn := (SlabCurve.graph_injective u v).injOn
  circle_injective j := j.elim0
  arc_ne_circle j := j.elim0
  arc_zero_height := rfl
  arc_one_height := rfl
  arc_height_mem _ ht := ht
  circle_height_mem j := j.elim0

/-- The vertical strand over `(3, 0)` with a shrunk pair of circles beside it. -/
noncomputable def withCircles (γ : Fin 2 → ℝ → ℝ × ℝ × ℝ) (hs : ∀ j, ContDiff ℝ ∞ (γ j))
    (hp : ∀ j, Function.Periodic (γ j) 1) (hd : ∀ j t, deriv (γ j) t ≠ 0)
    (hi : ∀ j j', ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1, γ j t = γ j' t' → j = j' ∧ t = t')
    (hb : ∀ j t, (γ j t).1 < 3 ∧ 0 < (γ j t).2.2 ∧ (γ j t).2.2 < 2) : SlabTangle 2 where
  arc := SlabCurve.graph (fun _ => 3) fun _ => 0
  circle := SlabCurve.half γ
  arc_contDiff := SlabCurve.contDiff_graph contDiff_const contDiff_const
  circle_contDiff := SlabCurve.contDiff_half hs
  circle_periodic := SlabCurve.half_periodic hp
  arc_deriv_ne_zero t _ := SlabCurve.deriv_graph_ne_zero contDiff_const contDiff_const t
  circle_deriv_ne_zero := SlabCurve.deriv_half_ne_zero hs hd
  arc_injOn := (SlabCurve.graph_injective _ _).injOn
  circle_injective := SlabCurve.half_injective hi
  arc_ne_circle j s _ t := SlabCurve.half_ne_graph (fun j t => (hb j t).1) j s t
  arc_zero_height := rfl
  arc_one_height := rfl
  arc_height_mem _ ht := ht
  circle_height_mem := SlabCurve.half_height_mem fun j t => (hb j t).2

/-- The Hopf link beside a strand. -/
noncomputable def hopfBeside : SlabTangle 2 :=
  withCircles hopfCircle contDiff_hopfCircle hopfCircle_periodic deriv_hopfCircle_ne_zero
    hopfCircle_injective fun j t => by
      obtain ⟨-, h1, -, -, h2, h3⟩ := hopfCircle_mem_box j t
      exact ⟨h1, h2, h3⟩

/-- Two unlinked circles beside a strand. -/
noncomputable def splitBeside : SlabTangle 2 :=
  withCircles splitCircle contDiff_splitCircle splitCircle_periodic deriv_splitCircle_ne_zero
    splitCircle_injective fun j t => by
      obtain ⟨-, h1, -, -, h2, h3⟩ := splitCircle_mem_box j t
      exact ⟨h1, h2, h3⟩

/-- The interval runs from the lower to the upper plane. -/
theorem arc_ends_height (e : SlabTangle c) : (e.arc 0).2.2 = 0 ∧ (e.arc 1).2.2 = 1 :=
  ⟨e.arc_zero_height, e.arc_one_height⟩

/-- A tangle is proper: its circles miss the boundary planes and so does the interior of the
interval. -/
theorem proper (e : SlabTangle c) :
    (∀ j t, (e.circle j t).2.2 ≠ 0 ∧ (e.circle j t).2.2 ≠ 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ((e.arc t).2.2 = 0 → t = 0) ∧ ((e.arc t).2.2 = 1 → t = 1) := by
  refine ⟨fun j t => ⟨(e.circle_height_mem j t).1.ne', (e.circle_height_mem j t).2.ne⟩,
    fun t ht => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra h0
    rcases eq_or_lt_of_le ht.2 with rfl | h1
    · exact zero_ne_one (h.symm.trans e.arc_one_height)
    · exact (e.arc_height_mem t ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), h1⟩).1.ne' h
  · by_contra h1
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · exact zero_ne_one (e.arc_zero_height.symm.trans h)
    · exact (e.arc_height_mem t ⟨h0, lt_of_le_of_ne ht.2 h1⟩).2.ne h

/-- Distinct circles do not meet. -/
theorem circle_ne (e : SlabTangle c) {j k : Fin c} (h : j ≠ k) (s t : ℝ) :
    e.circle j s ≠ e.circle k t := fun he => h (e.circle_eq_imp he).1

/-- Isotopy is an equivalence relation. -/
theorem isotopic_equivalence : Equivalence (Isotopic (c := c)) := Isotopic.equivalence

/-- Two arcs `t ↦ (u t, v t, t)` with the same ends are isotopic, by the straight homotopy. -/
theorem isotopic_graph {u v u' v' : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hu' : ContDiff ℝ ∞ u') (hv' : ContDiff ℝ ∞ v') (h0 : u 0 = u' 0 ∧ v 0 = v' 0)
    (h1 : u 1 = u' 1 ∧ v 1 = v' 1) : (graph u v hu hv).Isotopic (graph u' v' hu' hv') := by
  refine ⟨fun s => graph (fun t => (1 - s) * u t + s * u' t) (fun t => (1 - s) * v t + s * v' t)
    (by fun_prop) (by fun_prop), ?_, fun j => j.elim0, fun s _ => ⟨?_, ?_⟩, fun t _ => ?_,
    funext fun j => j.elim0, ⟨⟨_, isIncrDiffeo_id, rfl, rfl, fun t _ => ?_⟩, Equiv.refl _,
      fun j => j.elim0⟩⟩
  · refine ContDiff.contDiffOn ?_
    simp only [graph, SlabCurve.graph]
    fun_prop
  all_goals simp [graph, SlabCurve.graph, h0.1, h0.2, h1.1, h1.2]
  all_goals constructor <;> ring

/-- Arcs with different upper ends are not isotopic: the boundary stays fixed. -/
theorem not_isotopic_graph {u u' v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hu' : ContDiff ℝ ∞ u')
    (hv : ContDiff ℝ ∞ v) (h : u 1 ≠ u' 1) :
    ¬ (graph u v hu hv).Isotopic (graph u' v hu' hv) := fun hi =>
  h (congrArg Prod.fst hi.ends_eq.2).symm

/-- A change of parametrisation of the interval and the circles gives an isotopic tangle. -/
theorem isotopic_comp (e : SlabTangle c) {φ : ℝ → ℝ} (hφ : IsIncrDiffeo φ) (h0 : φ 0 = 0)
    (h1 : φ 1 = 1) (σ : Equiv.Perm (Fin c)) {θ : Fin c → ℝ → ℝ}
    (hθ : ∀ j, IsCircleLift (θ j)) : (e.comp hφ h0 h1 σ hθ).Isotopic e :=
  (isReparametrization_comp e hφ h0 h1 σ hθ).isotopic

/-- A tangle with some of its circles run backwards and the others forwards is isotopic to it. -/
theorem isotopic_reverse (D e : SlabTangle c) (ha : EqOn D.arc e.arc (Icc 0 1)) (r : Fin c → Bool)
    (hc : ∀ j t, D.circle j t = e.circle j (if r j then -t else t)) : D.Isotopic e :=
  IsReparametrization.isotopic ⟨⟨_, isIncrDiffeo_id, rfl, rfl, ha⟩, Equiv.refl _, fun j =>
    ⟨_, isIncrDiffeo_id, fun _ => rfl, by
      cases hr : r j <;> simp [hc, hr]⟩⟩

/-- Every diffeomorphism of `[0, 1]` fixing the ends, given by any smooth extension, is allowed:
composing the interval with it gives an isotopic tangle. -/
theorem isotopic_of_interval_diffeo (D e : SlabTangle c) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (h0 : φ 0 = 0) (h1 : φ 1 = 1) (hd : ∀ t ∈ Icc (0 : ℝ) 1, deriv φ t ≠ 0)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, D.arc t = e.arc (φ t)) (hc : D.circle = e.circle) :
    D.Isotopic e := by
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv φ t := by
    obtain ⟨m, hm, hm'⟩ := exists_deriv_eq_slope φ zero_lt_one hφ.continuous.continuousOn
      (hφ.differentiable (by simp)).differentiableOn
    have hm1 : deriv φ m = 1 := by rw [hm', h0, h1]; norm_num
    intro t ht
    refine lt_of_le_of_ne (not_lt.1 fun hneg => ?_) (hd t ht).symm
    have hcont : ContinuousOn (deriv φ) (uIcc t m) :=
      (hφ.continuous_deriv (by simp)).continuousOn
    obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc hcont
      (show (0 : ℝ) ∈ uIcc (deriv φ t) (deriv φ m) by
        rw [hm1]; exact Set.mem_uIcc.2 (Or.inl ⟨hneg.le, zero_le_one⟩))
    exact hd z (uIcc_subset_Icc ht (Ioo_subset_Icc_self hm) hz) hz0
  obtain ⟨g, hg, hge⟩ :=
    IsIncrDiffeo.exists_extension zero_le_one isOpen_univ (subset_univ _) hφ.contDiffOn hpos
  exact IsReparametrization.isotopic ⟨⟨g, hg, (hge (left_mem_Icc.2 zero_le_one)).trans h0,
    (hge (right_mem_Icc.2 zero_le_one)).trans h1, fun t ht => by rw [ha t ht, hge ht]⟩,
    Equiv.refl _, fun j => ⟨_, isIncrDiffeo_id, fun _ => rfl, Or.inl fun t => by rw [hc]; rfl⟩⟩

/-- The Hopf link beside the strand is not isotopic to two circles lying apart beside it. -/
theorem not_isotopic_hopf_split : ¬ hopfBeside.Isotopic splitBeside := by
  intro h
  obtain ⟨σ, hσ⟩ := h.gaussLinking_eq
  have h0 := SlabCurve.gaussLinking_hopf_neg
  have hs : ∀ j k, gaussLinking 1 (splitBeside.circle j) (splitBeside.circle k) = 0 :=
    SlabCurve.gaussLinking_split
  have hh : gaussLinking 1 (hopfBeside.circle 0) (hopfBeside.circle 1) =
      gaussLinking 1 (SlabCurve.hopf 0) (SlabCurve.hopf 1) := rfl
  have := hσ 0 1 (by decide)
  rw [hs, hh, neg_zero, or_self] at this
  exact h0.ne this

/-! ### Tangles in a box -/

/-- A (1,1)-tangle in a box, as a tangle in the slab. -/
noncomputable def ofBox (T : TangleB 1 c) (hT : T.IsOneOneTangle) : SlabTangle c where
  arc := T.arc 0
  circle := T.circle
  arc_contDiff := T.arc_contDiff 0
  circle_contDiff := T.circle_contDiff
  circle_periodic := T.circle_periodic
  arc_deriv_ne_zero := T.arc_deriv_ne_zero 0
  circle_deriv_ne_zero := T.circle_deriv_ne_zero
  arc_injOn t ht t' ht' h := (T.arc_injective 0 0 t ht t' ht' h).2
  circle_injective := T.circle_injective
  arc_ne_circle := T.arc_ne_circle 0
  arc_zero_height := by rw [hT.2.1]
  arc_one_height := by rw [hT.2.2]
  arc_height_mem t ht := by
    obtain ⟨-, -, -, -, h1, h2⟩ := T.arc_mem_openBox 0 t ht
    exact ⟨h1, hT.1 ▸ h2⟩
  circle_height_mem j t := by
    obtain ⟨-, -, -, -, h1, h2⟩ := T.circle_mem_openBox j t
    exact ⟨h1, hT.1 ▸ h2⟩

/-- A tangle of the slab that lies in the open strip over `(0, w) × (-1, 1)` and has both ends over
`(w / 2, 0)` is a (1,1)-tangle of the box of width `w`. -/
theorem exists_ofBox (e : SlabTangle c) {w : ℝ} (hw : 0 < w)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, (e.arc t).1 ∈ Ioo 0 w ∧ (e.arc t).2.1 ∈ Ioo (-1 : ℝ) 1)
    (hc : ∀ j t, (e.circle j t).1 ∈ Ioo 0 w ∧ (e.circle j t).2.1 ∈ Ioo (-1 : ℝ) 1)
    (h0 : e.arc 0 = (w / 2, 0, 0)) (h1 : e.arc 1 = (w / 2, 0, 1)) :
    ∃ (T : TangleB 1 c) (hT : T.IsOneOneTangle), T.width = w ∧ ofBox T hT = e := by
  let T : TangleB 1 c :=
    { width := w
      height := 1
      width_pos := hw
      height_pos := one_pos
      arc := fun _ => e.arc
      circle := e.circle
      arc_contDiff := fun _ => e.arc_contDiff
      circle_contDiff := e.circle_contDiff
      circle_periodic := e.circle_periodic
      arc_deriv_ne_zero := fun _ => e.arc_deriv_ne_zero
      circle_deriv_ne_zero := e.circle_deriv_ne_zero
      arc_injective := fun i i' t ht t' ht' h => ⟨Subsingleton.elim i i', e.arc_injOn ht ht' h⟩
      circle_injective := e.circle_injective
      arc_ne_circle := fun _ => e.arc_ne_circle
      arc_mem_openBox := fun _ t ht =>
        ⟨(ha t (Ioo_subset_Icc_self ht)).1.1, (ha t (Ioo_subset_Icc_self ht)).1.2,
          (ha t (Ioo_subset_Icc_self ht)).2.1, (ha t (Ioo_subset_Icc_self ht)).2.2,
          (e.arc_height_mem t ht).1, (e.arc_height_mem t ht).2⟩
      circle_mem_openBox := fun j t =>
        ⟨(hc j t).1.1, (hc j t).1.2, (hc j t).2.1, (hc j t).2.2, (e.circle_height_mem j t).1,
          (e.circle_height_mem j t).2⟩
      arc_zero_mem := fun _ => by
        rw [h0]; exact ⟨half_pos hw, half_lt_self hw, rfl, Or.inl rfl⟩
      arc_one_mem := fun _ => by
        rw [h1]; exact ⟨half_pos hw, half_lt_self hw, rfl, Or.inr rfl⟩ }
  exact ⟨T, ⟨rfl, h0, h1⟩, rfl, rfl⟩

/-- The curves of a box and their fixed-end isotopies are curves and isotopies of the slab. -/
theorem isotopic_ofBox {T T' : TangleB 1 c} (hT : T.IsOneOneTangle) (hT' : T'.IsOneOneTangle)
    (h : T.FixedEndIsotopic T') : (ofBox T hT).Isotopic (ofBox T' hT') := by
  obtain ⟨F, hF, hE, h0, h1⟩ := h
  have ends : ∀ s, (F s).arc 0 0 = T.arc 0 0 ∧ (F s).arc 0 1 = T.arc 0 1 := fun s => by
    obtain ⟨σ, τ, φ, ψ, hσ⟩ := h0
    have e0 := hσ.arc_eq 0 (left_mem_Icc.2 zero_le_one)
    have e1 := hσ.arc_eq 0 (right_mem_Icc.2 zero_le_one)
    rw [hσ.arc_zero, Subsingleton.elim (σ 0) 0] at e0
    rw [hσ.arc_one, Subsingleton.elim (σ 0) 0] at e1
    exact ⟨(hE s 0).1.trans e0, (hE s 0).2.trans e1⟩
  have hFT : ∀ s, (F s).IsOneOneTangle := fun s => by
    have hw : (F s).width = T.width := (hF.1 s).trans h0.width_eq.symm
    have hh : (F s).height = 1 := ((hF.2.1 s).trans h0.height_eq.symm).trans hT.1
    exact ⟨hh, by rw [(ends s).1, hT.2.1, hw], by rw [(ends s).2, hT.2.2, hw]⟩
  have toSlab : ∀ (A B : TangleB 1 c) (hA : A.IsOneOneTangle) (hB : B.IsOneOneTangle),
      A.IsReparam B → (ofBox B hB).IsReparametrization (ofBox A hA) := by
    rintro A B hA hB ⟨σ, τ, φ, ψ, hr⟩
    refine ⟨⟨φ 0, hr.arc_diffeo 0, hr.arc_zero 0, hr.arc_one 0, fun t ht => ?_⟩, τ.symm,
      fun j => ⟨ψ (τ.symm j), hr.circle_diffeo _, hr.circle_add_one _, Or.inl fun t => ?_⟩⟩
    · have e := hr.arc_eq 0 ht
      rwa [Subsingleton.elim (σ 0) 0] at e
    · have e := hr.circle_eq (τ.symm j) t
      rwa [Equiv.apply_symm_apply] at e
  refine ((toSlab T (F 0) hT (hFT 0) h0).isotopic.symm).trans (.trans ?_
    (toSlab (F 1) T' (hFT 1) hT' h1).isotopic.symm)
  exact ⟨fun s => ofBox (F s) (hFT s), (hF.2.2.1 0).contDiffOn, fun j => (hF.2.2.2 j).contDiffOn,
    fun s _ => ⟨(hE s 0).1, (hE s 0).2⟩, fun _ _ => rfl, rfl, .refl _⟩

end SlabTangleSanity

end SlabTangle
