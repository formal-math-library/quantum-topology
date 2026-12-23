import Canon.TangleGeneral.Higher.Proofs.Birth.NewMiddleKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightKeep

/-!
# Straight moves keep the new middle

Where a profile with one inflection descends between the times of a straight fold, the inflection
lies between them.  So when the profiles at both ends of a straight move descend, each profile on
the way descends at the inflection, whose value is in the window.  Hence the graphs of a straight
move which are formed stars are new in the middle when their start is, and the model descends.

## Main results

* `TangleGeneral.Higher.IsInflectedProfile.exists_blend_descent`: the descent on the way.
* `TangleGeneral.Higher.IsStraightFrame.new_middle_straightMembers`: **the classes are kept.**
* `TangleGeneral.Higher.IsStraightFrame.mem_newPart_straightMembers`: **the new middle is kept.**
-/

open CategoryTheory Opposite Matrix Set Filter HigherBord HigherTangle
open CobordismGeneral (axisRestriction)
open CobordismLow (MovingGrid)
open CobordismLow.Sites (IsStraightFold IsStarFold spanFold)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart points)
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

namespace IsInflectedProfile

variable {μ ν : ℝ → ℝ} {x₀ a b X : ℝ} (h : IsInflectedProfile μ x₀)
include h

/-- **The inflection lies between two rising points** around a descending one. -/
theorem mem_Ioo_of_descent (hX : X ∈ Ioo a b) (hd : deriv μ X < 0) (ha : 0 < deriv μ a)
    (hb : 0 < deriv μ b) : x₀ ∈ Ioo a b := by
  refine ⟨lt_of_not_ge fun hle ↦ ?_, lt_of_not_ge fun hle ↦ ?_⟩
  · linarith [h.strictMonoOn_deriv hle (hle.trans hX.1.le) hX.1]
  · obtain ⟨hm, he⟩ := h.mirror
    have := hm.strictMonoOn_deriv (mem_Ici.2 (neg_le_neg hle))
      (mem_Ici.2 (neg_le_neg (hX.2.le.trans hle))) (neg_lt_neg hX.2)
    rw [he, he, neg_neg, neg_neg] at this
    linarith

/-- **Straight lines of profiles which descend descend at the inflection**, with a value in the
gap. -/
theorem exists_blend_descent (h' : IsInflectedProfile ν x₀) {t lo hi : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hd : deriv μ X < 0) (hd' : ∃ Y, deriv ν Y < 0)
    (hv : ∀ Y, deriv μ Y = 0 → μ Y ∈ Ioo lo hi) (hv' : ∀ Y, deriv ν Y = 0 → ν Y ∈ Ioo lo hi) :
    deriv (fun Y ↦ (1 - t) * μ Y + t * ν Y) x₀ < 0 ∧
      (1 - t) * μ x₀ + t * ν x₀ ∈ Ioo lo hi := by
  obtain ⟨Y, hY⟩ := hd'
  have h₁ : deriv μ x₀ < 0 := (h.deriv_le X).trans_lt hd
  have h₂ : deriv ν x₀ < 0 := (h'.deriv_le Y).trans_lt hY
  have hd : deriv (fun Y ↦ (1 - t) * μ Y + t * ν Y) x₀ < 0 := by
    refine (congrFun (h.deriv_blend h' t) x₀).trans_lt ?_
    exact (convex_Iio (0 : ℝ)) h₁ h₂ (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 _)
  exact ⟨hd, (h.blend h' ht).mem_of_deriv_nonpos
    (fun Z hZ ↦ h.blend_critical_mem h' h₁.le h₂.le hv hv' ht hZ) hd.le⟩

end IsInflectedProfile

namespace IsStraightFrame

variable {k n i l : ℕ} {p : Fin (n + 1)} {kk : Fin (k + (n + 1)) → ℕ} {ι : Type} [Fintype ι]
  {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F : StraightFrame k n i l} {ax : Fin (k + n)}

/-- **At each time the profile descends inside the fold** where both ends descend. -/
theorem exists_descent_profileAt (h : IsStraightFrame R F) {kk₂ : Fin 2 → ℕ}
    (I : MovingGrid (ExtSimplex l) kk₂) (w : Fin (l + 1) → ℝ) {t t' : C(ExtSimplex l, ℝ)}
    {g₁ g₂ : ExtSimplex l → ℝ} (hμ : IsStraightFold I (fun z ↦ F.profile (z.1, z.2.1)) t t')
    (hwin : ∀ s, I.lo 1 0 s ≤ g₁ s ∧ g₂ s ≤ I.hi 1 (Fin.last _) s)
    (hv : ∀ s : ExtSimplex l, ∀ Y, deriv (fun x ↦ F.profile (x, s.1)) Y = 0 →
      F.profile (Y, s.1) ∈ Ioo (g₁ s) (g₂ s))
    (hv' : ∀ s : ExtSimplex l, ∀ Y, deriv (fun x ↦ F.model (x, s.1)) Y = 0 →
      F.model (Y, s.1) ∈ Ioo (g₁ s) (g₂ s))
    {s : ExtSimplex l} {X : ℝ} (hX : X ∈ Ioo (I.lo 0 0 s) (I.hi 0 (Fin.last _) s))
    (hd : deriv (fun x ↦ F.profile (x, s.1)) X < 0)
    (hd' : ∃ Y, deriv (fun x ↦ F.model (x, s.1)) Y < 0) :
    ∃ Y ∈ spanFold I (fun z ↦ F.profileAt (StraightFrame.moveTime w z.2.1) z.1 z.2.1) s,
      deriv (fun x ↦ F.profileAt (StraightFrame.moveTime w s.1) x s.1) Y < 0 := by
  obtain ⟨x₀, h₁, h₂, -⟩ := h.inflected s.1
  obtain ⟨hlo, htt, hhi⟩ := hμ.inside s
  have hXt : X ∈ Ioo (t s) (t' s) :=
    ⟨lt_of_not_ge fun e ↦ (hμ.left s X hX.1 e).2.asymm hd,
      lt_of_not_ge fun e ↦ (hμ.right s X e hX.2).2.asymm hd⟩
  obtain ⟨hx₁, hx₂⟩ := h₁.mem_Ioo_of_descent hXt hd (hμ.left s _ hlo le_rfl).2
    (hμ.right s _ le_rfl hhi).2
  obtain ⟨hdesc, hval⟩ := h₁.exists_blend_descent h₂
    (pieceClock_mem 2 (StraightFrame.moveTime w s.1)) hd hd' (hv s) (hv' s)
  refine ⟨x₀, fun r ↦ ?_, hdesc⟩
  fin_cases r
  exacts [⟨hlo.trans hx₁, hx₂.trans hhi⟩,
    ⟨(hwin s).1.trans_lt hval.1, hval.2.trans_le (hwin s).2⟩]

variable (h : IsStraightFrame R F) (hn : 0 < n) (hp : (p : ℕ) = i) (hax : (ax : ℕ) + 1 = k + n)
  (a₀ : ι)

include h hn hax a₀ in
/-- A point of the axis has its value in the axis direction. -/
theorem axisPoint_axisDir {s : ExtSimplex l}
    (hR : ∀ (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a → (r : ℕ) = k + n + a - (i + 1) →
      ∀ x, (R s.1 a₀ *ᵥ x) a = F.lift s.1 x r) (τ Y : ℝ) :
    F.axisPoint ax τ Y s.1 (axisDir k n) = Y := by
  have hne : F.lift s.1 (straightPathAxis (F.rows s.1) (F.axis s.1) (pieceClock 1 τ)) ax ≠ 0 :=
    (hR (Fin.last i) ax (by simp; omega) (by simp; omega) _) ▸
      ((h.straightPath_mem τ s.1).1 a₀).2.1.ne'
  rw [show axisDir k n = ax.castSucc from Fin.ext (by simp [axisDir]; omega),
    StraightFrame.axisPoint, Fin.snoc_castSucc]
  simp [div_mul_cancel₀ _ hne]

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {J : ∀ a, IntSimplex (kk a) l}
  {μ μ₀ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) kk l}
  (hR : ∀ (t : ExtSimplex l) (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
    (r : ℕ) = k + n + a - (i + 1) → ∀ x, (R t.1 a₀ *ᵥ x) a = F.lift t.1 x r)
  {w : Fin (l + 1) → ℝ} (hM : μ.M = planeGraphSet F.centre F.plane (F.timedHeight ax w) J)
  (hM₀ : μ₀.M = planeGraphSet F.centre F.plane (F.timedHeight ax fun _ ↦ 0) J)
  (hstar : ∀ t, IsStarMember (simplexMembers μ t))
  (hstar₀ : ∀ t, IsStarMember (simplexMembers μ₀ t))
  (hall : ∀ t, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 2)) (simplexMembers μ t))
  (hall₀ : ∀ t, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 2)) (simplexMembers μ₀ t))
  {t t' : C(ExtSimplex l, ℝ)} {g₁ g₂ : ExtSimplex l → ℝ}
  (hμ : IsStraightFold (lastTwoIntervals J) (fun z ↦ F.profile (z.1, z.2.1)) t t')
  (hwin : ∀ s, (lastTwoIntervals J).lo 1 0 s ≤ g₁ s ∧
    g₂ s ≤ (lastTwoIntervals J).hi 1 (Fin.last _) s)
  (hv : ∀ s : ExtSimplex l, ∀ Y, deriv (fun x ↦ F.profile (x, s.1)) Y = 0 →
    F.profile (Y, s.1) ∈ Ioo (g₁ s) (g₂ s))
  (hv' : ∀ s : ExtSimplex l, ∀ Y, deriv (fun x ↦ F.model (x, s.1)) Y = 0 →
    F.model (Y, s.1) ∈ Ioo (g₁ s) (g₂ s))
  (hin : ∀ s : ExtSimplex l, ∀ Y ∈ spanFold (lastTwoIntervals J)
      (fun z ↦ F.profileAt (StraightFrame.moveTime w z.2.1) z.1 z.2.1) s,
    (F.axisPoint ax (StraightFrame.moveTime w s.1) Y s.1, s) ∈ boxFamily J)
  (hmodel : ∀ s : ExtSimplex l, ∃ Y, deriv (fun x ↦ F.model (x, s.1)) Y < 0)
include h hn hp hax a₀ hR hM hM₀ hstar hstar₀ hall hall₀ hμ hwin hv hv' hin hmodel

/-- **A straight move keeps the classes of the new middle**, when the model descends: for any
families with the members of the straight path at a time and at the start. -/
theorem new_middle_straightMembers
    (hnew : (∀ s, IsMarkedAt (middleCondition k n ((p : ℕ) + 1)) (simplexMembers μ₀ s)) ∧
      ¬ ∀ s, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 1)) (simplexMembers μ₀ s)) :
    (∀ s, IsMarkedAt (middleCondition k n ((p : ℕ) + 1)) (simplexMembers μ s)) ∧
      ¬ ∀ s, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 1)) (simplexMembers μ s) := by
  have hchart : ∀ (u : Fin (l + 1) → ℝ)
      (ν : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) kk l),
      ν.M = planeGraphSet F.centre F.plane (F.timedHeight ax u) J → ∀ s, ∃ dom φ G sh,
        IsBirthChart (l := 0) p (memberOverPoint ν.toPBordSimplex.M s) dom φ G sh ∧
        (∀ Y, axisRestriction (fun x ↦ G (x, (ExtSimplex.vertex (l := 0) 0).1)) p Y =
          F.profileAt (StraightFrame.moveTime u s.1) Y s.1) ∧
        ∀ Y, ((Pi.single p Y, (ExtSimplex.vertex (l := 0) 0).1) ∈ dom ↔
            (F.axisPoint ax (StraightFrame.moveTime u s.1) Y s.1, s) ∈ boxFamily J) :=
    fun u ν hν s ↦ by
      obtain ⟨dom, φ, G, sh, hb⟩ := h.exists_isBirthChart hn hp hax a₀ (hR s) u J (s := s)
      exact ⟨dom, φ, G, sh, by rw [show ν.toPBordSimplex.M = _ from hν]; exact hb⟩
  have hcharts : ∀ {u : Fin (l + 1) → ℝ}
      {ν : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) kk l},
      ν.M = planeGraphSet F.centre F.plane (F.timedHeight ax u) J →
        HasMemberCharts ν.toPBordSimplex p := fun hν s ↦ by
    obtain ⟨dom, φ, G, sh, hb, -⟩ := hchart _ _ hν s
    exact ⟨dom, φ, G, sh, hb⟩
  have hs : ∀
      {ν : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) kk l},
      HasMemberCharts ν.toPBordSimplex p → (∀ s, IsStarMember (simplexMembers ν s)) →
        ∀ s, IsStarAt ν.toPBordSimplex s := fun {ν} hc hν s ↦
    (isStarMember_simplexMembers_iff ν ν.toPBordSimplex
      (inter_eq_left.2 fun x hx ↦ ν.subset_box x hx).symm (fun _ _ _ ↦ le_rfl)
      (fun _ _ _ ↦ le_rfl) (fun _ _ ↦ rfl) hn hc s).1 (hν s)
  have hev : ∀ {u : Fin (l + 1) → ℝ}
      {ν : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) kk l},
      ν.M = planeGraphSet F.centre F.plane (F.timedHeight ax u) J → ∀ {s : ExtSimplex l} {Y : ℝ},
      Y ∈ foldSet ν.toPBordSimplex s →
        deriv (fun Z ↦ foldValue ν.toPBordSimplex (Z, s)) Y =
          deriv (fun Z ↦ F.profileAt (StraightFrame.moveTime u s.1) Z s.1) Y ∧
        (F.axisPoint ax (StraightFrame.moveTime u s.1) Y s.1, s) ∈ boxFamily J := by
    intro u ν hν s Y hY
    obtain ⟨dom, φ, G, sh, hb, hG, hdom⟩ := hchart u ν hν s
    refine ⟨Filter.EventuallyEq.deriv_eq ?_, (hdom Y).1 ((mem_foldSet_iff hn hb).1 hY)⟩
    filter_upwards [(((hcharts hν).isOpen_foldSet hn).preimage
      (Continuous.prodMk_left s)).eventually_mem
      (show Y ∈ (fun Z ↦ (Z, s)) ⁻¹' {z | z.1 ∈ foldSet ν.toPBordSimplex z.2} from hY)] with Z hZ
    exact (foldValue_eq hn hb hZ).trans (hG Z)
  refine (new_middle_iff μ hn (hcharts hM) hall (hs (hcharts hM) hstar)).2 fun s ↦ ?_
  obtain ⟨Y, hY, hd⟩ :=
    (new_middle_iff μ₀ hn (hcharts hM₀) hall₀ (hs (hcharts hM₀) hstar₀)).1 hnew s
  obtain ⟨hdY, hbY⟩ := hev hM₀ hY
  rw [hdY, show (fun Z ↦ F.profileAt (StraightFrame.moveTime (fun _ ↦ 0) s.1) Z s.1) =
    fun Z ↦ F.profile (Z, s.1) by
      funext Z
      simp [StraightFrame.profileAt, StraightFrame.moveTime, acrossScale_zero,
        pieceClock_zero]] at hd
  have hsp := mem_Ioo.2 (hbY (axisDir k n))
  dsimp only at hsp
  rw [axisPoint_axisDir h hn hax a₀ (hR s)] at hsp
  obtain ⟨Z, hZ, hdZ⟩ := h.exists_descent_profileAt (lastTwoIntervals J) w hμ hwin hv hv' hsp hd
    (hmodel s)
  obtain ⟨dom, φ, G, sh, hb, -, hdom⟩ := hchart w μ hM s
  have hZμ : Z ∈ foldSet μ.toPBordSimplex s :=
    (mem_foldSet_iff hn hb).2 ((hdom Z).2 (hin s Z hZ))
  exact ⟨Z, hZμ, by rw [(hev hM hZμ).1]; exact hdZ⟩

end IsStraightFrame

section Part

variable {k n i : ℕ} {p : Fin (n + 1)} {ι : Type} [Fintype ι] {ax : Fin (k + n)}
  {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {Q : CobordismGeneral.CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {L : SimplexCategoryᵒᵖ}
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  (h : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
  {R : (Fin (L.unop.len + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F : StraightFrame k n i L.unop.len}

include hBP in
/-- **A straight move keeps the new middle** of the part at the births, when the model descends. -/
theorem IsStraightFrame.mem_newPart_straightMembers (hF : IsStraightFrame R F) (hn : 0 < n)
    (hp : (p : ℕ) = i) (hax : (ax : ℕ) + 1 = k + n) (a₀ : ι)
    (hR : ∀ (t : ExtSimplex L.unop.len) (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
      (r : ℕ) = k + n + a - (i + 1) → ∀ x, (R t.1 a₀ *ᵥ x) a = F.lift t.1 x r)
    (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
    {μ μ₀ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n)))
      (fun a ↦ (d.unop a).len) L.unop.len}
    {J : ∀ a, IntSimplex (d.unop a).len L.unop.len} {w : Fin (L.unop.len + 1) → ℝ}
    (hM : μ.M = planeGraphSet F.centre F.plane (F.timedHeight ax w) J)
    (hM₀ : μ₀.M = planeGraphSet F.centre F.plane (F.timedHeight ax fun _ ↦ 0) J)
    {t t' : C(ExtSimplex L.unop.len, ℝ)} {g₁ g₂ : ExtSimplex L.unop.len → ℝ}
    (hμ : IsStraightFold (lastTwoIntervals J) (fun z ↦ F.profile (z.1, z.2.1)) t t')
    (hwin : ∀ s, (lastTwoIntervals J).lo 1 0 s ≤ g₁ s ∧
      g₂ s ≤ (lastTwoIntervals J).hi 1 (Fin.last _) s)
    (hv : ∀ s : ExtSimplex L.unop.len, ∀ Y, deriv (fun x ↦ F.profile (x, s.1)) Y = 0 →
      F.profile (Y, s.1) ∈ Ioo (g₁ s) (g₂ s))
    (hv' : ∀ s : ExtSimplex L.unop.len, ∀ Y, deriv (fun x ↦ F.model (x, s.1)) Y = 0 →
      F.model (Y, s.1) ∈ Ioo (g₁ s) (g₂ s))
    (hin : ∀ s : ExtSimplex L.unop.len, ∀ Y ∈ spanFold (lastTwoIntervals J)
        (fun z ↦ F.profileAt (StraightFrame.moveTime w z.2.1) z.1 z.2.1) s,
      (F.axisPoint ax (StraightFrame.moveTime w s.1) Y s.1, s) ∈ boxFamily J)
    (hmodel : ∀ s : ExtSimplex L.unop.len, ∃ Y, deriv (fun x ↦ F.model (x, s.1)) Y < 0)
    (hmem : μ ∈ (birthPart π p Q B IsStarMember d).obj L)
    (hmem₀ : μ₀ ∈ (birthPart π p Q B IsStarMember d).obj L)
    (hnew : μ₀ ∈ (newPart h.mem_of_simplicial d).obj L) :
    μ ∈ (newPart h.mem_of_simplicial d).obj L :=
  (mem_newPart_iff_new_middle h hBP hmem).2
    (hF.new_middle_straightMembers hn hp hax a₀ hR hM hM₀ hmem.2 hmem₀.2 (hall _ hmem.1.2)
      (hall _ hmem₀.1.2) hμ hwin hv hv' hin hmodel
      ((mem_newPart_iff_new_middle h hBP hmem₀).1 hnew))

end Part

end TangleGeneral.Higher
