import Canon.TangleGeneral.Higher.Proofs.Birth.StarMarks
import Canon.TangleGeneral.Higher.Proofs.Birth.ZoomKeep

/-!
# Zooms keep stars and the new middle

Along the axis a zoom reads the fold of a member in the coordinate `x₀ + r Y` of its size `r` along
the axis, with the values moved by the shift of the last time and divided by the size there, and the
intervals of the last time go along.  So whatever values follow, the zoomed member is a star exactly
when the member is, and a family of stars is new in the middle exactly when the zoomed family is.

## Main results

* `TangleGeneral.Higher.mem_foldSet_zoomLabelled_iff`: the fold.
* `TangleGeneral.Higher.foldValue_zoomLabelled_eventuallyEq`: its values.
* `TangleGeneral.Higher.risesAt_zoomLabelled_iff`: levels taken as by a star.
* `TangleGeneral.Higher.isStarMember_zoomLabelled_iff`: **stars are kept.**
* `TangleGeneral.Higher.new_middle_zoomLabelled_iff`: **so is the new middle.**
-/

open Set Filter Canon.Bordism HigherBord
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Generation (AmbientMove BoxMove)
open TangleGeneral.Continuous
open CobordismGeneral (axisRestriction)
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)}

/-- The ends of the intervals pulled back. -/
theorem zoomIntervals_eq {d : ℕ} {K : Fin d → ℕ} {b a : (Fin (l + 1) → ℝ) → Fin d → ℝ}
    (hb : ContDiff ℝ ∞ b) (ha : ContDiff ℝ ∞ a) (hpos : ∀ w i, 0 < a w i)
    (I : ∀ i, IntSimplex (K i) l) (i : Fin d) (j : Fin (K i + 1)) (s : ExtSimplex l) :
    (zoomIntervals hb ha hpos I i).a j s = ((I i).a j s - b s.1 i) / a s.1 i ∧
      (zoomIntervals hb ha hpos I i).b j s = ((I i).b j s - b s.1 i) / a s.1 i := by
  have e : ∀ u, (boxZoom hb ha hpos).inv i s u = (u - b s.1 i) / a s.1 i := fun u ↦ by
    refine ((boxZoom hb ha hpos).strictMono i s).injective ?_
    rw [BoxMove.toFun_inv]
    simp only [boxZoom, BoxMove.zoom]
    field_simp [(hpos s.1 i).ne']
    ring
  exact ⟨e _, e _⟩

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {K : Fin (k + (n + 1)) → ℕ} {b a : (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  (hb : ContDiff ℝ ∞ b) (ha : ContDiff ℝ ∞ a) (hpos : ∀ w i, 0 < a w i)
  (ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l)
  (act : C((EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) × ExtSimplex l) × Mark k n, Mark k n))
  {x₀ : ExtSimplex l → ℝ}
  (hax : ∀ s (i : Fin (k + n)), (i : ℕ) + 1 = k + n → b s.1 i.castSucc = x₀ s)
  (hc : HasMemberCharts ρ.toPBordSimplex p)

include hax hc

/-- **All members of the zoomed family have charts.** -/
theorem hasMemberCharts_zoomLabelled :
    HasMemberCharts (zoomValued hb ha hpos act ρ).toPBordSimplex p := fun s ↦ by
  obtain ⟨dom, φ, F, sh, h⟩ := hc s
  exact ⟨_, _, _, _, isBirthChart_zoomLabelled hb ha hpos ρ h (hax s) act⟩

variable (hn : 1 ≤ n) {s : ExtSimplex l} {Y : ℝ}
include hn

/-- **The fold of the zoomed member** lies over that of the member. -/
theorem mem_foldSet_zoomLabelled_iff :
    Y ∈ foldSet (zoomValued hb ha hpos act ρ).toPBordSimplex s ↔
      x₀ s + a s.1 (axisDir k n) * Y ∈ foldSet ρ.toPBordSimplex s := by
  obtain ⟨dom, φ, F, sh, h⟩ := hc s
  rw [mem_foldSet_iff hn (isBirthChart_zoomLabelled hb ha hpos ρ h (hax s) act),
    mem_foldSet_iff hn h, mem_inter_iff, mem_preimage, zoomCoords,
    single_add_mul_single, zoomRatio_self hn]
  refine ⟨And.left, fun hY ↦ ⟨hY, ?_⟩⟩
  simp only [mem_ofPred_eq, zoomCoords, single_add_mul_single, zoomRatio_self hn]
  have hM := (h.mem_iff _ (ExtSimplex.vertex 0)).2 ⟨_, hY, rfl⟩
  refine (mem_boxFamily_zoomIntervals hb ha hpos ρ.I
    ((0 : Fin 0 → ℝ), _, s)).2 ?_
  rw [AmbientMove.pullback_eq_timesAt, AmbientMove.timesAt_invTimesAt]
  exact ρ.subset_box _ hM

/-- **Its values** are those of the member, moved and rescaled. -/
theorem foldValue_zoomLabelled_eventuallyEq (hY : Y ∈ foldSet
    (zoomValued hb ha hpos act ρ).toPBordSimplex s) :
    (fun Z ↦ foldValue (zoomValued hb ha hpos act ρ).toPBordSimplex (Z, s))
      =ᶠ[𝓝 Y] fun Z ↦ (a s.1 (Fin.last (k + n)))⁻¹ *
        (foldValue ρ.toPBordSimplex (x₀ s + a s.1 (axisDir k n) * Z, s) -
          b s.1 (Fin.last (k + n))) := by
  have hY' := (mem_foldSet_zoomLabelled_iff hb ha hpos ρ act hax hc hn).1 hY
  obtain ⟨dom, φ, F, sh, h⟩ := hc s
  refine (foldValue_eventuallyEq (isBirthChart_zoomLabelled hb ha hpos ρ h
    (hax s) act) hY hn).trans ?_
  rw [axisRestriction_zoomHeight, zoomRatio_self hn]
  filter_upwards [(show Continuous fun Z ↦ x₀ s + a s.1 (axisDir k n) * Z by
      fun_prop).continuousAt.eventually
    (foldValue_eventuallyEq h hY' hn)] with Z hZ
  rw [hZ]

/-- The slopes go along with positive factors. -/
theorem deriv_foldValue_zoomLabelled (hY : Y ∈ foldSet
    (zoomValued hb ha hpos act ρ).toPBordSimplex s) :
    deriv (fun Z ↦
        foldValue (zoomValued hb ha hpos act ρ).toPBordSimplex (Z, s)) Y =
      (a s.1 (Fin.last (k + n)))⁻¹ * a s.1 (axisDir k n) *
        deriv (fun Z ↦ foldValue ρ.toPBordSimplex (Z, s)) (x₀ s + a s.1 (axisDir k n) * Y) := by
  rw [(foldValue_zoomLabelled_eventuallyEq hb ha hpos ρ act hax hc hn hY).deriv_eq,
    deriv_const_mul_field, deriv_sub_const,
    deriv_comp_mul_left (a s.1 (axisDir k n)) (fun Z ↦ foldValue ρ.toPBordSimplex (x₀ s + Z, s)),
    deriv_comp_const_add (fun Z ↦ foldValue ρ.toPBordSimplex (Z, s))]
  simp only [smul_eq_mul]
  ring

/-- **A level is taken as by a star** when the member takes the level before so. -/
theorem risesAt_zoomLabelled_iff {v : ℝ} :
    RisesAt (zoomValued hb ha hpos act ρ).toPBordSimplex s v ↔
      RisesAt ρ.toPBordSimplex s (b s.1 (Fin.last (k + n)) + a s.1 (Fin.last (k + n)) * v) := by
  let e : ℝ ≃ ℝ := (Equiv.mulLeft₀ (a s.1 (axisDir k n)) (hpos s.1 (axisDir k n)).ne').trans
    (Equiv.addLeft (x₀ s))
  have he : ∀ Z, e Z = x₀ s + a s.1 (axisDir k n) * Z := fun _ ↦ rfl
  have hiff : ∀ Z, Z ∈ foldSet (zoomValued hb ha hpos act ρ).toPBordSimplex s →
      (foldValue (zoomValued hb ha hpos act ρ).toPBordSimplex (Z, s) = v ↔
        foldValue ρ.toPBordSimplex (e Z, s) =
          b s.1 (Fin.last (k + n)) + a s.1 (Fin.last (k + n)) * v) :=
    fun Z hZ ↦ by
      rw [show foldValue (zoomValued hb ha hpos act ρ).toPBordSimplex (Z, s) = _
        from (foldValue_zoomLabelled_eventuallyEq hb ha hpos ρ act hax hc hn
          hZ).self_of_nhds, he, inv_mul_eq_iff_eq_mul₀ (hpos s.1 (Fin.last (k + n))).ne',
        sub_eq_iff_eq_add']
  have hset : ∀ Z, Z ∈ foldSet (zoomValued hb ha hpos act ρ).toPBordSimplex s ↔
      e Z ∈ foldSet ρ.toPBordSimplex s :=
    fun Z ↦ mem_foldSet_zoomLabelled_iff hb ha hpos ρ act hax hc hn
  have hd : ∀ Z, Z ∈ foldSet (zoomValued hb ha hpos act ρ).toPBordSimplex s →
      (0 < deriv (fun Z ↦ foldValue (zoomValued hb ha hpos act ρ).toPBordSimplex
        (Z, s)) Z ↔
        0 < deriv (fun Z ↦ foldValue ρ.toPBordSimplex (Z, s)) (e Z)) := fun Z hZ ↦ by
    rw [deriv_foldValue_zoomLabelled hb ha hpos ρ act hax hc hn hZ, he]
    exact mul_pos_iff_of_pos_left (mul_pos (inv_pos.2 (hpos s.1 (Fin.last (k + n))))
      (hpos s.1 (axisDir k n)))
  refine and_congr (e.existsUnique_congr fun {Z} ↦ ?_) (e.forall_congr fun {Z} ↦ ?_)
  · exact ⟨fun ⟨hZ, hv⟩ ↦ ⟨(hset Z).1 hZ, (hiff Z hZ).1 hv⟩,
      fun ⟨hZ, hv⟩ ↦ ⟨(hset Z).2 hZ, (hiff Z ((hset Z).2 hZ)).2 hv⟩⟩
  · exact ⟨fun h hZ hv ↦ (hd Z ((hset Z).2 hZ)).1
        (h ((hset Z).2 hZ) ((hiff Z ((hset Z).2 hZ)).2 hv)),
      fun h hZ hv ↦ (hd Z hZ).2 (h ((hset Z).1 hZ) ((hiff Z hZ).1 hv))⟩

/-- **The zoomed member is a star exactly when the member is.** -/
theorem isStarMember_zoomLabelled_iff :
    IsStarMember (simplexMembers (zoomValued hb ha hpos act ρ) s) ↔
      IsStarMember (simplexMembers ρ s) := by
  have hc' := hasMemberCharts_zoomLabelled hb ha hpos ρ act hax hc
  rw [isStarMember_simplexMembers_iff _
    (zoomValued hb ha hpos act ρ).toPBordSimplex
      (inter_eq_left.2 (zoomValued hb ha hpos act ρ).subset_box).symm
      (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl) (fun _ _ ↦ rfl) hn hc' s,
    isStarMember_simplexMembers_iff _ ρ.toPBordSimplex (inter_eq_left.2 ρ.subset_box).symm
      (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl) (fun _ _ ↦ rfl) hn hc s,
    hc'.isStarAt_iff_centre hn, hc.isStarAt_iff_centre hn]
  refine forall_congr' fun j ↦ ?_
  rw [risesAt_zoomLabelled_iff hb ha hpos ρ act hax hc hn]
  obtain ⟨ea, eb⟩ := zoomIntervals_eq hb ha hpos ρ.I (Fin.last (k + n)) j s
  show RisesAt ρ.toPBordSimplex s (_ + _ * (((zoomIntervals hb ha hpos ρ.I _).a j s +
    (zoomIntervals hb ha hpos ρ.I _).b j s) / 2)) ↔ _
  rw [ea, eb]
  refine iff_of_eq (congrArg _ ?_)
  field_simp [(hpos s.1 (Fin.last (k + n))).ne']
  ring

/-- **A family of stars is new in the middle exactly when the zoomed family is.** -/
theorem new_middle_zoomLabelled_iff
    (hall : ∀ s, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 2)) (simplexMembers ρ s))
    (hall' : ∀ s, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 2))
      (simplexMembers (zoomValued hb ha hpos act ρ) s))
    (hstar : ∀ s, IsStarAt ρ.toPBordSimplex s) :
    ((∀ s, IsMarkedAt (middleCondition k n ((p : ℕ) + 1))
        (simplexMembers (zoomValued hb ha hpos act ρ) s)) ∧
      ¬ ∀ s, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 1))
        (simplexMembers (zoomValued hb ha hpos act ρ) s)) ↔
    (∀ s, IsMarkedAt (middleCondition k n ((p : ℕ) + 1)) (simplexMembers ρ s)) ∧
      ¬ ∀ s, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 1)) (simplexMembers ρ s) := by
  have hc' := hasMemberCharts_zoomLabelled hb ha hpos ρ act hax hc
  have hstar' : ∀ s, IsStarAt (zoomValued hb ha hpos act ρ).toPBordSimplex s :=
    fun s ↦
    (isStarMember_simplexMembers_iff _
      (zoomValued hb ha hpos act ρ).toPBordSimplex
      (inter_eq_left.2 (zoomValued hb ha hpos act ρ).subset_box).symm
      (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl) (fun _ _ ↦ rfl) hn hc' s).1
      ((isStarMember_zoomLabelled_iff hb ha hpos ρ act hax hc hn).2
        ((isStarMember_simplexMembers_iff _ ρ.toPBordSimplex
          (inter_eq_left.2 ρ.subset_box).symm (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl)
          (fun _ _ ↦ rfl) hn hc s).2 (hstar s)))
  rw [new_middle_iff (zoomValued hb ha hpos act ρ) hn hc' hall' hstar',
    new_middle_iff ρ hn hc hall hstar]
  refine forall_congr' fun t ↦ ?_
  have hpos' : 0 < (a t.1 (Fin.last (k + n)))⁻¹ * a t.1 (axisDir k n) :=
    mul_pos (inv_pos.2 (hpos t.1 (Fin.last (k + n)))) (hpos t.1 (axisDir k n))
  constructor
  · rintro ⟨Y, hY, hd⟩
    rw [deriv_foldValue_zoomLabelled hb ha hpos ρ act hax hc hn hY,
      ← not_le, mul_nonneg_iff_of_pos_left hpos', not_le] at hd
    exact ⟨_, (mem_foldSet_zoomLabelled_iff hb ha hpos ρ act hax hc hn).1 hY, hd⟩
  · rintro ⟨Z, hZ, hd⟩
    have e : x₀ t + a t.1 (axisDir k n) * ((Z - x₀ t) / a t.1 (axisDir k n)) = Z := by
      field_simp [(hpos t.1 (axisDir k n)).ne']
      ring
    rw [← e] at hZ hd
    have hY := (mem_foldSet_zoomLabelled_iff hb ha hpos ρ act hax hc hn).2 hZ
    refine ⟨_, hY, ?_⟩
    rw [deriv_foldValue_zoomLabelled hb ha hpos ρ act hax hc hn hY]
    exact mul_neg_of_pos_of_neg hpos' hd

end TangleGeneral.Higher
