import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.MonotoneArcs
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsGraph
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.Chains
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.View

/-!
# The branches of the drawing of two nested pants

Seen in the box, each strand of two nested round pants that is present, its degree not being zero,
is a branch: the height in the drawing falls as the height in the nesting rises, and the order from
left to right is opposite to that of the abscissas.

## Main definitions

* `Canon.RoundPants.strandDegree`, `Canon.RoundPants.nestBranch`.

## Main results

* `Canon.RoundPants.nestBranch_lt`: the order of the branches.
-/

noncomputable section

open Set Function

namespace Canon.RoundPants

open Skein (Branch)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable (σ : Bool) (k l p : ℤ)

/-- The degrees at the left and right holes of the outer pants, the inner ones on the left for
`true`. -/
def outerDegrees : ℤ × ℤ := bif σ then (k + l, p) else (k, l + p)

/-- The degrees at the two holes of the inner pants. -/
def innerDegrees : ℤ × ℤ := bif σ then (k, l) else (l, p)

/-- The distance from the axis of the upper ports of the outer pants. -/
def outerOffset : ℝ := offset (outerDegrees σ k l p).1 (outerDegrees σ k l p).2

/-- The distance from their axis of the upper ports of the inner pants, before they are shrunk. -/
def innerOffset : ℝ := offset (innerDegrees σ k l p).1 (innerDegrees σ k l p).2

/-- The degree of the arc of a branchlet of the inner (`true`) or outer pants. -/
def branchletDegree : Bool × Fin 7 → ℤ
  | (false, j) => legDegree (outerDegrees σ k l p).1 (outerDegrees σ k l p).2 (arcAt j)
  | (true, i) => legDegree (innerDegrees σ k l p).1 (innerDegrees σ k l p).2 (arcAt i)

/-- The degree of a strand, one for those of the colour `V₀`. -/
def strandDegree : NestStrand → ℤ
  | .inl j => branchletDegree σ k l p (false, j)
  | .inr q => branchletDegree σ k l p (true, innerAt q)

theorem branchletDegree_follow (s : NestStrand) (z : ℝ) :
    branchletDegree σ k l p (follow σ s z) = strandDegree σ k l p s := by
  rcases s with j | q
  · simp only [follow, strandDegree]
    split_ifs
    · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;> cases σ <;>
        simp [under, branchletDegree, outerDegrees, innerDegrees, arcAt, legDegree]
    · rfl
  · rfl

variable (r : ℕ) [r.AtLeastTwo]

/-- The colour of the arc of a branchlet. -/
def branchletColour : Bool × Fin 7 → UnrolledWeightModule r
  | (false, j) => colour (outerDegrees σ k l p).1 (outerDegrees σ k l p).2 r (arcAt j)
  | (true, i) => colour (innerDegrees σ k l p).1 (innerDegrees σ k l p).2 r (arcAt i)

/-- The colour of a strand. -/
def strandColour : NestStrand → UnrolledWeightModule r
  | .inl j => branchletColour σ k l p r (false, j)
  | .inr q => branchletColour σ k l p r (true, innerAt q)

/-- The direction of a strand: whether the height in the nesting rises along it. -/
def strandRises : NestStrand → Bool
  | .inl j => rises j
  | .inr q => rises (innerAt q)

/-- The height in the nesting of a height in the drawing. -/
def preHeight (y : ℝ) : ℝ := 38 / 25 - 69 / 50 * y

theorem preHeight_viewY (z : ℝ) : preHeight (viewY z) = z := by
  simp only [preHeight, viewY]; ring

theorem viewY_preHeight (y : ℝ) : viewY (preHeight y) = y := by
  simp only [preHeight, viewY]; ring

theorem strictAnti_viewY : StrictAnti viewY := fun a b h ↦ by
  simp only [viewY]; linarith

/-- The point of a strand at a height of the drawing. -/
def strandPoint (s : NestStrand) (y : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[viewX σ (chainX σ (outerOffset σ k l p) (innerOffset σ k l p) s (preHeight y)) (preHeight y),
    y, 0]

theorem nestView_chain (s : NestStrand) (z : ℝ) :
    nestView σ (planePoint (chainX σ (outerOffset σ k l p) (innerOffset σ k l p) s z) z) =
      strandPoint σ k l p s (viewY z) := by
  rw [nestView_planePoint, strandPoint, preHeight_viewY]

/-- The strands that are present. -/
abbrev PresentStrand : Type := {s : NestStrand // strandDegree σ k l p s ≠ 0}

/-- The branch of a present strand in the cube, upwards where the height in the nesting falls. -/
def nestBranch (s : PresentStrand σ k l p) : Branch (UnrolledWeightModule r) where
  tip := (strandColour σ k l p r s.1, !strandRises s.1)
  lo := max (-1) (viewY (chainHi s.1))
  hi := min 1 (viewY (chainLo σ s.1))
  point := strandPoint σ k l p s.1

theorem viewY_mem_iff {z : ℝ} : viewY z ∈ Icc (-1 : ℝ) 1 ↔ z ∈ Icc (7 / 50 : ℝ) (29 / 10) := by
  simp only [viewY, mem_Icc]
  constructor <;> intro h <;> constructor <;> linarith

theorem mem_nestBranch {s : PresentStrand σ k l p} {y : ℝ}
    (hy : y ∈ Icc (nestBranch σ k l p r s).lo (nestBranch σ k l p r s).hi) :
    preHeight y ∈ Icc (chainLo σ s.1) (chainHi s.1) ∧
      preHeight y ∈ Icc (7 / 50 : ℝ) (29 / 10) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ :
      (-1 ≤ y ∧ viewY (chainHi s.1) ≤ y) ∧ y ≤ 1 ∧ y ≤ viewY (chainLo σ s.1) :=
    ⟨max_le_iff.1 hy.1, le_min_iff.1 hy.2⟩
  refine ⟨⟨?_, ?_⟩, viewY_mem_iff.1 (by rw [viewY_preHeight]; exact ⟨h1, h3⟩)⟩ <;>
    (simp only [viewY, preHeight] at h2 h4 ⊢; linarith)

theorem nestBranch_point_one (s : PresentStrand σ k l p) (y : ℝ) :
    (nestBranch σ k l p r s).point y 1 = y := by
  simp [nestBranch, strandPoint]

theorem offsets_mem :
    outerOffset σ k l p ∈ Icc 0 portOffset ∧ innerOffset σ k l p ∈ Icc 0 portOffset :=
  ⟨offset_mem _ _, offset_mem _ _⟩

theorem continuousOn_nestBranch (s : PresentStrand σ k l p) :
    ContinuousOn (nestBranch σ k l p r s).point
      (Icc (nestBranch σ k l p r s).lo (nestBranch σ k l p r s).hi) := by
  have hp : Continuous preHeight := by unfold preHeight; fun_prop
  have h := (continuousOn_chainX (σ := σ) (δ' := innerOffset σ k l p)
    (offsets_mem σ k l p).1 s.1).comp hp.continuousOn
      fun y (hy : y ∈ Icc (nestBranch σ k l p r s).lo (nestBranch σ k l p r s).hi) ↦
        (mem_nestBranch σ k l p r hy).1
  have h2 := (continuous_viewX σ).comp_continuousOn (h.prodMk hp.continuousOn)
  refine (PiLp.continuous_toLp 2 fun _ : Fin 3 ↦ ℝ).comp_continuousOn
    (continuousOn_pi.2 fun i ↦ ?_)
  fin_cases i
  exacts [h2, continuousOn_id, continuousOn_const]

/-- The lower left corner in the drawing of the coupon of the outer pants, `10/79` wide and `25/69`
high. -/
def outerCorner : EuclideanSpace ℝ (Fin 3) := !₂[-(5 / 79), viewY (11 / 4), 0]

/-- The lower left corner in the drawing of the coupon of the inner pants, `5/158` wide and
`25/276` high. -/
def innerCorner : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(20 / 79) * (holeCentre σ + 1 / 16), viewY (11 / 16), 0]

/-- The label of the coupon of the outer pants. -/
abbrev outerLabel : CouponLabel (UnrolledWeightModule r)
    (CouponColour (UnrolledWeightModule r)) :=
  label (outerDegrees σ k l p).1 (outerDegrees σ k l p).2 r

/-- The label of the coupon of the inner pants. -/
abbrev innerLabel : CouponLabel (UnrolledWeightModule r)
    (CouponColour (UnrolledWeightModule r)) :=
  label (innerDegrees σ k l p).1 (innerDegrees σ k l p).2 r

variable {σ k l p r}

/-- Only the halves of the arches follow the halves of an arch. -/
theorem eq_of_follow_arch {s : NestStrand} {z : ℝ} {b : Bool} {i : Fin 7}
    (hi : i = 2 ∨ i = 4) (h : follow σ s z = (b, i)) :
    s = bif b then (if i = 2 then .inr 1 else .inr 2) else .inl i := by
  rcases s with j | q
  · simp only [follow] at h
    split_ifs at h
    · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;> cases σ <;>
        simp [under] at h <;> obtain ⟨rfl, rfl⟩ := h <;> first | exact absurd hi (by decide) | rfl
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      rfl
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    obtain rfl | rfl | rfl | rfl := fin_four q <;>
      simp [follow, innerAt] at hi ⊢

/-- Over a height of both the branches are in the order opposite to that of their ranks, save
where the halves of an arch meet. -/
theorem nestBranch_lt {s s' : PresentStrand σ k l p} (hr : rank σ s'.1 < rank σ s.1) {y : ℝ}
    (hy : y ∈ Icc (nestBranch σ k l p r s).lo (nestBranch σ k l p r s).hi)
    (hy' : y ∈ Icc (nestBranch σ k l p r s').lo (nestBranch σ k l p r s').hi)
    (htop : s.1 = .inl 4 ∧ s'.1 = .inl 2 ∨ s.1 = .inr 2 ∧ s'.1 = .inr 1 →
      preHeight y < chainHi s.1) :
    (nestBranch σ k l p r s).point y 0 < (nestBranch σ k l p r s').point y 0 := by
  obtain ⟨hd, hd'⟩ := offsets_mem σ k l p
  have h := chainX_lt hd hd' (mem_nestBranch σ k l p r hy').1 (mem_nestBranch σ k l p r hy).1 hr
    (fun b e e' ↦ ?_) fun b e e' ↦ ?_
  · simpa [nestBranch, strandPoint] using strictAnti_viewX σ (preHeight y) h
  · have h4 := branchletDegree_follow σ k l p s'.1 (preHeight y)
    have h5 := branchletDegree_follow σ k l p s.1 (preHeight y)
    rw [e] at h4
    rw [e'] at h5
    have hs := s.2
    have hs' := s'.2
    rw [← h5] at hs
    rw [← h4] at hs'
    cases b
    all_goals
      simp [branchletDegree, arcAt, legDegree] at hs hs'
      exact (offset_pos _ _ ((mem_slots _ _).2 (by simpa [legDegree] using hs'))
        ((mem_slots _ _).2 (by simpa [legDegree] using hs)))
  · have h2 := eq_of_follow_arch (.inl rfl) e
    have h4 := eq_of_follow_arch (.inr rfl) e'
    cases b <;> simp at h2 h4 <;> simp [h2, h4, chainHi] at htop ⊢ <;> linarith

end Canon.RoundPants
