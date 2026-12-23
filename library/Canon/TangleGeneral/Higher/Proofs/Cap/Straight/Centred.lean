import Canon.TangleGeneral.Higher.Proofs.Cap.Straight.Planes

/-!
# Straightened small bowls are families of bowls

At every progress the members of a straightening have their lowest points at the moved centres and
no other horizontal points, the paraboloid is under them, and the sides of the centres are those
of the selection.  Where the first stage has not started they are the members of the small bowl.

## Main results

* `TangleGeneral.Higher.StraightBowl.mem_verticalSpace_straighten_iff`: the vertical vectors.
* `TangleGeneral.Higher.StraightBowl.paraboloid_le`: the paraboloid is under the family.
* `TangleGeneral.Higher.StraightBowl.side_centreAt`: the sides of the moved centres.
* `TangleGeneral.Higher.StraightBowl.isBowlFamily_straighten`: families of bowls.
* `TangleGeneral.Higher.StraightBowl.mem_straighten_iff_of_step_zero`: the members at the start.
-/

open Set Filter Function HigherBord HigherTangle
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher.StraightBowl

variable {k n : ℕ} {K : Fin (k + (n + 1)) → ℕ}
  {g : ∀ i, Fin (K i + 1) →o Fin (capLengths k n i + 1)} {l : ℕ} (B : StraightBowl g l)
  (ξ : Progress l)

/-- The coordinates of a point of a straightening occur, and give the point. -/
theorem coord_spec_of_mem {x : Total 0 (k + (n + 1)) l} (hx : x ∈ (B.straighten ξ).M) :
    B.InDom ξ (B.coord ξ x.2.1 x.2.2) x.2.2 ∧
      x.2.1 = B.point ξ (B.coord ξ x.2.1 x.2.2) x.2.2 :=
  ((B.mem_carrierIn_iff ξ x).1 hx).2

/-- **The vertical vectors of a straightening** are the values of the sheared frames. -/
theorem mem_verticalSpace_straighten_iff {x : Total 0 (k + (n + 1)) l}
    (hx : x ∈ (B.straighten ξ).M) (v : (Fin 0 → ℝ) × (Fin (k + (n + 1)) → ℝ)) :
    v ∈ verticalSpace (B.straighten ξ).M x ↔
      ∃ w, v.2 = (B.frame x.2.2 + B.dispSlope ξ (B.coord ξ x.2.1 x.2.2) x.2.2) w := by
  have he : ∀ u : (Fin 0 → ℝ) × (Fin (k + (n + 1)) → ℝ),
      euclid 0 (k + (n + 1)) u = euclidVectorL _ u.2 := fun u ↦ by
    ext (i | i)
    exacts [i.elim0, rfl]
  have hpl := (B.straighten ξ).tangentSpace_fibre_eq hx
  let p : (B.graph ξ).Points (B.intervalsAt ξ) :=
    ⟨(euclid 0 (k + (n + 1)) (x.1, x.2.1), x.2.2), euclid_mem_fibre hx⟩
  have hfib : tangentSpace (fibre (B.straighten ξ).M x.2.2)
      (euclid 0 (k + (n + 1)) (x.1, x.2.1)) =
        ((euclidVectorL (k + (n + 1))).comp ((B.graph ξ).tangentAt p)).range :=
    ((B.graph ξ).fibreEquation p).2
  have htan : (B.graph ξ).tangentAt p =
      B.frame x.2.2 + B.dispSlope ξ (B.coord ξ x.2.1 x.2.2) x.2.2 := by
    show (B.graph ξ).tangentMap ((B.graph ξ).param (x.2.1, x.2.2.1)) = _
    exact B.tangentMap_graph ξ (B.coord_spec_of_mem ξ hx).1
  rw [hfib, htan] at hpl
  constructor
  · intro hv
    have hm : euclid 0 (k + (n + 1)) v ∈ verticalPlane (B.straighten ξ).M x := ⟨v, hv, rfl⟩
    rw [← hpl] at hm
    obtain ⟨w, hw⟩ := hm
    exact ⟨w, euclidVectorL_injective _ ((he v).symm.trans hw.symm)⟩
  · rintro ⟨w, hw⟩
    have hm : euclid 0 (k + (n + 1)) v ∈ verticalPlane (B.straighten ξ).M x := by
      rw [← hpl, he, hw]
      exact ⟨w, rfl⟩
    rw [mem_verticalPlane_iff] at hm
    simpa using hm

/-- A vertical vector without coordinates along the plane at the centre vanishes. -/
theorem eq_zero_of_leftInverse {x : Total 0 (k + (n + 1)) l} (hx : x ∈ (B.straighten ξ).M)
    {v : (Fin 0 → ℝ) × (Fin (k + (n + 1)) → ℝ)} (hv : v ∈ verticalSpace (B.straighten ξ).M x)
    (h : leftInverse (B.frame x.2.2) v.2 = 0) : v = 0 := by
  obtain ⟨w, hw⟩ := (B.mem_verticalSpace_straighten_iff ξ hx v).1 hv
  have hd := (B.coord_spec_of_mem ξ hx).1
  rw [hw, add_apply, map_add, B.framed.leftInverse_frame,
    B.leftInverse_dispSlope ξ hd, add_zero] at h
  refine Prod.ext (Subsingleton.elim _ _) ?_
  rw [hw, h, map_zero]
  rfl

/-- **The paraboloid is under the straightened family.** -/
theorem paraboloid_le {x : Total 0 (k + (n + 1)) l} (hx : x ∈ (B.straighten ξ).M) :
    B.centreAt ξ x.2.2 (Fin.last (k + n)) +
        ξ.step 0 x.2.2 * B.sizeAt ξ x.2.2 * sqLength (B.frame x.2.2 (B.coord ξ x.2.1 x.2.2)) ≤
      x.2.1 (Fin.last (k + n)) := by
  obtain ⟨hd, he⟩ := B.coord_spec_of_mem ξ hx
  have h := congrFun he (Fin.last (k + n))
  rw [B.point_last] at h
  have := B.flattened_nonneg ξ hd
  simp only [centreAt, Pi.smul_apply, smul_eq_mul]
  linarith

/-- **The sides of the moved centres** are those of the selection. -/
theorem side_centreAt (i : Fin (k + (n + 1))) (j : Fin (K i + 1)) (s : ExtSimplex l) :
    ((g i j : ℕ) = 0 → (B.intervalsAt ξ i).b j s < B.centreAt ξ s i) ∧
      ((g i j : ℕ) = 1 → B.centreAt ξ s i < (B.intervalsAt ξ i).a j s) := by
  obtain ⟨h₀, h₁⟩ := ξ.mem_Icc 3 s
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · have hb := (B.side i j s).1 hg
    simp only [intervalsAt, blendIntervals, IntSimplex.reindex_b, standardIntervals, centreAt,
      Pi.smul_apply, smul_eq_mul, hg, Nat.cast_zero]
    rcases h₀.eq_or_lt with e | e
    · rw [← e]
      linarith
    · nlinarith [mul_le_mul_of_nonneg_left hb.le (sub_nonneg.2 h₁)]
  · have ha := (B.side i j s).2 hg
    simp only [intervalsAt, blendIntervals, IntSimplex.reindex_a, standardIntervals, centreAt,
      Pi.smul_apply, smul_eq_mul, hg, Nat.cast_one]
    rcases h₀.eq_or_lt with e | e
    · rw [← e]
      linarith
    · nlinarith [mul_le_mul_of_nonneg_left ha.le (sub_nonneg.2 h₁)]

/-- The moved centres are in the moved boxes. -/
theorem centreAt_mem_box (s : ExtSimplex l) :
    (B.centreAt ξ s, s) ∈ boxFamily (B.intervalsAt ξ) := fun i ↦ by
  have hc := B.framed.mem_box s i
  constructor
  · rcases selection_cases (g := g) i 0 with e | e
    · exact ((B.intervalsAt ξ i).lt 0 s).trans ((B.side_centreAt ξ i 0 s).1 e)
    · exact absurd ((B.side i 0 s).2 e) hc.1.not_gt
  · rcases selection_cases (g := g) i (Fin.last _) with e | e
    · exact absurd ((B.side i (Fin.last _) s).1 e) hc.2.not_gt
    · exact ((B.side_centreAt ξ i (Fin.last _) s).2 e).trans ((B.intervalsAt ξ i).lt _ s)

/-- The moved centres are the points over zero coordinates. -/
theorem point_zero (s : ExtSimplex l) : B.point ξ 0 s = B.centreAt ξ s := by
  simp [point, disp, rest, B.framed.footLift_zero, sqLength]

/-- **A straightening is a family of bowls** at the moved centres. -/
theorem isBowlFamily_straighten :
    IsBowlFamily (d := k + n) (B.straighten ξ).toPBordSimplex (B.centreAt ξ) where
  smooth i := ((ExtSimplex.isSmooth_const 1).sub (ξ.smooth 3)).mul (B.framed.smooth i)
  mem s := by
    refine (B.mem_carrierIn_iff ξ _).2 ⟨B.centreAt_mem_box ξ s, ?_⟩
    have h : B.coord ξ (B.centreAt ξ s) s = 0 := by simp [coord]
    rw [h, B.point_zero]
    exact ⟨Or.inl (B.framed.zero_mem_footRegion _), rfl⟩
  le x hx := by
    refine le_trans ?_ (B.paraboloid_le ξ hx)
    have := B.three_lt_sizeAt ξ x.2.2
    exact le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (ξ.mem_Icc 0 _).1 (by linarith)) (sqLength_nonneg _))
  eq_of_horizontal x hx hh := by
    obtain ⟨hd, he⟩ := B.coord_spec_of_mem ξ hx
    by_cases hv : B.coord ξ x.2.1 x.2.2 = 0
    · rw [he, hv, B.point_zero]
    · refine absurd (hh ((0 : Fin 0 → ℝ), _)
        ((B.mem_verticalSpace_straighten_iff ξ hx _).2 ⟨B.coord ξ x.2.1 x.2.2, rfl⟩)) ?_
      exact (B.rise_pos ξ hd hv).ne'

/-- **Where the first stage has not started the members are those of the small bowl.** -/
theorem mem_straighten_iff_of_step_zero {s : ExtSimplex l} (h : ξ.step 0 s = 0)
    (w : Fin (k + (n + 1)) → ℝ) :
    ((0 : Fin 0 → ℝ), w, s) ∈ (B.straighten ξ).M ↔
      ((0 : Fin 0 → ℝ), w, s) ∈ B.tangle.M := by
  have hne : ξ.step 0 s ≠ 1 := by rw [h]; exact zero_ne_one
  have h₁ := ξ.chain 0 1 s (by decide) hne
  have h₃ := ξ.chain 0 3 s (by decide) hne
  have hbox : (w, s) ∈ boxFamily (B.intervalsAt ξ) ↔ (w, s) ∈ boxFamily B.tangle.I :=
    forall_congr' fun i ↦ by simp [intervalsAt, blendIntervals, h₃]
  have hcoord : B.coord ξ w s = planeFoot B.centre B.frame ((0 : Fin 0 → ℝ), w, s) := by
    simp [coord, centreAt, planeFoot, h₃]
  have hpoint : ∀ v, B.point ξ v s =
      footLift B.tangle.toPBordSimplex B.centre B.frame (v, s.1) := fun v ↦ by
    simp [point, centreAt, disp, rest, h, h₁, h₃]
  have hdom : ∀ v, B.InDom ξ v s ↔
      (v, s.1) ∈ footRegion B.tangle.toPBordSimplex B.centre B.frame := fun v ↦ by
    simp [InDom, h₃]
  show ((0 : Fin 0 → ℝ), w, s) ∈ (B.graph ξ).carrierIn (B.intervalsAt ξ) ↔ _
  rw [B.mem_carrierIn_iff, hbox, hcoord, hdom, hpoint, B.framed.mem_iff]
  exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨B.tangle.subset_box _ ((B.framed.mem_iff _).2 h'), h'⟩⟩

end TangleGeneral.Higher.StraightBowl
