/-
The places of the points in the standard model of glueings round blocks.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.BlockGap
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.BlockPlacement
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.BlockSeam

/-!
# The model of a comb of pants

A fixed composite of dilations and rotations, the pants turn, carries the disc in which the seam
is not kept into the cap in which it is.  In the chart at the antipode of the first standard point
the points of the first piece lie in `(-1/4, 0]` and those of the second at `± 8 √3`; a placement
carries them to the standard points, and with the pants turn it gives the places of the next block.

## Main definitions and results

* `FarTopology.ConformalBlocks.BlockModel.pantsTurn`: the pants turn.
* `FarTopology.ConformalBlocks.BlockModel.IsLeg`: the map of a first piece with its places.
* `FarTopology.ConformalBlocks.BlockModel.IsPlaced`: a placement of a block of pants.
* `FarTopology.ConformalBlocks.BlockModel.exists_legs`: legs and placements of all sizes.
-/

open BordismB BordismB.MarkedSurface
open scoped Manifold ContDiff Topology
open Filter Set Metric

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace FarTopology.ConformalBlocks.BlockModel

/-- The place of the second point of the second piece. -/
def farPlace : ℝ :=
  8 * √3

/-- The pants turn. -/
def pantsTurn : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
    (ClosedOrientedManifold.sphere 2).carrier :=
  (dilation 0 (Real.log 8)).trans ((polarTurn (Real.pi / 2)).trans
    ((dilation 0 (Real.log √3)).trans ((polarTurn Real.pi).trans (dilation 0 (-Real.log 8)))))

/-- The inverse of the pants turn, step by step. -/
theorem pantsTurn_symm_apply (p : (ClosedOrientedManifold.sphere 2).carrier) :
    pantsTurn.symm p = dilation 0 (-Real.log 8) ((polarTurn (Real.pi / 2)).symm
      (dilation 0 (-Real.log √3) (polarTurn Real.pi (dilation 0 (Real.log 8) p)))) := by
  refine EquivLike.injective pantsTurn ?_
  rw [pantsTurn.apply_symm_apply]
  simp only [pantsTurn, Diffeomorph.coe_trans, Function.comp_apply]
  rw [show dilation 0 (-Real.log 8) = (dilation 0 (Real.log 8)).symm from
      Diffeomorph.ext fun q => (dilation_symm_apply 0 _ q).symm,
    show dilation 0 (-Real.log √3) = (dilation 0 (Real.log √3)).symm from
      Diffeomorph.ext fun q => (dilation_symm_apply 0 _ q).symm]
  simp [polarTurn_pi_polarTurn_pi]

/-- The pants turn is upright. -/
theorem isUpright_pantsTurn : IsUpright pantsTurn :=
  (isUpright_dilation _ _).trans ((isUpright_polarTurn _).trans ((isUpright_dilation _ _).trans
    ((isUpright_polarTurn _).trans (isUpright_dilation _ _))))

/-- The inverse of the pants turn is upright. -/
theorem isUpright_pantsTurn_symm : IsUpright pantsTurn.symm :=
  ((((isUpright_dilation_symm _ _).trans (isUpright_polarTurn_symm _)).trans
    (isUpright_dilation_symm _ _)).trans (isUpright_polarTurn_symm _)).trans
      (isUpright_dilation_symm _ _)

/-- A dilation about the first standard point in its chart. -/
theorem dilation_log_zero {a : ℝ} (ha : 0 < a) (z : ℂ) :
    dilation 0 (Real.log a) (equatorChart 0 z) = equatorChart 0 (z / a) := by
  rw [dilation_equatorChart, Real.exp_neg, Real.exp_log ha, Complex.ofReal_inv, div_eq_inv_mul]

/-- The opposite chart is that at the opposite angle. -/
theorem equatorChart_neg_pi (z : ℂ) : equatorChart (0 - Real.pi) z = equatorChart Real.pi z := by
  refine ((equatorChart_periodic z) (0 - Real.pi)).symm.trans ?_
  show equatorChart (0 - Real.pi + 2 * Real.pi) z = _
  congr 1
  ring

/-- A dilation about the first standard point in the opposite chart. -/
theorem dilation_log_pi {a : ℝ} (ha : 0 < a) (z : ℂ) :
    dilation 0 (Real.log a) (equatorChart Real.pi z) = equatorChart Real.pi (a * z) := by
  rw [← equatorChart_neg_pi, dilation_equatorChart_sub_pi, Real.exp_log ha, equatorChart_neg_pi]

/-- A quarter turn of the chart. -/
theorem polarTurn_quarter_zero {z : ℂ} (hz : z ≠ 1) :
    polarTurn (Real.pi / 2) (equatorChart 0 z) = equatorChart 0 ((z + 1) / (1 - z)) := by
  have h4 : Real.cos (Real.pi / 2 / 2) ≠ 0 := by
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four]
    positivity
  rw [polarTurn_equatorChart, equatorChart_change 0 (Real.pi / 2) 1 h4
    (by rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.tan_pi_div_four])
    (by simpa [sub_eq_zero] using hz.symm)]
  simp

/-- A quarter turn of the opposite chart. -/
theorem polarTurn_quarter_pi {z : ℂ} (hz : z ≠ -1) :
    polarTurn (Real.pi / 2) (equatorChart Real.pi z) = equatorChart 0 ((z - 1) / (1 + z)) := by
  have h4 : Real.cos (-(Real.pi / 2) / 2) ≠ 0 := by
    rw [show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring, Real.cos_neg, Real.cos_pi_div_four]
    positivity
  rw [polarTurn_equatorChart,
    show Real.pi + Real.pi / 2 = 0 + -(Real.pi / 2) + 2 * Real.pi by ring]
  refine (equatorChart_periodic z _).trans ?_
  show equatorChart (0 + -(Real.pi / 2)) z = _
  rw [equatorChart_change 0 (-(Real.pi / 2)) (-1) h4
    (by rw [show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring, Real.tan_neg, Real.tan_pi_div_four])
    (by push_cast; intro h; exact hz (by linear_combination h))]
  push_cast
  congr 1
  ring

/-- A quarter turn back of the first chart. -/
theorem polarTurn_quarter_symm {z : ℂ} (hz : z ≠ -1) :
    (polarTurn (Real.pi / 2)).symm (equatorChart Real.pi z) =
      equatorChart Real.pi ((z - 1) / (1 + z)) := by
  refine EquivLike.injective (polarTurn (Real.pi / 2)) ?_
  rw [(polarTurn _).apply_symm_apply]
  have h4 : Real.cos (-(Real.pi / 2) / 2) ≠ 0 := by
    rw [show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring, Real.cos_neg, Real.cos_pi_div_four]
    positivity
  rw [polarTurn_equatorChart]
  refine (congrArg (fun a => equatorChart a z) (show Real.pi = Real.pi + Real.pi / 2 +
    -(Real.pi / 2) by ring)).trans ?_
  rw [equatorChart_change _ (-(Real.pi / 2)) (-1) h4
    (by rw [show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring, Real.tan_neg, Real.tan_pi_div_four])
    (by push_cast; intro h; exact hz (by linear_combination h))]
  push_cast
  congr 1
  ring

/-- The end of the pants turn lands in the cap. -/
theorem pantsTurn_tail_mem {w : ℂ} (hw : ‖w‖ ≤ 2) :
    (polarTurn Real.pi).trans (dilation 0 (-Real.log 8))
      (dilation 0 (Real.log √3) (equatorChart 0 w)) ∈ farCap (1 / 2) := by
  rw [dilation_log_zero (by positivity)]
  show dilation 0 (-Real.log 8) (polarTurn Real.pi (equatorChart 0 _)) ∈ _
  rw [polarTurn_pi_zero, ← Real.log_inv, dilation_log_pi (by norm_num)]
  refine ⟨_, mem_ball_zero_iff.2 ?_, rfl⟩
  have h3 : 1 ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
  rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
    Real.norm_of_nonneg (by positivity)]
  calc (8 : ℝ)⁻¹ * (‖w‖ / √3) ≤ 8⁻¹ * ‖w‖ := by
        gcongr
        exact div_le_self (norm_nonneg _) h3
    _ < 1 / 2 := by linarith

/-- **The pants turn carries the disc outside the cap into it.** -/
theorem pantsTurn_mem {p : (ClosedOrientedManifold.sphere 2).carrier} (hp : p ∉ farCap (1 / 2)) :
    pantsTurn p ∈ farCap (1 / 2) := by
  obtain ⟨z, hz, rfl⟩ := exists_of_notMem_farCap (by norm_num) hp
  norm_num at hz
  have hs : ‖z / (8 : ℝ)‖ ≤ 1 / 4 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    linarith
  show (polarTurn Real.pi).trans (dilation 0 (-Real.log 8)) (dilation 0 (Real.log √3)
    (polarTurn (Real.pi / 2) (dilation 0 (Real.log 8) (equatorChart 0 z)))) ∈ _
  rw [dilation_log_zero (by norm_num), polarTurn_quarter_zero fun h => by
    rw [h, norm_one] at hs
    norm_num at hs]
  refine pantsTurn_tail_mem ?_
  have h1 : ‖z / (8 : ℝ) + 1‖ ≤ 5 / 4 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have h2 : 3 / 4 ≤ ‖1 - z / (8 : ℝ)‖ :=
    le_trans (by rw [norm_one]; linarith) (norm_sub_norm_le _ _)
  rw [norm_div, div_le_iff₀ (by linarith)]
  linarith

/-- The pants turn keeps the part of the cap which is after the antipode. -/
theorem pantsTurn_pi_mem {u : ℝ} (hu : 0 ≤ u) :
    pantsTurn (equatorChart Real.pi (u : ℂ)) ∈ farCap (1 / 2) := by
  show (polarTurn Real.pi).trans (dilation 0 (-Real.log 8)) (dilation 0 (Real.log √3)
    (polarTurn (Real.pi / 2) (dilation 0 (Real.log 8) (equatorChart Real.pi (u : ℂ))))) ∈ _
  rw [dilation_log_pi (by norm_num), ← Complex.ofReal_mul, polarTurn_quarter_pi fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith]
  refine pantsTurn_tail_mem ?_
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_add, ← Complex.ofReal_div,
    Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos (show (0 : ℝ) < 1 + 8 * u by positivity),
    div_le_iff₀ (by positivity)]
  rcases abs_cases (8 * u - 1) with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith

/-- The place which the pants turn sends to a given real place. -/
def pantsPlace (v : ℝ) : ℝ :=
  (v / farPlace - 1) / (8 * (1 + v / farPlace))

/-- The far place is positive. -/
theorem farPlace_pos : 0 < farPlace := by
  unfold farPlace
  positivity

/-- The far place is beyond the places of the first piece. -/
theorem eight_le_farPlace : 8 ≤ farPlace := by
  have := Real.one_le_sqrt.2 (show (1 : ℝ) ≤ 3 by norm_num)
  unfold farPlace
  linarith

/-- **The real places of the pants turn.** -/
theorem pantsTurn_pantsPlace {v : ℝ} (hv : -farPlace < v) :
    pantsTurn (equatorChart Real.pi (pantsPlace v : ℂ)) = equatorChart 0 (v : ℂ) := by
  refine EquivLike.injective pantsTurn.symm ?_
  rw [pantsTurn.symm_apply_apply, pantsTurn_symm_apply, dilation_log_zero (by norm_num),
    polarTurn_pi_zero, ← Real.log_inv √3, dilation_log_pi (by positivity)]
  have hs : -1 < v / farPlace := by
    rw [lt_div_iff₀ farPlace_pos]
    linarith
  have he : ((√3)⁻¹ : ℝ) * ((v : ℂ) / (8 : ℝ)) = ((v / farPlace : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, ← Complex.ofReal_mul]
    congr 1
    rw [farPlace]
    field_simp
  rw [he, polarTurn_quarter_symm fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith, ← Real.log_inv, dilation_log_pi (by norm_num)]
  congr 1
  rw [pantsPlace]
  have : (1 + ((v / farPlace : ℝ) : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
    linarith
  push_cast
  field_simp

/-- The places of the pants turn increase. -/
theorem strictMonoOn_pantsPlace : StrictMonoOn pantsPlace (Ioi (-farPlace)) := by
  intro a ha b hb hab
  have key : ∀ c : ℝ, -farPlace < c → pantsPlace c = 1 / 8 - 1 / (4 * (1 + c / farPlace)) := by
    intro c hc
    have : 0 < 1 + c / farPlace := by
      rw [← neg_lt_iff_pos_add', lt_div_iff₀ farPlace_pos]
      linarith
    rw [pantsPlace]
    generalize c / farPlace = s at this
    field_simp
    ring
  have h0 : 0 < 1 + a / farPlace := by
    rw [← neg_lt_iff_pos_add', lt_div_iff₀ farPlace_pos]
    linarith [mem_Ioi.1 ha]
  have h1 : a / farPlace < b / farPlace := div_lt_div_of_pos_right hab farPlace_pos
  rw [key a ha, key b hb]
  gcongr

/-- The places are continuous. -/
theorem continuousOn_pantsPlace : ContinuousOn pantsPlace (Ioi (-farPlace)) := by
  refine ((continuous_id.div_const _).sub continuous_const).continuousOn.div
    (continuous_const.mul (continuous_const.add (continuous_id.div_const _))).continuousOn
    fun c hc => ?_
  have : 0 < 1 + c / farPlace := by
    rw [← neg_lt_iff_pos_add', lt_div_iff₀ farPlace_pos]
    linarith [mem_Ioi.1 hc]
  positivity

/-- The far place comes from the antipode. -/
theorem pantsPlace_farPlace : pantsPlace farPlace = 0 := by
  simp [pantsPlace, farPlace_pos.ne']

/-- The places of a first piece give such places again. -/
theorem pantsPlace_mem {v : ℝ} (hv : v ∈ Ioc (-(1 / 4) : ℝ) 0) :
    pantsPlace v ∈ Ioo (-(1 / 4) : ℝ) 0 := by
  have hm : ∀ {c : ℝ}, -1 < c → c ∈ Ioi (-farPlace) := fun {c} hc => by
    rw [mem_Ioi]
    linarith [eight_le_farPlace]
  constructor
  · have h : pantsPlace (-1 / 4) < pantsPlace v :=
      strictMonoOn_pantsPlace (hm (by norm_num)) (hm (by linarith [hv.1])) (by linarith [hv.1])
    refine lt_of_le_of_lt ?_ h
    have h8 := eight_le_farPlace
    have hs : -(1 / 32) ≤ -1 / 4 / farPlace := by
      rw [le_div_iff₀ farPlace_pos]
      linarith
    have hs' : -1 / 4 / farPlace ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) farPlace_pos.le
    rw [pantsPlace, le_div_iff₀ (by linarith)]
    linarith
  · rw [← pantsPlace_farPlace]
    exact strictMonoOn_pantsPlace (hm (by linarith [hv.1]))
      (show -farPlace < farPlace by linarith [farPlace_pos]) (by linarith [hv.2, farPlace_pos])

/-- The centre of the chart of all places of a block of pants. -/
def modelAngle : ℝ :=
  Real.pi - 2 * Real.arctan (-(1 / 2))

/-- A place read in that chart. -/
def modelCoord (u : ℝ) : ℝ :=
  (2 * u - 1) / (2 + u)

/-- The chart of all places. -/
theorem equatorChart_modelAngle {z : ℂ} (hz : z ≠ -2) :
    equatorChart Real.pi z = equatorChart modelAngle ((2 * z - 1) / (2 + z)) := by
  have h2 : (2 : ℂ) + z ≠ 0 := fun h => hz (by linear_combination h)
  have hd : (2 * Real.arctan (-(1 / 2)) : ℝ) / 2 = Real.arctan (-(1 / 2)) := by ring
  conv_lhs => rw [show Real.pi = modelAngle + 2 * Real.arctan (-(1 / 2)) by rw [modelAngle]; ring]
  rw [equatorChart_change modelAngle _ (-(1 / 2)) (by rw [hd]; exact (Real.cos_arctan_pos _).ne')
    (by rw [hd, Real.tan_arctan]) (by push_cast; intro h; exact h2 (by linear_combination 2 * h))]
  congr 1
  push_cast
  have : (1 : ℂ) - -(1 / 2) * z ≠ 0 := fun h => h2 (by linear_combination 2 * h)
  rw [div_eq_div_iff this h2]
  ring

/-- The real places in that chart. -/
theorem equatorChart_modelCoord {u : ℝ} (hu : u ≠ -2) :
    equatorChart Real.pi (u : ℂ) = equatorChart modelAngle (modelCoord u : ℂ) := by
  rw [equatorChart_modelAngle (by exact_mod_cast hu)]
  simp [modelCoord]

/-- After the pole the places increase. -/
theorem strictMonoOn_modelCoord : StrictMonoOn modelCoord (Ioi (-2)) := by
  intro a ha b hb hab
  rw [mem_Ioi] at ha hb
  rw [modelCoord, modelCoord, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **The map of a first piece**: the first standard point goes to its last point, places in
`(-1/4, 0]` to the others, the last of them the antipode. -/
structure IsLeg (m : ℕ) (A : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
    (ClosedOrientedManifold.sphere 2).carrier) (u : Fin m → ℝ) : Prop where
  /-- The map is upright. -/
  upright : IsUpright A
  /-- The glued point. -/
  centre : A (equatorChart 0 0) = standardPoint (m + 1) (Fin.last m)
  /-- The other points. -/
  point : ∀ j, A (equatorChart Real.pi (u j : ℂ)) = standardPoint (m + 1) j.castSucc
  /-- They are in order. -/
  strictMono : StrictMono u
  /-- They are near the antipode, before it. -/
  mem : ∀ j, u j ∈ Ioc (-(1 / 4) : ℝ) 0
  /-- The last one is the antipode. -/
  last : ∀ j : Fin m, (j : ℕ) + 1 = m → u j = 0

/-- **A placement of a block of pants**: the places go to the standard points, the arcs between
those of the first piece to arcs, and the pants turn carries the arcs from the last of them on
into the cap. -/
structure IsPlaced (m : ℕ) (u : Fin m → ℝ) (f : (ClosedOrientedManifold.sphere 2).carrier
    ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (ClosedOrientedManifold.sphere 2).carrier) : Prop where
  /-- The placement is upright. -/
  upright : IsUpright f
  /-- The inverse is upright. -/
  upright_symm : IsUpright f.symm
  /-- The points of the first piece. -/
  left : ∀ j, f (equatorChart Real.pi (u j : ℂ)) = standardPoint (m + 2) (Fin.castAdd 2 j)
  /-- The first point of the second piece. -/
  right₀ : f (equatorChart Real.pi (farPlace : ℂ)) = standardPoint (m + 2) (Fin.natAdd m 0)
  /-- The second point of the second piece. -/
  right₁ : f (equatorChart Real.pi ((-farPlace : ℝ) : ℂ)) = standardPoint (m + 2) (Fin.natAdd m 1)
  /-- The arcs of the first piece. -/
  arc_left : ∀ i j : Fin m, i ≤ j → ∀ θ ∈ Icc (standardAngle (m + 2) (Fin.castAdd 2 i))
      (standardAngle (m + 2) (Fin.castAdd 2 j)), ∃ v ∈ Icc (u i) (u j),
    f.symm (equatorChart θ 0) = equatorChart Real.pi (v : ℂ)
  /-- The arcs after the first piece. -/
  arc_right : ∀ a b : Fin (m + 2), m ≤ (a : ℕ) + 1 → a ≤ b →
    ∀ θ ∈ Icc (standardAngle (m + 2) a) (standardAngle (m + 2) b),
      pantsTurn (f.symm (equatorChart θ 0)) ∈ farCap (1 / 2)

/-- **Every first piece has a placement.** -/
theorem IsLeg.exists_isPlaced {m : ℕ} {A : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
    (ClosedOrientedManifold.sphere 2).carrier} {u : Fin m → ℝ} (h : IsLeg m A u) :
    ∃ f, IsPlaced m u f := by
  have h8 := eight_le_farPlace
  set a : Fin (m + 2) → ℝ :=
    Fin.append (fun j => modelCoord (u j)) ![modelCoord farPlace, modelCoord (-farPlace)] with hadef
  have ha_l : ∀ j, a (Fin.castAdd 2 j) = modelCoord (u j) := fun j => Fin.append_left _ _ j
  have ha0 : a (Fin.natAdd m 0) = modelCoord farPlace := Fin.append_right _ _ 0
  have ha1 : a (Fin.natAdd m 1) = modelCoord (-farPlace) := Fin.append_right _ _ 1
  have hu2 : ∀ j, u j ∈ Ioi (-2 : ℝ) := fun j => by
    rw [mem_Ioi]
    linarith [(h.mem j).1]
  have hf2 : farPlace ∈ Ioi (-2 : ℝ) := by
    rw [mem_Ioi]
    linarith
  have hu_lt : ∀ j, modelCoord (u j) < modelCoord farPlace := fun j =>
    strictMonoOn_modelCoord (hu2 j) hf2 (by linarith [(h.mem j).2])
  have hwrap : modelCoord farPlace < modelCoord (-farPlace) := by
    refine lt_trans (show modelCoord farPlace < 2 by
      rw [modelCoord, div_lt_iff₀ (by linarith)]
      linarith) ?_
    rw [modelCoord, show (2 * -farPlace - 1) / (2 + -farPlace) =
        (2 * farPlace + 1) / (farPlace - 2) by rw [← neg_div_neg_eq]; ring_nf,
      lt_div_iff₀ (by linarith)]
    linarith
  have ha : StrictMono a := by
    intro i j hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        rw [ha_l, ha_l]
        exact strictMonoOn_modelCoord (hu2 i) (hu2 j)
          (h.strictMono (show i < j from Fin.lt_def.2 hij))
      | right j =>
        rw [ha_l]
        fin_cases j
        · exact (hu_lt i).trans_eq ha0.symm
        · exact ((hu_lt i).trans hwrap).trans_eq ha1.symm
    | right i =>
      induction j using Fin.addCases with
      | left j => exact absurd (Fin.lt_def.1 hij) (by simp; omega)
      | right j =>
        fin_cases i <;> fin_cases j
        · exact absurd hij (lt_irrefl _)
        · exact ha0.trans_lt (hwrap.trans_eq ha1.symm)
        · exact absurd (Fin.lt_def.1 hij) (by simp)
        · exact absurd hij (lt_irrefl _)
  obtain ⟨f, hf, hf', hfp, hfa⟩ := exists_placement modelAngle a ha
  have hpl : ∀ j, f (equatorChart Real.pi (u j : ℂ)) = standardPoint (m + 2) (Fin.castAdd 2 j) :=
    fun j => by
      rw [equatorChart_modelCoord (by linarith [mem_Ioi.1 (hu2 j)]), ← ha_l, hfp]
  refine ⟨f, hf, hf', hpl, by rw [equatorChart_modelCoord (by linarith), ← ha0, hfp],
    by rw [equatorChart_modelCoord (by linarith), ← ha1, hfp], fun i j hij θ hθ => ?_,
    fun p q hp hpq θ hθ => ?_⟩
  · obtain ⟨x, hx, hxθ⟩ := hfa _ _ (Fin.le_def.2 (by simpa using hij)) θ hθ
    rw [ha_l, ha_l] at hx
    have hc : ContinuousOn modelCoord (Icc (u i) (u j)) := by
      refine ((continuous_const.mul continuous_id).sub continuous_const).continuousOn.div
        (continuous_const.add continuous_id).continuousOn fun v hv => ?_
      show 2 + v ≠ 0
      linarith [hv.1, mem_Ioi.1 (hu2 i)]
    obtain ⟨v, hv, rfl⟩ := intermediate_value_Icc (h.strictMono.monotone hij) hc hx
    refine ⟨v, hv, EquivLike.injective f ?_⟩
    rw [f.apply_symm_apply, equatorChart_modelCoord (by linarith [hv.1, mem_Ioi.1 (hu2 i)]), hxθ]
  · obtain ⟨x, hx, hxθ⟩ := hfa p q hpq θ hθ
    have hxp : -(1 / 2) ≤ x := by
      refine le_trans ?_ hx.1
      induction p using Fin.addCases with
      | left j =>
        rw [ha_l, h.last j (by simp at hp; omega)]
        norm_num [modelCoord]
      | right j =>
        refine le_trans ?_ (ha.monotone (show Fin.natAdd m 0 ≤ Fin.natAdd m j by
          rw [Fin.le_def]
          simp))
        rw [ha0, modelCoord, le_div_iff₀ (by linarith)]
        linarith
    rw [show f.symm (equatorChart θ 0) = equatorChart modelAngle (x : ℂ) from EquivLike.injective f
      ((f.apply_symm_apply _).trans hxθ.symm)]
    by_cases hfar : equatorChart modelAngle (x : ℂ) ∈ farCap (1 / 2)
    · obtain ⟨z, hz, hzx⟩ := hfar
      rw [mem_ball_zero_iff] at hz
      have hz2 : z ≠ -2 := fun e => by
        rw [e] at hz
        norm_num at hz
      have he := injective_equatorChart _ ((equatorChart_modelAngle hz2).symm.trans hzx)
      have h2z : (2 : ℂ) + z ≠ 0 := fun e => hz2 (by linear_combination e)
      rw [div_eq_iff h2z] at he
      have hx2 : x ≠ 2 := by
        rintro rfl
        exact absurd (congrArg Complex.re he) (by simp; linarith)
      have hzr : z = (((1 + 2 * x) / (2 - x) : ℝ) : ℂ) := by
        have : ((2 : ℂ) - x) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hx2.symm
        push_cast
        rw [eq_div_iff this]
        linear_combination he
      rw [hzr, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hz
      rw [← hzx, hzr]
      refine pantsTurn_pi_mem (div_nonneg (by linarith) ?_)
      by_contra hneg
      rw [not_le] at hneg
      have := hz.1
      rw [lt_div_iff_of_neg hneg] at this
      nlinarith
    · exact pantsTurn_mem hfar

/-- **The next first piece.** -/
theorem IsLeg.next {m : ℕ} {A f : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
    (ClosedOrientedManifold.sphere 2).carrier} {u : Fin m → ℝ} (h : IsLeg m A u)
    (hf : IsPlaced m u f) :
    IsLeg (m + 1) (pantsTurn.trans ((polarTurn Real.pi).trans f))
      (Fin.snoc (fun j => pantsPlace (u j)) 0) := by
  have key : ∀ v : ℝ, -farPlace < v →
      pantsTurn.trans ((polarTurn Real.pi).trans f) (equatorChart Real.pi (pantsPlace v : ℂ)) =
        f (equatorChart Real.pi (v : ℂ)) := fun v hv => by
    show f (polarTurn Real.pi (pantsTurn _)) = _
    rw [pantsTurn_pantsPlace hv, polarTurn_pi_zero]
  have hu : ∀ j, -farPlace < u j := fun j => by linarith [(h.mem j).1, eight_le_farPlace]
  refine ⟨isUpright_pantsTurn.trans ((isUpright_polarTurn _).trans hf.upright), ?_, ?_, ?_, ?_, ?_⟩
  · show f (polarTurn Real.pi (pantsTurn (equatorChart 0 0))) = _
    have hz : pantsTurn (equatorChart 0 0) = equatorChart 0 ((-farPlace : ℝ) : ℂ) := by
      show (polarTurn Real.pi).trans (dilation 0 (-Real.log 8)) (dilation 0 (Real.log √3)
        (polarTurn (Real.pi / 2) (dilation 0 (Real.log 8) (equatorChart 0 0)))) = _
      rw [dilation_log_zero (by norm_num), zero_div, polarTurn_quarter_zero zero_ne_one,
        dilation_log_zero (by positivity)]
      show dilation 0 (-Real.log 8) (polarTurn Real.pi (equatorChart 0 _)) = _
      rw [polarTurn_pi_zero, ← Real.log_inv, dilation_log_pi (by norm_num),
        equatorChart_pi_eq (by simp)]
      congr 1
      rw [farPlace]
      push_cast
      field_simp
      ring
    rw [hz, polarTurn_pi_zero, hf.right₁]
    congr 1
  · intro j
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, show (0 : ℝ) = pantsPlace farPlace from pantsPlace_farPlace.symm,
        key _ (by linarith [farPlace_pos]), hf.right₀]
      congr 1
    | cast j =>
      rw [Fin.snoc_castSucc, key _ (hu j), hf.left]
      congr 1
  · intro i j hij
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (lt_irrefl _)
      | cast i =>
        rw [Fin.snoc_last, Fin.snoc_castSucc]
        exact (pantsPlace_mem (h.mem i)).2
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_lt.2 (Fin.le_last _))
      | cast i =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact strictMonoOn_pantsPlace (hu i) (hu j)
          (h.strictMono (Fin.castSucc_lt_castSucc_iff.1 hij))
  · intro j
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      norm_num
    | cast j =>
      rw [Fin.snoc_castSucc]
      exact Ioo_subset_Ioc_self (pantsPlace_mem (h.mem j))
  · intro j hj
    rw [show j = Fin.last m from Fin.ext (by simp; omega), Fin.snoc_last]

/-- **Legs and placements of all sizes**, each leg from the placement before it. -/
theorem exists_legs : ∃ (A f : ℕ → (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier) (u : ∀ m, Fin m → ℝ),
    (∀ m, IsLeg m (A m) (u m) ∧ IsPlaced m (u m) (f m)) ∧
      ∀ m, A (m + 1) = pantsTurn.trans ((polarTurn Real.pi).trans (f m)) ∧
        u (m + 1) = Fin.snoc (fun j => pantsPlace (u m j)) 0 := by
  let X : ℕ → Type := fun m => {D : ((ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
    (ClosedOrientedManifold.sphere 2).carrier) × (Fin m → ℝ) // IsLeg m D.1 D.2}
  have h0 : IsLeg 0 (Diffeomorph.refl (𝓡 2) _ ∞) Fin.elim0 :=
    ⟨isUpright_refl, equatorChart_zero_zero, fun j => j.elim0, fun j => j.elim0,
      fun j => j.elim0, fun j => j.elim0⟩
  let next : ∀ m, X m → X (m + 1) := fun m D =>
    ⟨(_, _), D.2.next D.2.exists_isPlaced.choose_spec⟩
  let D : ∀ m, X m := fun m => Nat.rec ⟨(_, _), h0⟩ next m
  exact ⟨fun m => (D m).1.1, fun m => (D m).2.exists_isPlaced.choose, fun m => (D m).1.2,
    fun m => ⟨(D m).2, (D m).2.exists_isPlaced.choose_spec⟩, fun m => ⟨rfl, rfl⟩⟩

end FarTopology.ConformalBlocks.BlockModel

end
