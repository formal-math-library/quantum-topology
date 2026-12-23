import Canon.TangleGeneral.Higher.Proofs.Pairs.Models
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.FlippedMember

/-!
# The members of a configuration at the turns of the graphs

The horizontal plane of a graph, and the plane with the axis of space reversed, have orthonormal
frames by axes, so shearing them onto rows leaves them.  So where a parameter over the rows has
the paths of the turns of the graphs, the member of the configuration of a pair has the plane and
the coordinates of such a graph, and its turn is that of the graph after waiting half of the time.

## Main results

* `TangleGeneral.Higher.shearOf_eq_zero`: frames with orthogonal rows are not sheared.
* `TangleGeneral.Higher.pairFamily_member_of_graphTurn`: **the data at the turn of a graph.**
* `TangleGeneral.Higher.pairFamily_member_of_flippedTurn`: **and at the reversed one.**
* `TangleGeneral.Higher.onwardTime_one`: the waiting.
-/

open CategoryTheory Opposite Function Simplicial HigherBord
open TangleGeneral.Values (graphDir graphAlong graphTurn axisFlip axisFlip_apply
  planeTurned_planeUnturned graphAlong_eq_sum leftInverse_graphDir leftInverse_axisFlip_graphDir
  axisFlip_axisFlip)
open scoped unitInterval

noncomputable section

namespace TangleGeneral.Higher

section Shear

variable {k n : ℕ}

/-- Pairing with a composite pairs twice. -/
theorem pairing_comp {m N M : ℕ} (R : (Fin N → ℝ) →L[ℝ] (Fin M → ℝ))
    (D : (Fin m → ℝ) →L[ℝ] (Fin N → ℝ)) :
    pairing (R.comp D) = (pairing D).comp (pairing R) := by
  refine ContinuousLinearMap.ext fun z ↦ funext fun a ↦ ?_
  have e : ∀ i, R (D (Pi.single a 1)) i = ∑ r, D (Pi.single a 1) r * R (Pi.single r 1) i :=
    fun i ↦ by
      conv_lhs => rw [pi_eq_sum_univ' (D (Pi.single a 1))]
      simp
  simp only [pairing, ContinuousLinearMap.coe_pi', ContinuousLinearMap.comp_apply,
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, e, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

variable {p : Fin (n + 2)}

/-- **A frame with orthogonal rows is not sheared**: one whose pairing followed by itself keeps
the coordinates which vanish. -/
theorem shearOf_eq_zero {D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    (hD : ∀ x r, x r = 0 → D (pairing D x) r = 0) : shearOf p D = 0 := by
  refine ContinuousLinearMap.ext fun v ↦ funext fun r ↦ ?_
  by_cases hr : IsRow p r
  · simp only [shearOf, offRowPart, neg_apply, Pi.neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_pi', if_pos hr]
    simp
  · set z := Ring.inverse (pairRowGram p D) (readRows p (D v))
    have h₀ : pairing (readRows p) z r = 0 := by
      have h : readRows p (Pi.single r 1) = 0 := funext fun a ↦ by
        by_cases ha : HasRow p a
        · have hlt : k + (n + 1) + a - (p + 1) < k + (n + 1) := by
            have := Fin.le_def.1 ha.1; omega
          rw [readRows_apply ha _ ⟨_, hlt⟩
            (by have := Fin.le_def.1 ha.1; have := ha.2; simp; omega)]
          refine Pi.single_eq_of_ne (fun e ↦ hr ?_) _
          subst e
          have := Fin.le_def.1 ha.1
          have := ha.2
          exact ⟨by simp; omega, by simp; omega⟩
        · exact readRows_of_not_hasRow ha _
      simp [pairing, h]
    have h₁ := hD _ r h₀
    rw [← ContinuousLinearMap.comp_apply (pairing D), ← pairing_comp] at h₁
    simp only [shearOf, offRowPart, rowLift, neg_apply, Pi.neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_pi', if_neg hr,
      ContinuousLinearMap.proj_apply]
    exact neg_eq_zero.2 h₁

end Shear

/-- **Waiting half of the time** is continuous, from zero to one. -/
theorem onwardTime_one :
    Continuous (StartChange.onwardTime 1) ∧ StartChange.onwardTime 1 0 = 0 ∧
      StartChange.onwardTime 1 1 = 1 :=
  ⟨continuous_projIcc.comp ((continuous_subtype_val.sub continuous_const).div_const _),
    Set.projIcc_of_le_left _ (by norm_num), Set.projIcc_of_right_le _ (by norm_num)⟩

section Graphs

variable {j m : ℕ}

/-- The frame of the horizontal plane keeps the coordinates which vanish. -/
theorem graphDir_pairing_eq_zero {x : Fin (j + 1 + m) → ℝ} {r : Fin (j + 1 + m)} (h : x r = 0) :
    graphDir j m (pairing (graphDir j m) x) r = 0 := by
  have e : pairing (graphDir j m) x = graphAlong j m x :=
    funext fun a ↦ by simp [pairing, graphAlong_eq_sum]
  rw [e]
  by_cases hr : j ≤ (r : ℕ)
  · simp [graphDir, graphAlong, hr, h]
  · simp [graphDir, hr]

/-- So does the frame of the reversed plane. -/
theorem flippedDir_pairing_eq_zero {x : Fin (j + 1 + m) → ℝ} {r : Fin (j + 1 + m)} (h : x r = 0) :
    (axisFlip j).comp (graphDir j m) (pairing ((axisFlip j).comp (graphDir j m)) x) r = 0 := by
  have e : ∀ y, pairing (axisFlip (N := j + 1 + m) j) y = axisFlip j y := fun y ↦ funext fun a ↦ by
    simp only [pairing, ContinuousLinearMap.coe_pi', FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, axisFlip_apply]
    rw [Finset.sum_eq_single a (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi]) (by simp)]
    split_ifs <;> simp
  rw [pairing_comp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e,
    axisFlip_apply, graphDir_pairing_eq_zero (x := axisFlip j x) (r := r)
      (by simp [axisFlip_apply, h])]
  simp

/-- At time zero the turn of a graph is its plane. -/
theorem startDir_eq_of_zero {f : CapFrames (j + 1) (m + 1)}
    {D : (Fin (m + 2) → ℝ) →L[ℝ] (Fin (j + 1 + (m + 1)) → ℝ)}
    (h : f.1 0 = (horizontalIncl (j + 1) (m + 1)).comp D) : startDir f = D := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  show horizontal (j + 1) (m + 1) (f.1 0 v) = D v
  rw [h]
  exact horizontal_horizontalIncl _

variable {p : Fin (m + 2)} {S : SSet.{0}}
  (ι : S ⟶ (rowFrameSet (j + 1) (m + 1) p : SSet.{0})) (c : Bool) {a : S _⦋0⦌}

/-- At a parameter with a start which is not sheared the member has that start, and the path
after waiting half of the time. -/
theorem pairFamily_member_of_start
    {D : (Fin (m + 2) → ℝ) →L[ℝ] (Fin (j + 1 + (m + 1)) → ℝ)}
    (hx : ∀ s, startDir (smoothPoint (ι.app _ a) s).1 = D) (hD : shearOf p D = 0) :
    (∀ y, ((pairFamily ι c).member a).dir y = D) ∧
      (∀ y, ((pairFamily ι c).member a).along y = leftInverse D) ∧
      ∀ q, ((pairFamily ι c).member a).turn q =
        (smoothPoint (ι.app _ a) q.1).1.1 (StartChange.onwardTime 1 q.2) := by
  have hs : ∀ u s, (rowShear p).start (u, smoothPoint (ι.app _ a) s) = D := fun u s ↦ by
    show startDir (smoothPoint (ι.app _ a) s).1 +
      (u : ℝ) • shearOf p (startDir (smoothPoint (ι.app _ a) s).1) = D
    rw [hx, hD, smul_zero, add_zero]
  have hdir : ∀ y, frameDir ((ι ≫ shearedFrames p).app _ a).1 y = D := fun y ↦
    ((rowShear p).startDir_map (ι.app _ a) (toSimplex y)).trans (hs _ _)
  refine ⟨hdir, fun y ↦ congrArg leftInverse (hdir _), fun q ↦ ?_⟩
  show (rowShear p).restartFrame ((1, smoothPoint (ι.app _ a) q.1), q.2) = _
  simp [StartChange.restartFrame, hs, hx]

/-- **The data at the turn of a graph.** -/
theorem pairFamily_member_of_graphTurn
    (hx : ∀ s (t : I), (smoothPoint (ι.app _ a) s).1.1 t = graphTurn j (m + 1) t) :
    (∀ y, ((pairFamily ι c).member a).dir y = graphDir j (m + 1)) ∧
      (∀ y, ((pairFamily ι c).member a).along y = graphAlong j (m + 1)) ∧
      ∀ q, ((pairFamily ι c).member a).turn q =
        graphTurn j (m + 1) (StartChange.onwardTime 1 q.2 : ℝ) := by
  obtain ⟨h₁, h₂, h₃⟩ := pairFamily_member_of_start ι c (a := a)
    (fun s ↦ startDir_eq_of_zero ((hx s 0).trans (by simp [graphTurn])))
    (shearOf_eq_zero fun x r ↦ graphDir_pairing_eq_zero)
  exact ⟨h₁, fun y ↦ (h₂ y).trans leftInverse_graphDir, fun q ↦ (h₃ q).trans (hx _ _)⟩

/-- **The data at the turn of a reversed graph.** -/
theorem pairFamily_member_of_flippedTurn
    (hx : ∀ s (t : I),
      (smoothPoint (ι.app _ a) s).1.1 t = (axisFlip j).comp (graphTurn j (m + 1) t)) :
    (∀ y, ((pairFamily ι c).member a).dir y = (axisFlip j).comp (graphDir j (m + 1))) ∧
      (∀ y, ((pairFamily ι c).member a).along y = (graphAlong j (m + 1)).comp (axisFlip j)) ∧
      ∀ q, ((pairFamily ι c).member a).turn q =
        (axisFlip j).comp (graphTurn j (m + 1) (StartChange.onwardTime 1 q.2 : ℝ)) := by
  obtain ⟨h₁, h₂, h₃⟩ := pairFamily_member_of_start ι c (a := a)
    (fun s ↦ startDir_eq_of_zero ((hx s 0).trans (ContinuousLinearMap.ext fun v ↦ by
      simp [graphTurn, Values.axisFlip_horizontalIncl])))
    (shearOf_eq_zero fun x r ↦ flippedDir_pairing_eq_zero)
  exact ⟨h₁, fun y ↦ (h₂ y).trans leftInverse_axisFlip_graphDir, fun q ↦ (h₃ q).trans (hx _ _)⟩

end Graphs

end TangleGeneral.Higher

end
