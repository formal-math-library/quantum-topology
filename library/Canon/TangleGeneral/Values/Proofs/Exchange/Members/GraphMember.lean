import Canon.TangleGeneral.Higher.Proofs.Members.Sheet
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.Height

/-!
# Graphs of heights as members of sheets

The graph of a height over the horizontal axes is framed either as a hypersurface, by the segment
from the gradient of its equation to the axis of space, or as a member of sheets, by the turn of
its horizontal plane which rotates the axis of space against the last one.  The lines orthogonal
to the sheared turn are the segment with the square of the remaining time as the weight of the
differential.  Weighing the differential by any affine mixture of the two gives hypersurfaces with
the same points, so the two tangles are the ends of one family.

## Main definitions

* `TangleGeneral.Values.bentLine`: the segment with a weight on the differential.
* `TangleGeneral.Values.Hypersurface.ofHeightBent`: the hypersurfaces of a height with weights.
* `TangleGeneral.Values.graphMember`: the member of sheets of a height.

## Main results

* `TangleGeneral.Values.Hypersurface.toTang_ofHeightBent_zero`: **at weight zero the hypersurface.**
* `TangleGeneral.Values.Hypersurface.toTang_ofHeightBent_one`: **at weight one the member.**
-/

open Set Function Module HigherBord HigherTangle
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace TangleGeneral.Values

variable {j n l : ℕ}

/-! ### Bent segments -/

/-- The segment from the gradient of the equation of a graph to the axis of space, with the
differential bent by a weight. -/
def bentLine (f : (Fin n → ℝ) × (Fin (l + 1) → ℝ) → ℝ) (u : ExtSimplex l → ℝ)
    (p : ((Fin (j + 1 + n) → ℝ) × ExtSimplex l) × unitInterval) : Fin (j + 1 + n) → ℝ :=
  heightLine f p + (u p.1.2 * ((p.2 : ℝ) * (1 - p.2))) •
    (Pi.single (topAxis j n) 1 - planeGradient (heightEqn f) p.1)

variable {f : (Fin n → ℝ) × (Fin (l + 1) → ℝ) → ℝ} {u : ExtSimplex l → ℝ}

/-- Without weight it is the segment. -/
theorem bentLine_of_eq_zero {p : ((Fin (j + 1 + n) → ℝ) × ExtSimplex l) × unitInterval}
    (h : u p.1.2 = 0) : bentLine f u p = heightLine f p := by
  simp [bentLine, h]

/-- Along the last axis the bend does nothing. -/
theorem bentLine_topAxis (hf : ContDiff ℝ ∞ f)
    (p : ((Fin (j + 1 + n) → ℝ) × ExtSimplex l) × unitInterval) :
    bentLine f u p (topAxis j n) = heightLine f p (topAxis j n) := by
  simp [bentLine, planeGradient, gradient_heightEqn_topAxis hf,
    show j ≤ (topAxis j n : ℕ) by simp [topAxis]]

/-- It lies in the plane. -/
theorem bentLine_fixedAxis (p : ((Fin (j + 1 + n) → ℝ) × ExtSimplex l) × unitInterval)
    (a : Fin j) : bentLine f u p (fixedAxis a) = 0 := by
  have h₁ : fixedAxis a ≠ topAxis j n := Fin.ne_of_val_ne (by simp [topAxis]; omega)
  have h₂ : fixedAxis (n := n) a ≠ Fin.castAdd n (Fin.last j) := Fin.ne_of_val_ne (by simp; omega)
  simp [bentLine, heightLine, planeGradient, h₁, h₂, show ¬j ≤ (a : ℕ) by omega]

/-- It does not vanish. -/
theorem bentLine_ne_zero (hf : ContDiff ℝ ∞ f)
    (p : ((Fin (j + 1 + n) → ℝ) × ExtSimplex l) × unitInterval) : bentLine f u p ≠ 0 := by
  intro h
  by_cases ht : (p.2 : ℝ) = 1
  · refine heightLine_ne_zero (j := j) hf p ?_
    simpa [bentLine, ht] using h
  · have h₁ := congrFun h (topAxis j n)
    rw [bentLine_topAxis hf] at h₁
    simp only [heightLine, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, planeGradient,
      gradient_heightEqn_topAxis hf, if_pos (show j ≤ (topAxis j n : ℕ) by simp [topAxis])] at h₁
    rcases eq_or_ne (topAxis j n) (Fin.castAdd n (Fin.last j)) with e | e
    · rw [e, Pi.single_eq_same] at h₁
      linarith
    · rw [Pi.single_eq_of_ne e] at h₁
      exact ht (by linarith)

variable (f u) in
/-- The bent segments are continuous. -/
theorem continuous_bentLine (hf : ContDiff ℝ ∞ f) (hu : Continuous u) :
    Continuous (bentLine (j := j) f u) := by
  have hd : Continuous fun z => fderiv ℝ (heightEqn (j := j) f) z :=
    ContDiff.continuous_fderiv (((contDiff_apply ℝ ℝ (topAxis j n)).comp contDiff_fst).sub
      (hf.comp (((horizontal j n).contDiff.comp contDiff_fst).prodMk contDiff_snd))) (by simp)
  have ht : Continuous fun p : ((Fin (j + 1 + n) → ℝ) × ExtSimplex l) × unitInterval =>
      (p.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have hg : Continuous fun p : ((Fin (j + 1 + n) → ℝ) × ExtSimplex l) × unitInterval =>
      planeGradient (heightEqn f) p.1 := by
    refine continuous_pi fun i => ?_
    unfold planeGradient gradient
    split_ifs
    · exact (hd.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))).clm_apply
          continuous_const
    · exact continuous_const
  refine (((continuous_const.sub ht).smul hg).add (ht.smul continuous_const)).add ?_
  exact ((hu.comp (continuous_snd.comp continuous_fst)).mul (ht.mul (continuous_const.sub ht))).smul
    (continuous_const.sub hg)

namespace Hypersurface

variable {K : Fin (j + 1 + n) → ℕ} (I : ∀ i, IntSimplex (K i) l)
  (f : (Fin n → ℝ) × (Fin (l + 1) → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f)
  (hcut : ∀ x (s : ExtSimplex l), (graphPoint j x (f (x, s.1)), s) ∈ boxFamily I →
    ∀ i t, (I i).a t s ≤ graphPoint j x (f (x, s.1)) i →
      graphPoint j x (f (x, s.1)) i ≤ (I i).b t s →
        ∃ a : Fin n, horizontalAxis j a < i ∧ heightSlope f x s.1 a ≠ 0)

/-- **The hypersurface of a height with bent segments.** -/
def ofHeightBent (u : ExtSimplex l → ℝ) (hu : Continuous u) : Hypersurface j n l K :=
  { ofHeight I f hf hcut with
    line := bentLine f u
    continuous_line := continuous_bentLine f u hf hu
    line_fixed := bentLine_fixedAxis
    line_ne_zero := fun q _ t => bentLine_ne_zero hf _
    line_zero := fun q hq i hi => by
      refine Eq.trans ?_ ((ofHeight I f hf hcut).line_zero q hq i hi)
      show bentLine f u (q, 0) i = heightLine f (q, 0) i
      simp [bentLine]
    line_one := fun q hq => by
      refine Eq.trans ?_ ((ofHeight I f hf hcut).line_one q hq)
      show bentLine f u (q, 1) = heightLine f (q, 1)
      simp [bentLine] }

/-- Selecting intervals of it. -/
theorem reindex_ofHeightBent (u : ExtSimplex l → ℝ) (hu : Continuous u)
    {K' : Fin (j + 1 + n) → ℕ} (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) :
    (ofHeightBent I f hf hcut u hu).reindex g =
      ofHeightBent (fun i => (I i).reindex (g i)) f hf
        (fun x s hx i t => hcut x s (boxFamily_reindex_subset I g hx) i (g i t)) u hu :=
  rfl

/-- **Without weight it is the tangle of the height.** -/
theorem toTang_ofHeightBent_zero (u : ExtSimplex l → ℝ) (hu : Continuous u) (h : ∀ s, u s = 0) :
    (ofHeightBent I f hf hcut u hu).toTang = (ofHeight I f hf hcut).toTang :=
  TangSimplex.ext_framing rfl fun s _ _ _ _ =>
    congrArg (addLinePlane finrank_normal)
      (Subtype.ext (congrArg planeVector (bentLine_of_eq_zero (h s))))

end Hypersurface

/-! ### The member of a height -/

section Member

variable {n : ℕ}

/-- The horizontal coordinates from the coordinates along the plane. -/
def planeTurned (n : ℕ) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearMap.pi (Fin.cons (α := fun _ => (Fin (n + 1) → ℝ) →L[ℝ] ℝ)
    (-ContinuousLinearMap.proj (Fin.last n)) fun a => ContinuousLinearMap.proj a.castSucc)

/-- The coordinates along the plane from the horizontal ones. -/
def planeUnturned (n : ℕ) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearMap.pi (Fin.snoc (α := fun _ => (Fin (n + 1) → ℝ) →L[ℝ] ℝ)
    (fun a => ContinuousLinearMap.proj a.succ) (-ContinuousLinearMap.proj 0))

/-- They are inverse. -/
@[simp]
theorem planeUnturned_planeTurned (v : Fin (n + 1) → ℝ) :
    planeUnturned n (planeTurned n v) = v := by
  funext i
  induction i using Fin.lastCases <;> simp [planeUnturned, planeTurned]

/-- They are inverse the other way. -/
@[simp]
theorem planeTurned_planeUnturned (x : Fin (n + 1) → ℝ) :
    planeTurned n (planeUnturned n x) = x := by
  funext i
  induction i using Fin.cases <;> simp [planeUnturned, planeTurned]

/-- The frame of the horizontal plane. -/
def graphDir (j n : ℕ) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (j + 1 + n) → ℝ) :=
  ContinuousLinearMap.pi fun i => if h : j ≤ (i : ℕ) then
    (ContinuousLinearMap.proj ⟨i - j, by omega⟩).comp (planeTurned n) else 0

/-- The coordinates along the horizontal plane. -/
def graphAlong (j n : ℕ) : (Fin (j + 1 + n) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  (planeUnturned n).comp
    (ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj ⟨j + a, by omega⟩)

/-- The plane is read back. -/
theorem graphAlong_graphDir (v : Fin (n + 1) → ℝ) : graphAlong j n (graphDir j n v) = v := by
  have h : (fun a : Fin (n + 1) => graphDir j n v ⟨j + a, by omega⟩) = planeTurned n v :=
    funext fun a => by simp [graphDir]
  show planeUnturned n (fun a => graphDir j n v ⟨j + a, by omega⟩) = v
  rw [h, planeUnturned_planeTurned]

/-- The rotation of the axis of space against the last one. -/
def graphTurn (j n : ℕ) (t : ℝ) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (j + 1 + (n + 1)) → ℝ) :=
  (1 - t) • (Higher.horizontalIncl (j + 1) n).comp (graphDir j n) +
    t • Higher.lastFrame (j + 1) n

/-- Its coordinates: the axis of space. -/
theorem graphTurn_space (t : ℝ) (v : Fin (n + 1) → ℝ) :
    graphTurn j n t v (horizontalAxis j 0) = -((1 - t) * v (Fin.last n)) := by
  have e₁ : (horizontalAxis j (0 : Fin (n + 1))) =
      Fin.castSucc (⟨j, by omega⟩ : Fin (j + 1 + n)) :=
    Fin.ext (by simp [horizontalAxis])
  have e₂ : (horizontalAxis j (0 : Fin (n + 1))) = Fin.castAdd (n + 1) (Fin.last j) :=
    Fin.ext (by simp [horizontalAxis])
  have h₁ : Higher.horizontalIncl (j + 1) n (graphDir j n v) (horizontalAxis j 0) =
      -v (Fin.last n) := by
    rw [e₁]
    refine (congrFun (Higher.horizontal_horizontalIncl (k := j + 1) (n := n) _) _).trans ?_
    simp [graphDir, planeTurned]
  have h₂ : Higher.lastFrame (j + 1) n v (horizontalAxis j 0) = 0 := by
    rw [e₂]
    simp [Higher.lastFrame]
  simp [graphTurn, h₁, h₂]

/-- Its coordinates: the later horizontal axes. -/
theorem graphTurn_later (t : ℝ) (v : Fin (n + 1) → ℝ) (a : Fin n) :
    graphTurn j n t v (horizontalAxis j a.succ) = v a.castSucc := by
  have e₁ : (horizontalAxis j a.succ) = Fin.castSucc (⟨j + (a + 1), by omega⟩ : Fin (j + 1 + n)) :=
    Fin.ext (by simp [horizontalAxis])
  have e₂ : (horizontalAxis j a.succ) = Fin.natAdd (j + 1) a.castSucc :=
    Fin.ext (by simp [horizontalAxis]; omega)
  have h₁ : Higher.horizontalIncl (j + 1) n (graphDir j n v) (horizontalAxis j a.succ) =
      v a.castSucc := by
    rw [e₁]
    have h : (⟨j + ((a : ℕ) + 1) - j, by omega⟩ : Fin (n + 1)) = a.succ := Fin.ext (by simp)
    refine (congrFun (Higher.horizontal_horizontalIncl (k := j + 1) (n := n) _) _).trans ?_
    simp [graphDir, planeTurned]
    rw [show (⟨(a : ℕ) + 1, by omega⟩ : Fin (n + 1)) = a.succ from rfl, Fin.cons_succ]
    rfl
  have h₂ : Higher.lastFrame (j + 1) n v (horizontalAxis j a.succ) = v a.castSucc := by
    rw [e₂]
    simp [Higher.lastFrame]
  simp [graphTurn, h₁, h₂]
  ring

/-- Its coordinates: the last axis. -/
theorem graphTurn_top (t : ℝ) (v : Fin (n + 1) → ℝ) :
    graphTurn j n t v (topAxis j (n + 1)) = t * v (Fin.last n) := by
  have e₁ : topAxis j (n + 1) = Fin.last (j + 1 + n) := Fin.ext (by simp [topAxis]; omega)
  have e₂ : topAxis j (n + 1) = Fin.natAdd (j + 1) (Fin.last n) :=
    Fin.ext (by simp [topAxis]; omega)
  have h₁ : Higher.horizontalIncl (j + 1) n (graphDir j n v) (topAxis j (n + 1)) = 0 := by
    rw [e₁]
    simp [Higher.horizontalIncl]
  have h₂ : Higher.lastFrame (j + 1) n v (topAxis j (n + 1)) = v (Fin.last n) := by
    rw [e₂]
    simp [Higher.lastFrame, -Fin.natAdd_last]
  simp [graphTurn, h₁, h₂]

/-- Its coordinates: the fixed axes. -/
theorem graphTurn_fixed (t : ℝ) (v : Fin (n + 1) → ℝ) (a : Fin j) :
    graphTurn j n t v (fixedAxis a) = 0 := by
  have e₁ : fixedAxis (n := n + 1) a = Fin.castSucc (⟨a, by omega⟩ : Fin (j + 1 + n)) :=
    Fin.ext (by simp)
  have h₁ : Higher.horizontalIncl (j + 1) n (graphDir j n v) (fixedAxis a) = 0 := by
    rw [e₁]
    refine (congrFun (Higher.horizontal_horizontalIncl (k := j + 1) (n := n) _) _).trans ?_
    simp [graphDir, show ¬j ≤ (a : ℕ) by omega]
  have h₂ : Higher.lastFrame (j + 1) n v (fixedAxis a) = 0 := by
    simp [Higher.lastFrame, fixedAxis]
  simp [graphTurn, h₁, h₂]

/-- The rotation is by frames. -/
theorem injective_graphTurn (t : ℝ) : Injective (graphTurn j n t) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => funext fun i => ?_
  induction i using Fin.lastCases with
  | last =>
    have h₁ := congrFun hv (horizontalAxis j 0)
    have h₂ := congrFun hv (topAxis j (n + 1))
    rw [graphTurn_space, Pi.zero_apply] at h₁
    rw [graphTurn_top, Pi.zero_apply] at h₂
    simp only [Pi.zero_apply]
    linarith
  | cast a => simpa [graphTurn_later] using congrFun hv (horizontalAxis j a.succ)

variable (j) (f : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f)

/-- **The member of sheets of a height**: the horizontal plane, turning the axis of space against
the last one. -/
def graphMember : Higher.Member (j + 1) n l where
  dir _ := graphDir j n
  along _ := graphAlong j n
  height q := f (planeTurned n q.1, q.2)
  turn q := graphTurn j n q.2
  smooth_dir := contDiff_const
  continuous_along := continuous_const
  along_dir _ := graphAlong_graphDir
  smooth_height := hf.comp (((planeTurned n).contDiff.comp contDiff_fst).prodMk contDiff_snd)
  continuous_turn := by
    unfold graphTurn
    fun_prop
  injective_turn _ := injective_graphTurn _
  turn_zero _ := by simp [graphTurn]
  turn_one _ := by simp [graphTurn]

variable {j}

/-- Its points are those of the graph. -/
theorem graphMember_path (v : Fin (n + 1) → ℝ) (s : Fin (l + 1) → ℝ) :
    (graphMember j f hf).sheet.path (v, s) =
      graphPoint j (planeTurned n v) (f (planeTurned n v, s)) := by
  funext i
  refine Fin.lastCases (n := j + 1 + n) ?_ (fun i => ?_) i
  · rw [Higher.Member.sheet_path_last,
      show Fin.last (j + 1 + n) = topAxis j (n + 1) from Fin.ext (by simp [topAxis]; omega),
      graphPoint_topAxis]
    rfl
  · rw [Higher.Member.sheet_path_castSucc]
    show graphDir j n v i = _
    by_cases h : j ≤ (i : ℕ)
    · have hi : (i : ℕ) - j < n + 1 := by omega
      have e : i.castSucc = horizontalAxis j (⟨i - j, hi⟩ : Fin (n + 1)) :=
        Fin.ext (show (i : ℕ) = j + ((i : ℕ) - j) by omega)
      refine Eq.trans ?_ ((congrArg (graphPoint j _ _) e).trans
        (graphPoint_horizontalAxis _ _ _)).symm
      simp [graphDir, h]
    · refine Eq.trans ?_ (graphPoint_of_lt (planeTurned n v)
        (f (planeTurned n v, s)) (i := i.castSucc) (show (i : ℕ) < j by omega)).symm
      simp [graphDir, h]

/-- Its slope along the plane. -/
theorem graphMember_slope (q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) (w : Fin (n + 1) → ℝ) :
    (graphMember j f hf).slope q w =
      ∑ a, planeTurned n w a * heightSlope f (planeTurned n q.1) q.2 a := by
  have h : HasFDerivAt (fun q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) =>
      f (planeTurned n q.1, q.2)) _ q :=
    (hf.differentiable (by simp) (planeTurned n q.1, q.2)).hasFDerivAt.comp q
      (((planeTurned n).hasFDerivAt.comp q hasFDerivAt_fst).prodMk hasFDerivAt_snd)
  have e : ((planeTurned n w, 0) : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) =
      ∑ a, planeTurned n w a •
        ((Pi.single a 1, 0) : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) :=
    Prod.ext (funext fun i => by simp [Prod.fst_sum, Pi.single_apply]) (by simp [Prod.snd_sum])
  show fderiv ℝ (fun q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) =>
    f (planeTurned n q.1, q.2)) q (w, 0) = _
  rw [h.fderiv]
  show fderiv ℝ f _ (planeTurned n w, 0) = _
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul]
  rfl

/-- Where the height has a slope along an earlier axis, the points fill the later axes. -/
theorem surjective_fderiv_point_graphMember (v : Fin (n + 1) → ℝ) (s : ExtSimplex l)
    {i : Fin (j + 1 + (n + 1))} {a : Fin (n + 1)} (hai : horizontalAxis j a < i)
    (ha : heightSlope f (planeTurned n v) s.1 a ≠ 0) :
    Surjective fun w (r : {r : Fin (j + 1 + (n + 1)) // i ≤ r}) ↦
      fderiv ℝ (graphMember j f hf).point (v, s.1) (w, 0) r.1 := by
  intro w
  let w' : Fin (j + 1 + (n + 1)) → ℝ := fun r => if hr : i ≤ r then w ⟨r, hr⟩ else 0
  let S := heightSlope f (planeTurned n v) s.1
  let x₀ : Fin (n + 1) → ℝ := fun b => w' (horizontalAxis j b)
  let c := (w' (topAxis j (n + 1)) - ∑ b, x₀ b * S b) / S a
  refine ⟨planeUnturned n (x₀ + Pi.single a c), funext fun r => ?_⟩
  set x := x₀ + Pi.single a c with hx
  show fderiv ℝ (graphMember j f hf).point (v, s.1) (planeUnturned n x, 0) r.1 = w r
  have hd := DFunLike.congr_fun ((graphMember j f hf).fderiv_point_inl (v, s.1)) (planeUnturned n x)
  refine (congrFun hd r.1).trans ?_
  obtain ⟨r, hr⟩ := r
  have hw : w ⟨r, hr⟩ = w' r := by simp [w', hr]
  rw [hw]
  induction r using Fin.lastCases with
  | last =>
    have e : w' (Fin.last (j + 1 + n)) = w' (topAxis j (n + 1)) :=
      congrArg w' (Fin.ext (by simp [topAxis]; omega))
    have hsum : ∑ b, x b * S b = ∑ b, x₀ b * S b + c * S a := by
      simp [hx, add_mul, Finset.sum_add_distrib, Pi.single_apply]
    simp [Higher.horizontalIncl, Higher.lastUnit, graphMember_slope, e]
    refine hsum.trans ?_
    rw [div_mul_cancel₀ _ ha]
    ring
  | cast r =>
    have hjr : j ≤ (r : ℕ) := by
      have h₁ : (horizontalAxis j a : ℕ) < i := hai
      have h₂ : (i : ℕ) ≤ r := hr
      simp [horizontalAxis] at h₁
      omega
    have hr' : (r : ℕ) < j + 1 + n := r.isLt
    have hne : (⟨r - j, by omega⟩ : Fin (n + 1)) ≠ a := fun e => by
      have h₁ : j + (a : ℕ) < (i : ℕ) := hai
      have h₂ : (i : ℕ) ≤ r := hr
      have h₃ : (r : ℕ) - j = (a : ℕ) := congrArg Fin.val e
      omega
    have e : r.castSucc = horizontalAxis j (⟨r - j, by omega⟩ : Fin (n + 1)) :=
      Fin.ext (by simp [horizontalAxis]; omega)
    simp [Higher.horizontalIncl, Higher.lastUnit, Fin.castSucc_ne_last, graphMember, graphDir, hjr,
      hx, hne, x₀, ← e]

variable {K : Fin (j + 1 + (n + 1)) → ℕ} {I : ∀ i, IntSimplex (K i) l}
  (hcut : ∀ x (s : ExtSimplex l), (graphPoint j x (f (x, s.1)), s) ∈ boxFamily I →
    ∀ i t, (I i).a t s ≤ graphPoint j x (f (x, s.1)) i →
      graphPoint j x (f (x, s.1)) i ≤ (I i).b t s →
        ∃ a : Fin (n + 1), horizontalAxis j a < i ∧ heightSlope f x s.1 a ≠ 0)

include hcut

/-- Where the height gives a hypersurface the member is placed. -/
theorem isPlaced_graphMember : (graphMember j f hf).sheet.IsPlaced I := by
  intro v s hbox i t h h'
  rw [graphMember_path] at hbox h h'
  obtain ⟨a, hai, ha⟩ := hcut _ s hbox i t h h'
  exact surjective_fderiv_point_graphMember f hf v s hai ha

omit hcut in
/-- The sheared turn along the last axis. -/
theorem graphMember_lineAt_top (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) (t : unitInterval)
    (w : Fin (n + 1) → ℝ) :
    (graphMember j f hf).lineAt (v, s, t) w (topAxis j (n + 1)) =
      t * w (Fin.last n) + (1 - t) * ∑ a, graphTurn j n t w (horizontalAxis j a) *
        heightSlope f (planeTurned n v) s.1 a := by
  have e : topAxis j (n + 1) = Fin.last (j + 1 + n) := Fin.ext (by simp [topAxis]; omega)
  have ha : planeTurned n (graphAlong j n (Higher.horizontal (j + 1) n (graphTurn j n t w))) =
      fun a => graphTurn j n t w (horizontalAxis j a) := by
    simp [graphAlong, Higher.horizontal, horizontalAxis]
  show graphTurn j n t w _ + ((1 - (t : ℝ)) * (graphMember j f hf).slope (v, s.1)
    (graphAlong j n (Higher.horizontal (j + 1) n (graphTurn j n t w)))) •
      Higher.lastUnit (j + 1) n (topAxis j (n + 1)) = _
  rw [graphTurn_top, graphMember_slope, ha, e]
  simp [Higher.lastUnit]

omit hcut in
/-- The sheared turn off the last axis. -/
theorem graphMember_lineAt_of_ne (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) (t : unitInterval)
    (w : Fin (n + 1) → ℝ) {i : Fin (j + 1 + (n + 1))} (hi : i ≠ topAxis j (n + 1)) :
    (graphMember j f hf).lineAt (v, s, t) w i = graphTurn j n t w i := by
  have e : topAxis j (n + 1) = Fin.last (j + 1 + n) := Fin.ext (by simp [topAxis]; omega)
  simp [Higher.Member.lineAt, graphMember, Higher.lastUnit, Pi.single_eq_of_ne (e ▸ hi)]

omit hcut in
/-- **The bent segment is orthogonal to the sheared turn.** -/
theorem inner_bentLine_lineAt (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) (t : unitInterval)
    (u : ExtSimplex l → ℝ) (hu : u s = 1) (w : Fin (n + 1) → ℝ) :
    ∑ i, bentLine f u ((graphPoint j (planeTurned n v) (f (planeTurned n v, s.1)), s), t) i *
      (graphMember j f hf).lineAt (v, s, t) w i = 0 := by
  set q := ((graphPoint j (planeTurned n v) (f (planeTurned n v, s.1)), s) :
    (Fin (j + 1 + (n + 1)) → ℝ) × ExtSimplex l) with hq
  have hh : horizontal j (n + 1) q.1 = planeTurned n v := funext fun a => by simp [horizontal, hq]
  set S := heightSlope f (planeTurned n v) s.1 with hS
  set T := fun a : Fin (n + 1) => graphTurn j n t w (horizontalAxis j a) with hT
  have htop : bentLine f u (q, t) (topAxis j (n + 1)) = 1 - t := by
    rw [bentLine_topAxis hf]
    have : topAxis j (n + 1) ≠ Fin.castAdd (n + 1) (Fin.last j) :=
      Fin.ne_of_val_ne (by simp [topAxis])
    have h₃ : j ≤ (topAxis j (n + 1) : ℕ) := by simp [topAxis]
    simp only [heightLine, planeGradient, Pi.add_apply, Pi.smul_apply, smul_eq_mul, if_pos h₃,
      gradient_heightEqn_topAxis hf, Pi.single_eq_of_ne this]
    ring
  have hax : ∀ a : Fin (n + 1), bentLine f u (q, t) (horizontalAxis j a) =
      -((1 - (t : ℝ)) ^ 2 * S a) + if a = 0 then (t : ℝ) else 0 := fun a => by
    have h₁ : horizontalAxis j a ≠ topAxis j (n + 1) :=
      Fin.ne_of_val_ne (by simp [horizontalAxis, topAxis]; omega)
    have h₂ : horizontalAxis j a = Fin.castAdd (n + 1) (Fin.last j) ↔ a = 0 := by
      rw [Fin.ext_iff, Fin.ext_iff]
      simp only [horizontalAxis, Fin.val_castAdd, Fin.val_last, Fin.val_zero]
      omega
    have h₃ : j ≤ (horizontalAxis j a : ℕ) := by simp [horizontalAxis]
    have h₄ : gradient (heightEqn (j := j) f) q (horizontalAxis j a) = -S a := by
      rw [gradient_heightEqn_horizontalAxis hf, hh]
    have h₅ : u q.2 = 1 := hu
    simp only [bentLine, heightLine, planeGradient, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, h₅, h₄, if_pos h₃, Pi.single_apply, h₂, if_neg h₁]
    split_ifs <;> ring
  have hsplit : ∀ F : Fin (j + 1 + (n + 1)) → ℝ,
      (∀ i : Fin (j + 1 + (n + 1)), (i : ℕ) < j → F i = 0) →
      ∑ i, F i = (∑ a, F (horizontalAxis j a)) + F (topAxis j (n + 1)) := fun F hF => by
    rw [← Finset.sum_subset (Finset.subset_univ
      (insert (topAxis j (n + 1)) (Finset.univ.image (horizontalAxis j (n := n + 1)))))
      fun i _ hi => ?_, Finset.sum_insert, Finset.sum_image, add_comm]
    · exact fun a _ b _ e => Fin.ext (by simpa [horizontalAxis, Fin.ext_iff] using e)
    · simp [horizontalAxis, topAxis, Fin.ext_iff]
      omega
    · rcases lt_or_exists_horizontalAxis i with h | ⟨a, rfl⟩ | rfl
      · exact hF i h
      · simp at hi
      · simp at hi
  rw [hsplit _ fun i hi => ?_]
  · rw [htop, graphMember_lineAt_top, ← hS]
    rw [Finset.sum_congr rfl fun a _ => by
      rw [hax, graphMember_lineAt_of_ne f hf v s t w
        (Fin.ne_of_val_ne (by simp [horizontalAxis, topAxis]; omega))]]
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, graphTurn_space]
    rw [show (∑ a, -((1 - (t : ℝ)) ^ 2 * S a) * graphTurn j n t w (horizontalAxis j a)) =
      -((1 - (t : ℝ)) ^ 2) * ∑ a, graphTurn j n t w (horizontalAxis j a) * S a by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring]
    ring
  · have e : i = fixedAxis (n := n + 1) ⟨i, hi⟩ := Fin.ext rfl
    rw [e, bentLine_fixedAxis, zero_mul]

/-- **At weight one the hypersurface is the member.** -/
theorem Hypersurface.toTang_ofHeightBent_one (u : ExtSimplex l → ℝ) (hu : Continuous u)
    (h : ∀ s, u s = 1) :
    (Hypersurface.ofHeightBent I f hf hcut u hu).toTang =
      (graphMember j f hf).sheet.tangle (isPlaced_graphMember f hf hcut) := by
  have hcar : ∀ x : Total 0 (j + 1 + (n + 1)) l, IsZero I (heightEqn f) x.2 ↔
      x ∈ (graphMember j f hf).sheet.carrier I := fun x => by
    refine Iff.trans ?_ (graphMember j f hf).sheet.mem_carrier_iff.symm
    refine Hypersurface.isZero_ofHeight_iff.trans (and_congr Iff.rfl ⟨fun e => ?_, ?_⟩)
    · refine ⟨planeUnturned n (horizontal j (n + 1) x.2.1), ?_⟩
      rw [graphMember_path, planeTurned_planeUnturned]
      exact e
    · rintro ⟨v, e⟩
      rw [graphMember_path] at e
      have e' : horizontal j (n + 1) x.2.1 = planeTurned n v := funext fun a => by
        simp [horizontal, e]
      rw [e']
      exact e
  refine TangSimplex.ext_framing (PBordSimplex.ext rfl (Set.ext hcar)) fun s w hw hw' t => ?_
  set S := (graphMember j f hf).sheet
  set v := S.coord (fun i => w (Sum.inr i), s.1) with hv
  have hpt : (fun i => w (Sum.inr i)) = graphPoint j (planeTurned n v) (f (planeTurned n v, s.1)) :=
    hw'.2.trans (graphMember_path f hf v s.1)
  have hL : Injective (S.frame ((v, s), t)) := S.frame_injective _
  set b := bentLine f u (((fun i => w (Sum.inr i)), s), t) with hb
  have hb₀ : planeVector b ≠ 0 := fun e => bentLine_ne_zero (u := u) hf _
    (funext fun i => congrArg (fun v => v (Sum.inr i)) e)
  have hbf : planeVector b ∈ (fixedPlane j (n + 1))ᗮ :=
    mem_orthogonal_fixedPlane.2 fun a => bentLine_fixedAxis _ a
  show addLinePlane Hypersurface.finrank_normal ⟨planeVector b, hbf, hb₀⟩ =
    Higher.normalPlaneOf hL
  refine Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff
    (addLinePlane _ _).2.1 (Higher.normalPlaneOf hL).2.1).2 ?_)
  refine Submodule.eq_of_le_of_finrank_eq ?_ ((addLinePlane (Hypersurface.finrank_normal
    (j := j) (n := n + 1)) ⟨planeVector b, hbf, hb₀⟩).2.2.trans
      (Higher.normalPlaneOf hL).2.2.symm)
  refine (le_of_eq (toSubmodule_addLinePlane _ _)).trans
    ((sup_le ?_ ?_).trans (Higher.toSubmodule_normalPlaneOf hL).ge)
  · refine (Submodule.le_orthogonal_orthogonal _).trans (Submodule.orthogonal_le ?_)
    rintro _ ⟨z, rfl⟩
    refine mem_orthogonal_fixedPlane.2 fun a => ?_
    exact (graphMember_lineAt_of_ne f hf v s t z
      (Fin.ne_of_val_ne (by simp [topAxis]; omega))).trans (graphTurn_fixed _ _ _)
  · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_orthogonal]
    rintro _ ⟨z, rfl⟩
    have key := inner_bentLine_lineAt (j := j) f hf v s t u (h s) z
    rw [← hpt, ← hb] at key
    simp only [PiLp.inner_apply, Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty,
      zero_add]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) key
    simp [planeVector]
    exact Or.inl rfl

end Member

end TangleGeneral.Values
