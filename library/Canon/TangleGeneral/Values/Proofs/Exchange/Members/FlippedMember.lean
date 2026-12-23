import Canon.TangleGeneral.Values.Proofs.Exchange.Members.GraphMember
import Canon.TangleGeneral.Higher.Proofs.Members.Frame

/-!
# Graphs of heights turning the other way

Reflecting the axis of space carries the member of sheets of a reflected height to a member with
the points of the height whose turn rotates the axis of space against the last one the other way.
The frames of both planes are orthonormal, so their coordinates are the least squares inverses.

## Main definitions

* `TangleGeneral.Values.axisFlip i`: the sign change of one coordinate.
* `TangleGeneral.Values.flippedMember`: the member turning the other way.

## Main results

* `TangleGeneral.Values.isPlaced_flippedMember`: it is placed with the member of the height.
* `TangleGeneral.Values.leftInverse_graphDir`: the coordinates along the plane.
-/

open Set Function HigherBord HigherTangle
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

variable {j n l N : ℕ}

/-! ### Changing one sign -/

/-- The sign change of one coordinate. -/
def axisFlip (i : ℕ) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun r => if (r : ℕ) = i then -ContinuousLinearMap.proj r
    else ContinuousLinearMap.proj r

/-- Its coordinates. -/
theorem axisFlip_apply (i : ℕ) (v : Fin N → ℝ) (r : Fin N) :
    axisFlip i v r = if (r : ℕ) = i then -v r else v r := by
  simp only [axisFlip, ContinuousLinearMap.coe_pi', apply_ite (fun L : (Fin N → ℝ) →L[ℝ] ℝ => L v)]
  simp

/-- It is an involution. -/
@[simp]
theorem axisFlip_axisFlip (i : ℕ) (v : Fin N → ℝ) : axisFlip i (axisFlip i v) = v := by
  funext r
  simp only [axisFlip_apply]
  split_ifs <;> simp

/-- A vector along another axis is kept. -/
theorem axisFlip_single {i : ℕ} {r : Fin N} (h : (r : ℕ) ≠ i) (c : ℝ) :
    axisFlip i (Pi.single r c) = Pi.single r c := by
  funext r'
  rw [axisFlip_apply]
  rcases eq_or_ne r' r with rfl | e
  · rw [if_neg h]
  · simp [Pi.single_eq_of_ne e]

/-- On the horizontal axes the flip of the axis of space flips the first coordinate. -/
theorem horizontal_axisFlip (x : Fin (j + 1 + n) → ℝ) :
    horizontal j n (axisFlip j x) = axisFlip 0 (horizontal j n x) := by
  funext a
  simp [horizontal, horizontalAxis, axisFlip_apply]

/-- The flip of a point of a graph. -/
theorem axisFlip_graphPoint (x : Fin (n + 1) → ℝ) (c : ℝ) :
    axisFlip j (graphPoint j x c) = graphPoint j (axisFlip 0 x) c := by
  funext i
  rw [axisFlip_apply]
  rcases lt_or_exists_horizontalAxis i with h | ⟨a, rfl⟩ | rfl
  · rw [graphPoint_of_lt _ _ h, graphPoint_of_lt _ _ h, neg_zero, ite_self]
  · simp only [graphPoint_horizontalAxis, axisFlip_apply]
    simp [horizontalAxis]
  · simp [topAxis, graphPoint]

/-- The flip commutes with the vectors whose last coordinate is zero. -/
theorem axisFlip_horizontalIncl (x : Fin (j + 1 + n) → ℝ) :
    axisFlip j (Higher.horizontalIncl (j + 1) n x) =
      Higher.horizontalIncl (j + 1) n (axisFlip j x) := by
  funext i
  rw [axisFlip_apply]
  refine Fin.lastCases (n := j + 1 + n) ?_ (fun i => ?_) i <;>
    simp [Higher.horizontalIncl, axisFlip_apply]

variable (f : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ)

/-- The height with the first coordinate flipped. -/
def flipHeight : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ :=
  fun q => f (axisFlip 0 q.1, q.2)

variable {f} (hf : ContDiff ℝ ∞ f)

/-- It is smooth. -/
theorem contDiff_flipHeight (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (flipHeight f) :=
  hf.comp (((axisFlip 0).contDiff.comp contDiff_fst).prodMk contDiff_snd)

include hf in
/-- Its slopes. -/
theorem heightSlope_flipHeight (x : Fin (n + 1) → ℝ) (s : Fin (l + 1) → ℝ) (a : Fin (n + 1)) :
    heightSlope (flipHeight f) x s a =
      (if a = 0 then -1 else 1) * heightSlope f (axisFlip 0 x) s a := by
  have h : HasFDerivAt (fun q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) => f (axisFlip 0 q.1, q.2))
      _ (x, s) :=
    (hf.differentiable (by simp) (axisFlip 0 x, s)).hasFDerivAt.comp (x, s)
      (((axisFlip 0).hasFDerivAt.comp (x, s) hasFDerivAt_fst).prodMk hasFDerivAt_snd)
  show fderiv ℝ (flipHeight f) (x, s) (Pi.single a 1, 0) = _
  unfold flipHeight
  rw [h.fderiv]
  show fderiv ℝ f (axisFlip 0 x, s) (axisFlip 0 (Pi.single a 1), 0) = _
  split_ifs with ha
  · have e : axisFlip 0 (Pi.single a (1 : ℝ)) = -Pi.single a 1 := by
      funext b
      rw [axisFlip_apply]
      rcases eq_or_ne b a with rfl | hb
      · simp [ha]
      · simp [Pi.single_eq_of_ne hb]
    rw [e, show ((-Pi.single a 1, 0) : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) =
      -((Pi.single a 1, 0) : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) by simp, map_neg]
    simp [heightSlope]
  · rw [axisFlip_single (i := 0) (fun h => ha (Fin.ext h)), one_mul]
    rfl

/-! ### The member turning the other way -/

variable (j f) in
/-- **The member of sheets of a height turning the other way.** -/
def flippedMember : Higher.Member (j + 1) n l where
  dir _ := (axisFlip j).comp (graphDir j n)
  along _ := (graphAlong j n).comp (axisFlip j)
  height := (graphMember j (flipHeight f) (contDiff_flipHeight hf)).height
  turn q := (axisFlip j).comp (graphTurn j n q.2)
  smooth_dir := contDiff_const
  continuous_along := continuous_const
  along_dir _ v := by simp [graphAlong_graphDir]
  smooth_height := (graphMember j (flipHeight f) (contDiff_flipHeight hf)).smooth_height
  continuous_turn :=
    continuous_const.clm_comp
      (graphMember j (flipHeight f) (contDiff_flipHeight hf)).continuous_turn
  injective_turn _ v w h := injective_graphTurn _ (by simpa using congrArg (axisFlip j) h)
  turn_zero _ := ContinuousLinearMap.ext fun v => by
    simp [graphTurn, axisFlip_horizontalIncl]
  turn_one _ := ContinuousLinearMap.ext fun v => funext fun i => by
    simp only [graphTurn, ContinuousLinearMap.comp_apply, axisFlip_apply]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [Higher.lastFrame]
    · simp [Higher.lastFrame, show j + 1 + (i : ℕ) ≠ j by omega]

/-- Its points are the flipped ones of the flipped height. -/
theorem flippedMember_point (q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) :
    (flippedMember j f hf).point q =
      axisFlip j ((graphMember j (flipHeight f) (contDiff_flipHeight hf)).point q) := by
  have e : axisFlip j (Higher.lastUnit (j + 1) n) = Higher.lastUnit (j + 1) n :=
    axisFlip_single (by simp; omega) 1
  simp only [Higher.Member.point, map_add, map_smul, e, axisFlip_horizontalIncl]
  rfl

/-- Its points are those of the graph. -/
theorem flippedMember_path (v : Fin (n + 1) → ℝ) (s : Fin (l + 1) → ℝ) :
    (flippedMember j f hf).sheet.path (v, s) =
      graphPoint j (axisFlip 0 (planeTurned n v)) (f (axisFlip 0 (planeTurned n v), s)) :=
  (flippedMember_point hf (v, s)).trans ((congrArg (axisFlip j)
    (graphMember_path (flipHeight f) (contDiff_flipHeight hf) v s)).trans
      (axisFlip_graphPoint _ _))

/-- Its sheared turns are the flipped ones. -/
theorem flippedMember_lineAt (q : (Fin (n + 1) → ℝ) × ExtSimplex l × unitInterval)
    (w : Fin (n + 1) → ℝ) :
    (flippedMember j f hf).lineAt q w =
      axisFlip j ((graphMember j (flipHeight f) (contDiff_flipHeight hf)).lineAt q w) := by
  have e : axisFlip j (Higher.lastUnit (j + 1) n) = Higher.lastUnit (j + 1) n :=
    axisFlip_single (by simp; omega) 1
  have hh : ∀ x : Fin (j + 1 + (n + 1)) → ℝ, Higher.horizontal (j + 1) n (axisFlip j x) =
      axisFlip j (Higher.horizontal (j + 1) n x) := fun x => funext fun i => by
    simp [Higher.horizontal, axisFlip_apply]
  simp only [Higher.Member.lineAt, add_apply, ContinuousLinearMap.smulRight_apply, map_add,
    map_smul, e]
  simp only [flippedMember, ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply, hh,
    axisFlip_axisFlip]
  rfl

variable {K : Fin (j + 1 + (n + 1)) → ℕ} {I : ∀ i, IntSimplex (K i) l}
  (hcut : ∀ x (s : ExtSimplex l), (graphPoint j x (f (x, s.1)), s) ∈ boxFamily I →
    ∀ i t, (I i).a t s ≤ graphPoint j x (f (x, s.1)) i →
      graphPoint j x (f (x, s.1)) i ≤ (I i).b t s →
        ∃ a : Fin (n + 1), horizontalAxis j a < i ∧ heightSlope f x s.1 a ≠ 0)

include hcut in
/-- Where the height gives a hypersurface it is placed. -/
theorem isPlaced_flippedMember : (flippedMember j f hf).sheet.IsPlaced I := by
  intro v s hbox i t h h'
  rw [flippedMember_path] at hbox h h'
  obtain ⟨a, hai, ha⟩ := hcut _ s hbox i t h h'
  have ha' : heightSlope (flipHeight f) (planeTurned n v) s.1 a ≠ 0 := by
    rw [heightSlope_flipHeight hf]
    exact mul_ne_zero (by split_ifs <;> norm_num) ha
  have key : ∀ (r : {r : Fin (j + 1 + (n + 1)) // i ≤ r}) (w : Fin (n + 1) → ℝ),
      fderiv ℝ (flippedMember j f hf).point (v, s.1) (w, 0) r.1 =
        fderiv ℝ (graphMember j (flipHeight f) (contDiff_flipHeight hf)).point (v, s.1)
          (w, 0) r.1 := fun r w => by
    have h₁ := (axisFlip (N := j + 1 + (n + 1)) j).hasFDerivAt.comp (v, s.1)
      (((graphMember j (flipHeight f) (contDiff_flipHeight hf)).smooth_point.differentiable
        (by simp)) (v, s.1)).hasFDerivAt
    rw [show (flippedMember j f hf).point =
      axisFlip j ∘ (graphMember j (flipHeight f) (contDiff_flipHeight hf)).point from
        funext (flippedMember_point hf), h₁.fderiv]
    refine (axisFlip_apply j _ r.1).trans (if_neg ?_)
    have h₂ : j + (a : ℕ) < (i : ℕ) := hai
    have h₃ : (i : ℕ) ≤ (r.1 : ℕ) := r.2
    omega
  intro w
  obtain ⟨x, hx⟩ := surjective_fderiv_point_graphMember (flipHeight f) (contDiff_flipHeight hf)
    v s hai ha' w
  exact ⟨x, (funext fun r => key r x).trans hx⟩

/-! ### The coordinates along the planes -/

/-- An orthonormal frame is inverted by its pairings. -/
theorem leftInverse_eq_of_pairing {m : ℕ} {L : (Fin m → ℝ) →L[ℝ] (Fin N → ℝ)}
    {A : (Fin N → ℝ) →L[ℝ] (Fin m → ℝ)} (hA : ∀ v, A (L v) = v)
    (h : ∀ x a, A x a = ∑ i, L (Pi.single a 1) i * x i) : Higher.leftInverse L = A := by
  have e : Higher.pairing L = A := ContinuousLinearMap.ext fun x => funext fun a => by
    simp [Higher.pairing, h]
  have e' : (Higher.pairing L).comp L = 1 := ContinuousLinearMap.ext fun v => by simp [e, hA]
  rw [Higher.leftInverse, e', Ring.inverse_one, e]
  rfl

/-- The coordinates along the horizontal plane are the pairings with its frame. -/
theorem graphAlong_eq_sum (x : Fin (j + 1 + n) → ℝ) (a : Fin (n + 1)) :
    graphAlong j n x a = ∑ i, graphDir j n (Pi.single a 1) i * x i := by
  induction a using Fin.lastCases with
  | last =>
    rw [Finset.sum_eq_single (⟨j, by omega⟩ : Fin (j + 1 + n))]
    · simp [graphAlong, planeUnturned, graphDir, planeTurned]
    · intro i _ hi
      rcases lt_or_ge (i : ℕ) j with h | h
      · simp [graphDir, show ¬j ≤ (i : ℕ) by omega]
      · have e : (i : ℕ) ≠ j := fun e => hi (Fin.ext e)
        have hi' : (⟨(i : ℕ) - j, by omega⟩ : Fin (n + 1)) =
            (⟨(i : ℕ) - j - 1, by omega⟩ : Fin n).succ :=
          Fin.ext (by simp only [Fin.val_succ]; omega)
        simp only [graphDir, planeTurned, ContinuousLinearMap.coe_pi', dif_pos h,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hi', Fin.cons_succ]
        rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (by simp; omega)), zero_mul]
    · simp
  | cast a =>
    rw [Finset.sum_eq_single (⟨j + (a + 1), by omega⟩ : Fin (j + 1 + n))]
    · have e : (⟨(a : ℕ) + 1, by omega⟩ : Fin (n + 1)) = a.succ := rfl
      simp [graphAlong, planeUnturned, graphDir, planeTurned, e]
    · intro i _ hi
      rcases lt_or_ge (i : ℕ) j with h | h
      · simp [graphDir, show ¬j ≤ (i : ℕ) by omega]
      · rcases eq_or_ne (i : ℕ) j with e | e
        · have hi' : (⟨(i : ℕ) - j, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext (by simp [e])
          simp [graphDir, h, planeTurned, hi']
        · have hi' : (⟨(i : ℕ) - j, by omega⟩ : Fin (n + 1)) =
              (⟨(i : ℕ) - j - 1, by omega⟩ : Fin n).succ :=
            Fin.ext (by simp only [Fin.val_succ]; omega)
          have hne : (⟨(i : ℕ) - j - 1, by omega⟩ : Fin n) ≠ a := fun e' => hi (Fin.ext (by
            have := congrArg Fin.val e'
            simp only at this ⊢
            omega))
          simp only [graphDir, planeTurned, ContinuousLinearMap.coe_pi', dif_pos h,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hi', Fin.cons_succ]
          rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (by simpa [Fin.ext_iff] using hne)), zero_mul]
    · simp

/-- **The least squares coordinates along the horizontal plane.** -/
theorem leftInverse_graphDir : Higher.leftInverse (graphDir j n) = graphAlong j n :=
  leftInverse_eq_of_pairing graphAlong_graphDir graphAlong_eq_sum

/-- **The least squares coordinates along the flipped plane.** -/
theorem leftInverse_axisFlip_graphDir :
    Higher.leftInverse ((axisFlip j).comp (graphDir j n)) =
      (graphAlong j n).comp (axisFlip j) := by
  refine leftInverse_eq_of_pairing (fun v => by simp [graphAlong_graphDir]) fun x a => ?_
  refine (graphAlong_eq_sum (axisFlip j x) a).trans (Finset.sum_congr rfl fun i _ => ?_)
  simp only [ContinuousLinearMap.comp_apply, axisFlip_apply]
  split_ifs <;> simp

end TangleGeneral.Values
