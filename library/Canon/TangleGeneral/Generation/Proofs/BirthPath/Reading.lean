import Canon.TangleGeneral.Generation.Proofs.BirthPath.Form
import Canon.TangleGeneral.Generation.Proofs.Pair.Data

/-!
# The data of a pair of a path of births

A family of a path of births is that of pair data: its straight arcs, the sign of the parameter
and the turns of the parameter at all times, marked by the starts with the sign.

## Main definitions

* `TangleGeneral.Generation.BirthPath.Data.toPairData`: the data.

## Main results

* `TangleGeneral.Generation.BirthPath.Data.toMarked_toPairData`: they give the family.
-/

open Set HigherBord HigherTangle
open scoped ContDiff Matrix

noncomputable section

namespace TangleGeneral.Generation.BirthPath.Data

variable {k l : ℕ} (D : Data k l)

/-- The sign is the orientation of the sign of the parameter. -/
theorem orientation_eq_sign :
    orientation (D.turns (ExtSimplex.vertex 0)).2 = D.sign := by
  rw [sign]
  cases (D.turns (ExtSimplex.vertex 0)).2 <;> rfl

/-- The starts are unit vectors. -/
theorem dir_dotProduct_dir (s : ExtSimplex l) : D.dir s.1 ⬝ᵥ D.dir s.1 = 1 := by
  let v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) := (Turn.start (D.turns s).1).1
  have hv : ∑ i, v i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, mem_sphere_zero_iff_norm.1 (Turn.start (D.turns s).1).1.2,
      one_pow]
  rw [Fintype.sum_sum_type, Fintype.sum_empty, zero_add, Fin.sum_univ_castSucc,
    show v (Sum.inr (Fin.last k)) = 0 from (Turn.start (D.turns s).1).2, zero_pow two_ne_zero,
    add_zero] at hv
  simpa only [dotProduct, ← pow_two, D.dir_val] using hv

/-- The horizontal velocities of the arcs are the starts with the sign. -/
theorem dir_arc {s : ExtSimplex l} {v : ℝ} (hv : v ∈ D.arc.times s) :
    D.arc.dir s v = D.sign • D.dir s.1 :=
  funext fun i ↦
    PairArc.velocity_straight_castSucc _ _ _ _ _ _ _ _ _ _ _ _ hv i

/-- **The data of a pair** of the family. -/
def toPairData : PairData (cellLengths k) (cellGap k) l where
  I := intervals k l
  arc := D.arc
  cell := D.isFormOf_family.cell
  profile := D.isFormOf_family.profile
  unit s := by
    rw [D.dir_arc (D.arc.zero_mem s), smul_dotProduct, dotProduct_smul, D.dir_dotProduct_dir,
      smul_eq_mul, smul_eq_mul, mul_one, D.sign_mul_sign]
  up := (D.turns (ExtSimplex.vertex 0)).2
  turn q := D.member.turn (q.2.1, q.2.2)
  continuousOn_turn := (D.member.continuous_turn.comp continuous_snd).continuousOn
  turn_ne_zero q _ := D.member.turn_ne_zero _
  turn_zero s v hv := by
    rw [D.member.turn_zero, D.dir_arc hv, D.orientation_eq_sign]
    funext i
    cases i using Fin.lastCases with
    | cast i =>
      simp only [Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul, ← mul_assoc, D.sign_mul_sign,
        one_mul]
      rfl
    | last => simp
  turn_one s v _ := D.member.turn_one s
  mark p := D.sign • Fin.snoc (α := fun _ ↦ ℝ) (D.dir p.2.1) 0
  continuousOn_mark := by
    refine (continuous_pi fun i ↦ ?_).continuousOn
    cases i using Fin.lastCases with
    | cast i =>
      simp only [Pi.smul_apply, Fin.snoc_castSucc, smul_eq_mul]
      exact continuous_const.mul ((continuous_apply i).comp (D.contDiff_dir.continuous.comp
        (continuous_subtype_val.comp continuous_snd)))
    | last => simpa using continuous_const
  mark_pos s v hv := by
    rw [← D.arc.snoc_dir_rise, D.dir_arc hv]
    simp only [dotProduct, Fin.sum_univ_castSucc, Pi.smul_apply, Fin.snoc_castSucc, Fin.snoc_last,
      smul_eq_mul, mul_zero, zero_mul, add_zero]
    rw [Finset.sum_congr rfl fun i _ ↦ show D.sign * D.dir s.1 i * (D.sign * D.dir s.1 i) =
      D.dir s.1 i * D.dir s.1 i by rw [mul_mul_mul_comm, D.sign_mul_sign, one_mul]]
    exact (show (0 : ℝ) < 1 from one_pos).trans_eq (D.dir_dotProduct_dir s).symm

/-- The vertical velocities of the arcs are the slopes with the sign. -/
theorem rise_arc {s : ExtSimplex l} {v : ℝ} (hv : v ∈ D.arc.times s) :
    D.arc.rise s v = D.sign * D.member.slope (D.sign * v, s.1) := by
  rw [← D.arc.deriv_height hv, D.height_arc, D.slope_member,
    (CobordismLow.Sites.hasDerivAt_pairProfile _ v).deriv, ← mul_assoc, D.sign_mul_sign, one_mul,
    mul_pow, sq, sq, D.sign_mul_sign, one_mul]

/-- **The data give the family.** -/
theorem toMarked_toPairData : D.toPairData.toMarked = D.family := by
  have hor : orientation D.toPairData.up = D.sign := D.orientation_eq_sign
  have hM : D.toPairData.openCurve.carrier = D.member.curve.carrier (intervals k l) :=
    Set.ext fun x ↦ (D.toPairData.mem_carrier_iff x).trans (D.isFormOf_family.carrier x).symm
  refine MarkedSimplex.ext_mark (TangSimplex.ext_framing (PBordSimplex.ext rfl hM)
    fun s v hv hv' t ↦ ?_) fun q _ _ ↦ rfl
  refine Curve.normalPlane_congr (hv := D.toPairData.openCurve.boxVector_line_ne_zero (q := (v, s))
    hv t) (hw := D.member.curve.boxVector_line_ne_zero _) (congrArg boxVector ?_)
  set y : Fin (k + 1) → ℝ := fun i ↦ v (Sum.inr i) with hy
  set τ : ℝ := D.toPairData.openCurve.coord (y, s)
  obtain ⟨hτ, hp⟩ : (τ, s.1) ∈ D.toPairData.openCurve.dom ∧
      y = D.toPairData.openCurve.path (τ, s.1) :=
    D.toPairData.openCurve.coord_spec (x := (fun i ↦ v (Sum.inl i), y, s)) hv
  have htime : D.sign * τ ∈ D.arc.times s := hor ▸ hτ
  have hcoord : D.member.curve.coord (y, s.1) = τ := by
    rw [hp, show D.toPairData.openCurve.path (τ, s.1) = D.arc.path
      (orientation D.toPairData.up * τ, s.1) from rfl, hor, D.arc_path, ← mul_assoc,
      D.sign_mul_sign, one_mul, D.member.curve.coord_path]
  change shear (D.arc.dir s (orientation D.toPairData.up * τ))
      (D.arc.rise s (orientation D.toPairData.up * τ)) t (D.member.turn (s, t)) =
    D.member.lineAt (D.member.curve.coord (y, s.1), s, t)
  rw [hcoord, hor, D.dir_arc htime, D.rise_arc htime, ← mul_assoc, D.sign_mul_sign, one_mul]
  simp only [shear, Member.lineAt, Member.along_val]
  rw [show D.member.dir s.1 = D.dir s.1 from rfl, D.dir_dotProduct_dir, div_one, smul_dotProduct,
    smul_eq_mul, show (1 - (t : ℝ)) * (D.sign * D.member.slope (τ, s.1)) *
      (D.sign * (D.dir s.1 ⬝ᵥ fun i ↦ D.member.turn (s, t) i.castSucc)) =
      (D.sign * D.sign) * ((1 - (t : ℝ)) * D.member.slope (τ, s.1) *
        (D.dir s.1 ⬝ᵥ fun i ↦ D.member.turn (s, t) i.castSucc)) by ring, D.sign_mul_sign, one_mul]

end TangleGeneral.Generation.BirthPath.Data
