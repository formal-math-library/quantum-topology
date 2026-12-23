import Canon.TangleGeneral.Generation.Proofs.BirthPath.Member
import Canon.TangleGeneral.Generation.Proofs.Pair.Cubic
import Canon.TangleGeneral.Generation.Proofs.Pair.FormSlot

/-!
# The path of births has the form of a pair

Run through in the sense of the sign, the curves of a path of births are straight arcs whose
height is the standard cubic, and the labels are positive on their velocities. So the families of
the path have the form of a pair in the gaps of the cell, with least slope that of the cubic,
negative before the time one half.

## Main definitions

* `TangleGeneral.Generation.BirthPath.cellGap`: the gaps of the cell.
* `TangleGeneral.Generation.BirthPath.Data.arc`: the curves as a pair arc.

## Main results

* `TangleGeneral.Generation.BirthPath.Data.isFormOf_family`: the families have the form.
* `TangleGeneral.Generation.BirthPath.Data.family_mem_pairPart`: they are in the parts of forms.
-/

open CategoryTheory Opposite Set HigherBord HigherTangle
open CobordismLow.Sites (pairProfile hasDerivAt_pairProfile)
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Generation.BirthPath

variable {k l : ℕ}

/-- The gaps of the cell. -/
def cellGap (k : ℕ) (i : Fin (k + 1)) : Fin (cellLengths k i) :=
  ⟨0, by rw [cellLengths_eq]; exact one_pos⟩

/-- The ends of a gap of the cell are the walls. -/
theorem gap_ends (i : Fin (k + 1)) (s : ExtSimplex l) :
    (intervals k l i).b (cellGap k i).castSucc s = -wall i ∧
      (intervals k l i).a (cellGap k i).succ s = wall i := by
  constructor <;> simp [intervals, cellGap]
  ring

/-- The standard cubics are pair profiles between the walls of the last direction. -/
theorem isPairProfile_pairProfile {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsPairProfile {v : ℝ | |v| < 3} (-3) (-2) 2 3 (pairProfile t) := by
  have d₁ : deriv (pairProfile t) = fun v ↦ 3 * v ^ 2 / 2 - 3 * (1 - 2 * t) / 2 :=
    funext fun v ↦ (hasDerivAt_pairProfile t v).deriv
  have d₂ : deriv (deriv (pairProfile t)) = fun v ↦ 3 * v := funext fun v ↦ by
    rw [d₁]
    exact ((((hasDerivAt_pow 2 v).const_mul (3 : ℝ)).div_const 2).sub_const _ |>.congr_deriv
      (by ring)).deriv
  refine ⟨by unfold CobordismLow.Sites.pairProfile; fun_prop,
    fun v _ hv ↦ by rw [d₂]; linarith, fun v _ hv ↦ by rw [d₂]; linarith,
    by rw [d₂]; simp, ⟨-2, by norm_num, by norm_num, by rw [d₁]; linarith [ht.1, ht.2]⟩,
    ⟨2, by norm_num, by norm_num, by rw [d₁]; linarith [ht.1, ht.2]⟩,
    fun v _ hv ↦ ?_, fun v _ hv ↦ ?_,
    fun y hy ↦ ⟨-5 / 2, by norm_num [abs_of_neg], fun v _ hv ↦ ?_⟩,
    fun y hy ↦ ⟨5 / 2, by norm_num [abs_of_pos], fun v _ hv ↦ ?_⟩⟩ <;>
    unfold CobordismLow.Sites.pairProfile
  · nlinarith [mul_nonneg (sq_nonneg (v + 1)) (show (0 : ℝ) ≤ 2 - v by linarith),
      mul_nonneg (neg_nonneg.2 hv) ht.1]
  · nlinarith [mul_nonneg (sq_nonneg (v - 1)) (show (0 : ℝ) ≤ 2 + v by linarith),
      mul_nonneg hv ht.1]
  · nlinarith [mul_nonneg (show (0 : ℝ) ≤ -5 / 2 - v by linarith) (sq_nonneg (v - 5 / 4)),
      mul_nonneg (show (0 : ℝ) ≤ -v by linarith) ht.1]
  · nlinarith [mul_nonneg (show (0 : ℝ) ≤ v - 5 / 2 by linarith) (sq_nonneg (v + 5 / 4)),
      mul_nonneg (show (0 : ℝ) ≤ v by linarith) ht.1]

namespace Data

variable (D : Data k l)

/-- **The curves run through in the sense of the sign**, as straight arcs. -/
def arc : PairArc k l :=
  PairArc.straight {q | |q.1| < 3} (isOpen_lt continuous_fst.abs continuous_const)
    (fun _ ↦ by simp)
    (fun _ ↦ by
      change {v : ℝ | |v| < 3}.OrdConnected
      simp only [abs_lt]
      exact ordConnected_Ioo)
    (fun _ ↦ ⟨3, Filter.Eventually.of_forall fun _ _ hv ↦ le_of_lt hv⟩)
    (fun _ ↦ 0) (fun σ ↦ D.sign • D.dir σ) contDiff_const (D.contDiff_dir.const_smul D.sign)
    (fun s e ↦ D.member.dotProduct_dir_ne_zero s (by
      rw [show D.member.dir s.1 = 0 from (smul_eq_zero.1 e).resolve_left D.sign_ne_zero]
      simp))
    (fun q ↦ pairProfile (D.time q.2) q.1) (by
      have := D.smooth_time
      unfold CobordismLow.Sites.pairProfile
      fun_prop)

/-- The arcs are the curves of the member at the times with the sign. -/
theorem arc_path (v : ℝ) (σ : Fin (l + 1) → ℝ) :
    D.arc.path (v, σ) = D.member.curve.path (D.sign * v, σ) := funext fun i ↦ by
  cases i using Fin.lastCases with
  | cast i => simp [arc, PairArc.straight, member, Member.ofTurn]; ring
  | last =>
    simp only [arc, PairArc.straight, Fin.snoc_last, Member.curve_path_last]
    change _ = D.sign * pairProfile (D.time σ) (D.sign * v)
    unfold sign CobordismLow.Sites.pairProfile
    split_ifs <;> ring

/-- The height of the arcs is the cubic. -/
theorem height_arc (s : ExtSimplex l) : D.arc.height s = pairProfile (D.time s.1) := by
  funext v
  simp [PairArc.height, arc, PairArc.straight]

/-- **The families have the form of a pair.** -/
theorem isFormOf_family : D.arc.IsFormOf D.family (cellGap k) where
  carrier x := by
    refine D.member.curve.mem_carrier_iff.trans (and_congr_right fun hbox ↦
      ⟨fun ⟨τ, hτ⟩ ↦ ⟨D.sign * τ, ?_, ?_⟩,
        fun ⟨v, _, hv⟩ ↦ ⟨D.sign * v, (hv.symm.trans (D.arc_path v _) :)⟩⟩)
    · change |D.sign * τ| < 3
      rw [abs_mul, D.abs_sign, one_mul]
      exact D.abs_lt_three (s := x.2.2) (hτ ▸ hbox)
    · rw [arc_path, ← mul_assoc, D.sign_mul_sign, one_mul, hτ]
  cell s v hv i := by
    change D.arc.path (v, s.1) i.castSucc ∈ Ioo ((intervals k l i.castSucc).b _ s)
      ((intervals k l i.castSucc).a _ s)
    rw [(gap_ends _ s).1, (gap_ends _ s).2, arc_path, Member.curve_path_castSucc]
    refine abs_lt.1 (lt_of_lt_of_le ?_ (three_le_wall i))
    change |D.sign * v * D.dir s.1 i| < 3
    rw [abs_mul, abs_mul, D.abs_sign, one_mul]
    exact (mul_le_of_le_one_right (abs_nonneg v) (D.abs_dir_le s i)).trans_lt hv
  profile s := by
    change IsPairProfile _ ((intervals k l (Fin.last k)).a 0 s)
      ((intervals k l (Fin.last k)).b _ s) ((intervals k l (Fin.last k)).a _ s)
      ((intervals k l (Fin.last k)).b (Fin.last _) s) _
    rw [(gap_ends _ s).1, (gap_ends _ s).2, (outer_ends _ s).1, (outer_ends _ s).2, D.height_arc,
      wall_last, show -(2 : ℝ) - 1 = -3 by norm_num, show (2 : ℝ) + 1 = 3 by norm_num]
    exact isPairProfile_pairProfile (D.time_mem s.1)
  mark s v hv h := by
    change 0 < (D.sign • Fin.snoc (α := fun _ ↦ ℝ) (D.dir s.1) 0 : Fin (k + 1) → ℝ) ⬝ᵥ
      D.arc.velocity s v
    rw [dotProduct, Fin.sum_univ_castSucc]
    simp only [Pi.smul_apply, Fin.snoc_castSucc, Fin.snoc_last, smul_zero, zero_mul, add_zero]
    have e : ∀ i : Fin k, D.arc.velocity s v i.castSucc = D.sign * D.dir s.1 i :=
      PairArc.velocity_straight_castSucc _ _ _ _ _ _ _ _ _ _ _ _ hv
    simp only [e, smul_eq_mul]
    rw [Finset.sum_congr rfl fun i _ ↦ show D.sign * D.dir s.1 i * (D.sign * D.dir s.1 i) =
      D.dir s.1 i * D.dir s.1 i by rw [mul_mul_mul_comm, D.sign_mul_sign, one_mul]]
    exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
      (Ne.symm (D.member.dotProduct_dir_ne_zero s))

/-- **The least slope of the arcs** is that of the cubic. -/
theorem deriv_height_arc_zero (s : ExtSimplex l) :
    deriv (D.arc.height s) 0 = 3 * (2 * D.time s.1 - 1) / 2 := by
  rw [height_arc, (hasDerivAt_pairProfile _ 0).deriv]
  ring

end Data

variable {L : SimplexCategoryᵒᵖ} (D : Data k L.unop.len)

/-- **The families are in the parts of the forms** of their least slopes. -/
theorem Data.family_mem_pairPart {J : Set ℝ}
    (hJ : ∀ s : ExtSimplex L.unop.len, 3 * (2 * D.time s.1 - 1) / 2 ∈ J) :
    (show ((Marked k).obj (op (HigherCat.cellIndex (k + 1) (k + 1)))).obj L from D.family) ∈
      (pairPart J (op (HigherCat.cellIndex (k + 1) (k + 1)))).obj L :=
  ⟨cellGap k, D.arc, D.isFormOf_family, fun s ↦ by rw [D.deriv_height_arc_zero s]; exact hJ s⟩

end TangleGeneral.Generation.BirthPath
