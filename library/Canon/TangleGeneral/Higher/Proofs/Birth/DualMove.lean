import Canon.TangleGeneral.Higher.Proofs.Birth.DualFrame
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightScale

/-!
# Moving a straight member to another framing and product

Two dual framings in a plane on which finitely many slopes pair positively are joined by a
straight line of such framings.  During a first clock the rows of a straight member follow this
line to those of a reference slope on the second framing, the product moves straight to a second
one and the scale stays below that of the slopes; during a second clock the model moves straight to
a multiple of one at a scale which the slopes allow on the second framing and the profile straight
to a second one with the same inflection.  At every time this is a frame of a straight move, so the
graphs at these times deform straight members into the others.

## Main definitions

* `TangleGeneral.Higher.DualEnds`: the data at the two ends.
* `TangleGeneral.Higher.DualEnds.fieldsAt`: **the fields at times of the parameters.**

## Main results

* `TangleGeneral.Higher.IsDualEnds.isDualFields_fieldsAt`: **they are fields at all times.**
* `TangleGeneral.Higher.IsDualEnds.isSlopeForm_of_allowed`: the allowed forms once the rows have
  moved.
* `TangleGeneral.Higher.IsDualEnds.timedHeight_zero`, `timedHeight_one`: the heights at the ends.
* `TangleGeneral.Higher.DualEnds.fieldsAt_congr`: the fields at a parameter read the data there.
-/

open Matrix Set HigherBord
open scoped ContDiff

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i l : ℕ}

/-- **The data at the ends of a move** of straight members over one plane. -/
structure DualEnds (k n i l : ℕ) where
  /-- The points of the axes. -/
  centre : (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ
  /-- The planes. -/
  plane : (Fin (l + 1) → ℝ) → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)
  /-- The profiles at the start. -/
  startProfile : ℝ × (Fin (l + 1) → ℝ) → ℝ
  /-- The profiles at the end. -/
  endProfile : ℝ × (Fin (l + 1) → ℝ) → ℝ
  /-- The framings at the start. -/
  startFraming : (Fin (l + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (i + 1)) ℝ
  /-- The rows at the start. -/
  startRows : (Fin (l + 1) → ℝ) → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ
  /-- The products at the start. -/
  startProduct : (Fin (l + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ
  /-- The scales at the start, as shares of those of the slopes. -/
  startShare : (Fin (l + 1) → ℝ) → ℝ
  /-- The factors of the forms at the start. -/
  startFactor : (Fin (l + 1) → ℝ) → ℝ
  /-- The framings at the end. -/
  endFraming : (Fin (l + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (i + 1)) ℝ
  /-- The products at the end. -/
  endProduct : (Fin (l + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ
  /-- The scales at the end. -/
  endScale : (Fin (l + 1) → ℝ) → ℝ
  /-- The factors at the end. -/
  endFactor : (Fin (l + 1) → ℝ) → ℝ

namespace DualEnds

variable {ι : Type*} (D : DualEnds k n i l) (τ : (Fin (l + 1) → ℝ) → ℝ)
  (R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ) (a₀ : ι)

/-- The first clock at times `τ` of the parameters. -/
def rowClock (u : Fin (l + 1) → ℝ) : ℝ :=
  pieceClock 0 (τ u)

/-- The second one. -/
def formClock (u : Fin (l + 1) → ℝ) : ℝ :=
  pieceClock 1 (τ u)

/-- The fields without their small scale. -/
def baseFields : DualFields k n i l where
  centre := D.centre
  plane := D.plane
  framing u := dualFramingPath (D.startFraming u) (D.endFraming u) (rowClock τ u)
  rows u := rowsPath (R₀ a₀) (D.startRows u) (D.startFraming u) (D.endFraming u) (rowClock τ u)
  product u := (1 - rowClock τ u) • D.startProduct u + rowClock τ u • D.endProduct u
  profile z := (1 - formClock τ z.2) * D.startProfile z + formClock τ z.2 * D.endProfile z
  scale _ := 1
  factor := D.startFactor
  endScale := D.endScale
  endFactor := D.endFactor
  share := formClock τ

/-- **The fields at times `τ`** of the parameters. -/
def fieldsAt [Fintype ι] : DualFields k n i l :=
  { D.baseFields τ R₀ a₀ with
    scale := fun u ↦ ((1 - rowClock τ u) * D.startShare u + rowClock τ u) *
      slopeScale ((D.baseFields τ R₀ a₀).readSlopes R₀ u) ((D.baseFields τ R₀ a₀).readRows u) }

/-- The data at one parameter. -/
def fixed (u : Fin (l + 1) → ℝ) : DualEnds k n i 0 where
  centre _ := D.centre u
  plane _ := D.plane u
  startProfile z := D.startProfile (z.1, u)
  endProfile z := D.endProfile (z.1, u)
  startFraming _ := D.startFraming u
  startRows _ := D.startRows u
  startProduct _ := D.startProduct u
  startShare _ := D.startShare u
  startFactor _ := D.startFactor u
  endFraming _ := D.endFraming u
  endProduct _ := D.endProduct u
  endScale _ := D.endScale u
  endFactor _ := D.endFactor u

/-- **Equal data at two parameters and equal times there give equal fixed frames.** -/
theorem fieldsAt_congr [Fintype ι] {m : ℕ} {D' : DualEnds k n i m}
    {τ' : (Fin (m + 1) → ℝ) → ℝ} {u : Fin (l + 1) → ℝ} {u' : Fin (m + 1) → ℝ}
    (h : D.fixed u = D'.fixed u') (hτ : τ u = τ' u') :
    (D.fieldsAt τ R₀ a₀).frame.fixed u = (D'.fieldsAt τ' R₀ a₀).frame.fixed u' := by
  have e : ∀ {o : ℕ} (E : DualEnds k n i o) σ v, (E.fieldsAt σ R₀ a₀).frame.fixed v =
      ((E.fixed v).fieldsAt (fun _ ↦ σ v) R₀ a₀).frame.fixed 0 := fun _ _ _ ↦ rfl
  rw [e D, e D', h, hτ]

end DualEnds

/-- **The hypotheses on the ends**, for slopes `R₀`, one of which gives the rows at the end:
smooth data, framings in the planes on which all slopes pair positively, inner products and, at
the end, a scale which the slopes allow. -/
structure IsDualEnds {ι : Type*} [Fintype ι] (R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ)
    (a₀ : ι) (D : DualEnds k n i l) : Prop where
  /-- The centres are smooth. -/
  contDiff_centre : ContDiff ℝ ∞ D.centre
  /-- The planes form a field. -/
  isPlaneField : IsPlaneField D.plane
  /-- The profiles at the start are smooth. -/
  contDiff_startProfile : ContDiff ℝ ∞ D.startProfile
  /-- So are those at the end. -/
  contDiff_endProfile : ContDiff ℝ ∞ D.endProfile
  /-- The framings at the start are smooth. -/
  contDiff_startFraming : ∀ a b, ContDiff ℝ ∞ fun u ↦ D.startFraming u a b
  /-- So are those rows. -/
  contDiff_startRows : ∀ a b, ContDiff ℝ ∞ fun u ↦ D.startRows u a b
  /-- And those products. -/
  contDiff_startProduct : ∀ a b, ContDiff ℝ ∞ fun u ↦ D.startProduct u a b
  /-- And those scales. -/
  contDiff_startShare : ContDiff ℝ ∞ D.startShare
  /-- And those factors. -/
  contDiff_startFactor : ContDiff ℝ ∞ D.startFactor
  /-- And the framings at the end. -/
  contDiff_endFraming : ∀ a b, ContDiff ℝ ∞ fun u ↦ D.endFraming u a b
  /-- And those products. -/
  contDiff_endProduct : ∀ a b, ContDiff ℝ ∞ fun u ↦ D.endProduct u a b
  /-- And those scales. -/
  contDiff_endScale : ContDiff ℝ ∞ D.endScale
  /-- And the factors. -/
  contDiff_endFactor : ContDiff ℝ ∞ D.endFactor
  /-- The products at the start are inner products. -/
  posDef_start : ∀ u, (D.startProduct u).PosDef
  /-- So are those at the end. -/
  posDef_end : ∀ u, (D.endProduct u).PosDef
  /-- The rows at the start invert the framings. -/
  rows_framing : ∀ u, D.startRows u * D.startFraming u = 1
  /-- These are orthogonal to their kernel. -/
  start_orth : ∀ u c y, D.startRows u *ᵥ y = 0 →
    (D.startFraming u *ᵥ c) ⬝ᵥ D.startProduct u *ᵥ y = 0
  /-- The framings at the start are in the planes. -/
  plane_start : ∀ (s : ExtSimplex l) z,
    D.plane s.1 (D.startFraming s.1 *ᵥ z) = D.startFraming s.1 *ᵥ z
  /-- So are those at the end. -/
  plane_end : ∀ (s : ExtSimplex l) z,
    D.plane s.1 (D.endFraming s.1 *ᵥ z) = D.endFraming s.1 *ᵥ z
  /-- The slopes pair positively on the framings at the start. -/
  pairing_start : ∀ u a z, z ≠ 0 → 0 < R₀ a *ᵥ (D.startFraming u *ᵥ z) ⬝ᵥ z
  /-- And on those at the end. -/
  pairing_end : ∀ u a z, z ≠ 0 → 0 < R₀ a *ᵥ (D.endFraming u *ᵥ z) ⬝ᵥ z
  /-- The scales at the start are positive. -/
  startShare_pos : ∀ u, 0 < D.startShare u
  /-- And at most those of the slopes. -/
  startShare_le : ∀ u, D.startShare u ≤ 1
  /-- The factors at the start are positive. -/
  startFactor_pos : ∀ u, 0 < D.startFactor u
  /-- The scales at the end are positive. -/
  endScale_pos : ∀ u, 0 < D.endScale u
  /-- So are the factors. -/
  endFactor_pos : ∀ u, 0 < D.endFactor u
  /-- The slopes allow the model at the end. -/
  end_allowed : ∀ u a y, y ≠ 0 →
    let B := dualRows (R₀ a₀) (D.endFraming u)
    let z := y - (D.endFraming u * B) *ᵥ y
    let G := splitProduct (D.endFraming u) B (D.endProduct u)
    z ⬝ᵥ G *ᵥ z - D.endScale u *
        (B *ᵥ y ⬝ᵥ B *ᵥ y - (B *ᵥ y) (Fin.last i) * (B *ᵥ y) (Fin.last i)) ≤ 0 →
      0 < R₀ a *ᵥ y ⬝ᵥ B *ᵥ y
  /-- The profiles of both ends have one inflection. -/
  inflected : ∀ u, ∃ x₀, IsInflectedProfile (fun X ↦ D.startProfile (X, u)) x₀ ∧
    IsInflectedProfile (fun X ↦ D.endProfile (X, u)) x₀

namespace IsDualEnds

variable {ι : Type*} [Fintype ι] {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {a₀ : ι}
  {D : DualEnds k n i l} (h : IsDualEnds R₀ a₀ D) (τ : (Fin (l + 1) → ℝ) → ℝ)
include h

/-- The framings on the way are those of the slopes. -/
theorem framing_pos (u : Fin (l + 1) → ℝ) (a : ι) (z : Fin (i + 1) → ℝ) (hz : z ≠ 0) :
    0 < R₀ a *ᵥ ((D.baseFields τ R₀ a₀).framing u *ᵥ z) ⬝ᵥ z :=
  dualFramingPath_pos (h.pairing_start u a) (h.pairing_end u a) (pieceClock_mem _ _) z hz

/-- The rows of the reference slope on them are independent. -/
theorem isUnit_det (u : Fin (l + 1) → ℝ) :
    IsUnit (R₀ a₀ * (D.baseFields τ R₀ a₀).framing u).det :=
  isUnit_det_mul_framing (h.framing_pos τ u a₀)

/-- The rows on the way invert them. -/
theorem rows_mul (u : Fin (l + 1) → ℝ) :
    (D.baseFields τ R₀ a₀).rows u * (D.baseFields τ R₀ a₀).framing u = 1 :=
  rowsPath_mul (h.isUnit_det τ u)

/-- The products on the way are inner products. -/
theorem posDef_product (u : Fin (l + 1) → ℝ) : ((D.baseFields τ R₀ a₀).product u).PosDef := by
  rcases (pieceClock_mem 0 (τ u)).1.lt_or_eq with hc | hc
  · exact PosDef.posSemidef_add
      ((h.posDef_start u).posSemidef.smul (sub_nonneg.2 (pieceClock_mem _ _).2))
      ((h.posDef_end u).smul hc)
  · simpa [DualEnds.baseFields, DualEnds.rowClock, ← hc] using h.posDef_start u

variable (hτ : ContDiff ℝ ∞ τ)

section

omit h
include hτ

/-- The clocks are smooth. -/
theorem contDiff_clock (j : ℕ) : ContDiff ℝ ∞ fun u ↦ pieceClock j (τ u) :=
  (contDiff_pieceClock j).comp hτ

end

include hτ

/-- The framings on the way are smooth. -/
theorem contDiff_framing (a : Fin (k + n)) (b : Fin (i + 1)) :
    ContDiff ℝ ∞ fun u ↦ (D.baseFields τ R₀ a₀).framing u a b := by
  simp only [DualEnds.baseFields, dualFramingPath, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact ((contDiff_const.sub (contDiff_clock τ hτ 0)).mul (h.contDiff_startFraming a b)).add
    ((contDiff_clock τ hτ 0).mul (h.contDiff_endFraming a b))

/-- So are the rows. -/
theorem contDiff_rows (a : Fin (i + 1)) (b : Fin (k + n)) :
    ContDiff ℝ ∞ fun u ↦ (D.baseFields τ R₀ a₀).rows u a b :=
  contDiff_iff_contDiffAt.2 fun u ↦ by
    have hL : ∀ a b, ContDiffAt ℝ ∞ (fun u ↦ (D.baseFields τ R₀ a₀).framing u a b) u :=
      fun a b ↦ (h.contDiff_framing τ hτ a b).contDiffAt
    have hψ : ∀ a b, ContDiffAt ℝ ∞
        (fun u ↦ dualRows (R₀ a₀) ((D.baseFields τ R₀ a₀).framing u) a b) u :=
      contDiffAt_mul_apply (contDiffAt_inv_apply
        (contDiffAt_mul_apply (fun _ _ ↦ contDiffAt_const) hL) (h.isUnit_det τ u))
        fun _ _ ↦ contDiffAt_const
    simp only [DualEnds.baseFields, rowsPath, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply]
    exact (hψ a b).add (((contDiff_const.sub (contDiff_clock τ hτ 0)).contDiffAt).mul
      ((h.contDiff_startRows a b).contDiffAt.sub (contDiffAt_mul_apply
        (fun a b ↦ (h.contDiff_startRows a b).contDiffAt) (contDiffAt_mul_apply hL hψ) a b)))

omit hτ in
/-- **Once the rows are those of the reference slope**, multiples of models with second derivatives
along the axis are allowed where the slopes allow these on the framing at the end. -/
theorem isSlopeForm_of_allowed (u : Fin (l + 1) → ℝ) (hc1 : DualEnds.rowClock τ u = 1) {b : ι}
    {ε m c : ℝ} (hm : 0 < m)
    (hallow : ∀ y, y ≠ 0 →
      let B := dualRows (R₀ a₀) (D.endFraming u)
      let z := y - (D.endFraming u * B) *ᵥ y
      let G := splitProduct (D.endFraming u) B (D.endProduct u)
      z ⬝ᵥ G *ᵥ z - ε *
          (B *ᵥ y ⬝ᵥ B *ᵥ y - (B *ᵥ y) (Fin.last i) * (B *ᵥ y) (Fin.last i)) +
          c / m * (R₀ a₀ *ᵥ y) (Fin.last i) ^ 2 ≤ 0 →
        0 < R₀ b *ᵥ y ⬝ᵥ B *ᵥ y) :
    let F := D.baseFields τ R₀ a₀
    let r := F.readSlopes R₀ u a₀ (Fin.last i)
    IsSlopeForm (F.readSlopes R₀ u b) (F.readRows u)
      (m • birthModelForm ε (F.readRows u) (dualRow (F.readRows u) (Fin.last i)) +
        c • vecMulVec r r) := by
  intro F r x hx hle
  have hG := posDef_splitProduct (L := F.framing u) (B := F.rows u) (h.posDef_product τ u)
  set y := orthoLift (F.splitForm u) x
  have hy : y ≠ 0 := fun e ↦ hx <| by
    rw [← orthoRead_orthoLift hG x]
    exact (congrArg _ e).trans (map_zero _)
  have hL : F.framing u = D.endFraming u := by
    show dualFramingPath _ _ _ = _
    rw [hc1, dualFramingPath_one]
  have hB : F.rows u = dualRows (R₀ a₀) (D.endFraming u) := by
    show rowsPath _ _ _ _ _ = _
    rw [hc1, rowsPath_one]
  have hq : F.product u = D.endProduct u := by simp [F, DualEnds.baseFields, hc1]
  have hr : r ⬝ᵥ x = (R₀ a₀ *ᵥ y) (Fin.last i) := by
    show ((R₀ a₀ * orthoBasis (F.splitForm u)) *ᵥ x) (Fin.last i) = _
    rw [← mulVec_mulVec]
    rfl
  have hform := orthoRead_birthModelForm (h.posDef_product τ u) (h.rows_mul τ u) ε
    (Fin.last i) y
  change orthoRead (F.splitForm u) y ⬝ᵥ _ *ᵥ orthoRead (F.splitForm u) y = _ at hform
  rw [show orthoRead (F.splitForm u) y = x from orthoRead_orthoLift hG x] at hform
  replace hform : x ⬝ᵥ birthModelForm ε (F.readRows u) (dualRow (F.readRows u) (Fin.last i)) *ᵥ x =
      _ := hform
  have hker : ∀ y, (F.framing u * F.rows u) *ᵥ (y - (F.framing u * F.rows u) *ᵥ y) = 0 :=
    fun y ↦ by
      rw [mulVec_sub, mulVec_mulVec, Matrix.mul_assoc (F.framing u) (F.rows u),
        ← Matrix.mul_assoc (F.rows u) (F.framing u), h.rows_mul τ u, Matrix.one_mul, sub_self]
  have key := hallow y hy
  rw [← hB, ← hL, ← hq] at key
  simp only [dotProduct_splitProduct, hker, mulVec_zero, dotProduct_zero, zero_add,
    sub_zero] at key
  show 0 < (R₀ b * orthoBasis (F.splitForm u)) *ᵥ x ⬝ᵥ
    (F.rows u * orthoBasis (F.splitForm u)) *ᵥ x
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine key (nonpos_of_mul_nonpos_right (le_trans (le_of_eq ?_) hle) hm)
  rw [add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, hform, vecMulVec_mulVec, dotProduct_smul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, dotProduct_comm x r, hr]
  field_simp
  rfl

/-- **At all times the fields are those of straight frames.** -/
theorem isDualFields_fieldsAt : IsDualFields R₀ (D.fieldsAt τ R₀ a₀) := by
  set F := D.baseFields τ R₀ a₀
  have hpair : ∀ u a, PairsPositively (F.readSlopes R₀ u a) (F.readRows u) := fun u a ↦
    pairsPositively_orthoBasis (h.posDef_product τ u) (h.rows_mul τ u) (h.framing_pos τ u a)
  have hq : ∀ a b, ContDiff ℝ ∞ fun u ↦ F.product u a b := fun a b ↦ by
    simp only [F, DualEnds.baseFields, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact ((contDiff_const.sub (contDiff_clock τ hτ 0)).mul (h.contDiff_startProduct a b)).add
      ((contDiff_clock τ hτ 0).mul (h.contDiff_endProduct a b))
  have hG : ∀ a b, ContDiff ℝ ∞ fun u ↦ F.splitForm u a b := fun a b ↦ by
    have hP : ∀ a b, ContDiff ℝ ∞ fun u ↦ (F.framing u * F.rows u) a b := fun a b ↦ by
      simp only [Matrix.mul_apply]
      exact ContDiff.sum fun c _ ↦ (h.contDiff_framing τ hτ a c).mul (h.contDiff_rows τ hτ c b)
    simp only [DualFields.splitForm, splitProduct, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.sub_apply]
    simp only [Matrix.mul_apply] at hP
    exact (ContDiff.sum fun c _ ↦ (ContDiff.sum fun e _ ↦ (hP e a).mul (hq e c)).mul (hP c b)).add
      (ContDiff.sum fun c _ ↦ (ContDiff.sum fun e _ ↦ (contDiff_const.sub (hP e a)).mul
        (hq e c)).mul (contDiff_const.sub (hP c b)))
  have hQ := contDiff_orthoBasis hG fun u ↦ posDef_splitProduct (h.posDef_product τ u)
  refine
    { contDiff_centre := h.contDiff_centre
      isPlaneField := h.isPlaneField
      contDiff_framing := h.contDiff_framing τ hτ
      contDiff_rows := h.contDiff_rows τ hτ
      contDiff_product := hq
      contDiff_profile := ((contDiff_const.sub ((contDiff_clock τ hτ 1).comp contDiff_snd)).mul
        h.contDiff_startProfile).add
          (((contDiff_clock τ hτ 1).comp contDiff_snd).mul h.contDiff_endProfile)
      contDiff_scale := ?_
      contDiff_factor := h.contDiff_startFactor
      factor_pos := h.startFactor_pos
      contDiff_endScale := h.contDiff_endScale
      contDiff_endFactor := h.contDiff_endFactor
      contDiff_share := contDiff_clock τ hτ 1
      posDef := h.posDef_product τ
      rows_framing := h.rows_mul τ
      plane_framing := fun s z ↦ ?_
      pairing_pos := h.framing_pos τ
      scale_pos := fun u ↦ mul_pos ?_ (slopeScale_pos _ _)
      scale_le := fun u ↦ mul_le_of_le_one_left (slopeScale_pos _ _).le ?_
      endScale_pos := h.endScale_pos
      endFactor_pos := h.endFactor_pos
      share_mem := fun u ↦ pieceClock_mem _ _
      end_allowed := fun u a hc x hx hle ↦ ?_
      inflected := fun u ↦
        let ⟨x₀, h₁, h₂⟩ := h.inflected u
        ⟨x₀, (h₁.blend h₂ (pieceClock_mem 1 (τ u)) :)⟩ }
  · refine ((((contDiff_const.sub (contDiff_clock τ hτ 0)).mul h.contDiff_startShare).add
      (contDiff_clock τ hτ 0))).mul (contDiff_iff_contDiffAt.2 fun u ↦ ?_)
    refine contDiffAt_slopeScale (fun a b c ↦ ?_) (fun b c ↦ ?_) (hpair u)
    · exact contDiffAt_mul_apply (M := fun _ ↦ R₀ a) (fun _ _ ↦ contDiffAt_const)
        (fun a b ↦ (hQ a b).contDiffAt) b c
    · exact contDiffAt_mul_apply (fun a b ↦ (h.contDiff_rows τ hτ a b).contDiffAt)
        (fun a b ↦ (hQ a b).contDiffAt) b c
  · show D.plane s.1 (dualFramingPath _ _ _ *ᵥ z) = dualFramingPath _ _ _ *ᵥ z
    simp only [dualFramingPath, add_mulVec, smul_mulVec, map_add, map_smul, h.plane_start s z,
      h.plane_end s z]
  · have hc := pieceClock_mem 0 (τ u)
    rcases hc.1.lt_or_eq with h0 | h0
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hc.2) (h.startShare_pos u).le) h0
    · simpa [DualEnds.rowClock, ← h0] using h.startShare_pos u
  · show (1 - _) * _ + _ ≤ (1 : ℝ)
    nlinarith [h.startShare_le u,
      (pieceClock_mem 0 (τ u)).2, h.startShare_pos u,
      show DualEnds.rowClock τ u = pieceClock 0 (τ u) from rfl]
  · refine h.isSlopeForm_of_allowed τ u ((pieceClock_succ 0 _).resolve_left hc) (m := 1) (c := 0)
      one_pos (fun y hy hle ↦ h.end_allowed u a y hy (by simpa using hle)) x hx ?_
    simp only [one_smul, zero_smul, add_zero]
    exact hle

omit τ hτ in
/-- **Where the time is zero the height is that of the start.** -/
theorem timedHeight_zero (τ : (Fin (l + 1) → ℝ) → ℝ) (hτ : ContDiff ℝ ∞ τ) {s : ExtSimplex l}
    (h0 : τ s.1 = 0) (ax : Fin (k + n)) (y : Fin (k + n) → ℝ) :
    let z := y - D.centre s.1
    let r := z - (D.startFraming s.1 * D.startRows s.1) *ᵥ z
    let B := D.startRows s.1
    (D.fieldsAt τ R₀ a₀).frame.timedHeight ax (fun _ ↦ 0) (y, s.1) = D.startProfile (y ax, s.1) +
      D.startFactor s.1 / 2 * (r ⬝ᵥ D.startProduct s.1 *ᵥ r - D.startShare s.1 * slopeScale
          (fun a ↦ R₀ a * orthoBasis (D.startProduct s.1))
          (D.startRows s.1 * orthoBasis (D.startProduct s.1)) *
        (B *ᵥ z ⬝ᵥ B *ᵥ z - (B *ᵥ z) (Fin.last i) * (B *ᵥ z) (Fin.last i))) := by
  intro z r B
  have hB := rowsPath_zero (E := R₀ a₀) (L₁ := D.endFraming s.1) (h.rows_framing s.1)
  have hsplit := splitProduct_eq_self (q := D.startProduct s.1) (h.rows_framing s.1)
    (by simpa [conjTranspose_eq_transpose_of_trivial] using (h.posDef_start s.1).1.eq)
    (h.start_orth s.1)
  have hR : ∀ (G : DualFields k n i l) (u : Fin (l + 1) → ℝ),
      G.readSlopes R₀ u = fun a ↦ R₀ a * orthoBasis (G.splitForm u) := fun _ _ ↦ rfl
  rw [(h.isDualFields_fieldsAt τ hτ).timedHeight_frame]
  simp only [z, r, B, DualEnds.fieldsAt, hR, DualEnds.baseFields, DualFields.readRows,
    DualFields.splitForm, DualEnds.rowClock, DualEnds.formClock, h0,
    pieceClock_zero, dualFramingPath_zero, hB, hsplit, sub_zero, one_mul, zero_mul, add_zero,
    zero_smul, one_smul]
  ring

omit τ hτ in
/-- **Where it is one it is that of the end.** -/
theorem timedHeight_one (τ : (Fin (l + 1) → ℝ) → ℝ) (hτ : ContDiff ℝ ∞ τ) {s : ExtSimplex l}
    (h1 : τ s.1 = 1) (ax : Fin (k + n)) (y : Fin (k + n) → ℝ) :
    let z := y - D.centre s.1
    let B := dualRows (R₀ a₀) (D.endFraming s.1)
    let r := z - (D.endFraming s.1 * B) *ᵥ z
    (D.fieldsAt τ R₀ a₀).frame.timedHeight ax (fun _ ↦ 0) (y, s.1) = D.endProfile (y ax, s.1) +
      D.endFactor s.1 / 2 * (r ⬝ᵥ D.endProduct s.1 *ᵥ r - D.endScale s.1 *
        (B *ᵥ z ⬝ᵥ B *ᵥ z - (B *ᵥ z) (Fin.last i) * (B *ᵥ z) (Fin.last i))) := by
  intro z B r
  rw [(h.isDualFields_fieldsAt τ hτ).timedHeight_frame]
  simp only [z, r, B, DualEnds.fieldsAt, DualEnds.baseFields, DualEnds.rowClock,
    DualEnds.formClock, h1, pieceClock_one (show 0 ≤ 2 by norm_num),
    pieceClock_one (show 1 ≤ 2 by norm_num), dualFramingPath_one, rowsPath_one, sub_self, zero_smul,
    one_smul, zero_add, one_mul, zero_mul]
  ring

end IsDualEnds

end TangleGeneral.Higher

end
