import Canon.TangleGeneral.Higher.Proofs.Birth.DualMove
import Canon.TangleGeneral.Higher.Proofs.Birth.ScaleMargins
import Canon.TangleGeneral.Higher.Proofs.Meets.SlotWeights

/-!
# The factors at the start of dual moves against squares along the axis row

On the second clock of a dual move the rows and the small scale stay.  So the multiples of the
square of the row of the axis which the slopes allow over the model at that scale are open in the
parameter, contain zero and are natural, and the factors with which they contain all multiples up
to a natural bound are margins closed upwards.

## Main definitions

* `TangleGeneral.Higher.dualEndSet`: the allowed multiples.
* `TangleGeneral.Higher.dualEndMargins`: **the factors.**

## Main results

* `TangleGeneral.Higher.isSlopeForm_of_dualEndMargins`: **with them the slopes allow the model
  plus the square.**
-/

open CategoryTheory Opposite Matrix Set HigherBord
open scoped ContDiff

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i : ℕ} {ι : Type*} [Fintype ι]
  (R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ) (a₀ : ι) {X : SSet.{0}}
  (E : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, X.obj L → DualEnds k n i L.unop.len)

/-- **The multiples of the square of the row of the axis allowed at a parameter** over the model
at the small scale once the rows have moved. -/
def dualEndSet {L : SimplexCategoryᵒᵖ} (x : X.obj L) :
    Set ((ExtSimplex L.unop.len × ℝ) × ℝ) :=
  {q | ∀ b,
    let F := (E x).fieldsAt (fun _ ↦ 1) R₀ a₀
    let u := q.1.1.1
    IsSlopeForm (F.readSlopes R₀ u b) (F.readRows u)
      (birthModelForm (F.scale u) (F.readRows u) (dualRow (F.readRows u) (Fin.last i)) +
        q.2 • vecMulVec (F.readSlopes R₀ u a₀ (Fin.last i)) (F.readSlopes R₀ u a₀ (Fin.last i)))}

variable {R₀ a₀}
  (hE : ∀ ⦃L⦄ (x : X.obj L), IsDualEnds R₀ a₀ (E x))
  (hmap : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : X.obj L) (s : ExtSimplex L'.unop.len),
    (E (X.map f x)).fixed s.1 = (E x).fixed (ExtSimplex.map f.unop.toOrderHom s).1)

include hmap in
/-- **It is natural.** -/
theorem mem_dualEndSet_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (x : X.obj L)
    (s : ExtSimplex L'.unop.len) (z c : ℝ) :
    ((s, z), c) ∈ dualEndSet R₀ a₀ E (X.map f x) ↔
      ((ExtSimplex.map f.unop.toOrderHom s, z), c) ∈ dualEndSet R₀ a₀ E x := by
  have e : ∀ {m : ℕ} (D : DualEnds k n i m) (u : Fin (m + 1) → ℝ) b,
      (D.fieldsAt (fun _ ↦ 1) R₀ a₀).readSlopes R₀ u b =
          ((D.fixed u).fieldsAt (fun _ ↦ 1) R₀ a₀).readSlopes R₀ 0 b ∧
        (D.fieldsAt (fun _ ↦ 1) R₀ a₀).readRows u =
          ((D.fixed u).fieldsAt (fun _ ↦ 1) R₀ a₀).readRows 0 ∧
        (D.fieldsAt (fun _ ↦ 1) R₀ a₀).scale u =
          ((D.fixed u).fieldsAt (fun _ ↦ 1) R₀ a₀).scale 0 := fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩
  simp only [dualEndSet, mem_ofPred_eq]
  refine forall_congr' fun b ↦ ?_
  rw [(e (E (X.map f x)) s.1 b).1, (e (E (X.map f x)) s.1 b).2.1, (e (E (X.map f x)) s.1 b).2.2,
    (e (E (X.map f x)) s.1 a₀).1, hmap f x s, ← (e (E x) _ b).1, ← (e (E x) _ b).2.1,
    ← (e (E x) _ b).2.2, ← (e (E x) _ a₀).1]

include hE in
/-- **It is open.** -/
theorem isOpen_dualEndSet {L : SimplexCategoryᵒᵖ} (x : X.obj L) :
    IsOpen (dualEndSet R₀ a₀ E x) := by
  have hF := (hE x).isDualFields_fieldsAt (fun _ ↦ (1 : ℝ)) contDiff_const
  set F := (E x).fieldsAt (fun _ ↦ 1) R₀ a₀
  have hu : Continuous fun q : (ExtSimplex L.unop.len × ℝ) × ℝ ↦ q.1.1.1 :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hS : ∀ b, Continuous fun q : (ExtSimplex L.unop.len × ℝ) × ℝ ↦
      F.readSlopes R₀ q.1.1.1 b := fun b ↦ continuous_const.matrix_mul <| continuous_pi fun c ↦
    continuous_pi fun e ↦
      (contDiff_orthoBasis hF.contDiff_splitForm hF.posDef_splitForm c e).continuous.comp hu
  have hB : Continuous fun q : (ExtSimplex L.unop.len × ℝ) × ℝ ↦ F.readRows q.1.1.1 :=
    continuous_pi fun c ↦ continuous_pi fun e ↦ (hF.contDiff_readRows c e).continuous.comp hu
  have hr : Continuous fun q : (ExtSimplex L.unop.len × ℝ) × ℝ ↦
      F.readSlopes R₀ q.1.1.1 a₀ (Fin.last i) := (continuous_apply _).comp (hS a₀)
  simp only [dualEndSet, ofPred_forall]
  exact isOpen_iInter_of_finite fun b ↦ isOpen_setOf_isSlopeForm (hS b) hB
    ((continuous_pi fun c ↦ continuous_pi fun e ↦
      (hF.contDiff_model hF.contDiff_scale c e).continuous.comp hu).add
        (continuous_snd.smul (hr.matrix_vecMulVec hr)))

include hE in
/-- **It contains zero.** -/
theorem zero_mem_dualEndSet {L : SimplexCategoryᵒᵖ} (x : X.obj L) (s : ExtSimplex L.unop.len)
    (z : ℝ) : ((s, z), (0 : ℝ)) ∈ dualEndSet R₀ a₀ E x := fun b ↦ by
  have hF := (hE x).isDualFields_fieldsAt (fun _ ↦ (1 : ℝ)) contDiff_const
  simp only [zero_smul, add_zero]
  exact isSlopeForm_birthModelForm (hF.pairsPositively _) b (hF.scale_pos _) (hF.scale_le _) _

variable (b : NaturalFunction X)

/-- **The factors at the start**: over them the slopes allow the squares up to the bound. -/
def dualEndMargins : SmoothMargins X ℝ :=
  flatEnoughMargins (fun _ x ↦ dualEndSet R₀ a₀ E x)
    ⟨fun _ _ ↦ ContinuousMap.const _ 0, fun _ _ _ _ _ ↦ rfl⟩
    ⟨fun _ _ ↦ ContinuousMap.const _ 1, fun _ _ _ _ _ ↦ rfl⟩ b
    (fun _ x ↦ isOpen_dualEndSet E hE x)
    (fun _ _ f x s z c ↦ mem_dualEndSet_map E hmap f x s z c)
    fun _ x s z _ ↦ zero_mem_dualEndSet E hE x s z

/-- They are closed upwards. -/
theorem isUpperSet_dualEndMargins {L : SimplexCategoryᵒᵖ} (x : X.obj L)
    (s : ExtSimplex L.unop.len) :
    IsUpperSet {Λ | (dualEndMargins E hE hmap b).Allows x s Λ} :=
  isUpperSet_flatEnoughMargins _ _ _ _ _ _ _ x s

/-- **With them the slopes allow the multiple of the model plus the square** up to the bound,
wherever the rows have moved. -/
theorem isSlopeForm_of_dualEndMargins {L : SimplexCategoryᵒᵖ} {x : X.obj L}
    {s : ExtSimplex L.unop.len} {Λ c : ℝ} (hΛ : (dualEndMargins E hE hmap b).Allows x s Λ)
    (hΛ₀ : 0 < 1 + Λ) (hc : |c| ≤ b.value x s) {τ : (Fin (L.unop.len + 1) → ℝ) → ℝ}
    (hτ : DualEnds.rowClock τ s.1 = 1) (a : ι) :
    let F := (E x).fieldsAt τ R₀ a₀
    let r := F.readSlopes R₀ s.1 a₀ (Fin.last i)
    IsSlopeForm (F.readSlopes R₀ s.1 a) (F.readRows s.1)
      ((1 + Λ) • birthModelForm (F.scale s.1) (F.readRows s.1)
          (dualRow (F.readRows s.1) (Fin.last i)) + c • vecMulVec r r) := by
  set F₁ := (E x).fieldsAt (fun _ ↦ (1 : ℝ)) R₀ a₀
  have h₁ : DualEnds.rowClock (fun _ : Fin (L.unop.len + 1) → ℝ ↦ (1 : ℝ)) s.1 = 1 :=
    pieceClock_one (show 0 ≤ 2 by norm_num)
  have hQ : ((E x).fieldsAt τ R₀ a₀).splitForm s.1 = F₁.splitForm s.1 := by
    simp [F₁, DualEnds.fieldsAt, DualFields.splitForm, DualEnds.baseFields, hτ, h₁]
  have hR : ∀ a, ((E x).fieldsAt τ R₀ a₀).readSlopes R₀ s.1 a = F₁.readSlopes R₀ s.1 a :=
    fun a ↦ by rw [DualFields.readSlopes, hQ]; rfl
  have hB : ((E x).fieldsAt τ R₀ a₀).readRows s.1 = F₁.readRows s.1 := by
    rw [DualFields.readRows, hQ]
    simp [F₁, DualEnds.fieldsAt, DualFields.readRows, DualEnds.baseFields, hτ, h₁]
  have hs : ((E x).fieldsAt τ R₀ a₀).scale s.1 = F₁.scale s.1 := by
    have e : ∀ τ' : (Fin (L.unop.len + 1) → ℝ) → ℝ, DualEnds.rowClock τ' s.1 = 1 →
        ((E x).fieldsAt τ' R₀ a₀).scale s.1 = 1 * slopeScale
          (((E x).fieldsAt τ' R₀ a₀).readSlopes R₀ s.1)
          (((E x).fieldsAt τ' R₀ a₀).readRows s.1) := fun τ' h' ↦ by
      show ((1 - DualEnds.rowClock τ' s.1) * (E x).startShare s.1 +
        DualEnds.rowClock τ' s.1) * _ = _
      rw [h', sub_self, zero_mul, zero_add]
      rfl
    rw [e τ hτ, e _ h₁, hB, funext hR]
  intro F r
  have hmem : ((s, (0 : ℝ)), c / (1 + Λ)) ∈ dualEndSet R₀ a₀ E x := by
    rcases (abs_nonneg c).trans hc |>.eq_or_lt with e | e
    · simpa [abs_nonpos_iff.1 (hc.trans e.ge)] using zero_mem_dualEndSet E hE x s 0
    · have := hΛ.2 0 (left_mem_uIcc) (c / b.value x s)
        ⟨by rw [le_div_iff₀ e]; linarith [neg_abs_le c],
          by rw [div_le_one e]; exact le_of_abs_le hc⟩
      simpa [div_mul_cancel₀ _ e.ne'] using this
  have := (hmem a).smul hΛ₀
  rw [smul_add, smul_smul, mul_div_cancel₀ _ hΛ₀.ne'] at this
  simpa only [F, r, hR, hB, hs] using this

end TangleGeneral.Higher
