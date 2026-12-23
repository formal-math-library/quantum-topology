import Canon.TangleGeneral.Higher.Proofs.Birth.Contract

/-!
# Sheets over an axis

A sheet over an axis has the positions `a X + L_X v` for the coordinate `X` along the axis and the
part `v` across it, and as height a profile of `X` with a form of `v` varying with `X`.  When the
rows read the coordinates, moved along the axis, and the maps `L_X` are injective across it, this
is an aligned birth chart on all coordinates.

## Main definitions

* `TangleGeneral.Higher.axisSheet p a L F`: the sheet with the form of `F` across the axis.
* `TangleGeneral.Higher.sheetSet ψ`: the points of a parametrised family.
* `TangleGeneral.Higher.IsAxisSheet p a L F sh`: the hypotheses on the data.

## Main results

* `TangleGeneral.Higher.IsAxisSheet.isBirthChart`: the chart.
-/

open Set Filter HigherBord
open CobordismGeneral (IsAxisFunction axisRestriction)
open CobordismGeneral.Generation (axisCross axisCross_self axisCross_single axisCross_eq_self
  single_add_axisCross axisCross_apply)
open scoped ContDiff Topology

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)}

/-- The positions and the height of a sheet over the axis of `p`. -/
def axisSheet (p : Fin (n + 1)) (a : ℝ × (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ)
    (L : ℝ × (Fin (l + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))
    (F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ)
    (q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) : Fin (k + (n + 1)) → ℝ :=
  Fin.snoc (a (q.1 p, q.2) + L (q.1 p, q.2) (axisCross p q.1)) (axisQuadratic p F q)

/-- The points of a family parametrised by all coordinates. -/
def sheetSet (ψ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ) :
    Set (Total 0 (k + (n + 1)) l) :=
  {z | ∃ x, ψ (x, z.2.2.1) = z.2.1}

/-- Its points at a parameter. -/
theorem mem_sheetSet_iff {ψ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
    (y : Fin (k + (n + 1)) → ℝ) (s : ExtSimplex l) :
    ((0 : Fin 0 → ℝ), y, s) ∈ sheetSet ψ ↔ ∃ x, (x, s.1) ∈ (univ : Set _) ∧ ψ (x, s.1) = y := by
  simp [sheetSet]

/-- **The data of a sheet**: smooth positions and maps across the axis, injective there, whose
last horizontal coordinates with a time read the coordinates moved along the axis, and a height
with a fold. -/
structure IsAxisSheet (p : Fin (n + 1)) (a : ℝ × (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ)
    (L : ℝ × (Fin (l + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))
    (F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ)
    (sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ) : Prop where
  /-- There is a time before the last. -/
  pos : 0 < n
  /-- The positions on the axis are smooth. -/
  contDiff_base : ContDiff ℝ ∞ a
  /-- The maps across the axis are smooth. -/
  contDiff_cross : ContDiff ℝ ∞ L
  /-- They are injective across the axis. -/
  eq_zero : ∀ z v, v p = 0 → L z v = 0 → v = 0
  /-- The height is smooth. -/
  contDiff_height : ContDiff ℝ ∞ F
  /-- It has a fold along the axis at every parameter. -/
  isAxisFunction : ∀ w, IsAxisFunction (fun x ↦ F (x, w)) p
  /-- The shift is smooth. -/
  contDiff_shift : ContDiff ℝ ∞ sh
  /-- The axis itself is not moved. -/
  shift_axis : ∀ z, sh z p = 0
  /-- On the axis the rows read its coordinate, moved. -/
  base_row : ∀ z, ∀ i : Fin (n + 1), ∀ (_ : i ≤ p) (_ : (p : ℕ) + 1 ≤ n + i) (r : Fin (k + n)),
    (r : ℕ) = k + n + i - ((p : ℕ) + 1) → a z r = (if i = p then z.1 else 0) + sh z i
  /-- Across it they read the coordinates. -/
  cross_row : ∀ z v, v p = 0 → ∀ i : Fin (n + 1), ∀ (_ : i ≤ p) (_ : (p : ℕ) + 1 ≤ n + i)
    (r : Fin (k + n)), (r : ℕ) = k + n + i - ((p : ℕ) + 1) → L z v r = v i

namespace IsAxisSheet

variable {a : ℝ × (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ}
  {L : ℝ × (Fin (l + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
  {F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
  {sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ} (h : IsAxisSheet p a L F sh)
include h

omit h in
/-- The horizontal coordinates of a sheet. -/
theorem horizontal_axisSheet (q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) :
    horizontal k n (axisSheet p a L F q) = a (q.1 p, q.2) + L (q.1 p, q.2) (axisCross p q.1) := by
  funext r
  simp [horizontal, axisSheet]

/-- The last horizontal coordinate is that of the axis. -/
theorem row_axis (x : Fin (n + 1) → ℝ) (w : Fin (l + 1) → ℝ) :
    horizontal k n (axisSheet p a L F (x, w)) ⟨k + n - 1, by have := h.pos; omega⟩ = x p := by
  have hn : (p : ℕ) + 1 ≤ n + p := by have := h.pos; omega
  have hr : ((⟨k + n - 1, by have := h.pos; omega⟩ : Fin (k + n)) : ℕ) =
      k + n + (p : ℕ) - ((p : ℕ) + 1) := by simp only; omega
  rw [horizontal_axisSheet, Pi.add_apply, h.base_row _ p le_rfl hn _ hr,
    h.cross_row _ _ (axisCross_self p x) p le_rfl hn _ hr, axisCross_self, h.shift_axis, if_pos rfl,
    add_zero, add_zero]

/-- The sheet is smooth. -/
theorem contDiff_axisSheet : ContDiff ℝ ∞ (axisSheet p a L F) := by
  have hz : ContDiff ℝ ∞ fun q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) ↦ (q.1 p, q.2) :=
    ((contDiff_apply ℝ ℝ p).comp contDiff_fst).prodMk contDiff_snd
  refine contDiff_pi.2 fun j ↦ ?_
  cases j using Fin.lastCases with
  | last => simpa [axisSheet] using contDiff_axisQuadratic h.contDiff_height p
  | cast j =>
    simpa [axisSheet, Function.comp_def] using
      (contDiff_apply ℝ ℝ j).comp ((h.contDiff_base.comp hz).add
      ((h.contDiff_cross.comp hz).clm_apply ((axisCross p).contDiff.comp contDiff_fst)))

/-- The horizontal part is injective on each parameter. -/
theorem injective_horizontal (w : Fin (l + 1) → ℝ) :
    Function.Injective fun x ↦ horizontal k n (axisSheet p a L F (x, w)) := by
  intro x y e
  have hX : x p = y p := by
    simpa only [h.row_axis] using congrFun e ⟨k + n - 1, by have := h.pos; omega⟩
  simp only [horizontal_axisSheet, hX, add_right_inj] at e
  have hxy : axisCross p x = axisCross p y :=
    sub_eq_zero.1 (h.eq_zero _ _ (by simp) (by rw [map_sub, e, sub_self]))
  rw [← single_add_axisCross p x, ← single_add_axisCross p y, hX, hxy]

/-- The horizontal part is an immersion on each parameter. -/
theorem injective_fderiv_horizontal (x : Fin (n + 1) → ℝ) (w : Fin (l + 1) → ℝ) :
    Function.Injective (fderiv ℝ (fun y ↦ horizontal k n (axisSheet p a L F (y, w))) x) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  have hd : Differentiable ℝ fun y ↦ horizontal k n (axisSheet p a L F (y, w)) :=
    ((horizontal k n).contDiff.comp (h.contDiff_axisSheet.comp
      (contDiff_id.prodMk contDiff_const))).differentiable (by simp)
  have hline : HasDerivAt (fun r : ℝ ↦ x + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h₁ : HasDerivAt (fun r : ℝ ↦ horizontal k n (axisSheet p a L F (x + r • v, w))) 0 0 := by
    rw [← hv]
    exact HasFDerivAt.comp_hasDerivAt (l := fun y ↦ horizontal k n (axisSheet p a L F (y, w)))
      (0 : ℝ) (by simpa using (hd x).hasFDerivAt) hline
  have hvp : v p = 0 := by
    have h₂ := hasDerivAt_pi.1 h₁ ⟨k + n - 1, by have := h.pos; omega⟩
    simp only [h.row_axis, Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h₂
    simpa using h₂.unique (((hasDerivAt_id (0 : ℝ)).mul_const (v p)).const_add (x p)) |>.symm
  refine h.eq_zero (x p, w) v hvp ?_
  simp only [horizontal_axisSheet, Pi.add_apply, Pi.smul_apply, hvp, smul_zero, add_zero, map_add,
    map_smul, axisCross_eq_self p hvp] at h₁
  refine HasDerivAt.unique ?_ h₁
  simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (L (x p, w) v)).const_add
    (L (x p, w) (axisCross p x))).const_add (a (x p, w))

/-- The rows of the sheet. -/
theorem row_axisSheet (q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) (i : Fin (n + 1)) (hi : i ≤ p)
    (hi' : (p : ℕ) + 1 ≤ n + i) :
    axisSheet p a L F q ⟨k + n + i - ((p : ℕ) + 1), by omega⟩ = q.1 i + sh (q.1 p, q.2) i := by
  have hr : k + n + i - ((p : ℕ) + 1) < k + n := by
    have := Fin.le_def.1 hi
    omega
  show axisSheet p a L F q (Fin.castSucc ⟨_, hr⟩) = _
  simp only [axisSheet, Fin.snoc_castSucc, Pi.add_apply]
  rw [h.base_row _ i hi hi' _ rfl, h.cross_row _ _ (by simp) i hi hi' _ rfl, axisCross_apply]
  split_ifs with e
  · subst e; ring
  · ring

/-- **The sheet is an aligned birth chart** on all coordinates. -/
theorem isBirthChart :
    IsBirthChart p (sheetSet (axisSheet p a L F)) univ (axisSheet p a L F) (axisQuadratic p F)
      sh where
  isOpen := isOpen_univ
  contDiffOn := h.contDiff_axisSheet.contDiffOn
  injective_fderiv := fun ⟨x, w⟩ _ ↦ by
    have hd : DifferentiableAt ℝ (fun y ↦ axisSheet p a L F (y, w)) x :=
      ((h.contDiff_axisSheet.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) x
    have hh := ((horizontal k n).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
    exact fun u u' he ↦ h.injective_fderiv_horizontal x w
      ((DFunLike.congr_fun hh u).trans
        ((congrArg (horizontal k n) he).trans (DFunLike.congr_fun hh u').symm))
  injOn := fun ⟨x, w⟩ _ ⟨y, w'⟩ _ e ↦ by
    obtain ⟨hφ, rfl : w = w'⟩ := Prod.mk.inj e
    exact Prod.ext (h.injective_horizontal w (congrArg (horizontal k n) hφ)) rfl
  mem_iff := mem_sheetSet_iff
  contDiff_height := contDiff_axisQuadratic h.contDiff_height p
  isAxisFunction := fun w ↦
    isAxisFunction_axisQuadratic h.contDiff_height (h.isAxisFunction w)
  contDiff_shift := h.contDiff_shift
  shift_axis := h.shift_axis
  last_eq := fun _ _ ↦ Fin.snoc_last _ _
  row_eq := fun q _ i hi hi' ↦ h.row_axisSheet q i hi hi'

end IsAxisSheet

end TangleGeneral.Higher
