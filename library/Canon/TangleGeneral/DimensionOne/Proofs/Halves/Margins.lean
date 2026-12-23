import Canon.TangleGeneral.Slices.Proofs.LabelledZero.Forget

/-!
# Labelled configurations with margins

A configuration labelled in `X × ℝ` has margins when the second label is a smooth radius in
`(0, 1/2]` on each curve, less than the distance of the curve to the ends of the intervals in each
direction, and two radii add up to less than the Euclidean distance of their curves.  Selected
intervals keep the margins.  Admissible radii form a convex set with a point which depends smoothly
on the configuration and commutes with pullbacks, so forgetting the radii is a homotopy equivalence
at each multi-index.

## Main definitions

* `TangleGeneral.DimensionOne.HasMargins I τ`: the condition on a coloured configuration.
* `TangleGeneral.DimensionOne.marginSub a`: the labelled configurations with margins.
* `TangleGeneral.DimensionOne.marginForget a`: forgetting the radii.
* `TangleGeneral.DimensionOne.marginSection a K`: the radii given by a formula.

## Main results

* `TangleGeneral.DimensionOne.isWeakEquivalence_marginForget_app`: forgetting the radii is a
  weak equivalence at each multi-index.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat HigherBord HigherTangle
open TangleGeneral.DimensionZero
open TangleGeneral.Labels (LabelledSimplex)
open TangleGeneral.Local (Sub)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.DimensionOne

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {d l m : ℕ}
  {K : Fin d → SimplexCategory}

/-! ### Changing colours -/

open Classical in
/-- A coloured configuration with changed colours. -/
def recolour (τ : ColouredSpread X K l)
    (F : C(ExtSimplex l, X) × (ExtCurve d l × DeltaN.Cell K) → C(ExtSimplex l, Y)) :
    ColouredSpread Y K l where
  points := τ.points.image fun x ↦ (F x, x.2)
  eq_of_toFun_eq a ha b hb s h := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
    rw [τ.eq_of_toFun_eq x hx y hy s h]
  lt_of_cell_lt a ha b hb i h s := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
    exact τ.lt_of_cell_lt x hx y hy i h s

/-- The curves of a configuration with changed colours. -/
theorem mem_recolour {τ : ColouredSpread X K l}
    {F : C(ExtSimplex l, X) × (ExtCurve d l × DeltaN.Cell K) → C(ExtSimplex l, Y)}
    {z : C(ExtSimplex l, Y) × (ExtCurve d l × DeltaN.Cell K)} :
    z ∈ (recolour τ F).points ↔ ∃ x ∈ τ.points, (F x, x.2) = z := by
  classical
  simp only [recolour, Finset.mem_image]

/-- Changing colours keeps the configuration. -/
theorem uncolour_recolour (τ : ColouredSpread X K l)
    (F : C(ExtSimplex l, X) × (ExtCurve d l × DeltaN.Cell K) → C(ExtSimplex l, Y)) :
    (recolour τ F).uncolour = τ.uncolour := by
  refine Spread.ext (Finset.ext fun b ↦ ?_)
  simp only [ColouredSpread.mem_uncolour, mem_recolour]
  exact ⟨fun ⟨_, x, hx, e⟩ ↦ ⟨x.1, (show x.2 = b from (Prod.ext_iff.1 e).2) ▸ hx⟩,
    fun ⟨u, hu⟩ ↦ ⟨_, _, hu, rfl⟩⟩

/-- Changing colours commutes with pullbacks when the change of one colour does. -/
theorem recolour_spatial (τ : ColouredSpread X K l)
    (F : C(ExtSimplex l, X) × (ExtCurve d l × DeltaN.Cell K) → C(ExtSimplex l, Y))
    (F' : C(ExtSimplex m, X) × (ExtCurve d m × DeltaN.Cell K) → C(ExtSimplex m, Y))
    (f : Fin (m + 1) → Fin (l + 1))
    (h : ∀ x ∈ τ.points, colourSpatial f (F x) =
      F' (colourSpatial f x.1, x.2.1.spatial f, x.2.2)) :
    (recolour τ F).spatial f = recolour (τ.spatial f) F' := by
  refine ColouredSpread.ext (Finset.ext fun z ↦ ?_)
  simp only [ColouredSpread.mem_spatial, mem_recolour]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, Prod.ext (h x hx).symm rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, Prod.ext (h x hx) rfl⟩

/-! ### Margins -/

/-- **A configuration coloured in `X × ℝ` has margins**: smooth radii in `(0, 1/2]` below the
distances to the ends of the intervals, two radii adding up to less than the distance of their
curves. -/
structure HasMargins (I : ∀ i, IntSimplex (K i).len l) (τ : ColouredSpread (X × ℝ) K l) :
    Prop where
  /-- The radii are smooth. -/
  smooth : ∀ x ∈ τ.points, ExtSimplex.IsSmooth fun s ↦ (x.1 s).2
  /-- They are positive. -/
  pos : ∀ x ∈ τ.points, ∀ s, 0 < (x.1 s).2
  /-- They are at most one half. -/
  le_half : ∀ x ∈ τ.points, ∀ s, (x.1 s).2 ≤ 1 / 2
  /-- They are less than the distances to the ends of the intervals. -/
  lt_wall : ∀ x ∈ τ.points, ∀ s i j, (x.1 s).2 < |x.2.1.toFun s i - (I i).a j s| ∧
    (x.1 s).2 < |x.2.1.toFun s i - (I i).b j s|
  /-- The balls of two curves are disjoint. -/
  add_lt : ∀ x ∈ τ.points, ∀ y ∈ τ.points, x ≠ y → ∀ s, (x.1 s).2 + (y.1 s).2 <
    Real.sqrt (∑ i, (x.2.1.toFun s i - y.2.1.toFun s i) ^ 2)

variable {I : ∀ i, IntSimplex (K i).len l} {τ : ColouredSpread (X × ℝ) K l}

/-- Margins pull back. -/
theorem HasMargins.spatial (h : HasMargins I τ) (f : Fin (m + 1) → Fin (l + 1)) :
    HasMargins (fun i ↦ (I i).spatial f) (τ.spatial f) := by
  refine ⟨fun z hz ↦ ?_, fun z hz s ↦ ?_, fun z hz s ↦ ?_,
    fun z hz s i j ↦ ?_, fun z hz w hw hne s ↦ ?_⟩ <;>
    obtain ⟨x, hx, rfl⟩ := ColouredSpread.mem_spatial.1 hz
  · exact (h.smooth x hx).comp_map f
  · exact h.pos x hx _
  · exact h.le_half x hx _
  · exact h.lt_wall x hx _ i j
  · obtain ⟨y, hy, rfl⟩ := ColouredSpread.mem_spatial.1 hw
    exact h.add_lt x hx y hy (fun e ↦ hne (by rw [e])) _

/-! ### A radius given by a formula -/

/-- The sum of the inverse squared distances of a point to the ends and the curves, plus one. -/
def crowding (I : ∀ i, IntSimplex (K i).len l) (σ : Spread K l) (y : Fin d → ℝ)
    (s : ExtSimplex l) : ℝ :=
  1 + (∑ i, ∑ j, (((y i - (I i).a j s) ^ 2)⁻¹ + ((y i - (I i).b j s) ^ 2)⁻¹)) +
    ∑ c ∈ σ.points, (∑ i, (y i - c.1.toFun s i) ^ 2)⁻¹

/-- The radius of a point given by a formula. -/
def safeRadius (I : ∀ i, IntSimplex (K i).len l) (σ : Spread K l) (y : Fin d → ℝ)
    (s : ExtSimplex l) : ℝ :=
  (2 * Real.sqrt (crowding I σ y s))⁻¹

variable {σ : Spread K l}

/-- The sum is at least one. -/
theorem one_le_crowding (y : Fin d → ℝ) (s : ExtSimplex l) : 1 ≤ crowding I σ y s := by
  have h₁ : 0 ≤ ∑ i, ∑ j, (((y i - (I i).a j s) ^ 2)⁻¹ + ((y i - (I i).b j s) ^ 2)⁻¹) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
  have h₂ : 0 ≤ ∑ c ∈ σ.points, (∑ i, (y i - c.1.toFun s i) ^ 2)⁻¹ :=
    Finset.sum_nonneg fun c _ ↦ by positivity
  rw [crowding]
  linarith

/-- The radius is positive. -/
theorem safeRadius_pos (y : Fin d → ℝ) (s : ExtSimplex l) : 0 < safeRadius I σ y s :=
  inv_pos.2 (mul_pos two_pos (Real.sqrt_pos.2 (zero_lt_one.trans_le (one_le_crowding y s))))

/-- The radius is at most one half. -/
theorem safeRadius_le_half (y : Fin d → ℝ) (s : ExtSimplex l) : safeRadius I σ y s ≤ 1 / 2 := by
  rw [safeRadius, one_div]
  exact inv_anti₀ two_pos (by linarith [Real.one_le_sqrt.2 (one_le_crowding (I := I) (σ := σ) y s)])

/-- The radius is less than half a distance whose inverse square is a summand. -/
theorem safeRadius_lt_half {y : Fin d → ℝ} {s : ExtSimplex l} {t : ℝ} (ht : 0 < t)
    (h : t⁻¹ < crowding I σ y s) : safeRadius I σ y s < Real.sqrt t / 2 := by
  have h₁ : (Real.sqrt t)⁻¹ < Real.sqrt (crowding I σ y s) := by
    rw [← Real.sqrt_inv]
    exact Real.sqrt_lt_sqrt (inv_pos.2 ht).le h
  have h₂ : 0 < Real.sqrt t / 2 := by positivity
  rw [safeRadius, ← inv_inv (Real.sqrt t / 2)]
  refine inv_strictAnti₀ (inv_pos.2 h₂) ?_
  rw [inv_div, div_eq_mul_inv]
  linarith

/-- A fitted curve stays away from the ends of all intervals. -/
theorem fits_ne (hσ : σ.Fits I) {b : ExtCurve d l × DeltaN.Cell K} (hb : b ∈ σ.points)
    (i : Fin d) (s : ExtSimplex l) (j : Fin ((K i).len + 1)) :
    b.1.toFun s i ≠ (I i).a j s ∧ b.1.toFun s i ≠ (I i).b j s := by
  obtain ⟨h₁, h₂⟩ := hσ b hb i s
  rcases le_or_gt j (b.2 i).castSucc with hj | hj
  · have := (I i).b_mono j _ hj s
    have := (I i).lt j s
    constructor <;> exact ne_of_gt (by linarith)
  · have hj' : (b.2 i).succ ≤ j := Fin.castSucc_lt_iff_succ_le.1 hj
    have := (I i).a_mono _ j hj' s
    have := (I i).lt j s
    constructor <;> exact ne_of_lt (by linarith)

/-- The radius at a curve is less than its distances to the ends of the intervals. -/
theorem safeRadius_lt_wall (hσ : σ.Fits I) {b : ExtCurve d l × DeltaN.Cell K} (hb : b ∈ σ.points)
    (i : Fin d) (s : ExtSimplex l) (j : Fin ((K i).len + 1)) :
    safeRadius I σ (b.1.toFun s) s < |b.1.toFun s i - (I i).a j s| ∧
      safeRadius I σ (b.1.toFun s) s < |b.1.toFun s i - (I i).b j s| := by
  set y := b.1.toFun s
  have hw : ((y i - (I i).a j s) ^ 2)⁻¹ + ((y i - (I i).b j s) ^ 2)⁻¹ <
      crowding I σ y s := by
    have h₁ : ((y i - (I i).a j s) ^ 2)⁻¹ + ((y i - (I i).b j s) ^ 2)⁻¹ ≤
        ∑ i, ∑ j, (((y i - (I i).a j s) ^ 2)⁻¹ + ((y i - (I i).b j s) ^ 2)⁻¹) :=
      (Finset.single_le_sum (f := fun j ↦ ((y i - (I i).a j s) ^ 2)⁻¹ +
          ((y i - (I i).b j s) ^ 2)⁻¹) (fun j _ ↦ by positivity) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i ↦ ∑ j, (((y i - (I i).a j s) ^ 2)⁻¹ +
          ((y i - (I i).b j s) ^ 2)⁻¹)) (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity)
            (Finset.mem_univ i))
    have h₂ : 0 ≤ ∑ c ∈ σ.points, (∑ i, (y i - c.1.toFun s i) ^ 2)⁻¹ :=
      Finset.sum_nonneg fun c _ ↦ by positivity
    rw [crowding]
    linarith
  have key : ∀ z : ℝ, z ≠ 0 → (z ^ 2)⁻¹ < crowding I σ y s → safeRadius I σ y s < |z| :=
    fun z hz h ↦ (safeRadius_lt_half (lt_of_le_of_ne (sq_nonneg z) (pow_ne_zero 2 hz).symm) h).trans
      (by rw [Real.sqrt_sq_eq_abs]; exact half_lt_self (abs_pos.2 hz))
  obtain ⟨ha, hb'⟩ := fits_ne hσ hb i s j
  have h₁ : 0 ≤ ((y i - (I i).a j s) ^ 2)⁻¹ := by positivity
  have h₂ : 0 ≤ ((y i - (I i).b j s) ^ 2)⁻¹ := by positivity
  exact ⟨key _ (sub_ne_zero.2 ha) (by linarith), key _ (sub_ne_zero.2 hb') (by linarith)⟩

/-- Two curves are apart. -/
theorem sum_sq_pos {b c : ExtCurve d l × DeltaN.Cell K} (hb : b ∈ σ.points) (hc : c ∈ σ.points)
    (hne : b ≠ c) (s : ExtSimplex l) : 0 < ∑ i, (b.1.toFun s i - c.1.toFun s i) ^ 2 := by
  refine (Finset.sum_nonneg fun i _ ↦ sq_nonneg _).lt_of_ne fun h ↦
    hne (σ.eq_of_toFun_eq b hb c hc s (funext fun i ↦ ?_))
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).1 h.symm i (Finset.mem_univ i)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

/-- The radii at two curves add up to less than their distance. -/
theorem safeRadius_add_lt {b c : ExtCurve d l × DeltaN.Cell K} (hb : b ∈ σ.points)
    (hc : c ∈ σ.points) (hne : b ≠ c) (s : ExtSimplex l) :
    safeRadius I σ (b.1.toFun s) s + safeRadius I σ (c.1.toFun s) s <
      Real.sqrt (∑ i, (b.1.toFun s i - c.1.toFun s i) ^ 2) := by
  have key : ∀ {b c : ExtCurve d l × DeltaN.Cell K}, b ∈ σ.points → c ∈ σ.points → b ≠ c →
      safeRadius I σ (b.1.toFun s) s <
        Real.sqrt (∑ i, (b.1.toFun s i - c.1.toFun s i) ^ 2) / 2 := fun {b c} hb hc hne ↦ by
    refine safeRadius_lt_half (sum_sq_pos hb hc hne s) ?_
    have h₁ : (∑ i, (b.1.toFun s i - c.1.toFun s i) ^ 2)⁻¹ ≤
        ∑ e ∈ σ.points, (∑ i, (b.1.toFun s i - e.1.toFun s i) ^ 2)⁻¹ :=
      Finset.single_le_sum (f := fun e : ExtCurve d l × DeltaN.Cell K ↦
        (∑ i, (b.1.toFun s i - e.1.toFun s i) ^ 2)⁻¹) (fun e _ ↦ by positivity) hc
    have h₂ : 0 ≤ ∑ i, ∑ j, (((b.1.toFun s i - (I i).a j s) ^ 2)⁻¹ +
        ((b.1.toFun s i - (I i).b j s) ^ 2)⁻¹) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
    rw [crowding]
    linarith
  have h₁ := key hb hc hne
  have h₂ := key hc hb hne.symm
  rw [Finset.sum_congr rfl fun i _ ↦ sub_sq_comm (c.1.toFun s i) (b.1.toFun s i)] at h₂
  linarith

/-- The radius along a curve is smooth. -/
theorem isSmooth_safeRadius (hσ : σ.Fits I) {b : ExtCurve d l × DeltaN.Cell K}
    (hb : b ∈ σ.points) : ExtSimplex.IsSmooth fun s ↦ safeRadius I σ (b.1.toFun s) s := by
  rw [isSmooth_iff_contDiff_comp]
  have hcur : ∀ (c : ExtCurve d l) i, ContDiff ℝ ∞ fun x ↦ c.toFun (hyperplanePoint x) i :=
    fun c i ↦ isSmooth_iff_contDiff_comp.1 (c.isSmooth_apply i)
  have hwall : ∀ i j, ContDiff ℝ ∞ fun x ↦
      ((b.1.toFun (hyperplanePoint x) i - (I i).a j (hyperplanePoint x)) ^ 2)⁻¹ +
        ((b.1.toFun (hyperplanePoint x) i - (I i).b j (hyperplanePoint x)) ^ 2)⁻¹ := fun i j ↦
    ((((hcur b.1 i).sub (isSmooth_iff_contDiff_comp.1 ((I i).smooth_a j))).pow 2).inv
      fun x ↦ pow_ne_zero 2 (sub_ne_zero.2 (fits_ne hσ hb i _ j).1)).add
    ((((hcur b.1 i).sub (isSmooth_iff_contDiff_comp.1 ((I i).smooth_b j))).pow 2).inv
      fun x ↦ pow_ne_zero 2 (sub_ne_zero.2 (fits_ne hσ hb i _ j).2))
  have hpair : ∀ c ∈ σ.points, ContDiff ℝ ∞ fun x ↦
      (∑ i, (b.1.toFun (hyperplanePoint x) i - c.1.toFun (hyperplanePoint x) i) ^ 2)⁻¹ := by
    intro c hc
    rcases eq_or_ne b c with rfl | hne
    · simp only [sub_self, zero_pow two_ne_zero, Finset.sum_const_zero, inv_zero]
      exact contDiff_const
    · exact (ContDiff.sum fun i _ ↦ ((hcur b.1 i).sub (hcur c.1 i)).pow 2).inv
        fun x ↦ (sum_sq_pos hb hc hne _).ne'
  have hc : ContDiff ℝ ∞ fun x ↦
      crowding I σ (b.1.toFun (hyperplanePoint x)) (hyperplanePoint x) :=
    (contDiff_const.add (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ hwall i j)).add
      (ContDiff.sum fun c hc ↦ hpair c hc)
  exact (contDiff_const.mul (hc.sqrt fun x ↦
    (zero_lt_one.trans_le (one_le_crowding _ _)).ne')).inv fun x ↦ mul_ne_zero two_ne_zero
      (Real.sqrt_pos.2 (zero_lt_one.trans_le (one_le_crowding _ _))).ne'

/-- The radius commutes with pullbacks. -/
theorem safeRadius_spatial (f : Fin (m + 1) → Fin (l + 1)) (y : Fin d → ℝ) (s : ExtSimplex m) :
    safeRadius (fun i ↦ (I i).spatial f) (σ.spatial f) y s =
      safeRadius I σ y (ExtSimplex.map f s) := by
  classical
  refine congrArg (fun t ↦ (2 * Real.sqrt t)⁻¹) (congrArg₂ (· + ·) rfl ?_)
  exact Finset.sum_image (σ.injOn_spatial f)


/-! ### The subdiagram of configurations with margins -/

variable {k : ℕ} {L K' : Fin (k + 0) → SimplexCategory}
  {a : C(X, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0))))}

/-- The labels with a radius. -/
abbrev withRadius (a : C(X, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0))))) :
    C(X × ℝ, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0)))) :=
  a.comp ContinuousMap.fst

/-- A curve of selected intervals is a curve of the tangle, with its label. -/
theorem exists_mem_of_mem_reindex {P : Type} [TopologicalSpace P]
    {b : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0))))}
    (σ : LabelledSimplex b (fun i ↦ (L i).len) l) (g : K' ⟶ L)
    {u : C(ExtSimplex l, P)} {c : ExtCurve (k + 0) l} {e : DeltaN.Cell K'}
    (h : (u, c, e) ∈ (toColouredSpread (σ.reindex fun i ↦ (g i).toOrderHom :
      LabelledSimplex b (fun i ↦ (K' i).len) l)).points) :
    ∃ e' : DeltaN.Cell L, (u, c, e') ∈ (toColouredSpread σ).points := by
  let σ' : LabelledSimplex b (fun i ↦ (K' i).len) l := σ.reindex fun i ↦ (g i).toOrderHom
  have hc' : c ∈ sections (underTang σ') :=
    (mem_toSpread.1 (uncolour_toColouredSpread σ' ▸
      ColouredSpread.mem_uncolour.2 ⟨u, h⟩)).fst
  have hc : c ∈ sections (underTang σ) := mem_sections.2 fun s ↦ (mem_sections.1 hc' s).1
  obtain ⟨v, hv⟩ := ColouredSpread.mem_uncolour.1
    ((uncolour_toColouredSpread σ).symm ▸ mem_toSpread.2 ⟨hc, rfl⟩ :
      (c, sectionCell ⟨c, hc⟩) ∈ (toColouredSpread σ).uncolour.points)
  obtain rfl : u = v := ContinuousMap.ext fun s ↦
    (colour_eq_label h s ⟨curvePoint c s, mem_sections.1 hc' s⟩ rfl).trans
      (colour_eq_label hv s ⟨curvePoint c s, mem_sections.1 hc s⟩ rfl).symm
  exact ⟨_, hv⟩

/-- Selected intervals keep the margins. -/
theorem HasMargins.reindex {σ : LabelledSimplex (withRadius a) (fun i ↦ (L i).len) l}
    (h : HasMargins σ.I (toColouredSpread σ)) (g : K' ⟶ L) :
    HasMargins (fun i ↦ (σ.I i).reindex (g i).toOrderHom)
      (toColouredSpread (σ.reindex fun i ↦ (g i).toOrderHom :
        LabelledSimplex (withRadius a) (fun i ↦ (K' i).len) l)) := by
  refine ⟨fun z hz ↦ ?_, fun z hz s ↦ ?_, fun z hz s ↦ ?_,
    fun z hz s i j ↦ ?_, fun z hz w hw hne s ↦ ?_⟩ <;>
    obtain ⟨e, hx⟩ := exists_mem_of_mem_reindex σ g hz
  · exact h.smooth _ hx
  · exact h.pos _ hx s
  · exact h.le_half _ hx s
  · exact h.lt_wall _ hx s i _
  · obtain ⟨e', hy⟩ := exists_mem_of_mem_reindex σ g hw
    refine h.add_lt _ hx _ hy (fun hxy ↦ hne ?_) s
    exact (toColouredSpread _).eq_of_toFun_eq z hz w hw s
      (congrArg (fun t : C(ExtSimplex l, X × ℝ) × (ExtCurve (k + 0) l × DeltaN.Cell L) ↦
        t.2.1.toFun s) hxy)

/-- **The configurations labelled in `X × ℝ` whose radii have margins.** -/
def marginSub (a : C(X, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0))))) :
    Sub (Labels.Labelled (withRadius a)) :=
  Sub.ofMem (fun z ↦ HasMargins (LabelledSimplex.toPBordSimplex z).I (toColouredSpread z))
    (fun f z h ↦ by
      exact cast (congrArg (HasMargins _) (toColouredSpread_spatial z f.unop.toOrderHom).symm)
        (h.spatial f.unop.toOrderHom))
    fun g _ z h ↦ h.reindex g.unop

/-- Forgetting the radii. -/
def marginForget (a : C(X, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0))))) :
    (marginSub a).toDiagram ⟶ Labels.Labelled a :=
  (marginSub a).ι ≫ Labels.Labelled.map ContinuousMap.fst fun _ ↦ rfl

/-- The curves of a tangle with changed labels are those with changed colours. -/
theorem toColouredSpread_map {P P' : Type} [TopologicalSpace P] [TopologicalSpace P']
    {b : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0))))}
    {b' : C(P', RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0))))}
    (f : C(P, P')) (hf : ∀ z, b' (f z) = b z)
    (σ : LabelledSimplex b (fun i ↦ (L i).len) l) :
    toColouredSpread (((Labels.Labelled.map (a := b) (a' := b') f hf).app (op L)).app (op ⦋l⦌) σ) =
      recolour (toColouredSpread σ) (fun x ↦ f.comp x.1) := by
  let σ' : LabelledSimplex b' (fun i ↦ (L i).len) l :=
    ((Labels.Labelled.map (a := b) (a' := b') f hf).app (op L)).app (op ⦋l⦌) σ
  have hu : (toColouredSpread σ').uncolour = (toColouredSpread σ).uncolour := by
    rw [uncolour_toColouredSpread, uncolour_toColouredSpread]
    exact congrArg toSpread (TangSimplex.eq_of_toPBordSimplex_eq rfl)
  refine ColouredSpread.ext_uncolour (hu.trans (uncolour_recolour _ _).symm)
    fun c u v hu' hv ↦ ContinuousMap.ext fun s ↦ ?_
  obtain ⟨x, hx, e⟩ := mem_recolour.1 hv
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
  have hp : x.2.1 ∈ sections (underTang σ') :=
    (mem_toSpread.1 (uncolour_toColouredSpread σ' ▸
      ColouredSpread.mem_uncolour.2 ⟨u, hu'⟩)).fst
  exact (colour_eq_label hu' s ⟨curvePoint x.2.1 s, mem_sections.1 hp s⟩ rfl).trans
    (congrArg f (colour_eq_label (u := x.1) (b := x.2) hx s
      ⟨curvePoint x.2.1 s, mem_sections.1 hp s⟩ rfl).symm)

/-- The curves of a tangle without radii. -/
theorem toColouredSpread_map_fst (σ : LabelledSimplex (withRadius a) (fun i ↦ (L i).len) l) :
    toColouredSpread (((Labels.Labelled.map (a := withRadius a) (a' := a) ContinuousMap.fst
      fun _ ↦ rfl).app (op L)).app (op ⦋l⦌) σ) =
      recolour (toColouredSpread σ) (fun x ↦ ContinuousMap.fst.comp x.1) :=
  toColouredSpread_map _ _ σ

variable (I : ∀ i, IntSimplex (K i).len l)

open Classical in
/-- The radius of a curve given by the formula; one off the configuration. -/
def safeRadiusMap (τ : Spread K l) (hτ : τ.Fits I) (b : ExtCurve d l × DeltaN.Cell K) :
    C(ExtSimplex l, ℝ) :=
  if hb : b ∈ τ.points then
    ⟨fun s ↦ safeRadius I τ (b.1.toFun s) s, by
      obtain ⟨G, hG, e⟩ := isSmooth_safeRadius hτ hb
      rw [show (fun s ↦ safeRadius I τ (b.1.toFun s) s) = fun s ↦ G s.1
        from funext fun s ↦ (e s).symm]
      exact hG.continuous.comp continuous_subtype_val⟩
  else ContinuousMap.const _ 1

/-- On the configuration it is the formula. -/
theorem safeRadiusMap_apply {τ : Spread K l} (hτ : τ.Fits I)
    {b : ExtCurve d l × DeltaN.Cell K} (hb : b ∈ τ.points) (s : ExtSimplex l) :
    safeRadiusMap I τ hτ b s = safeRadius I τ (b.1.toFun s) s := by
  rw [safeRadiusMap, dif_pos hb]
  rfl

/-- Radii between the given ones and those of the formula, with the weight of an affine
function. -/
def mixRadii (c : Fin (l + 1) → ℝ) (τ : ColouredSpread (X × ℝ) K l) (hτ : τ.uncolour.Fits I) :
    ColouredSpread (X × ℝ) K l :=
  recolour τ fun x ↦ (ContinuousMap.fst.comp x.1).prodMk
    ⟨fun s ↦ (1 - Real.smoothTransition (ExtSimplex.affine c s)) *
        safeRadiusMap I τ.uncolour hτ x.2 s +
      Real.smoothTransition (ExtSimplex.affine c s) * (x.1 s).2, by
      have hc : Continuous fun s : ExtSimplex l ↦
          Real.smoothTransition (ExtSimplex.affine c s) :=
        Real.smoothTransition.continuous.comp (continuous_finsetSum _ fun i _ ↦
          ((continuous_apply i).comp continuous_subtype_val).mul continuous_const)
      exact ((continuous_const.sub hc).mul (safeRadiusMap I τ.uncolour hτ x.2).continuous).add
        (hc.mul (continuous_snd.comp x.1.continuous))⟩

/-- Radii between admissible ones are admissible. -/
theorem hasMargins_mixRadii (c : Fin (l + 1) → ℝ) {τ : ColouredSpread (X × ℝ) K l}
    (hτ : τ.uncolour.Fits I) (h : HasMargins I τ) : HasMargins I (mixRadii I c τ hτ) := by
  set w : ExtSimplex l → ℝ := fun s ↦ Real.smoothTransition (ExtSimplex.affine c s) with hw
  have hw₀ : ∀ s, 0 ≤ w s := fun s ↦ Real.smoothTransition.nonneg _
  have hw₁ : ∀ s, w s ≤ 1 := fun s ↦ Real.smoothTransition.le_one _
  have mix : ∀ {u v B : ℝ} s, u < B → v < B → (1 - w s) * u + w s * v < B := fun s hu hv ↦
    convex_Iio _ (Set.mem_Iio.2 hu) (Set.mem_Iio.2 hv) (sub_nonneg.2 (hw₁ s)) (hw₀ s)
      (sub_add_cancel _ _)
  have hmem : ∀ {x : C(ExtSimplex l, X × ℝ) × (ExtCurve d l × DeltaN.Cell K)},
      x ∈ τ.points → x.2 ∈ τ.uncolour.points := fun {x} hx ↦
    ColouredSpread.mem_uncolour.2 ⟨x.1, hx⟩
  have hval : ∀ {x : C(ExtSimplex l, X × ℝ) × (ExtCurve d l × DeltaN.Cell K)} (_ : x ∈ τ.points)
      (s : ExtSimplex l), (1 - w s) * safeRadiusMap I τ.uncolour hτ x.2 s + w s * (x.1 s).2 =
        (1 - w s) * safeRadius I τ.uncolour (x.2.1.toFun s) s + w s * (x.1 s).2 :=
    fun hx s ↦ by rw [safeRadiusMap_apply I hτ (hmem hx)]
  refine ⟨fun z hz ↦ ?_, fun z hz s ↦ ?_, fun z hz s ↦ ?_,
    fun z hz s i j ↦ ?_, fun z hz z' hz' hne s ↦ ?_⟩ <;>
    obtain ⟨x, hx, rfl⟩ := mem_recolour.1 hz
  · change ExtSimplex.IsSmooth fun s ↦ (1 - w s) * safeRadiusMap I τ.uncolour hτ x.2 s +
      w s * (x.1 s).2
    rw [funext (hval hx), isSmooth_iff_contDiff_comp]
    have hc : ContDiff ℝ ∞ fun y ↦ w (hyperplanePoint y) :=
      Real.smoothTransition.contDiff.comp
        (isSmooth_iff_contDiff_comp.1 (ExtSimplex.isSmooth_affine c))
    exact ((contDiff_const.sub hc).mul
      (isSmooth_iff_contDiff_comp.1 (isSmooth_safeRadius hτ (hmem hx)))).add
        (hc.mul (isSmooth_iff_contDiff_comp.1 (h.smooth x hx)))
  · show 0 < (1 - w s) * safeRadiusMap I τ.uncolour hτ x.2 s + w s * (x.1 s).2
    rw [hval hx]
    exact convex_Ioi _ (Set.mem_Ioi.2 (safeRadius_pos _ s)) (Set.mem_Ioi.2 (h.pos x hx s))
      (sub_nonneg.2 (hw₁ s)) (hw₀ s) (sub_add_cancel _ _)
  · show (1 - w s) * safeRadiusMap I τ.uncolour hτ x.2 s + w s * (x.1 s).2 ≤ 1 / 2
    rw [hval hx]
    exact convex_Iic (1 / 2 : ℝ) (Set.mem_Iic.2 (safeRadius_le_half _ s))
      (Set.mem_Iic.2 (h.le_half x hx s)) (sub_nonneg.2 (hw₁ s)) (hw₀ s) (sub_add_cancel _ _)
  · show (1 - w s) * safeRadiusMap I τ.uncolour hτ x.2 s + w s * (x.1 s).2 < _ ∧
      (1 - w s) * safeRadiusMap I τ.uncolour hτ x.2 s + w s * (x.1 s).2 < _
    rw [hval hx]
    obtain ⟨h₁, h₂⟩ := safeRadius_lt_wall hτ (hmem hx) i s j
    obtain ⟨h₃, h₄⟩ := h.lt_wall x hx s i j
    exact ⟨mix s h₁ h₃, mix s h₂ h₄⟩
  · obtain ⟨y, hy, rfl⟩ := mem_recolour.1 hz'
    have hxy : x ≠ y := fun e ↦ hne (by rw [e])
    show (1 - w s) * safeRadiusMap I τ.uncolour hτ x.2 s + w s * (x.1 s).2 +
      ((1 - w s) * safeRadiusMap I τ.uncolour hτ y.2 s + w s * (y.1 s).2) < _
    rw [hval hx, hval hy]
    have hne' : x.2 ≠ y.2 := fun e ↦ hxy
      (τ.eq_of_toFun_eq x hx y hy s (congrArg (fun b : ExtCurve d l × DeltaN.Cell K ↦
        b.1.toFun s) e))
    have := mix s (safeRadius_add_lt (I := I) (hmem hx) (hmem hy) hne' s) (h.add_lt x hx y hy hxy s)
    rw [mul_add, mul_add] at this
    linarith

end TangleGeneral.DimensionOne
