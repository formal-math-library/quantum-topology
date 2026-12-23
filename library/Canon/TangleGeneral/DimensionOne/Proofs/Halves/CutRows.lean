import Canon.TangleGeneral.DimensionOne.Proofs.Halves.HalfConfigurations
import Canon.TangleGeneral.Generation.Proofs.BirthPath.EdgeTime

/-!
# The rows of a cut zigzag moving to standard extrema

At a turn along the axis, the last direction of the space, a half of the zigzag can be cut between
its extremum and its strand.  Along an edge this row moves from the one with the extremum
standard, in standard intervals at the start of the shift, to the row of the cut zigzag.  The
extremum keeps a side of the cut, the right one for `d = true`, and the strand the other one.

## Main definitions

* `TangleGeneral.DimensionOne.cutCell j`: the cell with two intervals of the axis.
* `TangleGeneral.DimensionOne.cutPair d b sgn φ`: the configuration of a row along an edge.
* `TangleGeneral.DimensionOne.cutMotion j d b sgn`: **the moving row in the shifted source.**

## Main results

* `TangleGeneral.DimensionOne.hasMargins_cutPair`: it has margins.
* `TangleGeneral.DimensionOne.cutPair_spatial`: it commutes with maps of simplices.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat HigherBord HigherTangle
  HigherCat
open TangleGeneral.DimensionZero
open TangleGeneral.Generation (edgeTime edgeTime_comp contDiff_edgeTime)
open TangleGeneral.Labels (LabelledSimplex)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.DimensionOne

/-! ### The cell of a row -/

variable (j : ℕ)

/-- The axis: the last direction of the space. -/
abbrev cutAxis : Fin (j + 1 + 0) :=
  Fin.last j

/-- **The cell with two intervals of the axis.** -/
abbrev cutCell : Fin (j + 1 + 1) → SimplexCategory :=
  Function.update (cellIndex (j + 1 + 1) (j + 1 + 1)) (cutAxis j).castSucc ⦋2⦌

/-- The directions of the space of the row. -/
abbrev cutShape : Fin (j + 1 + 0) → SimplexCategory :=
  fun i ↦ cutCell j i.castSucc

/-- The number of intervals of a direction. -/
def axisFactor (i : Fin (j + 1 + 1)) : ℕ :=
  if i = (cutAxis j).castSucc then 2 else 1

variable {j}

/-- The cell has two intervals in the axis and one in the other directions. -/
theorem len_cutCell (i : Fin (j + 1 + 1)) : (cutCell j i).len = axisFactor j i := by
  by_cases h : i = (cutAxis j).castSucc
  · simp [axisFactor, cutCell, h]
  · rw [cutCell, Function.update_of_ne h, axisFactor, if_neg h, cellIndex, if_pos i.isLt,
      SimplexCategory.len_mk]

/-- The axis has two intervals. -/
theorem len_cutShape_axis : (cutShape j (cutAxis j)).len = 2 :=
  (len_cutCell _).trans (if_pos rfl)

/-- The other directions of the space have one. -/
theorem len_cutShape_of_ne {i : Fin (j + 1 + 0)} (h : i ≠ cutAxis j) :
    (cutShape j i).len = 1 :=
  (len_cutCell _).trans (if_neg fun e ↦ h (Fin.castSucc_injective _ e))

/-- The time has one. -/
theorem len_cutCell_last : (cutCell j (Fin.last (j + 1))).len = 1 :=
  (len_cutCell _).trans (if_neg (Fin.castSucc_lt_last _).ne')

/-! ### The numbers -/

variable (d : Bool) (τ : ℝ)

/-- The lower ends of the intervals of the axis at a time. -/
def cutLeft : Fin 3 → ℝ :=
  if d then ![-7 + 4 * τ, -3 + 11 / 4 * τ, 1] else ![-3, 1 - 7 / 8 * τ, 5 - 4 * τ]

/-- The upper ends. -/
def cutRight : Fin 3 → ℝ :=
  if d then ![-5 + 4 * τ, -1 + 7 / 8 * τ, 3] else ![-1, 3 - 11 / 4 * τ, 7 - 4 * τ]

/-- The place on the axis of the extremum, for `e = true`, and of the strand. -/
def cutPlace (e : Bool) : ℝ :=
  signOf d * if e then τ / 4 else -(4 - 7 / 2 * τ)

/-- The radius of the extremum and of the strand. -/
def cutRadius (e : Bool) : ℝ :=
  if e then 1 / 2 - τ / 4 else 1 / 8

variable {d τ}

/-- The intervals are nonempty and in order. -/
theorem cutIntervals_spec (h₁ : τ ≤ 1) :
    (∀ x, cutLeft d τ x < cutRight d τ x) ∧ Monotone (cutLeft d τ) ∧ Monotone (cutRight d τ) := by
  refine ⟨fun x ↦ ?_, Fin.monotone_iff_le_succ.2 fun x ↦ ?_,
    Fin.monotone_iff_le_succ.2 fun x ↦ ?_⟩ <;>
    fin_cases x <;> cases d <;> simp [cutLeft, cutRight] <;> linarith

/-- The strand and the extremum are on either side of the axis. -/
theorem cutPlace_ne (h₁ : τ ≤ 1) : cutPlace d τ true ≠ cutPlace d τ false := by
  cases d <;> simp [cutPlace, signOf] <;> intro h <;> linarith

/-! ### The configuration -/

variable (d) {L L' : SimplexCategory} (φ : L ⟶ ⦋1⦌)

/-- The time of the edge is in the unit interval. -/
theorem edgeTime_mem (σ : Fin (L.len + 1) → ℝ) : edgeTime L φ σ ∈ Set.Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- An affine function of the time is smooth over the simplex. -/
theorem isSmooth_comp_edgeTime {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ExtSimplex.IsSmooth fun s : ExtSimplex L.len ↦ f (edgeTime L φ s.1) :=
  ⟨fun σ ↦ f (edgeTime L φ σ), hf.comp (contDiff_edgeTime L φ), fun _ ↦ rfl⟩

/-- The index of an interval among three. -/
def clampThree {n : ℕ} (x : Fin (n + 1)) : Fin 3 :=
  ⟨min x 2, by omega⟩

/-- **The moving intervals of the axis.** -/
def cutIntervals (n : ℕ) : IntSimplex n L.len where
  a x s := cutLeft d (edgeTime L φ s.1) (clampThree x)
  b x s := cutRight d (edgeTime L φ s.1) (clampThree x)
  smooth_a x := isSmooth_comp_edgeTime φ (f := fun τ ↦ cutLeft d τ (clampThree x)) (by
    generalize clampThree x = y
    fin_cases y <;> cases d <;> simp [cutLeft] <;> fun_prop)
  smooth_b x := isSmooth_comp_edgeTime φ (f := fun τ ↦ cutRight d τ (clampThree x)) (by
    generalize clampThree x = y
    fin_cases y <;> cases d <;> simp [cutRight] <;> fun_prop)
  lt _ s := (cutIntervals_spec (edgeTime_mem φ s.1).2).1 _
  a_mono _ _ h s := (cutIntervals_spec (edgeTime_mem φ s.1).2).2.1
    (min_le_min_right 2 (Fin.le_def.1 h))
  b_mono _ _ h s := (cutIntervals_spec (edgeTime_mem φ s.1).2).2.2
    (min_le_min_right 2 (Fin.le_def.1 h))

/-- The intervals of the row: moving in the axis, standard in the other directions. -/
def cutBox (i : Fin (j + 1 + 0)) : IntSimplex (cutShape j i).len L.len :=
  if i = cutAxis j then cutIntervals d φ _ else standardIntervals _ _

/-- A moving point of the row. -/
def cutCurve (e : Bool) : ExtCurve (j + 1 + 0) L.len where
  toFun s i := if i = cutAxis j then cutPlace d (edgeTime L φ s.1) e else 0
  smooth := by
    refine ⟨fun σ i ↦ if i = cutAxis j then cutPlace d (edgeTime L φ σ) e else 0,
      contDiff_pi.2 fun i ↦ ?_, fun _ ↦ rfl⟩
    have := contDiff_edgeTime L φ
    split_ifs
    · cases e <;> simp [cutPlace] <;> fun_prop
    · exact contDiff_const

/-- The gap of a point: the right one of the axis for the extremum when `d` is true. -/
def cutGap (e : Bool) : DeltaN.Cell (cutShape j) := fun i ↦
  ⟨if i = cutAxis j ∧ d = e then 1 else 0, by
    by_cases h : i = cutAxis j
    · subst h
      rw [len_cutShape_axis]
      split_ifs <;> omega
    · rw [len_cutShape_of_ne h, if_neg fun e ↦ h e.1]
      exact Nat.one_pos⟩

variable (b sgn : Bool)

/-- The colour and radius of a point. -/
def cutColour (e : Bool) : C(ExtSimplex L.len, HalfColour × ℝ) :=
  ⟨fun s ↦ (if e then Sum.inr b else Sum.inl sgn, cutRadius (edgeTime L φ s.1) e), by
    have := (contDiff_edgeTime L φ).continuous.comp
      (continuous_subtype_val (p := fun σ ↦ ∑ i, σ i = 1))
    refine continuous_const.prodMk ?_
    cases e <;> simp only [cutRadius, Bool.false_eq_true, if_false, if_true] <;> fun_prop⟩

/-- A point of the row. -/
abbrev cutPoint (e : Bool) :
    C(ExtSimplex L.len, HalfColour × ℝ) ×
      (ExtCurve (j + 1 + 0) L.len × DeltaN.Cell (cutShape j)) :=
  (cutColour φ b sgn e, cutCurve d φ e, cutGap d e)

/-- The two points of a row are never one. -/
theorem cutCurve_injective {e e' : Bool} {s : ExtSimplex L.len}
    (h : (cutCurve (j := j) d φ e).toFun s = (cutCurve d φ e').toFun s) : e = e' := by
  have h' := congrFun h (cutAxis j)
  simp only [cutCurve, if_true] at h'
  have := cutPlace_ne (d := d) (edgeTime_mem φ s.1).2
  cases e <;> cases e' <;> first | rfl | (exact absurd h' this) | (exact absurd h'.symm this)

open Classical in
/-- The two points with their colours. -/
def cutColoured : ColouredSpread (HalfColour × ℝ) (cutShape j) L.len where
  points := Finset.univ.image (cutPoint d φ b sgn)
  eq_of_toFun_eq x hx y hy s h := by
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨e', -, rfl⟩ := Finset.mem_image.1 hy
    rw [cutCurve_injective d φ h]
  lt_of_cell_lt x hx y hy i h s := by
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨e', -, rfl⟩ := Finset.mem_image.1 hy
    simp only [cutGap, Fin.lt_def] at h
    obtain ⟨rfl, rfl⟩ : i = cutAxis j ∧ d = e' := by
      by_contra hn
      simp [hn] at h
    have he : d ≠ e := fun he ↦ by simp [he] at h
    have := edgeTime_mem φ s.1
    simp only [cutCurve, if_true]
    cases d <;> cases e <;> simp_all [cutPlace, signOf] <;> linarith [this.1, this.2]

/-- The members of the configuration. -/
theorem mem_cutColoured
    {x : C(ExtSimplex L.len, HalfColour × ℝ) ×
      (ExtCurve (j + 1 + 0) L.len × DeltaN.Cell (cutShape j))} :
    x ∈ (cutColoured d φ b sgn).points ↔ ∃ e, cutPoint d φ b sgn e = x := by
  classical
  simp only [cutColoured, Finset.mem_image, Finset.mem_univ, true_and]

/-- The intervals fit the points. -/
theorem fits_cutColoured :
    (cutColoured (j := j) d φ b sgn).uncolour.Fits (cutBox d φ) := by
  intro p hp i s
  obtain ⟨u, hu⟩ := ColouredSpread.mem_uncolour.1 hp
  obtain ⟨e, he⟩ := (mem_cutColoured d φ b sgn).1 hu
  obtain ⟨-, rfl⟩ := Prod.ext_iff.1 he
  have hτ := edgeTime_mem φ s.1
  by_cases h : i = cutAxis j
  · subst h
    simp only [cutBox, cutIntervals, cutCurve, if_true, clampThree, cutGap, true_and,
      Fin.val_castSucc, Fin.val_succ]
    cases d <;> cases e <;>
      simp [cutPlace, cutLeft, cutRight, signOf] <;> constructor <;> linarith [hτ.1, hτ.2]
  · simp only [cutBox, cutCurve, standardIntervals, Fin.val_castSucc, Fin.val_succ, cutGap, h,
      false_and, if_false]
    norm_num

/-- **The configuration of a row along an edge.** -/
def cutPair : LabelledSimplex (withRadius (halfPlanes (j + 1)))
    (fun i ↦ (cutShape j i).len) L.len :=
  ofColouredSpread _ (cutBox d φ) (cutColoured d φ b sgn) (fits_cutColoured d φ b sgn)

/-- Its curves, colours and radii. -/
theorem toColouredSpread_cutPair :
    toColouredSpread (cutPair (j := j) d φ b sgn) = cutColoured d φ b sgn :=
  toColouredSpread_ofColouredSpread _ _ _

/-- **A row has margins.** -/
theorem hasMargins_cutPair :
    HasMargins (cutPair (j := j) d φ b sgn).I (toColouredSpread (cutPair d φ b sgn)) := by
  rw [toColouredSpread_cutPair]
  refine ⟨fun x hx ↦ ?_, fun x hx s ↦ ?_, fun x hx s ↦ ?_, fun x hx s i n ↦ ?_,
    fun x hx y hy hne s ↦ ?_⟩ <;> obtain ⟨e, rfl⟩ := (mem_cutColoured d φ b sgn).1 hx
  · refine isSmooth_comp_edgeTime φ (f := fun τ ↦ cutRadius τ e) ?_
    cases e <;> simp only [cutRadius, Bool.false_eq_true, if_false, if_true] <;> fun_prop
  · have := edgeTime_mem φ s.1
    cases e <;> simp [cutColour, cutRadius] <;> linarith [this.2]
  · have := edgeTime_mem φ s.1
    cases e <;> simp [cutColour, cutRadius] <;> linarith [this.1]
  · have hτ := edgeTime_mem φ s.1
    change _ < |_ - (cutBox d φ i).a n s| ∧ _ < |_ - (cutBox d φ i).b n s|
    by_cases h : i = cutAxis j
    · subst h
      simp only [cutBox, cutIntervals, cutCurve, if_true, lt_abs]
      generalize clampThree n = y
      fin_cases y <;> cases d <;> cases e <;>
        simp [cutColour, cutRadius, cutPlace, cutLeft, cutRight, signOf] <;> constructor <;>
        first | (left; linarith [hτ.1, hτ.2]) | (right; linarith [hτ.1, hτ.2])
    · have hr : (cutColour φ b sgn e s).2 ≤ 1 / 2 := by
        cases e <;> simp [cutColour, cutRadius] <;> linarith [hτ.1]
      change (cutColour φ b sgn e s).2 < _ ∧ (cutColour φ b sgn e s).2 < _
      simp only [cutBox, cutCurve, if_neg h, standardIntervals, lt_abs]
      rcases Nat.eq_zero_or_pos (n : ℕ) with h₀ | h₀
      · rw [h₀, Nat.cast_zero]
        constructor <;> left <;> linarith
      · have : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast h₀
        constructor <;> right <;> linarith
  · obtain ⟨e', rfl⟩ := (mem_cutColoured d φ b sgn).1 hy
    have he : e' = !e := by
      cases e <;> cases e' <;> first | rfl | (exact absurd rfl hne)
    subst he
    have hτ := edgeTime_mem φ s.1
    refine lt_of_lt_of_le ?_ ((Real.le_sqrt (abs_nonneg _) (Finset.sum_nonneg fun i _ ↦
      sq_nonneg _)).2 ((sq_abs _).trans_le (Finset.single_le_sum (f := fun i ↦
        ((cutCurve d φ e).toFun s i - (cutCurve d φ (!e)).toFun s i) ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ (cutAxis j)))))
    simp only [cutCurve, if_true, lt_abs]
    cases d <;> cases e <;> simp [cutColour, cutRadius, cutPlace, signOf] <;>
      first | (left; linarith [hτ.1, hτ.2]) | (right; linarith [hτ.1, hτ.2])

/-- **A row pulls back along maps of simplices.** -/
theorem cutPair_spatial (θ : L' ⟶ L) :
    (cutPair (j := j) d φ b sgn).spatial θ.toOrderHom = cutPair d (θ ≫ φ) b sgn := by
  refine eq_of_toColouredSpread_eq (funext fun i ↦ ?_) ?_
  · change (cutBox d φ i).spatial θ.toOrderHom = cutBox d (θ ≫ φ) i
    by_cases h : i = cutAxis j
    · simp only [cutBox, if_pos h]
      exact IntSimplex.ext
        (funext fun x ↦ funext fun s ↦
          congrArg (fun τ ↦ cutLeft d τ (clampThree x)) (edgeTime_comp θ φ s).symm)
        (funext fun x ↦ funext fun s ↦
          congrArg (fun τ ↦ cutRight d τ (clampThree x)) (edgeTime_comp θ φ s).symm)
    · simp only [cutBox, if_neg h]
      rfl
  rw [toColouredSpread_spatial, toColouredSpread_cutPair, toColouredSpread_cutPair]
  refine ColouredSpread.ext (Finset.ext fun z ↦ ?_)
  have key : ∀ e, (colourSpatial θ.toOrderHom (cutColour φ b sgn e),
      (cutCurve (j := j) d φ e).spatial θ.toOrderHom, cutGap d e) =
        cutPoint d (θ ≫ φ) b sgn e := fun e ↦ by
    refine Prod.ext (ContinuousMap.ext fun s ↦ ?_)
      (Prod.ext (ExtCurve.ext (funext fun s ↦ funext fun i ↦ ?_)) rfl)
    · exact congrArg (fun τ ↦ ((if e then Sum.inr b else Sum.inl sgn : HalfColour), cutRadius τ e))
        (edgeTime_comp θ φ s).symm
    · exact congrArg (fun τ ↦ if i = cutAxis j then cutPlace d τ e else 0)
        (edgeTime_comp θ φ s).symm
  simp only [ColouredSpread.mem_spatial, mem_cutColoured]
  constructor
  · rintro ⟨_, ⟨e, rfl⟩, rfl⟩
    exact ⟨e, (key e).symm⟩
  · rintro ⟨e, rfl⟩
    exact ⟨_, ⟨e, rfl⟩, key e⟩

/-- The configuration of a row in selected intervals. -/
def cutSelected {K : Fin (j + 1 + 1) → SimplexCategory} (g : K ⟶ cutCell j) :
    LabelledSimplex (withRadius (halfPlanes (j + 1)))
      (fun i : Fin (j + 1 + 0) ↦ (K i.castSucc).len) L.len :=
  (cutPair d φ b sgn).reindex fun i ↦ (g i.castSucc).toOrderHom

/-! ### The moving row -/

/-- The time selected in the cell of a row. -/
def cutTime {K : Fin (j + 1 + 1) → SimplexCategory} (g : K ⟶ cutCell j) :
    K (Fin.last (j + 1)) ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun x ↦ Fin.cast (congrArg (· + 1) len_cutCell_last) ((g _).toOrderHom x),
      fun _ _ h ↦ (g _).toOrderHom.monotone h⟩

/-- The shift of a row: none for the lower half, along the edge for the upper one. -/
def cutShift : (Δ[1] : SSet.{0}) ⟶ Δ[1] :=
  if b then SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) else 𝟙 _

variable (j) in
/-- **The moving row in the shifted source**: the extremum standard at the start of the edge, the
row of the cut zigzag at its end. -/
def cutMotion : representable.{0} (cutCell j) ⋙ tensorRight Δ[1] ⟶
    halfSource (j + 1) ⋙ tensorRight Δ[1] where
  app K :=
    { app := fun M ↦ TypeCat.ofHom fun z ↦
        ((⟨cutSelected d (SSet.stdSimplex.objEquiv z.2) b sgn z.1.down,
            (hasMargins_cutPair d (SSet.stdSimplex.objEquiv z.2) b sgn).reindex
              (K' := fun i ↦ K.unop i.castSucc) fun i ↦ z.1.down i.castSucc⟩,
          ULift.up (cutTime z.1.down)),
        (cutShift b).app M z.2)
      naturality := fun M M' f ↦ by
        ext z : 3
        refine Prod.ext (Prod.ext (Subtype.ext ?_) rfl) (NatTrans.naturality_apply (cutShift b) f _)
        refine Eq.trans ?_ (LabelledSimplex.spatial_reindex f.unop.toOrderHom _ _).symm
        exact congrArg (LabelledSimplex.reindex _) (cutPair_spatial d _ b sgn f.unop).symm }
  naturality K K' a := by
    ext M z : 4
    refine Prod.ext (Prod.ext (Subtype.ext ?_) rfl) rfl
    refine Eq.symm ?_
    exact LabelledSimplex.reindex_comp (k := fun i ↦ (cutShape j i).len)
      (fun i ↦ (z.1.down i.castSucc).toOrderHom) (fun i ↦ (a.unop i.castSucc).toOrderHom)
      (cutPair d (SSet.stdSimplex.objEquiv z.2) b sgn)

end TangleGeneral.DimensionOne
