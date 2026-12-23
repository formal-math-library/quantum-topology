import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarTurn
import Canon.TangleGeneral.Free.Proofs.Adjoints.NormalTangent
import Canon.TangleGeneral.Free.Proofs.Adjoints.PlanarIndex
import Canon.TangleGeneral.Free.Proofs.Adjoints.TurnTimes
import Canon.TangleGeneral.Free.Proofs.Adjoints.UpperTurn

/-!
# Normal members turned into the plane of two times

A normal member is pulled back along the change of times of a planar turn.  Its new tangent spaces
are the old ones turned backwards.  The paths of planes of the labels follow the turn, faded first
in its weight and then in its angle, so that all determinants stay positive and the ends stay.

## Main definitions

* `TangleGeneral.Free.fadeTurn T τ`: a turn faded.
* `TangleGeneral.Free.turnMap h T`, `turnVectors h T`: the change of times and the turns of
  vectors of a planar turn, read as those of tangles.
* `TangleGeneral.Free.turnedMember h T G μ`: a member turned, over each parameter.

## Main results

* `TangleGeneral.Free.isMemberChange_turn`: a normal member pulls back along a turn.
* `TangleGeneral.Free.turnedMember_congr`, `turnedMember_eq_self`, `turnedMember_comap`.
-/

open CategoryTheory Set HigherBord Canon.Bordism
open TangleGeneral.Continuous
open TangleGeneral.Labels (PathSpace)
open scoped unitInterval
attribute [local instance] Canon.TopologicalSimplex.uniqueZero

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Free

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}
  {K : Fin (k + n) → ℕ} {μ : TangMember π K} {j r l : ℕ}

/-! ### Faded turns -/

/-- A turn faded by `τ`: the weight goes to zero in the first half, then the angle. -/
def fadeTurn (T : PlanarTurn j r l) (τ : I) : PlanarTurn j r l where
  time := T.time
  angle x := T.angle x * min 1 (2 - 2 * (τ : ℝ))
  weight x := T.weight x * max 0 (1 - 2 * (τ : ℝ))
  smooth := T.smooth
  mem_Ioo := T.mem_Ioo
  continuous_angle := T.continuous_angle.mul continuous_const
  continuous_weight := T.continuous_weight.mul continuous_const

variable {T T' : PlanarTurn j r l} {x : (Fin (r + 2 + j) → ℝ) × Canon.TopologicalSimplex l}

/-- A faded turn has positive determinant where the turn has. -/
theorem det_fadeTurn_pos (hx : 0 < T.det x) (τ : I) : 0 < (fadeTurn T τ).det x := by
  rw [PlanarTurn.det_eq]
  rw [PlanarTurn.det_eq] at hx
  have hs₁ : (fadeTurn T τ).slopeFst x = T.slopeFst x := rfl
  have hs₂ : (fadeTurn T τ).slopeSnd x = T.slopeSnd x := rfl
  rw [hs₁, hs₂]
  rcases le_or_gt (τ : ℝ) (1 / 2) with hτ | hτ
  · have e₁ : min 1 (2 - 2 * (τ : ℝ)) = 1 := min_eq_left (by linarith)
    have e₂ : max 0 (1 - 2 * (τ : ℝ)) = 1 - 2 * τ := max_eq_right (by linarith)
    simp only [fadeTurn, e₁, e₂, mul_one]
    rcases eq_or_lt_of_le hτ with h | h
    · simp [h]
    · nlinarith [mul_pos hx (show (0 : ℝ) < 1 - 2 * τ by linarith), τ.2.1]
  · have e₂ : max 0 (1 - 2 * (τ : ℝ)) = 0 := max_eq_left (by linarith)
    simp [fadeTurn, e₂]

/-- A turn with no angle and no weight turns no vector. -/
theorem unturn_of_zero (hA : T.angle x = 0) (hW : T.weight x = 0) (v : Ambient (r + 2 + j)) :
    T.unturn x v = v := by
  refine Prod.ext rfl (funext fun i ↦ ?_)
  simp only [PlanarTurn.unturn, PlanarTurn.det, PlanarTurn.entryFst, PlanarTurn.entrySnd, hA, hW]
  split_ifs with h₁ h₂ <;> simp [*]

/-- A turn with no angle and no weight, faded, turns no vector. -/
theorem unturn_fadeTurn_of_zero (hA : T.angle x = 0) (hW : T.weight x = 0) (τ : I)
    (v : Ambient (r + 2 + j)) : (fadeTurn T τ).unturn x v = v :=
  unturn_of_zero (by simp [fadeTurn, hA]) (by simp [fadeTurn, hW]) v

/-- The inverted turn of vectors, on the times alone. -/
def unturnTimes (T : PlanarTurn j r l)
    (x : (Fin (r + 2 + j) → ℝ) × Canon.TopologicalSimplex l) :
    (Fin (r + 2 + j) → ℝ) →L[ℝ] (Fin (r + 2 + j) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ (T.unturn x (0, v)).2
      map_add' := fun v w ↦ funext fun i ↦ by
        simp only [PlanarTurn.unturn, Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun c v ↦ funext fun i ↦ by
        simp only [PlanarTurn.unturn, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }

/-- The times of an inverted turn. -/
theorem unturnTimes_apply (T : PlanarTurn j r l)
    (x : (Fin (r + 2 + j) → ℝ) × Canon.TopologicalSimplex l) (v : Fin (r + 2 + j) → ℝ) :
    unturnTimes T x v = (T.unturn x (0, v)).2 :=
  rfl

/-! ### Turns read as those of tangles -/

variable (h : r + 2 + j = k + n)

/-- Times read across and back. -/
theorem tangleTimes_planarTimes (t : Fin (k + n) → ℝ) : tangleTimes h (planarTimes h t) = t :=
  rfl

/-- Times read back and across. -/
theorem planarTimes_tangleTimes (t : Fin (r + 2 + j) → ℝ) :
    planarTimes h (tangleTimes h t) = t :=
  rfl

/-- A time with the parameter, read across. -/
def planarPoint (x : (Fin (k + n) → ℝ) × Canon.TopologicalSimplex l) :
    (Fin (r + 2 + j) → ℝ) × Canon.TopologicalSimplex l :=
  (planarTimes h x.1, x.2)

/-- Reading points across is continuous. -/
theorem continuous_planarPoint : Continuous (planarPoint (l := l) h) :=
  ((planarTimes h).continuous.comp continuous_fst).prodMk continuous_snd

/-- The change of times of a turn, for tangles. -/
def turnMap (T : PlanarTurn j r l) (x : (Fin (k + n) → ℝ) × Canon.TopologicalSimplex l) :
    Fin (k + n) → ℝ :=
  tangleTimes h (T.timeMap (planarPoint h x))

/-- The turns of vectors of a planar turn, for tangles: they fade to the identity. -/
def turnVectors (T : PlanarTurn j r l) (x : (Fin (k + n) → ℝ) × Canon.TopologicalSimplex l)
    (_ : Plane k n) (τ : I) : TimeSpace (k + n) →L[ℝ] TimeSpace (k + n) :=
  ((timeVector (k + n)).comp (tangleTimes h)).comp
    ((unturnTimes (fadeTurn T τ) (planarPoint h x)).comp
      ((planarTimes h).comp (timeCoords (k + n))))

/-- The grid of intervals for tangles of a grid read across. -/
def tangleGrid {K' : Fin (k + n) → ℕ} (G : IntervalGrid (fun i ↦ K' (Fin.cast h i)) l) :
    ParamGrid K' (Canon.TopologicalSimplex l) :=
  ParamGrid.ofIntervalGrid fun i ↦ G (Fin.cast h.symm i)

variable {K' : Fin (k + n) → ℕ}

/-- Points of the box of a grid for tangles lie, read across, in the box of the grid. -/
theorem planarPoint_mem_box {G : IntervalGrid (fun i ↦ K' (Fin.cast h i)) l}
    {x : (Fin (k + n) → ℝ) × Canon.TopologicalSimplex l} (hx : x ∈ (tangleGrid h G).box) :
    planarPoint h x ∈ G.box :=
  fun i ↦ hx (Fin.cast h i)

/-- The derivative of the change of times of a turn. -/
theorem fibreDeriv_turnMap (T : PlanarTurn j r l)
    (x : (Fin (k + n) → ℝ) × Canon.TopologicalSimplex l) (u : Fin (k + n) → ℝ) :
    fibreDeriv (turnMap h T) x u =
      tangleTimes h (fibreDeriv T.timeMap (planarPoint h x) (planarTimes h u)) := by
  have hT := T.isSmoothAlongFibres_timeMap.hasFDerivAt (q := planarPoint h x) (mem_univ _)
  have hc : HasFDerivAt (fun e : Fin (k + n) → ℝ ↦ T.timeMap (planarTimes h e, x.2))
      ((fibreDeriv T.timeMap (planarPoint h x)).comp (planarTimes h)) x.1 :=
    HasFDerivAt.comp (g := fun y ↦ T.timeMap (y, x.2)) x.1 hT (planarTimes h).hasFDerivAt
  have hd : HasFDerivAt (fun e : Fin (k + n) → ℝ ↦ turnMap h T (e, x.2))
      ((tangleTimes h).comp ((fibreDeriv T.timeMap (planarPoint h x)).comp (planarTimes h))) x.1 :=
    (tangleTimes h).hasFDerivAt.comp x.1 hc
  exact DFunLike.congr_fun (hd.fderiv : fibreDeriv (turnMap h T) x = _) u

/-- The turn of a vector of times, for tangles. -/
theorem turnVectors_timeVector (T : PlanarTurn j r l)
    (x : (Fin (k + n) → ℝ) × Canon.TopologicalSimplex l) (P : Plane k n) (τ : I)
    (u : Fin (k + n) → ℝ) :
    turnVectors h T x P τ (timeVector (k + n) u) =
      timeVector (k + n)
        (tangleTimes h (unturnTimes (fadeTurn T τ) (planarPoint h x) (planarTimes h u))) := by
  simp [turnVectors, timeCoords_timeVector]

/-- A turn with no angle and no weight turns no vector. -/
theorem turnVectors_eq_id {x : (Fin (k + n) → ℝ) × Canon.TopologicalSimplex l} {τ : I}
    (hu : ∀ v, (fadeTurn T τ).unturn (planarPoint h x) v = v) (P : Plane k n) :
    turnVectors h T x P τ = ContinuousLinearMap.id ℝ _ := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  obtain ⟨u, rfl⟩ : ∃ u, timeVector (k + n) u = v := ⟨_, timeVector_timeCoords v⟩
  rw [turnVectors_timeVector, unturnTimes_apply, hu]
  rfl

/-- The turns of vectors are injective where the determinant of the faded turn is positive. -/
theorem injective_turnVectors {x : (Fin (k + n) → ℝ) × Canon.TopologicalSimplex l} {τ : I}
    (hx : 0 < (fadeTurn T τ).det (planarPoint h x)) (P : Plane k n) :
    Function.Injective (turnVectors h T x P τ) := by
  intro v v' hvv
  obtain ⟨u, rfl⟩ : ∃ u, timeVector (k + n) u = v := ⟨_, timeVector_timeCoords v⟩
  obtain ⟨u', rfl⟩ : ∃ u, timeVector (k + n) u = v' := ⟨_, timeVector_timeCoords v'⟩
  rw [turnVectors_timeVector, turnVectors_timeVector] at hvv
  have := congrArg (fun a ↦ planarTimes h (timeCoords (k + n) a)) hvv
  simp only [timeCoords_timeVector, planarTimes_tangleTimes, unturnTimes_apply] at this
  have hinj := ((fadeTurn T τ).turnEquiv _ hx.ne').symm.injective
  have hu : (0, planarTimes h u) = ((0, planarTimes h u') : Ambient (r + 2 + j)) :=
    hinj (Prod.ext rfl this)
  exact congrArg (fun a : Ambient (r + 2 + j) ↦ timeVector (k + n) (tangleTimes h a.2)) hu

/-- The turns of vectors are continuous where the determinants of the faded turns are positive. -/
theorem continuousOn_turnVectors
    {S : Set (((Fin (k + n) → ℝ) × Canon.TopologicalSimplex l) × Plane k n)}
    (hdet : ∀ q ∈ S, ∀ τ : I, 0 < (fadeTurn T τ).det (planarPoint h q.1)) :
    ContinuousOn (fun q : (((Fin (k + n) → ℝ) × Canon.TopologicalSimplex l) × Plane k n) × I ↦
      turnVectors h T q.1.1 q.1.2 q.2) (S ×ˢ univ) := by
  refine continuousOn_clm_apply.2 fun v ↦ ?_
  obtain ⟨u, rfl⟩ : ∃ u, timeVector (k + n) u = v := ⟨_, timeVector_timeCoords v⟩
  simp only [turnVectors_timeVector]
  refine ((timeVector (k + n)).comp (tangleTimes h)).continuous.comp_continuousOn
    (continuousOn_pi.2 fun m ↦ ?_)
  let φ : (((Fin (k + n) → ℝ) × Canon.TopologicalSimplex l) × Plane k n) × I →
      (Fin (r + 2 + j) → ℝ) × Canon.TopologicalSimplex l := fun q ↦ planarPoint h q.1.1
  have hφ : Continuous φ :=
    (continuous_planarPoint h).comp (continuous_fst.comp continuous_fst)
  have hτ : Continuous fun q : (((Fin (k + n) → ℝ) × Canon.TopologicalSimplex l) ×
      Plane k n) × I ↦ (q.2 : ℝ) := continuous_subtype_val.comp continuous_snd
  have hA : Continuous fun q ↦ (fadeTurn T q.2).angle (φ q) :=
    (T.continuous_angle.comp hφ).mul
      (continuous_const.min (continuous_const.sub (continuous_const.mul hτ)))
  have hW : Continuous fun q ↦ (fadeTurn T q.2).weight (φ q) :=
    (T.continuous_weight.comp hφ).mul
      (continuous_const.max (continuous_const.sub (continuous_const.mul hτ)))
  have h₁ : Continuous fun q ↦ (fadeTurn T q.2).entryFst (φ q) :=
    ((continuous_const.sub hW).mul (Real.continuous_cos.comp hA)).add
      (hW.mul (T.continuous_slopeFst.comp hφ))
  have h₂ : Continuous fun q ↦ (fadeTurn T q.2).entrySnd (φ q) :=
    ((continuous_const.sub hW).mul (Real.continuous_sin.comp hA)).add
      (hW.mul (T.continuous_slopeSnd.comp hφ))
  have hD : Continuous fun q ↦ (fadeTurn T q.2).det (φ q) :=
    (h₁.mul (Real.continuous_cos.comp hA)).add (h₂.mul (Real.continuous_sin.comp hA))
  simp only [unturnTimes_apply, PlanarTurn.unturn]
  split_ifs
  · exact (((Real.continuous_cos.comp hA).mul continuous_const).sub
      (h₂.mul continuous_const)).continuousOn.div hD.continuousOn
        fun q hq ↦ (hdet q.1 hq.1 q.2).ne'
  · exact (((Real.continuous_sin.comp hA).mul continuous_const).add
      (h₁.mul continuous_const)).continuousOn.div hD.continuousOn
        fun q hq ↦ (hdet q.1 hq.1 q.2).ne'
  · exact continuousOn_const

/-! ### Turned members -/

variable {G : IntervalGrid (fun i ↦ K' (Fin.cast h i)) l}

/-- At a point met by a turn of a normal member, a vector of times supported on the directions
which the member does not see is orthogonal to the plane there. -/
theorem timeVector_mem_of_changeStarts (hμ : IsNormalMember (j + 1) μ)
    {q : ((Fin (k + n) → ℝ) × Canon.TopologicalSimplex l) × Plane k n}
    (hq : q ∈ changeStarts (fun _ ↦ μ) (tangleGrid h G) (turnMap h T))
    {v : Fin (r + 2 + j) → ℝ}
    (hv : ∀ m : Fin (r + 2 + j), v m = 0 ∨ j + 1 ≤ (m : ℕ) ∨
      ∃ i ≤ m, (i : ℕ) < j + 1 ∧
        (T.timeMap (planarPoint h q.1) i ≤ 1 / 3 ∨ 2 / 3 ≤ T.timeMap (planarPoint h q.1) i)) :
    q.2.1 (timeVector (k + n) (tangleTimes h v)) = 0 := by
  obtain ⟨-, z, hz, hz₀⟩ := hq
  rw [← hz₀]
  refine hμ.timeVector_mem hz fun m ↦ (hv (Fin.cast h.symm m)).imp id (Or.imp id ?_)
  rintro ⟨i, hi, hi', ho⟩
  exact ⟨Fin.cast h i, hi, hi', ho⟩

/-- The turn of a vector differs from the derivative of the change of times by a vector of times
orthogonal to the plane. -/
theorem turn_sub_timeMap_mem (hμ : IsNormalMember (j + 1) μ) (hT : T.IsTurnOn G)
    {q : ((Fin (k + n) → ℝ) × Canon.TopologicalSimplex l) × Plane k n}
    (hq : q ∈ changeStarts (fun _ ↦ μ) (tangleGrid h G) (turnMap h T))
    (v : Fin (r + 2 + j) → ℝ) :
    q.2.1 (timeVector (k + n) (tangleTimes h
      ((T.turnEquiv (planarPoint h q.1) (hT.det_pos _ (planarPoint_mem_box h hq.1)).ne' (0, v)).2 -
        fibreDeriv T.timeMap (planarPoint h q.1) v))) = 0 :=
  timeVector_mem_of_changeStarts h hμ hq
    (turnEquiv_sub_fibreDeriv_apply hT (planarPoint_mem_box h hq.1) v)

/-- **A normal member pulls back along a turn.** -/
theorem isMemberChange_turn (hμ : IsNormalMember (j + 1) μ) (hT : T.IsTurnOn G) :
    IsMemberChange (fun _ : Canon.TopologicalSimplex l ↦ μ) (tangleGrid h G) (turnMap h T)
      (turnVectors h T) := by
  have hdet : ∀ q ∈ changeStarts (fun _ ↦ μ) (tangleGrid h G) (turnMap h T), ∀ τ : I,
      0 < (fadeTurn T τ).det (planarPoint h q.1) := fun q hq τ ↦
    det_fadeTurn_pos (hT.det_pos _ (planarPoint_mem_box h hq.1)) τ
  refine
    { smooth := ?_
      mapsTo := ?_
      transverse := ?_
      submersive := ?_
      injective := ?_
      turn_one := ?_
      turn_zero := ?_
      continuousOn := ?_ }
  · exact ((T.isSmoothAlongFibres_timeMap.comp_right isOpen_univ (planarTimes h)).comp_left
      (tangleTimes h)).mono fun _ _ ↦ mem_univ _
  · intro x _ i
    rw [hμ.lo_eq, if_pos rfl, hμ.hi_eq,
      if_neg fun h' ↦ h'.2 (by simpa [Fin.ext_iff] using h'.1)]
    exact PlanarTurn.timeMap_mem_Ioo _
  · intro q hq w
    set e := T.turnEquiv (planarPoint h q.1) (hT.det_pos _ (planarPoint_mem_box h hq.1)).ne'
    refine ⟨w - fibreDeriv (turnMap h T) q.1 (tangleTimes h (e.symm (0, planarTimes h w)).2),
      tangleTimes h (e.symm (0, planarTimes h w)).2, ?_, sub_add_cancel _ _⟩
    have h₀ := turn_sub_timeMap_mem h hμ hT hq (e.symm (0, planarTimes h w)).2
    have h₁ : ((0, (e.symm (0, planarTimes h w)).2) : Ambient (r + 2 + j)) =
        e.symm (0, planarTimes h w) := rfl
    rw [h₁, e.apply_symm_apply] at h₀
    rw [fibreDeriv_turnMap, planarTimes_tangleTimes]
    rw [map_sub (tangleTimes h), tangleTimes_planarTimes] at h₀
    exact h₀
  · intro q hq i p hi w
    obtain ⟨i, rfl⟩ : ∃ i₀, Fin.cast h i₀ = i := ⟨Fin.cast h.symm i, rfl⟩
    obtain ⟨u, hu, hD⟩ := exists_fibreDeriv_timeMap hT (planarPoint_mem_box h hq.1)
      (show (planarPoint h q.1).1 i ∈ Icc ((G i).lo p q.1.2) ((G i).hi p q.1.2) from hi)
      (planarTimes h w)
    refine ⟨tangleTimes h u, ?_, fun m hm ↦ hu (Fin.cast h.symm m) hm⟩
    rw [fibreDeriv_turnMap, planarTimes_tangleTimes]
    exact timeVector_mem_of_changeStarts h hμ hq hD
  · exact fun q hq τ ↦ injective_turnVectors h (hdet q hq τ) q.2
  · intro q _
    exact turnVectors_eq_id h
      (unturn_of_zero (by norm_num [fadeTurn]) (by norm_num [fadeTurn])) q.2
  · intro q hq u
    set e := T.turnEquiv (planarPoint h q.1) (hT.det_pos _ (planarPoint_mem_box h hq.1)).ne'
    have h₀ := turn_sub_timeMap_mem h hμ hT hq (planarTimes h u)
    rw [map_sub (tangleTimes h), map_sub (timeVector (k + n)), map_sub, sub_eq_zero,
      ← fibreDeriv_turnMap] at h₀
    have hf : fadeTurn T 0 = T := by ext <;> simp [fadeTurn]
    rw [← h₀]
    constructor
    · intro hu
      refine ⟨_, hu, ?_⟩
      rw [turnVectors_timeVector, planarTimes_tangleTimes, hf, unturnTimes_apply]
      have : T.unturn (planarPoint h q.1) (0, (e (0, planarTimes h u)).2) = (0, planarTimes h u) :=
        e.symm_apply_apply (0, planarTimes h u)
      rw [this, tangleTimes_planarTimes]
    · rintro ⟨w, hw, hwu⟩
      obtain ⟨a, rfl⟩ : ∃ a, timeVector (k + n) a = w := ⟨_, timeVector_timeCoords w⟩
      rw [turnVectors_timeVector, hf, unturnTimes_apply] at hwu
      have := congrArg (fun a ↦ planarTimes h (timeCoords (k + n) a)) hwu
      simp only [timeCoords_timeVector, planarTimes_tangleTimes] at this
      have hu : e.symm (0, planarTimes h a) = (0, planarTimes h u) := Prod.ext rfl this
      rw [← hu, e.apply_symm_apply, tangleTimes_planarTimes]
      exact hw
  · exact continuousOn_turnVectors h hdet

/-- A member turned, over each parameter: pulled back along the turn to the new box, with its
labels following the faded turn. -/
def turnedMember (T : PlanarTurn j r l) (G : IntervalGrid (fun i ↦ K' (Fin.cast h i)) l)
    (μ : TangMember π K) (s : Canon.TopologicalSimplex l) : TangMember π K' :=
  changeMember (fun i p ↦ (tangleGrid h G).lo i p s) (fun i p ↦ (tangleGrid h G).hi i p s)
    (fun t ↦ turnMap h T (t, s)) (fun t ↦ turnVectors h T (t, s)) μ

/-- Turns with indistinguishable changes of times and the same turns of vectors give the same. -/
theorem turnedMember_congr (hμ : IsNormalMember (j + 1) μ)
    (hrel : ∀ x ∈ G.box, NormalRel (j + 1) (T.timeMap x) (T'.timeMap x))
    (hun : ∀ x ∈ G.box, ∀ (τ : I) v, (fadeTurn T τ).unturn x v = (fadeTurn T' τ).unturn x v) :
    turnedMember h T G μ = turnedMember h T' G μ := by
  funext s
  have hr : ∀ e ∈ Excision.timesInside (fun i p ↦ (tangleGrid h G).lo i p s)
      (fun i p ↦ (tangleGrid h G).hi i p s),
      NormalRel (j + 1) (turnMap h T (e.2, s)) (turnMap h T' (e.2, s)) := fun e he ↦
    have hx := hrel _ (planarPoint_mem_box h (x := (e.2, s)) he)
    ⟨fun i ↦ hx.1 (Fin.cast h.symm i), fun i hi ↦ (hx.2 (Fin.cast h.symm i) hi).imp id
      fun ⟨m, hm, hm'⟩ ↦ ⟨Fin.cast h m, hm, hm'⟩⟩
  refine changeMember_congr (fun e he β ↦ ?_) (fun e he ↦ ?_) fun e he ↦ ?_
  · have hu : ∀ a, a ∈ μ.base.part β ↔ a ∈ μ.base.union := fun a ↦ by
      rw [Subsingleton.elim β 0, Labels.union_eq_part]
    rw [hu, hu]
    exact ⟨hμ.mem_of_rel _ _ _ (hr e he), hμ.mem_of_rel _ _ _ (hr e he).symm⟩
  · exact hμ.label_eq_of_rel _ _ _ (hr e he)
  · refine funext fun P ↦ funext fun τ ↦ ?_
    have hu : unturnTimes (fadeTurn T τ) (planarPoint h (e.2, s)) =
        unturnTimes (fadeTurn T' τ) (planarPoint h (e.2, s)) :=
      ContinuousLinearMap.ext fun v ↦ by
        rw [unturnTimes_apply, unturnTimes_apply,
          hun _ (planarPoint_mem_box h (x := (e.2, s)) he)]
    rw [turnVectors, turnVectors, hu]

/-- A normal member turned over the bands by a turn which it does not see is itself. -/
theorem turnedMember_eq_self {T : PlanarTurn j r l} (hμ : IsNormalMember (j + 1) μ)
    (hrel : ∀ x ∈ (bandGrid (fun i ↦ K (Fin.cast h i)) l).box,
      NormalRel (j + 1) (T.timeMap x) x.1)
    (hun : ∀ x ∈ (bandGrid (fun i ↦ K (Fin.cast h i)) l).box, ∀ (τ : I) v,
      (fadeTurn T τ).unturn x v = v) (s : Canon.TopologicalSimplex l) :
    turnedMember h T (bandGrid (fun i ↦ K (Fin.cast h i)) l) μ s = μ := by
  have hlo : μ.base.lo = fun i p ↦
      (tangleGrid (l := l) h (bandGrid (fun i ↦ K (Fin.cast h i)) l)).lo i p s :=
    funext fun i ↦ funext fun p ↦ hμ.lo_eq i p
  have hhi : μ.base.hi = fun i p ↦
      (tangleGrid (l := l) h (bandGrid (fun i ↦ K (Fin.cast h i)) l)).hi i p s :=
    funext fun i ↦ funext fun p ↦ hμ.hi_eq i p
  have hin : ∀ e ∈ μ.base.union,
      e ∈ Excision.timesInside μ.base.lo μ.base.hi := fun e he ↦
    Labels.union_subset_timesInside hμ.isMember.isMemberFamily
      (default : Canon.TopologicalSimplex 0) he
  have hr : ∀ e ∈ Excision.timesInside μ.base.lo μ.base.hi,
      NormalRel (j + 1) (turnMap h T (e.2, s)) e.2 := fun e he ↦ by
    rw [hlo, hhi] at he
    have hx := hrel _ (planarPoint_mem_box h (x := (e.2, s)) he)
    exact ⟨fun i ↦ hx.1 (Fin.cast h.symm i), fun i hi ↦ (hx.2 (Fin.cast h.symm i) hi).imp id
      fun ⟨m, hm, hm'⟩ ↦ ⟨Fin.cast h m, hm, hm'⟩⟩
  rw [turnedMember, ← hlo, ← hhi]
  refine TangMember.ext (FamilyMember.ext rfl rfl (funext fun β ↦ Set.ext fun e ↦ ?_))
    (funext fun e ↦ ?_)
  · have hu : ∀ a, a ∈ μ.base.part β ↔ a ∈ μ.base.union := fun a ↦ by
      rw [Subsingleton.elim β 0, Labels.union_eq_part]
    show e ∈ Excision.timesInside μ.base.lo μ.base.hi ∧ _ ↔ _
    rw [hu, hu]
    exact ⟨fun he ↦ hμ.mem_of_rel _ _ _ (hr e he.1) he.2,
      fun he ↦ ⟨hin e he, hμ.mem_of_rel _ _ _ (hr e (hin e he)).symm he⟩⟩
  · by_cases he : e ∈ Excision.timesInside μ.base.lo μ.base.hi
    · have hz : ∀ z : PathSpace π, turnLabel (turnVectors h T (e.2, s)) z = z := fun z ↦
        turnLabel_of_fixed fun τ ↦ turnVectors_eq_id h
          (hun _ (planarPoint_mem_box h (x := (e.2, s)) (by rw [hlo, hhi] at he; exact he)) τ) _
      simp only [changeMember, if_pos he]
      rw [hμ.label_eq_of_rel _ _ _ (hr e he)]
      cases μ.label e with
      | none => rfl
      | some z => exact congrArg some (hz z)
    · simp only [changeMember, if_neg he]
      exact (hμ.isMember.label_eq_none default e fun h' ↦ he (hin e h')).symm

/-- Selecting intervals and pulling back parameters commute with turning. -/
theorem turnedMember_comap {a b : SimplexCategory} {K'' : Fin (k + n) → ℕ}
    (T : PlanarTurn j r b.len) (G : IntervalGrid (fun i ↦ K' (Fin.cast h i)) b.len)
    (g : ∀ i, Fin (K'' i + 1) →o Fin (K' i + 1)) (u : a ⟶ b) (μ : TangMember π K)
    (s : Canon.TopologicalSimplex a.len) :
    turnedMember h (T.comap u) (G.reindex (fun i ↦ g (Fin.cast h i)) u) μ s =
      (Labels.labelModel π).select g (turnedMember h T G μ (Canon.TopologicalSimplex.map u s)) :=
  (regridLabels_changeMember (fun t ↦ turnMap h T (t, Canon.TopologicalSimplex.map u s))
    (fun t ↦ turnVectors h T (t, Canon.TopologicalSimplex.map u s)) μ fun _ he i ↦
      ⟨((G (Fin.cast h.symm i)).monotone_lo _ (Fin.zero_le _)).trans_lt (he i).1,
        (he i).2.trans_le ((G (Fin.cast h.symm i)).monotone_hi _ (Fin.le_last _))⟩).symm

end TangleGeneral.Free
