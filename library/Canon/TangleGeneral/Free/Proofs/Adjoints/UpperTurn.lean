import Canon.TangleGeneral.Free.Proofs.Adjoints.ChangeMember
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Turning tangent spaces along changes of the later times

A linear map of the times is upper at a direction when it fixes the earlier times and its later
values see only the later times.  Where the orthogonal complement of a plane surjects onto the
later times it has vectors with prescribed later times, chosen linearly and without frames.
Adding the earlier part of such a vector for the change of the later times carries the complement
onto its preimage under the map, and fading this away gives a path of turns that ends at the
identity.

## Main definitions

* `TangleGeneral.Free.IsUpperLinear m D`: maps of the times upper at `m`.
* `TangleGeneral.Free.Surjects m P`: complements onto the times from `m` on.
* `TangleGeneral.Free.timesLiftCLM m P`: vectors of the complement with given later times.
* `TangleGeneral.Free.upperTurn m D P τ`: the turns.

## Main results

* `TangleGeneral.Free.injective_upperTurn`, `upperTurn_id`, `upperTurn_one`: the turns are
  injective and trivial for the identity and at the end.
* `TangleGeneral.Free.upperTurn_zero_iff`: at the start they go onto the preimage.
* `TangleGeneral.Free.continuousAt_upperTurn`: they are continuous.
-/

open Set Canon.Bordism
open TangleGeneral.Continuous
open scoped unitInterval InnerProductSpace

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Free

/-- The times of a vector. -/
def timeCoords (d : ℕ) : TimeSpace d →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ EuclideanSpace.proj (Sum.inr i)

/-- A time of a vector of times. -/
@[simp]
theorem timeVector_apply_inr {d : ℕ} (a : Fin d → ℝ) (i : Fin d) :
    timeVector d a (Sum.inr i) = a i :=
  toEuclid_apply_inr _ i

/-- A time of a vector. -/
@[simp]
theorem timeCoords_apply {d : ℕ} (v : TimeSpace d) (i : Fin d) :
    timeCoords d v i = v (Sum.inr i) :=
  rfl

/-- A vector is that of its times. -/
theorem timeVector_timeCoords {d : ℕ} (v : TimeSpace d) :
    timeVector d (timeCoords d v) = v := by
  ext (i | i)
  · exact i.elim0
  · simp

/-- The times of a vector of times. -/
theorem timeCoords_timeVector {d : ℕ} (a : Fin d → ℝ) : timeCoords d (timeVector d a) = a := by
  funext i
  simp

variable {k n : ℕ} (m : Fin (k + n))

/-- A map of the times is upper at a direction when it fixes the earlier times and its later
values vanish where the later times do. -/
structure IsUpperLinear (D : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) : Prop where
  /-- The earlier times are fixed. -/
  apply_of_lt : ∀ u, ∀ i < m, D u i = u i
  /-- The later times see only themselves. -/
  eq_zero : ∀ u, (∀ i, m ≤ i → u i = 0) → ∀ i, m ≤ i → D u i = 0

/-- The complement of a plane surjects onto the times from a direction on. -/
def Surjects (P : Plane k n) : Prop :=
  ∀ w : Fin (k + n) → ℝ, ∃ a, P.1 (timeVector (k + n) a) = 0 ∧ ∀ i, m ≤ i → a i = w i

/-- The part of a vector in the times from a direction on. -/
def laterPart : TimeSpace (k + n) →L[ℝ] TimeSpace (k + n) :=
  (timeVector (k + n)).comp
    (ContinuousLinearMap.pi fun i ↦
      (if m ≤ i then (1 : ℝ) else 0) • (ContinuousLinearMap.proj i).comp (timeCoords (k + n)))

/-- Its times. -/
@[simp]
theorem laterPart_apply_inr (v : TimeSpace (k + n)) (i : Fin (k + n)) :
    laterPart m v (Sum.inr i) = if m ≤ i then v (Sum.inr i) else 0 := by
  by_cases hi : m ≤ i <;> simp [laterPart, hi]

/-- The later part of a later part. -/
theorem laterPart_laterPart (v : TimeSpace (k + n)) :
    laterPart m (laterPart m v) = laterPart m v := by
  ext (i | i)
  · exact i.elim0
  · simp only [laterPart_apply_inr]
    split_ifs <;> rfl

/-- Taking later parts is symmetric. -/
theorem inner_laterPart (v w : TimeSpace (k + n)) :
    ⟪laterPart m v, w⟫_ℝ = ⟪v, laterPart m w⟫_ℝ := by
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_empty, zero_add,
    laterPart_apply_inr, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

variable (P : Plane k n)

/-- The Gram operator of the later times of the complement, filled up by the identity. -/
def laterGram : TimeSpace (k + n) →L[ℝ] TimeSpace (k + n) :=
  laterPart m * (1 - P.1) * laterPart m + (1 - laterPart m)

/-- The lift of later times to the complement. -/
def timesLiftCLM : TimeSpace (k + n) →L[ℝ] TimeSpace (k + n) :=
  (1 - P.1) * laterPart m * Ring.inverse (laterGram m P) * laterPart m

variable {m P}

/-- **Where the complement surjects onto the later times the Gram operator is invertible.** -/
theorem isUnit_laterGram (h : Surjects m P) : IsUnit (laterGram m P) := by
  refine ContinuousLinearMap.isUnit_iff_bijective.2
    ((fun hinj ↦ ⟨hinj, (LinearMap.injective_iff_surjective
      (f := (laterGram m P).toLinearMap)).1 hinj⟩) ?_)
  refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
  obtain ⟨hidem, hadj⟩ := P.2.1
  have hsym : ∀ u v, ⟪P.1 u, v⟫_ℝ = ⟪u, P.1 v⟫_ℝ := fun u v ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_left, hadj.adjoint_eq]
  have hy' : laterPart m (laterPart m y - P.1 (laterPart m y)) + (y - laterPart m y) = 0 := hy
  have hlater : laterPart m (laterPart m y - P.1 (laterPart m y)) = 0 := by
    have := congrArg (laterPart m) hy'
    simpa only [map_add, map_sub, map_zero, laterPart_laterPart, sub_self, add_zero] using this
  have hyl : laterPart m y = y := by
    rw [hlater, zero_add, sub_eq_zero] at hy'
    exact hy'.symm
  rw [hyl] at hlater
  have hQ : y - P.1 y = 0 := by
    have h0 : ⟪laterPart m (y - P.1 y), y⟫_ℝ = 0 := by rw [hlater, inner_zero_left]
    rw [inner_laterPart, hyl, inner_sub_left, hsym] at h0
    have hPy : P.1 (P.1 y) = P.1 y := DFunLike.congr_fun hidem.eq y
    refine inner_self_eq_zero (𝕜 := ℝ).1 ?_
    rw [inner_sub_sub_self, hsym y, hsym y (P.1 y), hPy]
    linarith
  obtain ⟨a, ha, hay⟩ := h (timeCoords (k + n) y)
  have hla : laterPart m (timeVector (k + n) a) = y := by
    rw [← hyl]
    ext (i | i)
    · exact i.elim0
    · simp only [laterPart_apply_inr, timeVector_apply_inr]
      split_ifs with hi
      · exact hay i hi
      · rfl
  refine inner_self_eq_zero (𝕜 := ℝ).1 ?_
  calc ⟪y, y⟫_ℝ = ⟪laterPart m y, timeVector (k + n) a⟫_ℝ := by
        rw [inner_laterPart, hla]
    _ = ⟪y, P.1 (timeVector (k + n) a)⟫_ℝ := by rw [hyl, ← hsym, ← sub_eq_zero.1 hQ]
    _ = 0 := by rw [ha, inner_zero_right]

/-- A lift lies in the complement. -/
theorem apply_timesLiftCLM (v : TimeSpace (k + n)) : P.1 (timesLiftCLM m P v) = 0 := by
  have hidem : ∀ x, P.1 (P.1 x) = P.1 x := fun x ↦ DFunLike.congr_fun P.2.1.1.eq x
  simp [timesLiftCLM, hidem]

/-- **A lift has the given later times.** -/
theorem laterPart_timesLiftCLM (h : Surjects m P) (v : TimeSpace (k + n)) :
    laterPart m (timesLiftCLM m P v) = laterPart m v := by
  set z := Ring.inverse (laterGram m P) (laterPart m v)
  have hz : laterGram m P z = laterPart m v := DFunLike.congr_fun
    (Ring.mul_inverse_cancel _ (isUnit_laterGram h)) (laterPart m v)
  have hz' : laterPart m (laterPart m z - P.1 (laterPart m z)) + (z - laterPart m z) =
      laterPart m v := hz
  show laterPart m (laterPart m z - P.1 (laterPart m z)) = _
  have := congrArg (laterPart m) hz'
  simpa only [map_add, map_sub, laterPart_laterPart, sub_self, add_zero] using this

/-- The lift depends continuously on the plane where this surjects. -/
theorem continuousAt_timesLiftCLM (hP : Surjects m P) :
    ContinuousAt (timesLiftCLM (k := k) (n := n) m) P := by
  have hQ : Continuous fun P : Plane k n ↦ 1 - P.1 := continuous_const.sub continuous_subtype_val
  have hG : Continuous (laterGram (k := k) (n := n) m) :=
    ((continuous_const.mul hQ).mul continuous_const).add continuous_const
  obtain ⟨u, hu⟩ := isUnit_laterGram hP
  have hinv : ContinuousAt (fun P : Plane k n ↦ Ring.inverse (laterGram m P)) P :=
    ContinuousAt.comp (g := Ring.inverse) (hu ▸ NormedRing.inverse_continuousAt u) hG.continuousAt
  exact (((hQ.mul continuous_const).continuousAt).mul hinv).mul continuousAt_const

variable (m) in
/-- **The turn along a map of the times**, fading to the identity. -/
def upperTurn (D : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) (P : Plane k n) (τ : I) :
    TimeSpace (k + n) →L[ℝ] TimeSpace (k + n) :=
  1 + (1 - (τ : ℝ)) • ((1 - laterPart m) * timesLiftCLM m P *
    (timeVector (k + n)).comp ((D - 1).comp (timeCoords (k + n))))

variable {D : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}

/-- A turn at a vector. -/
theorem upperTurn_apply (P : Plane k n) (τ : I) (v : TimeSpace (k + n)) :
    upperTurn m D P τ v = v + (1 - (τ : ℝ)) •
      (timesLiftCLM m P (timeVector (k + n) (D (timeCoords (k + n) v) - timeCoords (k + n) v)) -
        laterPart m (timesLiftCLM m P
          (timeVector (k + n) (D (timeCoords (k + n) v) - timeCoords (k + n) v)))) :=
  rfl

/-- Along the identity nothing turns. -/
theorem upperTurn_id (P : Plane k n) (τ : I) :
    upperTurn m (ContinuousLinearMap.id ℝ _) P τ = ContinuousLinearMap.id ℝ _ :=
  ContinuousLinearMap.ext fun v ↦ by simp [upperTurn_apply]

/-- The turns end at the identity. -/
theorem upperTurn_one (D : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) (P : Plane k n) :
    upperTurn m D P 1 = ContinuousLinearMap.id ℝ _ :=
  ContinuousLinearMap.ext fun v ↦ by simp [upperTurn_apply]

/-- The later times do not turn. -/
theorem laterPart_upperTurn (P : Plane k n) (τ : I) (v : TimeSpace (k + n)) :
    laterPart m (upperTurn m D P τ v) = laterPart m v := by
  simp [upperTurn_apply, laterPart_laterPart]

/-- The lift sees only the later times. -/
theorem timesLiftCLM_congr {v w : TimeSpace (k + n)} (h : laterPart m v = laterPart m w) :
    timesLiftCLM m P v = timesLiftCLM m P w := by
  show ((1 - P.1) * laterPart m * Ring.inverse (laterGram m P)) (laterPart m v) = _
  rw [h]
  rfl

/-- **The turns are injective.** -/
theorem injective_upperTurn (hD : IsUpperLinear m D) (P : Plane k n) (τ : I) :
    Function.Injective (upperTurn m D P τ) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  have h0 : laterPart m v = 0 := by rw [← laterPart_upperTurn (D := D) P τ, hv, map_zero]
  have hc : ∀ i, m ≤ i → v (Sum.inr i) = 0 := fun i hi ↦ by
    have := congrArg (fun e : TimeSpace (k + n) ↦ e (Sum.inr i)) h0
    simpa [hi] using this
  have hδ : timesLiftCLM m P
      (timeVector (k + n) (D (timeCoords (k + n) v) - timeCoords (k + n) v)) = 0 := by
    refine (timesLiftCLM_congr (w := 0) ?_).trans (map_zero _)
    rw [map_zero]
    ext (i | i)
    · exact i.elim0
    · simp only [laterPart_apply_inr, timeVector_apply_inr, Pi.sub_apply, timeCoords_apply]
      split_ifs with hi
      · simp [hD.eq_zero (timeCoords (k + n) v) hc i hi, hc i hi]
      · rfl
  rw [upperTurn_apply, hδ] at hv
  simpa using hv

/-- **At the start the turn goes onto the preimage of the complement.** -/
theorem upperTurn_zero_iff (hD : IsUpperLinear m D) (h : Surjects m P) (u : Fin (k + n) → ℝ) :
    P.1 (timeVector (k + n) (D u)) = 0 ↔
      ∃ w, P.1 w = 0 ∧ upperTurn m D P 0 w = timeVector (k + n) u := by
  have hlift : ∀ z : TimeSpace (k + n), ∀ i, m ≤ i →
      timesLiftCLM m P z (Sum.inr i) = z (Sum.inr i) := fun z i hi ↦ by
    have := congrArg (fun e : TimeSpace (k + n) ↦ e (Sum.inr i)) (laterPart_timesLiftCLM h z)
    simpa [hi] using this
  have hcongr : ∀ a b : Fin (k + n) → ℝ, (∀ i, m ≤ i → a i = b i) →
      ∀ i, m ≤ i → D a i = D b i := fun a b hab i hi ↦ by
    have := hD.eq_zero (a - b) (fun j hj ↦ by simp [hab j hj]) i hi
    rwa [map_sub, Pi.sub_apply, sub_eq_zero] at this
  constructor
  · intro hu
    set l := timesLiftCLM m P (timeVector (k + n) (D u - u)) with hl
    have hli : ∀ i, m ≤ i → l (Sum.inr i) = D u i - u i := fun i hi ↦ by
      simp [hl, hlift _ i hi]
    refine ⟨timeVector (k + n) (D u) - l, by rw [map_sub, hu, hl, apply_timesLiftCLM, sub_zero],
      ?_⟩
    have hw : timesLiftCLM m P (timeVector (k + n)
        (D (timeCoords (k + n) (timeVector (k + n) (D u) - l)) -
          timeCoords (k + n) (timeVector (k + n) (D u) - l))) = l := by
      refine timesLiftCLM_congr ?_
      ext (i | i)
      · exact i.elim0
      · simp only [laterPart_apply_inr, timeVector_apply_inr, Pi.sub_apply]
        split_ifs with hi
        · rw [hcongr _ u (fun j hj ↦ by simp [hli j hj]) i hi]
          simp [hli i hi]
        · rfl
    rw [upperTurn_apply, hw]
    ext (i | i)
    · exact i.elim0
    · by_cases hi : m ≤ i
      · simp [hi, hli i hi]
      · simp [hi, hD.apply_of_lt u i (not_le.1 hi)]
  · rintro ⟨w, hw, hu⟩
    set l := timesLiftCLM m P
      (timeVector (k + n) (D (timeCoords (k + n) w) - timeCoords (k + n) w)) with hl
    have key : timeVector (k + n) (D u) = w + l := by
      have hu' : u = timeCoords (k + n) (upperTurn m D P 0 w) := by
        rw [hu, timeCoords_timeVector]
      ext (i | i)
      · exact i.elim0
      · by_cases hi : m ≤ i
        · have hsame : ∀ j, m ≤ j → u j = timeCoords (k + n) w j := fun j hj ↦ by
            rw [hu']
            simp [upperTurn_apply, hj]
          simp [hcongr _ _ hsame i hi, hl, hlift _ i hi]
        · rw [timeVector_apply_inr, hD.apply_of_lt u i (not_le.1 hi), hu']
          simp [upperTurn_apply, hi, hl]
    rw [key, map_add, hw, hl, apply_timesLiftCLM, add_zero]

/-- **The turns are continuous** at every plane that surjects. -/
theorem continuousAt_upperTurn (h : Surjects m P) (D : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))
    (τ : I) :
    ContinuousAt (fun q : ((Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) × Plane k n × I ↦
      upperTurn m q.1 q.2.1 q.2.2) (D, P, τ) := by
  have hD : Continuous fun q : ((Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) × Plane k n × I ↦
      (timeVector (k + n)).comp ((q.1 - 1).comp (timeCoords (k + n))) :=
    continuous_const.clm_comp ((continuous_fst.sub continuous_const).clm_comp continuous_const)
  refine continuousAt_const.add (ContinuousAt.smul ((continuous_const.sub
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).continuousAt) ?_)
  exact (continuousAt_const.mul ((continuousAt_timesLiftCLM h).comp_of_eq
    (continuous_fst.comp continuous_snd).continuousAt rfl)).mul hD.continuousAt

end TangleGeneral.Free

end
