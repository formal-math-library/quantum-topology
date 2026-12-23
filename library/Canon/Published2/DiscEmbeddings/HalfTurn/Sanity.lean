/-
Tests for the half-turn of two discs.
-/
import Canon.Published2.DiscEmbeddings.HalfTurn
import Canon.Lemmas.FactorizationHomology.MarkedLoopDirections

/-!
# Tests for the half-turn of two discs

* The first disc starts as the left half of the plane and ends as the right half.
* The segment from the centre of the first disc to that of the second turns anticlockwise through
  half a turn, and half-way the first disc lies below the second.
* The discs keep their direction at their centres.
-/

noncomputable section

namespace Published2.DiscEmbeddings.HalfTurnSanity

open CategoryTheory FactorizationHomology FactorizationHomology.Disk2Op InfinityCat.OperadicNerve

universe u

variable {m : ℕ}

/-- The map of `ℝ²` by which the embedding `h` of planes in the plane embeds the `i`-th one. -/
def place (h : Fam.copies (Surface.forget.{u} false) (Surface.continuous_comp.{u} false) m
    (Surface.plane false) ⟶ Fam.copies _ _ 1 (Surface.plane false)) (i : Fin m)
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  Sum.elim (fun _ => 0) (fun f => ModelDisk.toPlane ((Surface.forget false).map
    (show Surface.plane.{u} false ⟶ Surface.plane false from f.2) (ModelDisk.ofPlane p))) (h.1 i)

theorem place_halfTurn (t : unitInterval) (i : Fin 2) :
    place (halfTurn.{u} t) i = (braidIsotopy t).map i :=
  rfl

/-- **The first disc starts on the left and ends on the right.** -/
theorem first_disc (p : EuclideanSpace ℝ (Fin 2)) :
    place (halfTurn.{u} 0) 0 p 0 < 0 ∧ 0 < place (halfTurn.{u} 1) 0 p 0 := by
  rw [halfTurn.source, halfTurn.target]
  exact ⟨IncreasingMap.negExp_neg _, IncreasingMap.exp_pos _⟩

/-- **The centres turn anticlockwise**: at the time `t` the vector from the first centre to the
second has the direction of the angle `π t`. -/
theorem centres (t : unitInterval) :
    place (halfTurn.{u} t) 1 0 - place (halfTurn.{u} t) 0 0 =
      (2 : ℝ) • !₂[Real.cos (Real.pi * t), Real.sin (Real.pi * t)] := by
  rw [place_halfTurn, place_halfTurn, Mfld2Op.braidIsotopy_centres]

/-- **The first disc passes below the second**: half-way they are the lower and the upper half of
the plane. -/
theorem below (t : unitInterval) (ht : (t : ℝ) = 1 / 2) (p q : EuclideanSpace ℝ (Fin 2)) :
    place (halfTurn.{u} t) 0 p 1 < 0 ∧ 0 < place (halfTurn.{u} t) 1 q 1 := by
  have h : ∀ i r, place (halfTurn.{u} t) i r 1 =
      mulMap.map i (PlaneMap.rot (-(Real.pi * t)) r) 0 := fun i r => by
    change Real.sin (Real.pi * t) * (mulMap.map i (PlaneMap.rot (-(Real.pi * t)) r) 0) +
      Real.cos (Real.pi * t) * (mulMap.map i (PlaneMap.rot (-(Real.pi * t)) r) 1) = _
    rw [ht, mul_one_div, Real.sin_pi_div_two, Real.cos_pi_div_two, one_mul, zero_mul, add_zero]
  rw [h, h]
  exact ⟨IncreasingMap.negExp_neg _, IncreasingMap.exp_pos _⟩

/-- **The discs keep their direction**: at their centres the differential is the identity. -/
theorem direction (t : unitInterval) (i : Fin 2) :
    HasFDerivAt (place (halfTurn.{u} t) i) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 0 := by
  have h1 : HasFDerivAt (mulMap.map i) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 0 := by
    have hd : HasDerivAt (![IncreasingMap.negExp, IncreasingMap.exp] i) 1 0 := by
      fin_cases i
      · exact (((Real.hasDerivAt_exp (-0)).comp (0 : ℝ) (hasDerivAt_neg 0)).neg).congr_deriv (by simp)
      · exact (Real.hasDerivAt_exp 0).congr_deriv Real.exp_zero
    refine (PlaneMap.hasFDerivAt_prod (p := 0) hd (hasDerivAt_id 0)).congr_fderiv ?_
    ext v j
    fin_cases j <;> simp [PlaneMap.toEuclideanCLM_apply_zero, PlaneMap.toEuclideanCLM_apply_one]
  have hr : ∀ θ, ∃ R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      PlaneMap.rot θ = R := fun θ => ⟨_, PlaneMap.rot_eq_toEuclideanCLM θ⟩
  obtain ⟨R, hR⟩ := hr (Real.pi * t)
  obtain ⟨R', hR'⟩ := hr (-(Real.pi * t))
  rw [← map_zero R'] at h1
  refine ((R.hasFDerivAt.comp _ (h1.comp (0 : EuclideanSpace ℝ (Fin 2)) R'.hasFDerivAt)).congr_fderiv
    ?_).congr_of_eventuallyEq (.of_forall fun p => ?_)
  · ext1 v
    change R (R' v) = v
    rw [← hR, ← hR']
    simpa using PlaneMap.rot_neg_rot (-(Real.pi * t)) v
  · change PlaneMap.rot (Real.pi * t) (mulMap.map i (PlaneMap.rot (-(Real.pi * t)) p)) = _
    rw [hR, hR']
    rfl

end Published2.DiscEmbeddings.HalfTurnSanity

end
