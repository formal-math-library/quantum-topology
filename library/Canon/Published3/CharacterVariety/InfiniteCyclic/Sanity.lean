import Canon.Published3.CharacterVariety.InfiniteCyclic
import Canon.CharacterVariety.IdealPoint
import Canon.Lemmas.AlgebraicSet.RatFuncPlaces

/-!
# Tests for `Canon.Published3.CharacterVariety.InfiniteCyclic`

The generator of the infinite cyclic group `Multiplicative ℤ` is `Multiplicative.ofAdd 1`.

* Characters: the trivial representation has coordinate `2`, and the one that sends the generator to
  a diagonal matrix with entries `u` and `u⁻¹` has coordinate `u + u⁻¹`; the character with
  coordinate `t` takes the value `t ^ 2 - 2` at the square of the generator. For the group with two
  elements the trace of the generator is not a coordinate.
* Regular functions: the values of the function given by a polynomial; the trace functions of the
  inverse and of the square of the generator.
* The curve: it contains all characters, it is the only irreducible curve in the set of characters,
  and it has exactly one ideal point, at which the trace of the generator has a pole.
-/

namespace Published3.InfiniteCyclic.Sanity

open CharacterVariety Matrix Polynomial AlgebraicSet

/-! ### Characters -/

/-- The representation that sends the generator to the matrix `A` has the coordinate `tr A`. -/
theorem traceEquiv_of_matrix (A : SpecialLinearGroup (Fin 2) ℂ) :
    traceEquiv (characterMapB (zpowersHom _ A)) = A.1 0 0 + A.1 1 1 := by
  rw [← trace_fin_two]
  exact congrArg (fun B : SpecialLinearGroup (Fin 2) ℂ => Matrix.trace B.1) (zpow_one A)

/-- The trivial representation has coordinate `2`. -/
theorem traceEquiv_trivial : traceEquiv (characterMapB 1) = 2 := by
  have h := traceEquiv_of_matrix 1
  rw [show zpowersHom (SpecialLinearGroup (Fin 2) ℂ) 1 = 1 from
    MonoidHom.ext fun n => one_zpow n.toAdd] at h
  rw [h]
  norm_num

/-- A representation that sends the generator to a diagonal matrix with entries `u` and `u⁻¹` has
coordinate `u + u⁻¹`. -/
theorem traceEquiv_diagonal (u : ℂ) (hu : u ≠ 0) :
    traceEquiv (characterMapB (zpowersHom (SpecialLinearGroup (Fin 2) ℂ)
      ⟨!![u, 0; 0, u⁻¹], by simp [hu]⟩)) = u + u⁻¹ :=
  traceEquiv_of_matrix _

/-- The character with coordinate `t` takes the value `t ^ 2 - 2` at the square of the generator. -/
theorem traceEquiv_symm_apply_two (t : ℂ) : (traceEquiv.symm t).1 (.ofAdd 2) = t ^ 2 - 2 := by
  have h : (traceEquiv.symm t).1 (.ofAdd 1) = t := traceEquiv.apply_symm_apply t
  rw [character_apply, h, Chebyshev.C_two]
  simp

/-- For the group with two elements the trace of the generator is no coordinate: its values are `2`
and `-2` only. -/
theorem traceFunction_not_bijective_of_order_two :
    ¬ Function.Bijective (traceFunction (Multiplicative.ofAdd (1 : ZMod 2))) := by
  intro h
  obtain ⟨⟨χ, ρ, rfl⟩, hχ⟩ := h.surjective 0
  have hρ : ρ (.ofAdd 1) ^ 2 = 1 := by
    rw [← map_pow, ← map_one ρ]
    exact congrArg ρ (by decide)
  have h1 : Matrix.trace (ρ (.ofAdd 1)).1 = 0 := hχ
  have h2 := trace_zpow (ρ (.ofAdd 1)) 2
  rw [h1, Chebyshev.C_two] at h2
  rw [show ρ (.ofAdd 1) ^ (2 : ℤ) = 1 from hρ] at h2
  norm_num [trace_fin_two] at h2

/-! ### Regular functions -/

/-- The regular function that a polynomial gives has as value at a character the value of the
polynomial at its coordinate. -/
theorem coordinateRingEquiv_apply (p : ℂ[X]) (χ : characterSet (Multiplicative ℤ)) :
    (coordinateRingEquiv p).1 χ = p.eval (traceEquiv χ) :=
  aeval_apply _ p χ

/-- The trace function of the square of the generator is given by the polynomial `X ^ 2 - 2`. -/
theorem coordinateRingEquiv_sq :
    (coordinateRingEquiv (X ^ 2 - 2)).1 = traceFunction (.ofAdd 2) := by
  funext χ
  rw [coordinateRingEquiv_apply, ← traceEquiv.symm_apply_apply χ]
  refine Eq.trans ?_ (traceEquiv_symm_apply_two _).symm
  simp

/-- The trace function of the inverse of the generator is given by the polynomial `X`. -/
theorem coordinateRingEquiv_inv : (coordinateRingEquiv X).1 = traceFunction (.ofAdd (-1)) := by
  funext χ
  rw [coordinateRingEquiv_apply, eval_X]
  refine Eq.trans ?_ (character_apply χ (-1)).symm
  rw [Chebyshev.C_neg_one, eval_X]
  rfl

/-! ### The curve -/

/-- Every character lies on the curve. -/
theorem mem_characterCurve (ρ : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ) :
    characterMapB ρ ∈ characterCurve.carrier :=
  trivial

/-- Every irreducible curve in the set of characters of the infinite cyclic group is the whole
set. -/
theorem carrier_eq (C : Curve (characterCoordinateRing (Multiplicative ℤ))) :
    C.carrier = characterCurve.carrier := by
  let _ := zariskiTopology (characterCoordinateRing (Multiplicative ℤ))
  have : T1Space (characterSet (Multiplicative ℤ)) := ⟨isClosed_singleton⟩
  refine ((isClosed_iff_finite_or_eq_univ _ finite_zeroLocus isClosed_singleton _).1
    C.isClosed).resolve_left fun hfin => ?_
  obtain ⟨χ, hχ⟩ := KrullDimCofinite.exists_eq_singleton_of_finite C.isIrreducible hfin
  have h := C.dim_eq_one
  rw [hχ, dim_singleton] at h
  exact zero_ne_one h

/-- The curve has exactly one ideal point. -/
theorem existsUnique_isIdealPoint :
    ∃! x : Place ℂ characterCurve.functionField, characterCurve.IsIdealPoint x := by
  have hφ : ∀ p : ℂ[X], (∀ χ ∈ characterCurve.carrier, (coordinateRingEquiv p).1 χ = 0) → p = 0 :=
    fun p h => Polynomial.funext fun t => by
      have h1 := h (traceEquiv.symm t) trivial
      rwa [coordinateRingEquiv_apply, traceEquiv.apply_symm_apply, ← eval_zero (x := t)] at h1
  have hsurj : ∀ f : characterCoordinateRing (Multiplicative ℤ), ∃ p q : ℂ[X], q ≠ 0 ∧
      ∀ χ ∈ characterCurve.carrier,
        (coordinateRingEquiv q).1 χ * f.1 χ = (coordinateRingEquiv p).1 χ := fun f => by
    obtain ⟨p, rfl⟩ := coordinateRingEquiv.surjective f
    exact ⟨p, 1, one_ne_zero, fun χ _ => by simp⟩
  refine ⟨characterCurve.placeOfRatFunc coordinateRingEquiv.toAlgHom hφ hsurj (placeInfty ℂ),
    ⟨coordinateRingEquiv X, fun h => ?_⟩, fun x ⟨f, hf⟩ => ?_⟩
  · have h1 := (characterCurve.algebraMap_mem_placeOfRatFunc_iff _ hφ hsurj _ X).1 h
    rw [RatFunc.algebraMap_X] at h1
    exact X_notMem_ring_placeInfty h1
  · obtain ⟨p, rfl⟩ := coordinateRingEquiv.surjective f
    exact Place.ext_ring
      (characterCurve.ring_eq_placeOfRatFunc_placeInfty_of_notMem _ hφ hsurj x p hf)

/-- At the ideal point the trace of the generator has a pole. -/
theorem curveTrace_notMem (x : Place ℂ characterCurve.functionField)
    (hx : characterCurve.IsIdealPoint x) : curveTrace characterCurve (.ofAdd 1) ∉ x.ring := by
  obtain ⟨f, hf⟩ := hx
  obtain ⟨p, rfl⟩ := coordinateRingEquiv.surjective f
  refine fun h => hf (characterCurve.algebraMap_mem_of_algebraMap_X_mem
    coordinateRingEquiv.toAlgHom x ?_ p)
  refine (congrArg (fun g => characterCurve.restrict g ∈ x.ring) ?_).mpr h
  exact aeval_X _

end Published3.InfiniteCyclic.Sanity
