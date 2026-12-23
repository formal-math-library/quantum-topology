import Canon.Topology.Knot.KhovanovRozansky.BigradedProjective

open CategoryTheory DirectSum

namespace KhovanovRozansky.BigradedProjectiveSanity

/-- `ℚ` in every bidegree: the bigraded vector space `ℚ[q^{±1}, t^{±1}]`, one monomial in each
bidegree. Every summand is one-dimensional, so no clause holds vacuously on it. -/
abbrev laurent : BigradedAllDegrees ℚ := ⟨fun _ => ModuleCat.of ℚ ℚ⟩

/-- The inclusion of `x ∈ ℚ` as the summand of bidegree `p` of `laurent`. -/
noncomputable def ι (p : ℤ × ℤ) (x : ℚ) : ⨁ q, laurent.toGradedVect q :=
  lof ℚ (ℤ × ℤ) (fun q => laurent.toGradedVect q) p x

/-- The coefficient in bidegree `q` of an element of the total space of `laurent`. -/
noncomputable def coeff (q : ℤ × ℤ) (v : ⨁ q, laurent.toGradedVect q) : ℚ :=
  component ℚ (ℤ × ℤ) (fun q => laurent.toGradedVect q) q v

/-- The coefficient of `ι p x` in its own bidegree is `x`. -/
theorem coeff_ι_self (p : ℤ × ℤ) (x : ℚ) : coeff p (ι p x) = x := by
  unfold coeff ι
  exact component.lof_self ℚ (M := fun q => laurent.toGradedVect q) p x

/-- The coefficient of `ι p x` in any other bidegree is `0`. -/
theorem coeff_ι_of_ne {p q : ℤ × ℤ} (h : p ≠ q) (x : ℚ) : coeff q (ι p x) = 0 := by
  unfold coeff ι
  rw [component.of, dif_neg h]

/-- The coefficient map is homogeneous: `coeff q (c • v) = c * coeff q v`. -/
theorem coeff_smul (q : ℤ × ℤ) (c : ℚ) (v : ⨁ q, laurent.toGradedVect q) :
    coeff q (c • v) = c * coeff q v := by
  unfold coeff
  rw [map_smul]
  rfl

/-- The coefficient of `0` is `0`. -/
theorem coeff_zero (q : ℤ × ℤ) : coeff q 0 = 0 := by
  unfold coeff
  rw [map_zero]

/-- Multiplication by the monomial of bidegree `d`: the summand of bidegree `p` goes onto the
summand of bidegree `p + d` by the identity of `ℚ`. -/
noncomputable def shiftMap (d : ℤ × ℤ) :
    (⨁ q, laurent.toGradedVect q) →ₗ[ℚ] ⨁ q, laurent.toGradedVect q :=
  toModule ℚ (ℤ × ℤ) _ fun p => lof ℚ (ℤ × ℤ) (fun q => laurent.toGradedVect q) (p + d)

/-- `shiftMap d` sends `ι p x` to `ι (p + d) x`. -/
theorem shiftMap_ι (d p : ℤ × ℤ) (x : ℚ) : shiftMap d (ι p x) = ι (p + d) x := by
  unfold shiftMap ι
  exact toModule_lof ℚ (M := fun q => laurent.toGradedVect q) p x

/-- `shiftMap d` is graded of bidegree `d`. -/
theorem shiftMap_isOfBidegree (d : ℤ × ℤ) : IsOfBidegree (shiftMap d) d :=
  fun p x => ⟨x, shiftMap_ι d p x⟩

/-- `shiftMap (0, 1)` is not graded of bidegree `0`. This guards against a misreading of the
source: there, `C(S)` moves `j` by `(1 − n)χ(S)`. -/
theorem shiftMap_not_isOfBidegree_zero : ¬ IsOfBidegree (shiftMap (0, 1)) 0 := by
  intro h
  obtain ⟨y, hy⟩ := h (0, 0) (1 : ℚ)
  have h1 := congrArg (coeff (0, 1)) hy
  change coeff (0, 1) (shiftMap (0, 1) (ι (0, 0) 1)) = coeff (0, 1) (ι ((0, 0) + 0) y) at h1
  rw [shiftMap_ι, add_zero, coeff_ι_of_ne (by decide : ((0, 0) : ℤ × ℤ) ≠ (0, 1))] at h1
  simp only [Prod.mk_add_mk, add_zero, zero_add, coeff_ι_self] at h1
  exact one_ne_zero h1

/-- `shiftMap (0, 1)` is not graded of bidegree `(1, 1)` either: for this map the first
grading counts too. -/
theorem shiftMap_not_isOfBidegree_one_one : ¬ IsOfBidegree (shiftMap (0, 1)) (1, 1) := by
  intro h
  obtain ⟨y, hy⟩ := h (0, 0) (1 : ℚ)
  have h1 := congrArg (coeff (0, 1)) hy
  change coeff (0, 1) (shiftMap (0, 1) (ι (0, 0) 1)) = coeff (0, 1) (ι ((0, 0) + (1, 1)) y) at h1
  rw [shiftMap_ι] at h1
  simp only [Prod.mk_add_mk, add_zero, zero_add, coeff_ι_self] at h1
  rw [coeff_ι_of_ne (by decide : ((1, 1) : ℤ × ℤ) ≠ (0, 1))] at h1
  exact one_ne_zero h1

/-- The restriction of `shiftMap (0, 1)` to bidegree `(2, 3)` sends `5` to `5` in bidegree
`(2, 4)`. -/
theorem restrict_shiftMap :
    restrict (shiftMap (0, 1)) (0, 1) (2, 3) (5 : ℚ) = (5 : ℚ) := by
  change coeff ((2, 3) + (0, 1)) (shiftMap (0, 1) (ι (2, 3) 5)) = 5
  rw [shiftMap_ι, coeff_ι_self]

/-- Restricted at the wrong bidegree `0`, the same map gives `0`: `restrict` reads the target
summand `p + d` and not `p`. -/
theorem restrict_shiftMap_wrong_bidegree :
    restrict (shiftMap (0, 1)) 0 (2, 3) (5 : ℚ) = (0 : ℚ) := by
  change coeff ((2, 3) + 0) (shiftMap (0, 1) (ι (2, 3) 5)) = 0
  rw [shiftMap_ι, add_zero]
  exact coeff_ι_of_ne (by decide) 5

/-- `shiftMap d` as a graded linear map `laurent → laurent`. -/
noncomputable def shiftHom (d : ℤ × ℤ) : laurent ⟶ laurent :=
  ⟨shiftMap d, d, shiftMap_isOfBidegree d⟩

/-- `shiftHom (0, 1)` is not the zero map: it sends `ι (0, 0) 1` to a vector with coefficient
`1` in bidegree `(0, 1)`. -/
theorem shiftHom_ne_zero : (shiftHom (0, 1)).toLinearMap (ι (0, 0) 1) ≠ 0 := by
  intro h
  have h1 := congrArg (coeff (0, 1)) h
  change coeff (0, 1) (shiftMap (0, 1) (ι (0, 0) 1)) = coeff (0, 1) 0 at h1
  rw [shiftMap_ι, coeff_zero] at h1
  simp only [Prod.mk_add_mk, add_zero, zero_add, coeff_ι_self] at h1
  exact one_ne_zero h1

/-- The composite `shiftHom (0, 1) ≫ shiftHom (1, 0)` sends `ι (0, 0) 1` to `ι (1, 1) 1`. -/
theorem comp_shiftHom_apply :
    (shiftHom (0, 1) ≫ shiftHom (1, 0)).toLinearMap (ι (0, 0) 1) = ι (1, 1) 1 := by
  rw [BigradedAllDegrees.comp_toLinearMap, LinearMap.comp_apply]
  change shiftMap (1, 0) (shiftMap (0, 1) (ι (0, 0) 1)) = _
  rw [shiftMap_ι, shiftMap_ι]
  simp only [Prod.mk_add_mk, add_zero, zero_add]

/-- The composite of maps of bidegrees `(0, 1)` and `(1, 0)` is of bidegree `(1, 1)`. -/
theorem comp_shiftHom_isOfBidegree :
    IsOfBidegree (shiftHom (0, 1) ≫ shiftHom (1, 0)).toLinearMap (1, 1) :=
  (shiftMap_isOfBidegree (0, 1)).comp (shiftMap_isOfBidegree (1, 0))

/-- The composite `shiftHom (0, 1) ≫ shiftHom (1, 0)` is not of bidegree `(0, 1)`: composition
adds bidegrees. -/
theorem comp_shiftHom_not_isOfBidegree :
    ¬ IsOfBidegree (shiftHom (0, 1) ≫ shiftHom (1, 0)).toLinearMap (0, 1) := by
  intro h
  obtain ⟨y, hy⟩ := h (0, 0) (1 : ℚ)
  have h1 := congrArg (coeff (1, 1)) hy
  change coeff (1, 1) ((shiftHom (0, 1) ≫ shiftHom (1, 0)).toLinearMap (ι (0, 0) 1)) =
    coeff (1, 1) (ι ((0, 0) + (0, 1)) y) at h1
  rw [comp_shiftHom_apply, coeff_ι_self] at h1
  simp only [Prod.mk_add_mk, add_zero, zero_add] at h1
  rw [coeff_ι_of_ne (by decide : ((0, 1) : ℤ × ℤ) ≠ (1, 1))] at h1
  exact one_ne_zero h1

/-- The identity of `laurent` is the identity linear map. -/
theorem id_apply (v : ⨁ q, laurent.toGradedVect q) :
    (𝟙 laurent : laurent ⟶ laurent).toLinearMap v = v :=
  rfl

/-- The zero graded map `laurent → laurent` (of bidegree `0`). -/
noncomputable def zeroHom : laurent ⟶ laurent :=
  ⟨0, 0, fun p _ => ⟨0, by rw [LinearMap.zero_apply, map_zero]⟩⟩

/-- `2 · shiftHom (0, 1)`, again of bidegree `(0, 1)`. -/
noncomputable def twiceShiftHom : laurent ⟶ laurent :=
  ⟨(2 : ℚ) • shiftMap (0, 1), (0, 1), (shiftMap_isOfBidegree (0, 1)).smul 2⟩

/-- `shiftHom (0, 1)` is related to `2 · shiftHom (0, 1)`: `λ = 2`. -/
theorem scalarRel_two : scalarRel ℚ (shiftHom (0, 1)) twiceShiftHom :=
  ⟨Units.mk0 2 two_ne_zero, rfl⟩

/-- A nonzero map is not related to the zero map: the scalar `λ` must be nonzero. Fails for the
mis-reading `λ ∈ ℚ` (then `0 = 0 · f` would put every map in the class of `0`). -/
theorem not_scalarRel_zero : ¬ scalarRel ℚ (shiftHom (0, 1)) zeroHom := by
  rintro ⟨c, h⟩
  have h1 := congrArg (fun f => coeff (0, 1) (f (ι (0, 0) 1))) h
  change coeff (0, 1) 0 = coeff (0, 1) ((c : ℚ) • shiftMap (0, 1) (ι (0, 0) 1)) at h1
  rw [shiftMap_ι, coeff_zero, coeff_smul] at h1
  simp only [Prod.mk_add_mk, add_zero, zero_add, coeff_ι_self, mul_one] at h1
  exact c.ne_zero h1.symm

/-- The identity is not related to `shiftHom (0, 1)`: these two maps, of bidegrees `0` and
`(0, 1)`, are not proportional. -/
theorem not_scalarRel_id_shift : ¬ scalarRel ℚ (𝟙 laurent) (shiftHom (0, 1)) := by
  rintro ⟨c, h⟩
  have h1 := congrArg (fun f => coeff (0, 1) (f (ι (0, 0) 1))) h
  change coeff (0, 1) (shiftMap (0, 1) (ι (0, 0) 1)) = coeff (0, 1) ((c : ℚ) • ι (0, 0) 1) at h1
  rw [shiftMap_ι, coeff_smul, coeff_ι_of_ne (by decide : ((0, 0) : ℤ × ℤ) ≠ (0, 1)),
    mul_zero] at h1
  simp only [Prod.mk_add_mk, add_zero, zero_add, coeff_ι_self] at h1
  exact one_ne_zero h1

/-- In `BigradedVectModScalars ℚ`, `shiftHom (0, 1)` and `2 · shiftHom (0, 1)` are the same
morphism. -/
theorem modScalars_map_eq :
    (Quotient.functor (scalarRel ℚ)).map (shiftHom (0, 1)) =
      (Quotient.functor (scalarRel ℚ)).map twiceShiftHom :=
  (BigradedVectModScalars.map_eq_map_iff _ _).2 scalarRel_two

/-- In `BigradedVectModScalars ℚ`, the class of `shiftHom (0, 1)` is not the class of `0`. -/
theorem modScalars_map_ne_zero :
    (Quotient.functor (scalarRel ℚ)).map (shiftHom (0, 1)) ≠
      (Quotient.functor (scalarRel ℚ)).map zeroHom :=
  fun h => not_scalarRel_zero ((BigradedVectModScalars.map_eq_map_iff _ _).1 h)

/-- In `BigradedVectModScalars ℚ`, the identity of `laurent` is not the class of
`shiftHom (0, 1)`. -/
theorem modScalars_id_ne_shift :
    (𝟙 ((Quotient.functor (scalarRel ℚ)).obj laurent) :
        ((Quotient.functor (scalarRel ℚ)).obj laurent : BigradedVectModScalars ℚ) ⟶ _) ≠
      (Quotient.functor (scalarRel ℚ)).map (shiftHom (0, 1)) := by
  intro h
  rw [← (Quotient.functor (scalarRel ℚ)).map_id] at h
  exact not_scalarRel_id_shift ((BigradedVectModScalars.map_eq_map_iff _ _).1 h)

end KhovanovRozansky.BigradedProjectiveSanity
