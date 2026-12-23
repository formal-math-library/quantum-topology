import Canon.Topology.Stratified.VariFraming.FrameChange

namespace VectInj.Framed.FrameChangeSanity

open CategoryTheory TopologicalSpace

/-- `ℝⁿ` with its standard frame, the image of `n ∈ ℤ≥0`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
noncomputable abbrev std (n : ℕ) : Framed := ⟨n, ContinuousLinearEquiv.refl ℝ _⟩

/-- `ℝ¹` with the reflection `-1` as its frame.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
noncomputable abbrev reflected : Framed := ⟨1, ContinuousLinearEquiv.neg ℝ⟩

/-- The straight morphism from the standard to the reflected frame of `ℝ¹` lies over `-1`: a
different reading of ⸤straight⸥ would give the identity here.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem endpoint_straight_std_reflected :
    (endpoint (straight (std 1) reflected le_rfl)).1 = -ContinuousLinearMap.id ℝ _ := by
  rw [endpoint_straight]
  ext v j
  simp [base, reflected, pad_self]

/-- The straight morphism from the standard to the reflected frame is not the constant path at
the identity: its end point sends `e₀` to `-e₀`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem endpoint_straight_std_reflected_single :
    (endpoint (straight (std 1) reflected le_rfl)).1 (EuclideanSpace.single 0 1) ≠
      EuclideanSpace.single 0 1 := by
  rw [endpoint_straight_std_reflected]
  intro h
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h
  norm_num at this

/-- The frame change of the standard frame of `ℝ¹` by `-1` is the reflected frame.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem reframe_std_neg : reframe (std 1) (ContinuousLinearEquiv.neg ℝ) = reflected := by
  change (⟨1, (ContinuousLinearEquiv.refl ℝ _).trans (ContinuousLinearEquiv.neg ℝ)⟩ : Framed) =
    ⟨1, ContinuousLinearEquiv.neg ℝ⟩
  congr 1

/-- A frame change by `-1` gives a new object: `reframe (std 1) (-1) ≠ std 1`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem reframe_std_neg_ne : reframe (std 1) (ContinuousLinearEquiv.neg ℝ) ≠ std 1 := by
  rw [reframe_std_neg]
  intro h
  obtain ⟨-, h₂⟩ := Framed.mk.inj h
  have := congrArg (fun e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] EuclideanSpace ℝ (Fin 1) =>
    e (EuclideanSpace.single 0 1) 0) (eq_of_heq h₂)
  norm_num at this

/-- The lift of `-1` at the standard frame of `ℝ¹` ends at `-1` and is an isomorphism.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem lift_neg_isIso :
    (endpoint (straight (std 1) (reframe (std 1) (ContinuousLinearEquiv.neg ℝ)) le_rfl)).1
        (EuclideanSpace.single 0 1) =
        (-EuclideanSpace.single (0 : Fin 1) 1 : EuclideanSpace ℝ (Fin 1)) ∧
      compFun (straight (std 1) (reframe (std 1) (ContinuousLinearEquiv.neg ℝ)) le_rfl,
        straight (reframe (std 1) (ContinuousLinearEquiv.neg ℝ)) (std 1) le_rfl) =
        idPath (std 1) := by
  refine ⟨?_, (isIso_straight_reframe _ _).1⟩
  rw [endpoint_straight_reframe]
  rfl

/-- The reflected frame is isomorphic to the image of `1 ∈ ℤ≥0`, though it is not that image.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem reflected_iso_unitTop :
    unitTop.obj ⟨1⟩ ≠ reflected ∧
      compFun (straight reflected (unitTop.obj ⟨1⟩) le_rfl,
        straight (unitTop.obj ⟨1⟩) reflected le_rfl) = idPath reflected := by
  refine ⟨fun h => ?_, compFun_straight_unitTop' reflected⟩
  change (⟨1, ContinuousLinearEquiv.refl ℝ _⟩ : Framed) = ⟨1, ContinuousLinearEquiv.neg ℝ⟩ at h
  obtain ⟨-, h₂⟩ := Framed.mk.inj h
  have := congrArg (fun e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] EuclideanSpace ℝ (Fin 1) =>
    e (EuclideanSpace.single 0 1) 0) (eq_of_heq h₂)
  norm_num at this

/-- Straight morphisms `ℝ¹ → ℝ² → ℝ³` compose to the straight morphism `ℝ¹ → ℝ³`, whose end point
keeps the first basis vector.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem endpoint_compFun_straight_one_two_three :
    (endpoint (compFun (straight (std 1) (std 2) (by norm_num),
      straight (std 2) (std 3) (by norm_num)))).1 (EuclideanSpace.single 0 5) =
      EuclideanSpace.single 0 5 := by
  rw [compFun_straight, endpoint_straight]
  ext j
  fin_cases j <;> simp [base, pad_apply]

/-- There is no morphism from `ℝ²` to `ℝ¹` in the model: straight morphisms need `a.dim ≤ b.dim`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem isEmpty_homSpace_two_one : IsEmpty (HomSpace (std 2) (std 1)) :=
  ⟨fun γ => absurd (dim_le_of_injective (base_injective γ)) (by norm_num)⟩

section Contraction

open scoped NNReal unitInterval

/-- The time `1/2` of the unit interval.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
noncomputable abbrev half : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Cutting a path of length `4` at time `1/2` gives length `2`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem truncLength_half_four : truncLength half 4 = 2 := by
  apply Subtype.ext
  change (1 / 2 : ℝ) * 4 = 2
  norm_num

/-- The scaling `c • id` of `ℝ¹` (`c ≠ 0`) as a linear injection.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
noncomputable def scaleInj (c : ℝ) (hc : c ≠ 0) : Inj 1 1 :=
  ⟨c • ContinuousLinearMap.id ℝ _, fun _ _ h => smul_right_injective _ hc h⟩

/-- A Moore path of length `1` from the identity of `ℝ¹`: `t ↦ (1 + min t 1) • id`, ending at
`2 • id`; a morphism `std 1 → std 1` of the model over `2 • id`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
noncomputable def growPath : HomSpace (std 1) (std 1) :=
  ⟨⟨(1, ⟨fun t => scaleInj (1 + min (t : ℝ) 1) (by positivity),
      ((continuous_const.add (continuous_subtype_val.min continuous_const)).smul
        continuous_const).subtype_mk _⟩),
    fun t ht => by
      have ht' : (1 : ℝ) ≤ t := ht
      apply Subtype.ext
      change (1 + min (t : ℝ) 1) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) =
        (1 + min ((1 : ℝ≥0) : ℝ) 1) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
      rw [min_eq_right ht', NNReal.coe_one, min_self]⟩, by
    change ((1 + min ((0 : ℝ≥0) : ℝ) 1) • ContinuousLinearMap.id ℝ _) = base (std 1) (std 1)
    rw [base_self]
    norm_num⟩

/-- Cut at time `1/2`, the path `growPath` ends at `(3/2) • id`: cutting shortens the path, it does
not rescale it to end at `2 • id`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem endpoint_truncate_half_growPath :
    (endpoint (truncate half growPath)).1
      (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 (3 / 2) := by
  have h : (endpoint (truncate half growPath)).1 =
      (1 + min ((1 / 2 : ℝ) * 1) 1) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    change (growPath.1.1.2 (min (truncLength half growPath.1.1.1)
      (truncLength half growPath.1.1.1))).1 = _
    rw [min_self]
    rfl
  rw [h]
  ext j
  fin_cases j
  norm_num

/-- The contraction joins `growPath` to the identity of `std 1`: the hom-space is contractible,
hence path-connected, though `growPath` is not the identity (it has length `1`).
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem joined_growPath_idPath :
    Joined growPath (idPath (std 1)) ∧ growPath ≠ idPath (std 1) := by
  refine ⟨?_, fun h => ?_⟩
  · have := contractibleSpace_homSpace (a := std 1) (b := std 1) le_rfl
    exact PathConnectedSpace.joined _ _
  · have := congrArg (fun γ : HomSpace (std 1) (std 1) => (γ.1.1.1 : ℝ)) h
    norm_num [growPath, idPath, MoorePath.const] at this

/-- The contraction at time `1/2` is the cut path, here ending at `(3/2) • id`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem contraction_half_growPath :
    (endpoint ((contraction (a := std 1) (b := std 1) le_rfl)
      (half, growPath))).1 (EuclideanSpace.single 0 1) =
      EuclideanSpace.single 0 (3 / 2) :=
  endpoint_truncate_half_growPath

/-- Nothing over the reflection at `std 1`: no morphism `std 1 → std 1` of the model ends at `-1`
(a path of injections of `ℝ¹` from `1` to `-1` would pass through `0`). So the reflection lifts only
as a morphism to another object (`lift_neg_isIso`): a model with the objects `(n, id)` alone would
not lift isomorphisms.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem endpoint_ne_neg (γ : HomSpace (std 1) (std 1)) :
    (endpoint γ).1 ≠ -ContinuousLinearMap.id ℝ _ := by
  intro hγ
  let φ : ℝ≥0 → ℝ := fun t =>
    EuclideanSpace.proj (0 : Fin 1) ((γ.1.1.2 t).1 (EuclideanSpace.single 0 1))
  have hφ : Continuous φ := (EuclideanSpace.proj (0 : Fin 1)).continuous.comp
    ((continuous_subtype_val.comp γ.1.1.2.continuous).clm_apply continuous_const)
  have h0 : φ 0 = 1 := by
    change EuclideanSpace.proj (0 : Fin 1) ((γ.1.1.2 0).1 (EuclideanSpace.single 0 1)) = 1
    rw [γ.2, base_self]
    simp
  have hL : φ γ.1.1.1 = -1 := by
    change EuclideanSpace.proj (0 : Fin 1) ((endpoint γ).1 (EuclideanSpace.single 0 1)) = -1
    rw [hγ]
    simp
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc' (zero_le : (0 : ℝ≥0) ≤ γ.1.1.1)
    hφ.continuousOn (show (0 : ℝ) ∈ Set.Icc (φ γ.1.1.1) (φ 0) by rw [h0, hL]; norm_num)
  have hz : (γ.1.1.2 t).1 (EuclideanSpace.single 0 1) = (γ.1.1.2 t).1 0 := by
    rw [map_zero]
    ext j
    fin_cases j
    exact ht
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) ((γ.1.1.2 t).2 hz)
  norm_num at this

end Contraction

section HomotopyCategory

open Opposite Simplicial

/-- Distinct points give distinct vertices of the singular complex: `vertex 2 ≠ vertex 3` in
`Sing ℝ`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem vertex_two_ne_three :
    vertex (T := TopCat.of ℝ) (2 : ℝ) ≠ vertex (T := TopCat.of ℝ) (3 : ℝ) := by
  intro h
  have h' := congrArg (fun w => TopCat.toSSetObjEquiv (TopCat.of ℝ) (op ⦋0⦌) w) h
  simp only [vertex, Equiv.apply_symm_apply] at h'
  have := congrArg (fun f : C(_, ℝ) => f (stdSimplex.vertex 0)) h'
  norm_num at this

/-- In `π₀`, the classes of the straight morphisms `reflected → ℝ¹ → reframe reflected (-1)`
compose to the class of the straight morphism `reflected → reframe reflected (-1)`; the composite
of the inverse of `isoUnit reflected` and `isoUnit (reframe reflected (-1))` is that class.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem isoUnit_inv_hom :
    (isoUnit reflected).inv ≫ (isoUnit (reframe reflected (ContinuousLinearEquiv.neg ℝ))).hom =
      cls (straight reflected (reframe reflected (ContinuousLinearEquiv.neg ℝ)) le_rfl) := by
  exact (cls_comp (b := std 1) _ _).trans (congrArg cls (compFun_straight _ _))

/-- The straight morphism `reflected → reframe reflected (-1)` ends at `-1`, so its `π₀`-class lies over the reflection, not over the identity.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem endpoint_straight_reflected_reframe :
    (endpoint (straight reflected (reframe reflected (ContinuousLinearEquiv.neg ℝ)) le_rfl)).1
        (EuclideanSpace.single 0 1) =
        (-EuclideanSpace.single (0 : Fin 1) 1 : EuclideanSpace ℝ (Fin 1)) := by
  rw [endpoint_straight_reframe]
  rfl

/-- The reflected frame is isomorphic in `π₀` to the image of an object of `ℤ≥0`, though it is
not itself such an image (essential surjectivity is not surjectivity on objects).
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem reflected_mem_essImage :
    (EnrichedFunctor.transport TopCat.toSSet unitTop).homotopyCategoryMap.essImage
        (toHo reflected) ∧
      ∀ n : NatPoset, unitTop.obj n ≠ reflected := by
  refine ⟨essSurj_homotopyCategoryMap_unit.mem_essImage _, fun n h => ?_⟩
  obtain ⟨k⟩ := n
  change (⟨k, ContinuousLinearEquiv.refl ℝ _⟩ : Framed) = ⟨1, ContinuousLinearEquiv.neg ℝ⟩ at h
  obtain ⟨rfl, h₂⟩ := Framed.mk.inj h
  have := congrArg (fun e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] EuclideanSpace ℝ (Fin 1) =>
    e (EuclideanSpace.single 0 1) 0) (eq_of_heq h₂)
  norm_num at this

end HomotopyCategory

end VectInj.Framed.FrameChangeSanity
