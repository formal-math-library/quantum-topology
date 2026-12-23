import Canon.Topology.Stratified.VariFraming

/-!
# Tests for vari-framings

The line has several frames, over one object of `Vectinj`, and its reflection lifts to an
isomorphism between two of them. A frame may stretch and reverse. Points and strict vari-framings
lift along the model.
-/

namespace VectInj.Framed.Sanity

open CategoryTheory TopologicalSpace

/-- `ℝ¹` with its standard frame, the image of `1 ∈ ℤ≥0`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
noncomputable abbrev standard : Framed := ⟨1, ContinuousLinearEquiv.refl ℝ _⟩

/-- `ℝ¹` with the reflection `-1` as its frame.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
noncomputable abbrev reflected : Framed := ⟨1, ContinuousLinearEquiv.neg ℝ⟩

/-- The reflection `-1` of `ℝ¹` as a linear injection.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
noncomputable def negInj : Inj 1 1 :=
  ⟨-ContinuousLinearMap.id ℝ _, fun x y h => by simpa using h⟩

/-- `pad 1 2` sends the first basis vector of `ℝ¹` (times `3`) to that of `ℝ²`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem pad_one_two_single :
    pad 1 2 (EuclideanSpace.single 0 3) = EuclideanSpace.single 0 3 := by
  ext j
  fin_cases j <;> simp [pad_apply]

/-- `pad 2 1` truncates, so it is not injective (it is used only below the inclusions).
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem pad_two_one_not_injective : ¬ Function.Injective (pad 2 1) := by
  intro h
  have h₀ : pad 2 1 (EuclideanSpace.single 1 1) = pad 2 1 0 := by
    ext j
    fin_cases j
    simp [pad_apply]
  have := congrArg (fun v => v 1) (h h₀)
  simp at this

/-- The base point of `standard → reflected` is `-1`, not the standard inclusion.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem base_standard_reflected :
    base standard reflected = -ContinuousLinearMap.id ℝ _ := by
  ext v j
  simp [base, standard, reflected, pad_self]

/-- The base point of `reflected → standard` is `-1`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem base_reflected_standard :
    base reflected standard = -ContinuousLinearMap.id ℝ _ := by
  ext v j
  simp [base, standard, reflected, pad_self]

/-- The base point of `reflected → reflected` is the identity (`(-1) ∘ (-1)⁻¹`).
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem base_reflected_reflected :
    base reflected reflected = ContinuousLinearMap.id ℝ _ := by
  ext v j
  simp [base, reflected, pad_self]

/-- The lift of the reflection: the constant path at `-1`, a morphism `standard → reflected`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
noncomputable def liftNeg : HomSpace standard reflected :=
  ⟨MoorePath.const negInj, base_standard_reflected.symm⟩

/-- The inverse lift: the constant path at `-1`, a morphism `reflected → standard`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
noncomputable def liftNegInv : HomSpace reflected standard :=
  ⟨MoorePath.const negInj, base_reflected_standard.symm⟩

/-- The reflection of `ℝ¹` lifts along the endpoint functor (isomorphisms lift).
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem exists_lift_reflection :
    ∃ γ : HomSpace standard reflected, (endpoint γ).1 = -ContinuousLinearMap.id ℝ _ :=
  ⟨liftNeg, rfl⟩

/-- The lift followed by its inverse is the identity of `standard`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem compFun_liftNeg_liftNegInv : compFun (liftNeg, liftNegInv) = idPath standard := by
  refine Subtype.ext (Subtype.ext (Prod.ext (add_zero 0) (ContinuousMap.ext fun t =>
    Subtype.ext ?_)))
  rw [compFun_apply]
  split_ifs
  · change (-ContinuousLinearMap.id ℝ _).comp (base standard reflected) =
      ContinuousLinearMap.id ℝ _
    rw [base_standard_reflected]
    simp
  · change (-ContinuousLinearMap.id ℝ _).comp (-ContinuousLinearMap.id ℝ _) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    simp

/-- The inverse followed by the lift is the identity of `reflected`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem compFun_liftNegInv_liftNeg : compFun (liftNegInv, liftNeg) = idPath reflected := by
  refine Subtype.ext (Subtype.ext (Prod.ext (add_zero 0) (ContinuousMap.ext fun t =>
    Subtype.ext ?_)))
  rw [compFun_apply]
  split_ifs
  · change (-ContinuousLinearMap.id ℝ _).comp (base reflected standard) =
      ContinuousLinearMap.id ℝ _
    rw [base_reflected_standard]
    simp
  · change (-ContinuousLinearMap.id ℝ _).comp (-ContinuousLinearMap.id ℝ _) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    simp

/-- The composite of the lift and its inverse ends at the identity `(-1) ∘ (-1)`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem endpoint_compFun_liftNeg :
    (endpoint (compFun (liftNeg, liftNegInv))).1 = ContinuousLinearMap.id ℝ _ := by
  rw [endpoint_compFun]
  change (-ContinuousLinearMap.id ℝ _).comp (-ContinuousLinearMap.id ℝ _) =
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  simp

/-- Precomposition with `-1` of `-1` is the identity.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem precomp_neg_neg :
    (precomp (n := 1) (-ContinuousLinearMap.id ℝ _) negInj.2 negInj).1 =
      ContinuousLinearMap.id ℝ _ := by
  change (-ContinuousLinearMap.id ℝ _).comp (-ContinuousLinearMap.id ℝ _) =
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  simp

/-- Postcomposition with the inclusion `ℝ¹ ↪ ℝ²` of `-1` sends `e₀` to `-e₀`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem postcomp_inclusion_neg :
    (postcomp (NatPoset.inclusion (by norm_num : 1 ≤ 2)) negInj).1 (EuclideanSpace.single 0 1) =
      -EuclideanSpace.single 0 1 := by
  ext j
  fin_cases j <;> simp [postcomp, negInj]

/-- Distinct frames of `ℝ¹` are distinct objects of the model; the reflected frame is not the
image of any object of `ℤ≥0`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem unitTop_obj_ne_reflected (n : NatPoset) : unitTop.obj n ≠ reflected := by
  obtain ⟨k⟩ := n
  intro h
  change (⟨k, ContinuousLinearEquiv.refl ℝ _⟩ : Framed) = ⟨1, ContinuousLinearEquiv.neg ℝ⟩ at h
  obtain ⟨rfl, h₂⟩ := Framed.mk.inj h
  have := congrArg (fun e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] EuclideanSpace ℝ (Fin 1) =>
    e (EuclideanSpace.single 0 1) 0) (eq_of_heq h₂)
  norm_num at this

/-- The endpoint functor identifies the two distinct objects `standard` and `reflected`: the
model has more objects than `ℤ≥0`, over the same object `ℝ¹` of `Vectinj`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem endpointTop_obj_standard_reflected :
    endpointTop.obj standard = endpointTop.obj reflected ∧ standard ≠ reflected :=
  ⟨rfl, unitTop_obj_ne_reflected ⟨1⟩⟩

/-- The same at the level of the tangential structure: two distinct objects of its carrier lie
over the same object of `Vectinj`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem tangential_not_injective_on_objects :
    ∃ x y : tangential.carrier, x ≠ y ∧ tangential.toVectInj.obj x = tangential.toVectInj.obj y :=
  ⟨standard, reflected, unitTop_obj_ne_reflected ⟨1⟩, rfl⟩

/-- The endpoint functor on the composite of the lift and its inverse: the identity of `ℝ¹`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem endpointTop_map_compFun :
    (ConcreteCategory.hom (endpointTop.map standard standard)
      (compFun (liftNeg, liftNegInv))).1 = ContinuousLinearMap.id ℝ _ :=
  endpoint_compFun_liftNeg

/-- In the model of `[0]`, every object lies over `ℝ⁰`: the bound `k ≤ n` is enforced.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.24 and display (2), pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem tangentialAtMost_zero_obj (x : (tangentialAtMost 0).carrier) :
    (tangentialAtMost 0).toVectInj.obj x = ⟨0⟩ := by
  obtain ⟨a, ha⟩ := x
  change (⟨a.dim⟩ : VectInj) = ⟨0⟩
  rw [Nat.le_zero.1 ha]

/-- In the model of `[1]`, the standard and the reflected frame of `ℝ¹` are two distinct objects
over the same object of `Vectinj`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.24 and display (2), pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem tangentialAtMost_one_not_injective_on_objects :
    ∃ x y : (tangentialAtMost 1).carrier,
      x ≠ y ∧ (tangentialAtMost 1).toVectInj.obj x = (tangentialAtMost 1).toVectInj.obj y :=
  ⟨(⟨standard, le_rfl⟩ : AtMost 1), (⟨reflected, le_rfl⟩ : AtMost 1),
    fun h => unitTop_obj_ne_reflected ⟨1⟩ (congrArg Subtype.val h), rfl⟩

/-- The endpoint functor of the model of `[1]` on the composite of the lift of `-1` and its
inverse: the identity of `ℝ¹`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.24 and display (2), pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem endpointAtMostTop_map_compFun :
    (ConcreteCategory.hom ((endpointAtMostTop 1).map (⟨standard, le_rfl⟩ : AtMost 1)
      (⟨standard, le_rfl⟩ : AtMost 1)) (compFun (liftNeg, liftNegInv))).1 =
      ContinuousLinearMap.id ℝ _ :=
  endpoint_compFun_liftNeg

/-- A frame is any linear automorphism, not only an isometry: with the frame `2` on `ℝ¹` the base
point of a hom-space doubles the length of every vector. -/
theorem exists_base_dilation :
    ∃ a b : Framed, 0 < a.dim ∧ ∀ v, ‖base a b v‖ = 2 * ‖v‖ := by
  refine ⟨⟨1, .refl ℝ _⟩, ⟨1, ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)⟩,
    one_pos, fun v => ?_⟩
  have h : base ⟨1, .refl ℝ _⟩
      ⟨1, ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)⟩ v = (2 : ℝ) • v := by
    simp only [base, pad_self]
    rfl
  rw [h, norm_smul, Real.norm_two]

/-- The frame is part of an object: the space `ℝ¹` carries different objects. -/
theorem exists_ne_of_dim_eq : ∃ a b : Framed, a.dim = b.dim ∧ a ≠ b := by
  refine ⟨⟨1, .refl ℝ _⟩, ⟨1, ContinuousLinearEquiv.neg ℝ⟩, rfl, fun h => ?_⟩
  have h1 := congrArg (fun e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] EuclideanSpace ℝ (Fin 1) =>
    e (EuclideanSpace.single 0 1) 0) (eq_of_heq (Framed.mk.inj h).2)
  norm_num at h1

/-- A frame may reverse the orientation: a base point between two objects over `ℝ¹` sends a vector
with a positive coordinate to one with a negative coordinate. -/
theorem exists_base_reflection :
    ∃ (a b : Framed) (v : EuclideanSpace ℝ (Fin a.dim)), a.dim = 1 ∧ b.dim = 1 ∧ (∀ i, 0 < v i) ∧
      ∀ i, base a b v i < 0 := by
  refine ⟨⟨1, .refl ℝ _⟩, ⟨1, ContinuousLinearEquiv.neg ℝ⟩, EuclideanSpace.single 0 1, rfl, rfl,
    fun i => ?_, fun i => ?_⟩
  · fin_cases i
    simp
  · fin_cases i
    simp [base, pad_self]

section Lift

open MonoidalCategory

/-- Composing with an identity on the left of an enriched composite.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem eId_tensorHom_eComp {D : Type} [EnrichedCategory SSet.{0} D] {U : SSet.{0}} {P Q : D}
    (m : U ⟶ (P ⟶[SSet.{0}] Q)) :
    (eId SSet.{0} P ⊗ₘ m) ≫ eComp SSet.{0} P P Q = (λ_ U).hom ≫ m := by
  rw [MonoidalCategory.tensorHom_def', Category.assoc,
    ((Iso.inv_comp_eq _).1 (e_id_comp (V := SSet.{0}) P Q)).trans (Category.comp_id _)]
  exact leftUnitor_naturality m

/-- Composing with an identity on the right of an enriched composite.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem tensorHom_eId_eComp {D : Type} [EnrichedCategory SSet.{0} D] {U : SSet.{0}} {P Q : D}
    (m : U ⟶ (P ⟶[SSet.{0}] Q)) :
    (m ⊗ₘ eId SSet.{0} Q) ≫ eComp SSet.{0} P Q Q = (ρ_ U).hom ≫ m := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc,
    ((Iso.inv_comp_eq _).1 (e_comp_id (V := SSet.{0}) P Q)).trans (Category.comp_id _)]
  exact rightUnitor_naturality m

/-- The left side of the naturality square of an identity graded transformation.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem unitBraiding_tensorHom_eId_eComp {D : Type} [EnrichedCategory SSet.{0} D]
    {U : SSet.{0}} {P Q : D} (m : U ⟶ (P ⟶[SSet.{0}] Q)) :
    ((𝟙_ (Center SSet.{0})).2.β U).hom ≫ (m ⊗ₘ eId SSet.{0} Q) ≫ eComp SSet.{0} P Q Q =
      (λ_ U).hom ≫ m := by
  change ((λ_ U).hom ≫ (ρ_ U).inv) ≫ (m ⊗ₘ eId SSet.{0} Q) ≫ eComp SSet.{0} P Q Q = _
  rw [Category.assoc, tensorHom_eId_eComp, Iso.inv_hom_id_assoc]

/-- The identity composed with itself is the identity.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem leftUnitor_inv_eId_tensorHom_eId_eComp {D : Type} [EnrichedCategory SSet.{0} D]
    (P : D) :
    (λ_ _).inv ≫ (eId SSet.{0} P ⊗ₘ eId SSet.{0} P) ≫ eComp SSet.{0} P P P = eId SSet.{0} P := by
  rw [eId_tensorHom_eComp, Iso.inv_hom_id_assoc]

/-- The point with tangent space `ℝⁿ` lifts along the model: the object `(n, 1)`, with the
identity of `ℝⁿ` as the identification.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem nonempty_lift_framed (n : ℕ) :
    Nonempty (TangentialStructure.Lift tangential (TangentialStructure.framed n).toVectInj) := by
  let F : EnrichedFunctor SSet.{0} (TangentialStructure.framed n).carrier tangential.carrier :=
    { obj _ := (⟨n, .refl ℝ _⟩ : Framed)
      map _ _ := eId SSet.{0} (C := Simplicial) (⟨n, .refl ℝ _⟩ : Framed)
      map_id _ := Category.id_comp _
      map_comp _ _ _ := (eId_tensorHom_eComp (D := Simplicial) (P := (⟨n, .refl ℝ _⟩ : Framed))
        (Q := (⟨n, .refl ℝ _⟩ : Framed))
        (eId SSet.{0} (C := Simplicial) (⟨n, .refl ℝ _⟩ : Framed))).symm }
  have h : (EnrichedFunctor.comp SSet.{0} F tangential.toVectInj).map () () =
      (TangentialStructure.framed n).toVectInj.map () () :=
    tangential.toVectInj.map_id (⟨n, .refl ℝ _⟩ : Framed)
  exact ⟨TangentialStructure.Lift.ofStrict (τ := tangential) F
      { app X := eId SSet.{0} ((TangentialStructure.framed n).toVectInj.obj X)
        naturality X Y := (unitBraiding_tensorHom_eId_eComp _).trans
          ((congrArg ((λ_ _).hom ≫ ·) h).trans (eId_tensorHom_eComp _).symm) }
      { app X := eId SSet.{0} ((TangentialStructure.framed n).toVectInj.obj X)
        naturality X Y := (unitBraiding_tensorHom_eId_eComp _).trans
          ((congrArg ((λ_ _).hom ≫ ·) h.symm).trans (eId_tensorHom_eComp _).symm) }
    (fun _ => leftUnitor_inv_eId_tensorHom_eId_eComp _)
    (fun _ => leftUnitor_inv_eId_tensorHom_eId_eComp _)⟩

/-- A lift along `τ` from a functor whose composite with `τ → Vectinj` is `D`, together with a
strict identification of `D` with `T`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem nonempty_lift_of_comp_eq {τ : TangentialStructure} {E : Type}
    [EnrichedCategory SSet.{0} E] {T D : EnrichedFunctor SSet.{0} E VectInj.Simplicial}
    (F : EnrichedFunctor SSet.{0} E τ.carrier)
    (h : EnrichedFunctor.comp SSet.{0} F τ.toVectInj = D)
    (hom : GradedNatTrans (𝟙_ (Center SSet.{0})) D T)
    (inv : GradedNatTrans (𝟙_ (Center SSet.{0})) T D)
    (hom_inv_id : ∀ X : E,
      (λ_ _).inv ≫ (hom.app X ⊗ₘ inv.app X) ≫ eComp SSet.{0} _ _ _ = eId SSet.{0} _)
    (inv_hom_id : ∀ X : E,
      (λ_ _).inv ≫ (inv.app X ⊗ₘ hom.app X) ≫ eComp SSet.{0} _ _ _ = eId SSet.{0} _) :
    Nonempty (TangentialStructure.Lift τ T) := by
  subst h
  exact ⟨TangentialStructure.Lift.ofStrict F hom inv hom_inv_id inv_hom_id⟩

/-- `ε` factors through the model on the nose: `ℤ≥0 → Framed → Vectinj` is `ε`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem comp_unit_endpoint :
    EnrichedFunctor.comp SSet.{0} (EnrichedFunctor.transport TopCat.toSSet unitTop)
      tangential.toVectInj = NatPoset.euclidean := by
  congr 1

/-- Every strict vari-framing gives a lift along the model: the lifted functor is
`E → ℤ≥0 → Framed`, and the identification is that of `φ`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem nonempty_lift_of_strictVariFraming {E : Type} [EnrichedCategory SSet.{0} E]
    {T : EnrichedFunctor SSet.{0} E VectInj.Simplicial} (φ : Stratified.StrictVariFraming T) :
    Nonempty (TangentialStructure.Lift tangential T) := by
  let U : EnrichedFunctor SSet.{0} NatPoset.Simplicial Simplicial :=
    EnrichedFunctor.transport TopCat.toSSet unitTop
  have hU : EnrichedFunctor.comp SSet.{0}
      (EnrichedFunctor.comp SSet.{0} (Stratified.stratumDimension T) U) tangential.toVectInj =
      Stratified.dimensionBundle T := by
    rw [Stratified.dimensionBundle, ← comp_unit_endpoint]
    unfold EnrichedFunctor.comp
    congr 1
  exact nonempty_lift_of_comp_eq _ hU φ.hom φ.inv φ.hom_inv_id φ.inv_hom_id

end Lift

end VectInj.Framed.Sanity
