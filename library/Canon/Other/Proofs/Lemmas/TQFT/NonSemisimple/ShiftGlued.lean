import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Existence
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.ShiftAlong

/-!
# Shifts along functions through collar gluings

Where the class of a collar gluing is shifted along a function and those of the halves along its
restrictions, the shifted halves glue to the shifted whole.

## Main results

* `Canon.DecoratedCobordism.IsCollarGluing.exists_isGluing_shiftAlong`;
* `Canon.DecoratedCobordism.exists_shiftAlong_eq_degreeShift`,
  `Canon.DecoratedCobordism.exists_shiftAlong_eq_self`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo] {S T U : DecoratedSurface r} {M : DecoratedCobordism S T}
  {N : DecoratedCobordism T U} {X : DecoratedCobordism S U}
  {φ : (M.bordism.comp N.bordism).carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ X.Carrier}

private lemma eq_of_omega_eq {a b} {h₁ h₂ h₃ h₄ h₁' h₂' h₃' h₄'} (e : a = b) :
    ({ M with omega := a, omega_inFace := h₁, omega_outFace := h₂, omega_meridian := h₃,
              admissible := h₄ } : DecoratedCobordism S T) =
      { M with omega := b, omega_inFace := h₁', omega_outFace := h₂', omega_meridian := h₃',
               admissible := h₄' } := by
  subst e
  rfl

/-- Where a degree shift has the class of the shift along a function that is one on the boundary,
it is that shift. -/
theorem exists_shiftAlong_eq_degreeShift {F : C(M.Carrier, {z : ℂ // z ≠ 0})}
    {χ : ℂ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hin : ∀ x, (F (M.bordism.inFace x) : ℂ) = 1) (hout : ∀ y, (F (M.bordism.outFace y) : ℂ) = 1)
    {ϕ : Fin T.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h : (M.degreeShift ϕ).omega = M.omega + M.windingClass F χ) :
    ∃ hadm, M.shiftAlong F χ hin hout hadm = M.degreeShift ϕ :=
  ⟨fun x hx ↦ h ▸ (M.degreeShift ϕ).admissible x hx, eq_of_omega_eq (M := M) h.symm⟩

/-- A shift along a function that is one everywhere is no shift. -/
theorem exists_shiftAlong_eq_self {F : C(M.Carrier, {z : ℂ // z ≠ 0})}
    (χ : ℂ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (h : ∀ p, (F p : ℂ) = 1) :
    ∃ hin hout hadm, M.shiftAlong F χ hin hout hadm = M := by
  have hw : M.windingClass F χ = 0 := (RelativeCohomologyOne.map_id _).symm.trans
    (CircleWinding.map_mk_logCocycle_eq_zero _ χ _ (ContinuousMap.id M.Complement) (mapsTo_id _) 0
      (fun p ↦ (h p.1).trans Complex.exp_zero.symm) fun _ _ ↦ rfl)
  have e : M.omega + M.windingClass F χ = M.omega := by
    rw [hw]
    exact add_zero M.omega
  exact ⟨fun x ↦ h _, fun y ↦ h _, fun x hx ↦ e.symm ▸ M.admissible x hx,
    eq_of_omega_eq (M := M) (b := M.omega) e⟩

/-- A finite set of points is totally disconnected in the complement of the graph. -/
private lemma isTotallyDisconnected_preimage_of_finite {S' T' : DecoratedSurface r}
    {K : DecoratedCobordism S' T'} {A : Set K.Carrier} (hA : A.Finite) :
    IsTotallyDisconnected (Subtype.val ⁻¹' A : Set K.Complement) :=
  have : Finite ↥(Subtype.val ⁻¹' A : Set K.Complement) :=
    (hA.preimage Subtype.val_injective.injOn).to_subtype
  totallyDisconnectedSpace_subtype_iff.1 inferInstance

/-- A class pulled back has on a closed curve the value on its image. -/
private lemma value_comp {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {G : Type}
    [AddCommGroup G] {s : Set A} {t : Set B} (f : C(A, B)) (h : MapsTo f s t)
    (c : RelativeCohomologyOne B G t) (γ : C(Circle, A)) :
    RelativeCohomologyOne.toHomologyHom (RelativeCohomologyOne.map f h c) (loopHomologyClass γ) =
      RelativeCohomologyOne.toHomologyHom c (loopHomologyClass (f.comp γ)) := by
  rw [RelativeCohomologyOne.toHomologyHom_map, singularHomologyMap_loopHomologyClass]

/-- A collar gluing with a class that has on the halves the values of two shifted halves is
admissible with that class. -/
private lemma admissible_of_halves (g : IsCollarGluing M N X φ)
    {G₁ : C(M.Carrier, {z : ℂ // z ≠ 0})} {G₂ : C(N.Carrier, {z : ℂ // z ≠ 0})}
    {χ : ℂ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {hi₁ ho₁ ha₁ hi₂ ho₂ ha₂}
    {ω' : RelativeCohomologyOne X.Complement (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (Subtype.val ⁻¹' X.basePoints)}
    {f₁ : C(M.Complement, X.Complement)} {f₂ : C(N.Complement, X.Complement)}
    (p₁ : ∀ p, (f₁ p : X.Carrier) = (φ ∘ (M.bordism.gluing N.bordism).inl) p.1)
    (p₂ : ∀ q, (f₂ q : X.Carrier) = (φ ∘ (M.bordism.gluing N.bordism).inr) q.1)
    (hv₁ : ∀ γ : C(Circle, (M.shiftAlong G₁ χ hi₁ ho₁ ha₁).Complement),
      RelativeCohomologyOne.toHomologyHom ω' (loopHomologyClass (f₁.comp γ)) =
        RelativeCohomologyOne.toHomologyHom (M.shiftAlong G₁ χ hi₁ ho₁ ha₁).omega
          (loopHomologyClass γ))
    (hv₂ : ∀ γ : C(Circle, (N.shiftAlong G₂ χ hi₂ ho₂ ha₂).Complement),
      RelativeCohomologyOne.toHomologyHom ω' (loopHomologyClass (f₂.comp γ)) =
        RelativeCohomologyOne.toHomologyHom (N.shiftAlong G₂ χ hi₂ ho₂ ha₂).omega
          (loopHomologyClass γ))
    (x : X.Carrier) (hx : Disjoint (connectedComponent x) X.bordism.inBoundary) :
    (∃ e, CategoryTheory.Projective (X.graph.strandColour e) ∧
        X.graph.curve e 0 ∈ connectedComponent x) ∨
      ∃ γ : C(Circle, X.Complement), (γ 1).1 ∈ connectedComponent x ∧
        ∀ m : ℤ, RelativeCohomologyOne.toHomologyHom ω' (loopHomologyClass γ) ≠
          QuotientAddGroup.mk (m : ℂ) := by
  set j := φ ∘ (M.bordism.gluing N.bordism).inl
  set k := φ ∘ (M.bordism.gluing N.bordism).inr
  have hjc : Continuous j := (IsCollarGluing.contMDiff_left φ).continuous
  have hkc : Continuous k := (IsCollarGluing.contMDiff_right φ).continuous
  by_cases h : ∃ p, j p ∈ connectedComponent x
  · obtain ⟨p, hp⟩ := h
    refine (M.shiftAlong G₁ χ hi₁ ho₁ ha₁).admissible_of_half hjc p₁
      (subset_union_left.trans g.strands.superset) hv₁ hp
      (disjoint_left.2 fun q hq ⟨a, ha⟩ ↦ disjoint_left.1 hx
        (connectedComponent_eq hp ▸ hjc.image_connectedComponent_subset p ⟨q, hq, rfl⟩)
        ⟨a, ?_⟩)
    exact (g.inCollar (a, 0)).trans (congrArg j ha)
  · obtain ⟨q, hq⟩ : ∃ q, k q = x :=
      ((IsCollarGluing.range_union φ).ge (mem_univ x)).resolve_left
        fun ⟨p, hp⟩ ↦ h ⟨p, hp.symm ▸ mem_connectedComponent⟩
    refine (N.shiftAlong G₂ χ hi₂ ho₂ ha₂).admissible_of_half (p := q) hkc p₂
      (subset_union_right.trans g.strands.superset)
      hv₂ (hq.symm ▸ mem_connectedComponent)
      (disjoint_left.2 fun q' hq' ⟨y, hy⟩ ↦ h ⟨M.bordism.outFace y, ?_⟩)
    rw [show j (M.bordism.outFace y) = k (N.bordism.inFace y) from
      congrArg φ ((M.bordism.gluing N.bordism).inl_collar_zero y), ← hq]
    exact hkc.image_connectedComponent_subset q ⟨q', hq', congrArg k hy.symm⟩

/-- The class of a collar gluing changed by the logarithm of a function restricts to the classes
of the halves shifted along it. -/
private lemma exists_shiftedClass (g : IsCollarGluing M N X φ)
    {χ : ℂ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} (F : C(X.Carrier, {z : ℂ // z ≠ 0})) :
    ∃ (c : RelativeCohomologyOne X.Complement (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (Subtype.val ⁻¹' (X.basePoints ∪ (φ ∘ (M.bordism.gluing N.bordism).inl) ''
          (M.bordism.outFace '' range T.basePoint))))
      (f₁ : C(M.Complement, X.Complement)) (h₁ : _) (f₂ : C(N.Complement, X.Complement)) (h₂ : _),
      (∀ p, (f₁ p : X.Carrier) = (φ ∘ (M.bordism.gluing N.bordism).inl) p.1) ∧
      (∀ q, (f₂ q : X.Carrier) = (φ ∘ (M.bordism.gluing N.bordism).inr) q.1) ∧
      RelativeCohomologyOne.map (s := Subtype.val ⁻¹' M.basePoints) f₁ h₁ c =
        M.omega + M.windingClass (F.comp ⟨φ ∘ (M.bordism.gluing N.bordism).inl,
          (IsCollarGluing.contMDiff_left φ).continuous⟩) χ ∧
      RelativeCohomologyOne.map (s := Subtype.val ⁻¹' N.basePoints) f₂ h₂ c =
        N.omega + N.windingClass (F.comp ⟨φ ∘ (M.bordism.gluing N.bordism).inr,
          (IsCollarGluing.contMDiff_right φ).continuous⟩) χ ∧
      RelativeCohomologyOne.map (ContinuousMap.id _)
        (fun _ h ↦ Or.inl h : MapsTo (ContinuousMap.id X.Complement)
          (Subtype.val ⁻¹' X.basePoints) _) c = X.omega + X.windingClass F χ := by
  set j := φ ∘ (M.bordism.gluing N.bordism).inl
  set k := φ ∘ (M.bordism.gluing N.bordism).inr
  set Fj := F.comp ⟨j, (IsCollarGluing.contMDiff_left φ).continuous⟩
  set Fk := F.comp ⟨k, (IsCollarGluing.contMDiff_right φ).continuous⟩
  have hs : IsTotallyDisconnected (Subtype.val ⁻¹'
      (X.basePoints ∪ j '' (M.bordism.outFace '' range T.basePoint)) : Set X.Complement) :=
    isTotallyDisconnected_preimage_of_finite
      (X.finite_basePoints.union (((finite_range _).image _).image _))
  have hsX : IsTotallyDisconnected (Subtype.val ⁻¹' X.basePoints : Set X.Complement) :=
    isTotallyDisconnected_preimage_of_finite X.finite_basePoints
  obtain ⟨c, ⟨f₁, h₁, p₁, c₁⟩, ⟨f₂, h₂, p₂, c₂⟩, c₃⟩ := g.exists_class
  set D := RelativeCohomologyOne.mk
    (CircleWinding.logCocycle (F.comp ⟨Subtype.val, continuous_subtype_val⟩) χ hs)
  have hD₁ : RelativeCohomologyOne.map f₁ h₁ D = M.windingClass Fj χ := by
    refine (CircleWinding.map_mk_logCocycle' _ _ hs f₁ h₁
      (isTotallyDisconnected_preimage_of_finite M.finite_basePoints)).trans
      (congrArg RelativeCohomologyOne.mk (Subtype.ext ?_))
    show (fun τ ↦ χ (logIncrement _ τ 0 1)) = fun τ ↦ χ (logIncrement _ τ 0 1)
    rw [show (F.comp ⟨Subtype.val, continuous_subtype_val⟩).comp f₁ =
      Fj.comp ⟨Subtype.val, continuous_subtype_val⟩ from
      ContinuousMap.ext fun p ↦ congrArg F (p₁ p)]
  have hD₂ : RelativeCohomologyOne.map f₂ h₂ D = N.windingClass Fk χ := by
    refine (CircleWinding.map_mk_logCocycle' _ _ hs f₂ h₂
      (isTotallyDisconnected_preimage_of_finite N.finite_basePoints)).trans
      (congrArg RelativeCohomologyOne.mk (Subtype.ext ?_))
    show (fun τ ↦ χ (logIncrement _ τ 0 1)) = fun τ ↦ χ (logIncrement _ τ 0 1)
    rw [show (F.comp ⟨Subtype.val, continuous_subtype_val⟩).comp f₂ =
      Fk.comp ⟨Subtype.val, continuous_subtype_val⟩ from
      ContinuousMap.ext fun p ↦ congrArg F (p₂ p)]
  have hD₀ : RelativeCohomologyOne.map (ContinuousMap.id _)
      (fun _ h ↦ Or.inl h : MapsTo (ContinuousMap.id X.Complement)
        (Subtype.val ⁻¹' X.basePoints) _) D = X.windingClass F χ :=
    (CircleWinding.map_mk_logCocycle' _ _ hs _ _ hsX).trans rfl
  have hω₁ : RelativeCohomologyOne.map f₁ h₁ (c + D) = M.omega + M.windingClass Fj χ :=
    (map_add _ _ _).trans (congrArg₂ (· + ·) c₁ hD₁)
  have hω₂ : RelativeCohomologyOne.map f₂ h₂ (c + D) = N.omega + N.windingClass Fk χ :=
    (map_add _ _ _).trans (congrArg₂ (· + ·) c₂ hD₂)
  have hω : RelativeCohomologyOne.map (ContinuousMap.id _)
      (fun _ h ↦ Or.inl h : MapsTo (ContinuousMap.id X.Complement)
        (Subtype.val ⁻¹' X.basePoints) _) (c + D) = X.omega + X.windingClass F χ :=
    (map_add _ _ _).trans (congrArg₂ (· + ·) c₃ hD₀)
  exact ⟨c + D, f₁, h₁, f₂, h₂, p₁, p₂, hω₁, hω₂, hω⟩

/-- A collar gluing stays a gluing with other classes that one class restricts to. -/
private lemma isGluing_of_classes (g : IsCollarGluing M N X φ) {θ₁ θ₂ θ}
    {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a b c' d}
    (c : RelativeCohomologyOne X.Complement (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (Subtype.val ⁻¹' (X.basePoints ∪ (φ ∘ (M.bordism.gluing N.bordism).inl) ''
        (M.bordism.outFace '' range T.basePoint))))
    (f₁ : C(M.Complement, X.Complement)) (h₁) (f₂ : C(N.Complement, X.Complement)) (h₂)
    (p₁ : ∀ p, (f₁ p : X.Carrier) = (φ ∘ (M.bordism.gluing N.bordism).inl) p.1)
    (p₂ : ∀ q, (f₂ q : X.Carrier) = (φ ∘ (M.bordism.gluing N.bordism).inr) q.1)
    (hω₁ : RelativeCohomologyOne.map (s := Subtype.val ⁻¹' M.basePoints) f₁ h₁ c = θ₁)
    (hω₂ : RelativeCohomologyOne.map (s := Subtype.val ⁻¹' N.basePoints) f₂ h₂ c = θ₂)
    (hω : RelativeCohomologyOne.map (ContinuousMap.id _)
      (fun _ h ↦ Or.inl h : MapsTo (ContinuousMap.id X.Complement)
        (Subtype.val ⁻¹' X.basePoints) _) c = θ) :
    IsGluing
      ({ M with omega := θ₁, omega_inFace := a₁, omega_outFace := b₁, omega_meridian := c₁,
                admissible := d₁ } : DecoratedCobordism S T)
      ({ N with omega := θ₂, omega_inFace := a₂, omega_outFace := b₂, omega_meridian := c₂,
                admissible := d₂ } : DecoratedCobordism T U)
      ({ X with omega := θ, omega_inFace := a, omega_outFace := b, omega_meridian := c',
                admissible := d } : DecoratedCobordism S U) := by
  refine ⟨g.weight, φ ∘ (M.bordism.gluing N.bordism).inl, φ ∘ (M.bordism.gluing N.bordism).inr,
    ⟨IsCollarGluing.contMDiff_left φ, φ.injective.comp (M.bordism.gluing N.bordism).inl_injective,
      fun x ↦ (PreservesOrientation.bijective (g.isOrientationPreserving_left x)).1,
      g.isOrientationPreserving_left⟩,
    ⟨IsCollarGluing.contMDiff_right φ,
      φ.injective.comp (M.bordism.gluing N.bordism).inr_injective,
      fun x ↦ (PreservesOrientation.bijective (g.isOrientationPreserving_right x)).1,
      g.isOrientationPreserving_right⟩,
    IsCollarGluing.range_union φ, IsCollarGluing.range_inter φ,
    fun y ↦ congrArg φ ((M.bordism.gluing N.bordism).inl_collar_zero y),
    fun x ↦ (g.inCollar (x, 0)).symm, fun z ↦ (g.outCollar (z, 0)).symm, g.image, g.coupons,
    g.strands, ?_⟩
  exact ⟨c, ⟨f₁, h₁, p₁, hω₁⟩, ⟨f₂, h₂, p₂, hω₂⟩, hω⟩

/-- The shifts of the halves along the restrictions of a function glue to the shift of the whole
along it. -/
theorem IsCollarGluing.exists_isGluing_shiftAlong (g : IsCollarGluing M N X φ)
    (F : C(X.Carrier, {z : ℂ // z ≠ 0})) (χ : ℂ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hi₁ ho₁ ha₁ hi₂ ho₂ ha₂) :
    ∃ hin hout hadm, IsGluing
      (M.shiftAlong (F.comp ⟨φ ∘ (M.bordism.gluing N.bordism).inl,
        (IsCollarGluing.contMDiff_left φ).continuous⟩) χ hi₁ ho₁ ha₁)
      (N.shiftAlong (F.comp ⟨φ ∘ (M.bordism.gluing N.bordism).inr,
        (IsCollarGluing.contMDiff_right φ).continuous⟩) χ hi₂ ho₂ ha₂)
      (X.shiftAlong F χ hin hout hadm) := by
  set j := φ ∘ (M.bordism.gluing N.bordism).inl
  set k := φ ∘ (M.bordism.gluing N.bordism).inr
  set Fj := F.comp ⟨j, (IsCollarGluing.contMDiff_left φ).continuous⟩
  set Fk := F.comp ⟨k, (IsCollarGluing.contMDiff_right φ).continuous⟩
  set M' := M.shiftAlong Fj χ hi₁ ho₁ ha₁
  set N' := N.shiftAlong Fk χ hi₂ ho₂ ha₂
  obtain ⟨c, f₁, h₁, f₂, h₂, p₁, p₂, hω₁, hω₂, hω⟩ :=
    exists_shiftedClass (χ := χ) g F
  have hv : ∀ γ : C(Circle, X.Complement),
      RelativeCohomologyOne.toHomologyHom (X.omega + X.windingClass F χ) (loopHomologyClass γ) =
        RelativeCohomologyOne.toHomologyHom c (loopHomologyClass γ) := fun γ ↦ by
    rw [← hω]
    exact value_comp (ContinuousMap.id _) _ c γ
  have hin : ∀ y, (F (X.bordism.inFace y) : ℂ) = 1 := fun y ↦ by
    rw [show X.bordism.inFace y = j (M.bordism.inFace y) from g.inCollar (y, 0)]
    exact hi₁ y
  have hout : ∀ y, (F (X.bordism.outFace y) : ℂ) = 1 := fun y ↦ by
    rw [show X.bordism.outFace y = k (N.bordism.outFace y) from g.outCollar (y, 0)]
    exact ho₂ y
  refine ⟨hin, hout, fun x hx ↦ ?_, ?_⟩
  rotate_left
  exact isGluing_of_classes g c f₁ h₁ f₂ h₂ p₁ p₂ hω₁ hω₂ hω
  have hv₁ : ∀ γ : C(Circle, M'.Complement),
      RelativeCohomologyOne.toHomologyHom (X.omega + X.windingClass F χ)
          (loopHomologyClass (f₁.comp γ)) =
        RelativeCohomologyOne.toHomologyHom M'.omega (loopHomologyClass γ) := fun γ ↦
    (hv _).trans ((value_comp f₁ h₁ c γ).symm.trans
      (congrArg (fun a ↦ RelativeCohomologyOne.toHomologyHom a (loopHomologyClass γ)) hω₁))
  have hv₂ : ∀ γ : C(Circle, N'.Complement),
      RelativeCohomologyOne.toHomologyHom (X.omega + X.windingClass F χ)
          (loopHomologyClass (f₂.comp γ)) =
        RelativeCohomologyOne.toHomologyHom N'.omega (loopHomologyClass γ) := fun γ ↦
    (hv _).trans ((value_comp f₂ h₂ c γ).symm.trans
      (congrArg (fun a ↦ RelativeCohomologyOne.toHomologyHom a (loopHomologyClass γ)) hω₂))
  exact admissible_of_halves g p₁ p₂ hv₁ hv₂ x hx

end Canon.DecoratedCobordism

end
