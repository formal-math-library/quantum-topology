import Canon.Models.SatakeTheory.GroundLinear.ConstantFunctor
import Canon.Models.SatakeTheory.GroundLinear.IdempotentPart
import Canon.Models.SatakeTheory.GroundLinear.TensorFormula

/-!
# Checks of linear functors

Constant sheaves are linear, as is the part of a complex that an idempotent of `A` cuts out.  Linear
functors keep the tensor products with complexes of `k`-modules, and stay linear under natural
equivalence and under pullback of sheaves.  A functor that is linear for one structure of a
`k`-algebra need not be linear for another, and an equivalence is linear for one structure at most.
A functor that is constant at a unit object is linear for none.  On the homology at a point of the
prestack a linear functor keeps the multiplication by scalars.
-/

namespace SatakeTheory.GroundLinearSanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.DeRhamLine DeRhamLine

section Constant

variable (k : Type u) [Field k] [CharZero k] (A : Type u) [Ring A] [Algebra k A] (Y : Prestack k)

/-- For every algebra `A` and every prestack `Y` there is a linear functor that sends a complex of
`A`-modules to the pullback to `Y` of its complex of vector spaces, as a sheaf on the point. -/
theorem exists_isGroundLinear_constant :
    ∃ (V : nerve (SemifreeOperators (groundAlgebra k)) ⟶ (QCohTensor (point k) : SSet.{u + 1}))
      (E : derivedInfinityCategory (ModuleCat.{u} A) ⟶ (QCoh Y : SSet.{u + 1})),
      AreNaturallyEquivalentOver (modProj _) (V ≫ evaluation (point k) (groundPoint k))
        (constantForms (groundSemifree k)) ∧ IsGroundLinear E ∧
      AreNaturallyEquivalentOver (qcohProj Y)
        (nerveMap ((IsFibrantComplex (ModuleCat.{u} A)).ι ⋙ ActionTuple.single k A) ≫
          nerveMap (ActionTuple.toComplexes k A) ≫ V ≫ pullback (toPoint Y))
        (derivedOfFibrant (ModuleCat.{u} A) ≫ E ≫ (QCoh Y).ι) := by
  obtain ⟨V, -, hV⟩ := exists_complexesOnPoint (k := k)
  obtain ⟨E, hE, h⟩ := SatakeTheory.exists_isGroundLinear_constant hV A Y
  exact ⟨V, E, hV, hE, h⟩

variable {A} in
/-- An idempotent `e` of `A` gives a linear functor to the sheaves on every prestack `Y`.  It sends
a complex `M` of `A`-modules to the pullback to `Y` of the complex of vector spaces `e M`. -/
theorem exists_isGroundLinear_idempotent {e : A} (he : e * e = e) :
    ∃ (P : ModuleCat.{u} A ⥤ ModuleCat.{u} k) (_ : P.Additive)
      (i : P ⟶ ModuleCat.restrictScalars (algebraMap k A))
      (V : nerve (SemifreeOperators (groundAlgebra k)) ⟶ (QCohTensor (point k) : SSet.{u + 1}))
      (E : derivedInfinityCategory (ModuleCat.{u} A) ⟶ (QCoh Y : SSet.{u + 1})),
      (∀ M, Function.Injective (i.app M) ∧ ∀ x : M, (∃ y, i.app M y = x) ↔ e • x = x) ∧
      AreNaturallyEquivalentOver (modProj _) (V ≫ evaluation (point k) (groundPoint k))
        (constantForms (groundSemifree k)) ∧ IsGroundLinear E ∧
      AreNaturallyEquivalentOver (qcohProj Y)
        (nerveMap ((IsFibrantComplex (ModuleCat.{u} A)).ι ⋙ P.mapHomologicalComplex _ ⋙
            ActionTuple.single k k) ≫
          nerveMap (ActionTuple.toComplexes k k) ≫ V ≫ pullback (toPoint Y))
        (derivedOfFibrant (ModuleCat.{u} A) ≫ E ≫ (QCoh Y).ι) := by
  obtain ⟨V, -, hV⟩ := exists_complexesOnPoint (k := k)
  obtain ⟨E, hE, h⟩ := exists_isGroundLinear_kept hV he Y
  exact ⟨keptPart k e, inferInstance, keptPartInclusion k e, V, E, fun M =>
    ⟨fun _ _ => Subtype.ext, fun x => ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩⟩,
    hV, hE, h⟩

end Constant

section Scalars

/-- Over a field, a functor to the sheaves on the point can be linear for one structure of an
algebra and not for another. -/
theorem exists_isGroundLinear_not {k : Type u} [Field k] [CharZero k] {A : Type u} [Ring A]
    {alg₁ alg₂ : Algebra k A} (hne : alg₁ ≠ alg₂) :
    ∃ E : derivedInfinityCategory (ModuleCat.{u} A) ⟶ (QCoh (point k) : SSet.{u + 1}),
      @IsGroundLinear k _ A _ alg₁ _ _ E ∧ ¬ @IsGroundLinear k _ A _ alg₂ _ _ E :=
  SatakeTheory.exists_isGroundLinear_not hne

/-- A functor that is linear over the complex numbers need not be linear for the conjugate structure
on complex vector spaces. -/
theorem exists_isGroundLinear_not_conj :
    ∃ E : derivedInfinityCategory (ModuleCat.{0} ℂ) ⟶ (QCoh (point ℂ) : SSet.{1}),
      IsGroundLinear (k := ℂ) E ∧ ¬ @IsGroundLinear ℂ _ ℂ _ (starRingEnd ℂ).toAlgebra _ _ E :=
  SatakeTheory.exists_isGroundLinear_not_conj

/-- An equivalence is linear for at most one structure of a `k`-algebra on the ring `A`. -/
theorem algebra_eq_of_isGroundLinear {k : Type u} [CommRing k] [Algebra ℚ k] {A : Type u} [Ring A]
    {Y : Prestack k} {E : derivedInfinityCategory (ModuleCat.{u} A) ⟶ (QCoh Y : SSet.{u + 1})}
    (hE : InfinityCat.IsEquivalence E) {alg₁ alg₂ : Algebra k A}
    (h₁ : @IsGroundLinear k _ A _ alg₁ _ Y E) (h₂ : @IsGroundLinear k _ A _ alg₂ _ Y E) :
    alg₁ = alg₂ :=
  IsGroundLinear.algebra_unique hE h₁ h₂

/-- The functor that is constant at a unit object of the sheaves on the point is not linear. -/
theorem not_isGroundLinear_const {k : Type u} [Field k] [CharZero k] {A : Type u} [Ring A]
    [Algebra k A] {h : IsSymmetricMonoidal (qcohProj (point k))}
    {x : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌}
    (hx : SymmetricMonoidalInfinityCategory.IsUnitObject ⟨_, qcohProj (point k), h⟩ x) :
    ¬ IsGroundLinear (SSet.const x : derivedInfinityCategory (ModuleCat.{u} A) ⟶ _) :=
  SatakeTheory.not_isGroundLinear_const hx

end Scalars

section Choice

variable {k : Type u} [Field k] [CharZero k] {A : Type u} [Ring A] [Algebra k A]
  {Y : Prestack k} {E : derivedInfinityCategory (ModuleCat.{u} A) ⟶ (QCoh Y : SSet.{u + 1})}

/-- The complexes of `k`-modules as sheaves on the point are unique: two choices of them agree after
pullback to every prestack. -/
theorem areNaturallyEquivalentOver_complexes
    {V V' : nerve (SemifreeOperators (groundAlgebra k)) ⟶ (QCohTensor (point k) : SSet.{u + 1})}
    (hV : AreNaturallyEquivalentOver (modProj _) (V ≫ evaluation (point k) (groundPoint k))
      (constantForms (groundSemifree k)))
    (hV' : AreNaturallyEquivalentOver (modProj _) (V' ≫ evaluation (point k) (groundPoint k))
      (constantForms (groundSemifree k))) (Y : Prestack k) :
    AreNaturallyEquivalentOver (qcohProj Y) (V ≫ pullback (toPoint Y))
      (V' ≫ pullback (toPoint Y)) := by
  have := quasicategory_dgAlgebra k
  have := innerFibration_fst (DGAlgebra k) InfinityCat.NFin.{u + 1}
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (fst (DGAlgebra k) InfinityCat.NFin.{u + 1})
  have hq := isCoCartesianFibration_moduleFamilyProj k
  have hp : IsCoCartesianFibration (qcohProj (point k)) := hq.isCoCartesianFibration_familiesProj
  have hY : IsCoCartesianFibration (qcohProj Y) := hq.isCoCartesianFibration_familiesProj
  have hm := isCoCartesianFibration_modProj (k := k) (algebraVertex (groundSemifree k))
  have := hm.1
  have := hY.1
  exact CatTransfer.areNaturallyEquivalentOver_comp_right (pullback (toPoint Y)) (pullback_proj _)
    (CatTransfer.areNaturallyEquivalentOver_of_comp hp hm
      ((isVectAtGround hq).isEquivalenceOver hp hm (evaluation_proj _ _))
      (CatTransfer.areNaturallyEquivalentOver_trans hm hV
        (CatTransfer.areNaturallyEquivalentOver_symm hm hV')))

/-- The choice of the sheaves `V` on the point is harmless: a linear functor is linear for each. -/
theorem isGroundLinear_iff
    {V : nerve (SemifreeOperators (groundAlgebra k)) ⟶ (QCohTensor (point k) : SSet.{u + 1})}
    (hV : AreNaturallyEquivalentOver (modProj _) (V ≫ evaluation (point k) (groundPoint k))
      (constantForms (groundSemifree k))) :
    IsGroundLinear E ↔ ∃ Λ : nerve (ActionTuple k A) ⟶ (QCohTensor Y : SSet.{u + 1}),
      IsSymMonFunctor (ActionTuple.toNFin k A) (qcohProj Y) Λ ∧
      AreNaturallyEquivalentOver (qcohProj Y) (nerveMap (ActionTuple.ofComplexes k A) ≫ Λ)
        (V ≫ pullback (toPoint Y)) ∧
      (∀ ⦃K L : ChainComplex (ModuleCat.{u} A) ℤ⦄ (f : K ⟶ L), QuasiIso f →
        InvertsEdge Λ (ComposableArrows.mk₁ ((ActionTuple.single k A).map f))) ∧
      AreNaturallyEquivalentOver (qcohProj Y)
        (nerveMap ((IsFibrantComplex (ModuleCat.{u} A)).ι ⋙ ActionTuple.single k A) ≫ Λ)
        (derivedOfFibrant (ModuleCat.{u} A) ≫ E ≫ (QCoh Y).ι) := by
  have := quasicategory_dgAlgebra k
  have hY : IsCoCartesianFibration (qcohProj Y) := (isSymmetricMonoidal_qcohProj
    (isCoCartesianFamily_moduleFamilyProj k) Y).isCoCartesianFibration
  refine ⟨?_, fun ⟨Λ, h⟩ => ⟨V, Λ, hV, h⟩⟩
  rintro ⟨V', Λ, hV', hΛ, hc, h⟩
  exact ⟨Λ, hΛ, CatTransfer.areNaturallyEquivalentOver_trans hY hc
    (areNaturallyEquivalentOver_complexes hV' hV Y), h⟩

end Choice

section Closure

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A : Type u} [Ring A] [Algebra k A]
  {Y : Prestack k} {E E' : derivedInfinityCategory (ModuleCat.{u} A) ⟶ (QCoh Y : SSet.{u + 1})}

/-- A functor naturally equivalent to a linear one is linear. -/
theorem isGroundLinear_of_areNaturallyEquivalent (hE : IsGroundLinear E)
    (h : AreNaturallyEquivalent E E') : IsGroundLinear E' := by
  have := quasicategory_dgAlgebra k
  have hY : IsCoCartesianFibration (qcohProj Y) := (isSymmetricMonoidal_qcohProj
    (isCoCartesianFamily_moduleFamilyProj k) Y).isCoCartesianFibration
  have := hY.1
  obtain ⟨V, Λ, hV, hΛ, hc, hi, hE⟩ := hE
  exact ⟨V, Λ, hV, hΛ, hc, hi, CatTransfer.areNaturallyEquivalentOver_trans hY hE
    (h.comp_left (derivedOfFibrant (ModuleCat.{u} A))).comp_fibre_ι⟩

/-- The pullbacks of the values of a linear functor form a linear functor. -/
theorem isGroundLinear_comp_underlyingPullback (hE : IsGroundLinear E) {Z : Prestack k}
    (f : Z ⟶ Y) : IsGroundLinear (E ≫ underlyingPullback f) := by
  have := quasicategory_dgAlgebra k
  have := (isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k)
    Z).isCoCartesianFibration.1
  obtain ⟨V, Λ, hV, hΛ, hc, hi, hE⟩ := hE
  have hf := isSymMonFunctor_pullback (isCoCartesianFamily_moduleFamilyProj k) f
  have hp : pullback (toPoint Y) ≫ pullback f = pullback (toPoint Z) := by
    rw [← pullback_comp, comp_toPoint]
  refine ⟨V, Λ ≫ pullback f, hV, ⟨?_, fun e he => hf.2 _ (hΛ.2 e he)⟩, ?_, fun K L g hg => ?_, ?_⟩
  · rw [Category.assoc, hf.1, hΛ.1]
  · have h := CatTransfer.areNaturallyEquivalentOver_comp_right (pullback f) (pullback_proj f) hc
    rwa [Category.assoc, Category.assoc, hp] at h
  · exact InfinityCat.IsInvertibleEdge.map (hi g hg) (pullback f)
  · have h := CatTransfer.areNaturallyEquivalentOver_comp_right (pullback f) (pullback_proj f) hE
    rw [Category.assoc, Category.assoc, Category.assoc] at h
    rwa [Category.assoc, underlyingPullback, Subcomplex.lift_ι]

/-- **A linear functor keeps the tensor products with complexes of `k`-modules.**  Let a bilinear
map `u` exhibit `T` as the tensor product of a complex `P` of `k`-modules and a complex `M` of
`A`-modules.  Then the value of `E` at `T`, so at each fibrant complex `N` quasi-isomorphic to it,
is the tensor product of the pullback of `P` to `Y` and the value at `M`. -/
theorem exists_isTensorOf (hE : IsGroundLinear E) :
    ∃ V : nerve (SemifreeOperators (groundAlgebra k)) ⟶ (QCohTensor (point k) : SSet.{u + 1}),
      AreNaturallyEquivalentOver (modProj _) (V ≫ evaluation (point k) (groundPoint k))
        (constantForms (groundSemifree k)) ∧
      ∀ {P : SemifreeModule (groundAlgebra k).obj}
        {M N : (IsFibrantComplex (ModuleCat.{u} A)).FullSubcategory}
        {T : ChainComplex (ModuleCat.{u} A) ℤ}
        {u : (⟨FinPtd.of 2, ![.inl P, .inr M.obj]⟩ : ActionTuple k A) ⟶
          (ActionTuple.single k A).obj T}, (ActionTuple.toFinPtd k A).map u = FinPtd.fold 2 →
        (ActionTuple.toFinPtd k A).IsStronglyCocartesian ((ActionTuple.toFinPtd k A).map u) u →
        ∀ f : T ⟶ N.obj, QuasiIso f →
          InfinityCat.IsTensorOf (qcohProj Y)
            ![(V ≫ pullback (toPoint Y)).app (Opposite.op ⦋0⦌)
                (nerveEquiv.symm ⟨FinPtd.of 1, fun _ => P⟩),
              ((derivedOfFibrant (ModuleCat.{u} A) ≫ E).app (Opposite.op ⦋0⦌)
                (nerveEquiv.symm M)).1]
            ((derivedOfFibrant (ModuleCat.{u} A) ≫ E).app (Opposite.op ⦋0⦌)
              (nerveEquiv.symm N)).1 := by
  obtain ⟨V, Λ, hV, hΛ, hc, hi, h⟩ := hE
  exact ⟨V, hV, isTensorOf_of_isSymMonFunctor hΛ hc hi h⟩

end Closure

section Multiplication

variable {k : Type u} [Field k] [CharZero k] {A : Type u} [Ring A] [Algebra k A] {Y : Prestack k}
  {E : derivedInfinityCategory (ModuleCat.{u} A) ⟶ (QCoh Y : SSet.{u + 1})}

/-- A linear functor keeps the multiplication by scalars.  At a `k`-point `p` of `Y` the homology of
its values in degree zero is a functor `F` of complexes of `A`-modules, and `F` carries the multiple
`c f` of a chain map `f` to the multiple `c F(f)`. -/
theorem exists_functor_smul (hE : IsGroundLinear E) (p : point k ⟶ Y) :
    ∃ F : (IsFibrantComplex (ModuleCat.{u} A)).FullSubcategory ⥤
        ModuleCat.{u} (CommDGAlgCat.zeroHomology (groundAlgebra k)),
      nerveMap F = derivedOfFibrant (ModuleCat.{u} A) ≫ (E ≫ underlyingPullback p) ≫
        underlyingEvaluation (point k) (groundPoint k) ≫ moduleHomology (groundSemifree k) ∧
      ∀ {M N : (IsFibrantComplex (ModuleCat.{u} A)).FullSubcategory} (f g : M ⟶ N) (c : k),
        (∀ n x, g.hom.f n x = algebraMap k A c • f.hom.f n x) →
          F.map g = algebraMap k (CommDGAlgCat.zeroHomology (groundAlgebra k)) c • F.map f :=
  ⟨_, nerveMap_functorOfNerveMap _, (isGroundLinear_comp_underlyingPullback hE p).map_eq_smul
    (nerveMap_functorOfNerveMap _)⟩

end Multiplication

end SatakeTheory.GroundLinearSanity
