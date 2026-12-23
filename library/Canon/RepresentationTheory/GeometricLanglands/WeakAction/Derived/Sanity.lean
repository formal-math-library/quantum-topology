import Canon.RepresentationTheory.GeometricLanglands.WeakAction.Derived

universe t w v u u'

noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry.AffineGroupScheme.WeakAction

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {F : CommAlgCat.{u} k ⥤ Cat.{v, w}} (a : WeakAction k A F)
  [Preadditive (F.obj (pt k))] [Abelian a.WeaklyEquivariant] [a.forget.Additive]
  [HasDerivedCategory.{t} a.WeaklyEquivariant]

/-- A quasi-isomorphism of complexes of weakly equivariant objects becomes an isomorphism in
`D(C^{w,H})`.
Catalogue: rt-def-dg-derived-category-weakly-equivariant-objects. -/
theorem isIso_derivedQ_map_of_quasiIso {K L : a.ComplexWeaklyEquivariant} (f : K ⟶ L)
    [QuasiIso f] : IsIso ((a.derivedQ).map f) :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso _ f).2 inferInstance

/-- Between acyclic complexes of weakly equivariant objects the zero map becomes an isomorphism
in `D(C^{w,H})` (acyclic complexes are zero there; not so in the homotopy category).
Catalogue: rt-def-dg-derived-category-weakly-equivariant-objects. -/
theorem isIso_derivedQ_map_zero_of_exactAt (K L : a.ComplexWeaklyEquivariant)
    (hK : ∀ n, K.ExactAt n) (hL : ∀ n, L.ExactAt n) :
    IsIso ((a.derivedQ).map (0 : K ⟶ L)) := by
  have : QuasiIso (0 : K ⟶ L) := by
    rw [quasiIso_iff]
    intro n
    exact (quasiIsoAt_iff_exactAt _ n (hK n)).2 (hL n)
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 this

/-- `C^{w,H}` embeds fully faithfully in `D(C^{w,H})` as the complexes concentrated in degree `0`:
morphisms there between weakly equivariant objects are exactly the equivariant morphisms.
Catalogue: rt-def-dg-derived-category-weakly-equivariant-objects. -/
theorem single_derivedQ_full_faithful :
    (CochainComplex.singleFunctor a.WeaklyEquivariant 0 ⋙ a.derivedQ).Full ∧
      (CochainComplex.singleFunctor a.WeaklyEquivariant 0 ⋙ a.derivedQ).Faithful :=
  ⟨Functor.Full.of_iso (DerivedCategory.singleFunctorIsoCompQ a.WeaklyEquivariant 0),
    Functor.Faithful.of_iso (DerivedCategory.singleFunctorIsoCompQ a.WeaklyEquivariant 0)⟩

/-- The degree-`0` cohomology of `X[0]` in `D(C^{w,H})` is `X` again: the localisation keeps the
cohomological degree.
Catalogue: rt-def-dg-derived-category-weakly-equivariant-objects. -/
theorem homology_zero_derivedQ_single (X : a.WeaklyEquivariant) :
    Nonempty ((DerivedCategory.homologyFunctor _ 0).obj
      ((a.derivedQ).obj ((CochainComplex.singleFunctor _ 0).obj X)) ≅ X) :=
  ⟨(DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app X⟩

variable {V : Type u'} [Category.{t} V] [Abelian V] [HasDerivedCategory.{t} V]
  (act : DerivedCategory V ⥤ a.DerivedWeaklyEquivariant ⥤ a.DerivedWeaklyEquivariant)

/-- `RHom_{D(C)}(X₁•, X₂•) ∈ D(Rep H)` represents `V• ↦ Hom(V• ∗ X₁•, X₂•)`: there are bijections
`Hom(V•, RHom(X₁•, X₂•)) ≃ Hom(V• ∗ X₁•, X₂•)`, natural in `V•` (precomposition with `f` goes to
precomposition with `f ∗ X₁•`).
Catalogue: rt-def-derived-hom-functor-rhom-d-d. -/
theorem rHom_homEquiv (X₁ X₂ : a.DerivedWeaklyEquivariant)
    [(act.actionIHomFunctor X₁ X₂).IsRepresentable] :
    ∃ e : ∀ W : DerivedCategory V, (W ⟶ a.rHom act X₁ X₂) ≃ ((act.obj W).obj X₁ ⟶ X₂),
      ∀ (W W' : DerivedCategory V) (f : W' ⟶ W) (g : W ⟶ a.rHom act X₁ X₂),
        e W' (f ≫ g) = (act.map f).app X₁ ≫ e W g :=
  ⟨fun _ => (act.actionIHomRepr X₁ X₂).homEquiv,
    fun _ _ f g => (act.actionIHomRepr X₁ X₂).homEquiv_comp f g⟩

/-- Degenerate case: `RHom_{D(C)}(X₁•, 0) = 0` in `D(Rep H)`.
Catalogue: rt-def-derived-hom-functor-rhom-d-d. -/
theorem isZero_rHom_of_isZero (X₁ X₂ : a.DerivedWeaklyEquivariant)
    [(act.actionIHomFunctor X₁ X₂).IsRepresentable] (hX₂ : IsZero X₂) :
    IsZero (a.rHom act X₁ X₂) := by
  rw [IsZero.iff_id_eq_zero]
  exact (act.actionIHomRepr X₁ X₂).homEquiv.injective (hX₂.eq_of_tgt _ _)

end AlgebraicGeometry.AffineGroupScheme.WeakAction

namespace CategoryTheory.Functor

/-- The cartesian action `(V, X) ↦ V × X` of `Type` on itself. -/
def prodAct : Type ⥤ Type ⥤ Type where
  obj V :=
    { obj := fun X => V × X
      map := fun f => TypeCat.ofHom fun p => (p.1, f p.2)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map g :=
    { app := fun _ => TypeCat.ofHom fun p => (g p.1, p.2)
      naturality := fun _ _ _ => rfl }
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- For the cartesian action of `Type` on itself, every internal `Hom(X₁, X₂)` (a
representing object of `V ↦ (V × X₁ → X₂)`) is the function type `X₁ → X₂`, by currying.
Catalogue: rt-def-derived-internal-hom-rhom-d-d-h. -/
theorem prodAct_actionHomRepr_equiv (X₁ X₂ O : Type)
    (r : (prodAct.actionIHomFunctor X₁ X₂).RepresentableBy O) :
    Nonempty (O ≃ (X₁ → X₂)) :=
  ⟨(Equiv.punitArrowEquiv.{1} O).symm.trans
    ((TypeCat.homEquiv (X := PUnit.{1}) (Y := O)).symm.trans
    (r.homEquiv.trans ((TypeCat.homEquiv (X := PUnit.{1} × X₁) (Y := X₂)).trans
      ((Equiv.punitProd X₁).arrowCongr (Equiv.refl X₂)))))⟩

variable {R E : Type*} [Category.{t} R] [Category.{t} E] (act : R ⥤ E ⥤ E)

/-- Degenerate case: any representing object of `V ↦ Hom(V ∗ X₁, X₂)` with `X₂ = 0` is zero.
Catalogue: rt-def-derived-internal-hom-rhom-d-d-h. -/
theorem isZero_of_actionHomRepr [Preadditive R] (X₁ X₂ : E) (hX₂ : IsZero X₂) (O : R)
    (r : (act.actionIHomFunctor X₁ X₂).RepresentableBy O) : IsZero O := by
  rw [IsZero.iff_id_eq_zero]
  exact r.homEquiv.injective (hX₂.eq_of_tgt _ _)

/-- The internal `RHom` is the representing object up to unique isomorphism: any `O` with a
representation of `V ↦ Hom(V ∗ X₁, X₂)` is isomorphic to `actionIHom act X₁ X₂`.
Catalogue: rt-def-derived-internal-hom-rhom-d-d-h. -/
theorem nonempty_iso_actionHom (X₁ X₂ : E)
    [(act.actionIHomFunctor X₁ X₂).IsRepresentable] (O : R)
    (r : (act.actionIHomFunctor X₁ X₂).RepresentableBy O) :
    Nonempty (O ≅ act.actionIHom X₁ X₂) :=
  ⟨r.uniqueUpToIso (act.actionIHomRepr X₁ X₂)⟩

end CategoryTheory.Functor

namespace DerivedCategory

variable {C : Type u'} [Category.{t} C] [Abelian C] [HasDerivedCategory.{t} C]
  (P : ObjectProperty C)

/-- An object `X ∈ C` with `X ∈ C^{I'}` (and `C^{I'}` containing the zero objects) gives
`X[0] ∈ D^b(C)^{I'}`.
Catalogue: rt-con-i-equivariant-derived-category-ctame. -/
theorem singleFunctor_mem_boundedEquivariant [P.IsClosedUnderIsomorphisms]
    (hP : ∀ Z, IsZero Z → P Z) (X : C) (hX : P X) :
    boundedEquivariant P ((singleFunctor C 0).obj X) := by
  refine ⟨⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩, fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn
    exact P.prop_of_iso ((singleFunctorCompHomologyFunctorIso C 0).app X).symm hX
  · rcases lt_or_gt_of_ne hn with h | h
    · exact hP _ (isZero_of_isGE _ 0 n h)
    · exact hP _ (isZero_of_isLE _ 0 n h)

/-- Non-instance: if `X ∉ C^{I'}`, then `X[0] ∉ D^b(C)^{I'}`, even when `C^{I'}` contains the
zero objects.
Catalogue: rt-con-i-equivariant-derived-category-ctame. -/
theorem singleFunctor_not_mem_boundedEquivariant [P.IsClosedUnderIsomorphisms]
    (_hP : ∀ Z, IsZero Z → P Z) (X : C) (hX : ¬ P X) :
    ¬ boundedEquivariant P ((singleFunctor C 0).obj X) := by
  intro h
  exact hX (P.prop_of_iso ((singleFunctorCompHomologyFunctorIso C 0).app X) (h.2 0))

/-- Every object of `D^b(C)^{I'}` has only finitely many nonzero cohomology objects.
Catalogue: rt-con-i-equivariant-derived-category-ctame. -/
theorem exists_isZero_homology_of_mem_boundedEquivariant (K : DerivedCategory C)
    (hK : boundedEquivariant P K) :
    ∃ a b : ℤ, ∀ n : ℤ, (n < a ∨ b < n) → IsZero ((homologyFunctor C n).obj K) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hK.1
  refine ⟨a, b, fun n hn => ?_⟩
  rcases hn with h | h
  · exact (isGE_iff K a).1 ha n h
  · exact (isLE_iff K b).1 hb n h

end DerivedCategory
