import Canon.AlgebraicGeometry.FundamentalGroup.Arithmetic

universe u

open CategoryTheory AlgebraicGeometry Scheme Opposite Topology

noncomputable section

namespace ComplementaryLemmas

/-- The *étale fundamental groupoid* of a scheme `X`: its objects are the geometric points of `X`,
its morphisms `x̄ ⟶ ȳ` the paths, the isomorphisms of fibre functors `F_x̄ ≅ F_ȳ`. The loops at `x̄`
form `π₁(X, x̄)`.
See more: agkrrv-restricted-variation, §24.1.1, unnumbered (p. 250).
Catalogue: rt-con-frobenius-automorphism-locsysrestr. -/
structure EtaleGroupoid (X : Scheme.{u}) where
  /-- The geometric point. -/
  point : X.GeometricPoint

namespace EtaleGroupoid

variable {X Y : Scheme.{u}}

/-- Paths, composed in the order in which they are followed. -/
instance : Groupoid (EtaleGroupoid X) where
  Hom x y := FiniteEtale.fiberFunctor x.point ≅ FiniteEtale.fiberFunctor y.point
  id _ := Iso.refl _
  comp γ δ := γ ≪≫ δ
  inv γ := γ.symm
  id_comp := Iso.refl_trans
  comp_id := Iso.trans_refl
  assoc := Iso.trans_assoc
  inv_comp := Iso.symm_self_id
  comp_inv := Iso.self_symm_id

/-- The loops at `x̄` carry the profinite topology of `π₁(X, x̄)`. -/
instance (x : EtaleGroupoid X) : TopologicalSpace (x ⟶ x) :=
  inferInstanceAs (TopologicalSpace (EtaleFundamentalGroup X x.point))

/-- The points of a cover of `Y` over `f(x̄)` are the points over `x̄` of its pullback to `X`.
See more: agkrrv-restricted-variation, §24.1.1, unnumbered (p. 250).
Catalogue: rt-con-frobenius-automorphism-locsysrestr. -/
def fiberPullbackIso (f : X ⟶ Y) (x : X.GeometricPoint) :
    MorphismProperty.Over.pullback (@IsFinite ⊓ @Etale) ⊤ f ⋙ FiniteEtale.fiberFunctor x ≅
      FiniteEtale.fiberFunctor (x.map f) :=
  Functor.isoWhiskerLeft (MorphismProperty.Over.forget _ ⊤ Y)
    ((Over.mapPullbackAdj f).compCoyonedaIso.app (op (Over.mk x.hom))).symm

/-- The functor `f_*` of étale fundamental groupoids given by a morphism of schemes `f`, on loops
the homomorphism `f_* : π₁(X, x̄) → π₁(Y, f(x̄))`.
See more: agkrrv-restricted-variation, §24.1.1, unnumbered (p. 250).
Catalogue: rt-con-frobenius-automorphism-locsysrestr. -/
def map (f : X ⟶ Y) : EtaleGroupoid X ⥤ EtaleGroupoid Y where
  obj x := ⟨x.point.map f⟩
  map {x y} γ := (fiberPullbackIso f x.point).symm ≪≫
    Functor.isoWhiskerLeft (MorphismProperty.Over.pullback (@IsFinite ⊓ @Etale) ⊤ f) γ ≪≫
      fiberPullbackIso f y.point
  map_id x := by
    refine Iso.ext ?_
    change (fiberPullbackIso f x.point).inv ≫ Functor.whiskerLeft _ (𝟙 _) ≫
      (fiberPullbackIso f x.point).hom = 𝟙 _
    rw [Functor.whiskerLeft_id', Category.id_comp, Iso.inv_hom_id]
  map_comp {x y z} γ δ := by
    refine Iso.ext ?_
    change (fiberPullbackIso f x.point).inv ≫ Functor.whiskerLeft _ (γ.hom ≫ δ.hom) ≫
      (fiberPullbackIso f z.point).hom = ((fiberPullbackIso f x.point).inv ≫
        Functor.whiskerLeft _ γ.hom ≫ (fiberPullbackIso f y.point).hom) ≫
      (fiberPullbackIso f y.point).inv ≫ Functor.whiskerLeft _ δ.hom ≫
        (fiberPullbackIso f z.point).hom
    simp only [Functor.whiskerLeft_comp, Category.assoc, Iso.hom_inv_id_assoc]

/-- `f_*` is continuous on loops. -/
lemma continuous_map (f : X ⟶ Y) (x : EtaleGroupoid X) :
    Continuous fun γ : x ⟶ x => (map f).map γ := by
  refine continuous_iInf_rng.2 fun Z => continuous_iInf_rng.2 fun z => continuous_induced_rng.2 ?_
  let e := fiberPullbackIso f x.point
  have h : Continuous[_, ⊥] fun γ : x ⟶ x => γ.hom.app
      ((MorphismProperty.Over.pullback (@IsFinite ⊓ @Etale) ⊤ f).obj Z) (e.inv.app Z z) :=
    continuous_iInf_dom (continuous_iInf_dom continuous_induced_dom)
  exact @Continuous.comp _ _ _ _ ⊥ ⊥ _ (e.hom.app Z) continuous_bot h

end EtaleGroupoid

end ComplementaryLemmas
