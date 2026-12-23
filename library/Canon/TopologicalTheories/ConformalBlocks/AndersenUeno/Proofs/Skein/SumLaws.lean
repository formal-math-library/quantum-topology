/-
Handles respect disjoint unions.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.Existence
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.HandleUnionSquare
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.HandleUnique
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.Rays

/-!
# Handles and disjoint unions

A handle beside an identity cylinder is a handle of the disjoint union.  As all handle cobordisms
of one glueing, colours and morphism have one map in a graph functor, the glueing isomorphisms
given by handles commute with the isomorphisms of disjoint unions.

## Main results

* `FarTopology.ConformalBlocks.isHandleGlueing_sum_left`: the law with the glued surface first.
* `FarTopology.ConformalBlocks.isHandleGlueing_sum_right`: the law with the glued surface second.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface CategoryTheory DGGPR MonoidalCategory Set
open DefectTQFT.MappingCylinder
open scoped Manifold ContDiff TensorProduct DirectSum

noncomputable section

universe u

namespace FarTopology.ConformalBlocks

variable {Λ : Type} [ModularFunctor.LabelSet Λ]

section Labels

variable {S S' T : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  (G : S.Glueing p q c S') (l : S'.points → Λ) (m : T.points → Λ) (b : Λ)

/-- In a disjoint union with the glued surface first the points of that surface keep their
labels. -/
theorem label_union_sumInl
    {c' : Module.RaySpace (TangentSpace (𝓡 2) (S.sumInl T p : (S.union T).surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (S.sumInl T q : (S.union T).surface.carrier))}
    (G' : (S.union T).Glueing (S.sumInl T p) (S.sumInl T q) c' (S'.union T))
    (hG : ∀ y, G'.collapse y = Sum.map G.collapse id y) (x : S.points) :
    G'.label ((Labeled.mk S' l).sum (Labeled.mk T m)).label b (S.sumInl T x) =
      G.label l b x := by
  by_cases hp : x = p
  · subst hp
    exact (G'.label_left _ b).trans (G.label_left l b).symm
  by_cases hq : x = q
  · subst hq
    exact (G'.label_right _ b).trans (G.label_right l b).symm
  obtain ⟨y, hy, -⟩ := G.existsUnique_collapse_eq x hp hq
  exact (G'.label_collapse _ b (S'.sumInl T y) (S.sumInl T x)
    ((hG _).trans (congrArg Sum.inl hy))).trans (G.label_collapse l b y x hy).symm

/-- In a disjoint union with the glued surface first the points of the other surface keep their
labels. -/
theorem label_union_sumInr
    {c' : Module.RaySpace (TangentSpace (𝓡 2) (S.sumInl T p : (S.union T).surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (S.sumInl T q : (S.union T).surface.carrier))}
    (G' : (S.union T).Glueing (S.sumInl T p) (S.sumInl T q) c' (S'.union T))
    (hG : ∀ y, G'.collapse y = Sum.map G.collapse id y) (x : T.points) :
    G'.label ((Labeled.mk S' l).sum (Labeled.mk T m)).label b (S.sumInr T x) = m x :=
  G'.label_collapse _ b (S'.sumInr T x) (S.sumInr T x) (hG _)

/-- In a disjoint union with the glued surface second the points of that surface keep their
labels. -/
theorem label_union_sumInr_of_glueing
    {c' : Module.RaySpace (TangentSpace (𝓡 2) (T.sumInr S p : (T.union S).surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (T.sumInr S q : (T.union S).surface.carrier))}
    (G' : (T.union S).Glueing (T.sumInr S p) (T.sumInr S q) c' (T.union S'))
    (hG : ∀ y, G'.collapse y = Sum.map id G.collapse y) (x : S.points) :
    G'.label ((Labeled.mk T m).sum (Labeled.mk S' l)).label b (T.sumInr S x) =
      G.label l b x := by
  by_cases hp : x = p
  · subst hp
    exact (G'.label_left _ b).trans (G.label_left l b).symm
  by_cases hq : x = q
  · subst hq
    exact (G'.label_right _ b).trans (G.label_right l b).symm
  obtain ⟨y, hy, -⟩ := G.existsUnique_collapse_eq x hp hq
  exact (G'.label_collapse _ b (T.sumInr S' y) (T.sumInr S x)
    ((hG _).trans (congrArg Sum.inr hy))).trans (G.label_collapse l b y x hy).symm

/-- In a disjoint union with the glued surface second the points of the other surface keep their
labels. -/
theorem label_union_sumInl_of_glueing
    {c' : Module.RaySpace (TangentSpace (𝓡 2) (T.sumInr S p : (T.union S).surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (T.sumInr S q : (T.union S).surface.carrier))}
    (G' : (T.union S).Glueing (T.sumInr S p) (T.sumInr S q) c' (T.union S'))
    (hG : ∀ y, G'.collapse y = Sum.map id G.collapse y) (x : T.points) :
    G'.label ((Labeled.mk T m).sum (Labeled.mk S' l)).label b (T.sumInl S x) = m x :=
  G'.label_collapse _ b (T.sumInl S' x) (T.sumInl S x) (hG _)

end Labels

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C] {col : Λ → C}
  {δ : ∀ S, SurfaceDecoration S} {obj : DecoratedSurface C → ModuleCat.{0} ℂ}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty}
  (φ : ∀ a : Λ, col a ≅ (col (ModularFunctor.LabelSet.dual a))ᘁ)
  (hZ : IsGraphFunctor obj map μ ε)
  (hfin : ∀ X : Labeled Λ, Module.Finite ℂ (obj (decorationOf δ col X)))

omit [ModularFunctor.LabelSet Λ] in
/-- **A cylinder into a relabelled disjoint union followed by the morphism of the identity** is
the cylinder of the disjoint union. -/
theorem map_morphism_cylinder {X Y : Labeled Λ}
    {lU : (X.toMarkedSurface.union Y.toMarkedSurface).points → Λ}
    (f : Labeled.mk (X.toMarkedSurface.union Y.toMarkedSurface) lU ⟶ X.sum Y)
    (hf : f.toMorphism = Morphism.id (X.toMarkedSurface.union Y.toMarkedSurface))
    {K : DecoratedCobordism ((decorationOf δ col X).sum (decorationOf δ col Y))
      (decorationOf δ col (Labeled.mk (X.toMarkedSurface.union Y.toMarkedSurface) lU))}
    (hK : K.IsMappingCylinder
      (Diffeomorph.refl _ (X.toMarkedSurface.union Y.toMarkedSurface).surface.carrier _))
    (x : (morphismFunctor hZ hfin).obj X) (y : (morphismFunctor hZ hfin).obj Y) :
    (morphismFunctor hZ hfin).map f ((map K).hom ((μ _ _).hom.hom (x ⊗ₜ y))) =
      (unionEquiv hZ hfin X Y).symm (x ⊗ₜ y) := by
  obtain ⟨V, hV, eV⟩ := exists_unionEquiv_symm_eq hZ hfin X Y
  obtain ⟨A, ⟨hAw, h, hh, hA⟩, eA⟩ := exists_map_morphismFunctor_eq hZ hfin f
  have hA0 : A.weight = 0 := hAw.trans (by rw [hf]; rfl)
  have hA' : A.IsMappingCylinder
      (Diffeomorph.refl _ (X.toMarkedSurface.union Y.toMarkedSurface).surface.carrier _) := by
    obtain ⟨ψ, hψ, hfig, -⟩ := Skein.isMappingCylinder_of_isotopic (Morphism.mk_eq_mk_iff.1
      (show Quot.mk Morphism.Isotopic h = Quot.mk _ ⟨Diffeomorph.refl _ _ _,
        Morphism.isMarkedDiffeo_refl (X.toMarkedSurface.union Y.toMarkedSurface)⟩ from
        hh.trans (congrArg Morphism.isotopyClass hf))) hA
    exact ⟨ψ, hψ, hfig, hA0⟩
  obtain ⟨I, hI, eI⟩ := comp_of_sameRays
    (S := decorationOf δ col (Labeled.mk (X.toMarkedSurface.union Y.toMarkedSurface) lU))
    (T := decorationOf δ col (X.sum Y))
    (Manifold.Orientation.Preserves.id _) (comap_map_refl _)
    (DefectTQFT.MappingCylinder.sameRays_of_isMappingCylinder hA') hZ
    ⟨K, hK, rfl⟩ ⟨A, hA', rfl⟩
  refine (eA _).trans (Eq.trans ?_ (eV x y).symm)
  exact congrArg (fun f => f.hom ((μ _ _).hom.hom (x ⊗ₜ y)))
    (eI.symm.trans (DefectTQFT.MappingCylinder.map_eq_of_isMappingCylinder hZ hI hV))

open Classical in
/-- **Handles respect disjoint unions, the glued surface first.** -/
theorem isHandleGlueing_sum_left
    {S S' T : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    {c' : Module.RaySpace (TangentSpace (𝓡 2) (S.sumInl T p : (S.union T).surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (S.sumInl T q : (S.union T).surface.carrier))}
    (G : S.Glueing p q c S')
    (G' : (S.union T).Glueing (S.sumInl T p) (S.sumInl T q) c' (S'.union T)) (l : S'.points → Λ)
    (m : T.points → Λ)
    (ι : ∀ a, Labeled.mk (S.union T) (G'.label ((Labeled.mk S' l).sum (Labeled.mk T m)).label a) ⟶
      (Labeled.mk S (G.label l a)).sum (Labeled.mk T m))
    (hι : ∀ a, (ι a).toMorphism = Morphism.id (S.union T))
    (hG : ∀ y, G'.collapse y = Sum.map G.collapse id y)
    {e e'} (he : IsHandleGlueing φ hZ hfin G l e)
    (he' : IsHandleGlueing φ hZ hfin G' ((Labeled.mk S' l).sum (Labeled.mk T m)).label e')
    (x : (morphismFunctor hZ hfin).obj ((Labeled.mk S' l).sum (Labeled.mk T m))) (a : Λ) :
    unionEquiv hZ hfin (Labeled.mk S (G.label l a)) (Labeled.mk T m)
        ((morphismFunctor hZ hfin).map (ι a) (e' x a)) =
      TensorProduct.map
        (DirectSum.component ℂ Λ
          (fun b => (morphismFunctor hZ hfin).obj (Labeled.mk S (G.label l b))) a ∘ₗ e.toLinearMap)
        LinearMap.id (unionEquiv hZ hfin (Labeled.mk S' l) (Labeled.mk T m) x) := by
  let F := morphismFunctor hZ hfin
  let eU := unionEquiv hZ hfin (Labeled.mk S' l) (Labeled.mk T m)
  let lhs : F.obj (Labeled.mk S' l) ⊗[ℂ] F.obj (Labeled.mk T m) →ₗ[ℂ]
      F.obj (Labeled.mk S (G.label l a)) ⊗[ℂ] F.obj (Labeled.mk T m) :=
    (unionEquiv hZ hfin (Labeled.mk S (G.label l a)) (Labeled.mk T m)).toLinearMap ∘ₗ
      (F.map (ι a)).hom.hom ∘ₗ DirectSum.component ℂ Λ _ a ∘ₗ e'.toLinearMap ∘ₗ
        eU.symm.toLinearMap
  let rhs : F.obj (Labeled.mk S' l) ⊗[ℂ] F.obj (Labeled.mk T m) →ₗ[ℂ]
      F.obj (Labeled.mk S (G.label l a)) ⊗[ℂ] F.obj (Labeled.mk T m) :=
    TensorProduct.map (DirectSum.component ℂ Λ _ a ∘ₗ e.toLinearMap) LinearMap.id
  have key : ∀ b z w, lhs (e.symm (DirectSum.lof ℂ Λ _ b z) ⊗ₜ w) =
      rhs (e.symm (DirectSum.lof ℂ Λ _ b z) ⊗ₜ w) := by
    intro b z w
    obtain ⟨M, hM, eM⟩ := he b
    obtain ⟨M', hM', eM'⟩ := he' b
    obtain ⟨U, hU, eU'⟩ :=
      exists_unionEquiv_symm_eq hZ hfin (Labeled.mk S' l) (Labeled.mk T m)
    have hl : ∀ x, col (G'.label ((Labeled.mk S' l).sum (Labeled.mk T m)).label b
        (S.sumInl T x)) = col (G.label l b x) := fun x =>
      congrArg col (label_union_sumInl G l m b G' hG x)
    have hr : ∀ x, col (G'.label ((Labeled.mk S' l).sum (Labeled.mk T m)).label b
        (S.sumInr T x)) = col (m x) := fun x =>
      congrArg col (label_union_sumInr G l m b G' hG x)
    have hrK := sameRays_sum_decorate (δ S) (δ T) (δ (S.union T)) (K := univ) (KT := univ)
      (KU := univ)
      (colU := fun z => col (G'.label ((Labeled.mk S' l).sum (Labeled.mk T m)).label b z))
      (fun x _ => hl x) (fun x _ => hr x) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    obtain ⟨K, hK⟩ := exists_cylinder_of_preserves
      (S := (decorationOf δ col (Labeled.mk S (G.label l b))).sum
        (decorationOf δ col (Labeled.mk T m)))
      (T := decorationOf δ col (Labeled.mk (S.union T)
        (G'.label ((Labeled.mk S' l).sum (Labeled.mk T m)).label b)))
      (Diffeomorph.refl _ (S.union T).surface.carrier _)
      (Manifold.Orientation.Preserves.id _) hrK.map_refl
    obtain ⟨M'', hM'', hsq⟩ := exists_isHandleCobordism_sumInl G' (δ := δ S) (δ' := δ S')
      (δT := δ T) (δU := δ (S.union T)) (δU' := δ (S'.union T))
      (col := fun x => col (G.label l b x)) (colT := fun x => col (m x))
      (colU := fun z => col (G'.label ((Labeled.mk S' l).sum (Labeled.mk T m)).label b z))
      (colU' := fun z => col (((Labeled.mk S' l).sum (Labeled.mk T m)).label z))
      (φU := eqToHom (congrArg col (G'.label_left _ b)) ≫ (φ b).hom ≫
        eqToHom (congrArg (fun b => (col b)ᘁ) (G'.label_right _ b).symm))
      hZ hG hl hr (fun _ => rfl) (fun _ => rfl) (by simp [eqToHom_trans, eqToHom_trans_assoc])
      hM K hK U hU
    have hMM := hM'.map_eq hZ hM''
    -- the element as a value of the handle of the union
    let v := (map K).hom ((μ _ _).hom.hom (z ⊗ₜ w))
    have hx : (unionEquiv hZ hfin (Labeled.mk S' l) (Labeled.mk T m)).symm
        (e.symm (DirectSum.lof ℂ Λ _ b z) ⊗ₜ w) = e'.symm (DirectSum.lof ℂ Λ _ b v) := by
      refine (congrArg (fun y => eU.symm (y ⊗ₜ w)) (eM z)).trans
        ((eU' _ w).trans (Eq.trans ?_ (eM' v).symm))
      refine Eq.trans ?_ (congrArg (fun f => f.hom v) hMM).symm
      exact congrArg (fun f => f.hom (z ⊗ₜ w)) hsq
    show unionEquiv hZ hfin _ _ (F.map (ι a)
        (DirectSum.component ℂ Λ _ a (e' (eU.symm (e.symm (DirectSum.lof ℂ Λ _ b z) ⊗ₜ w))))) =
      DirectSum.component ℂ Λ _ a (e (e.symm (DirectSum.lof ℂ Λ _ b z))) ⊗ₜ w
    erw [hx]
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    by_cases hab : b = a
    · subst hab
      erw [DirectSum.component.lof_self, DirectSum.component.lof_self]
      refine (LinearEquiv.eq_symm_apply _).1 ?_
      exact map_morphism_cylinder hZ hfin (X := Labeled.mk S (G.label l b))
        (Y := Labeled.mk T m) (ι b) (hι b) hK z w
    · erw [DirectSum.component.of, DirectSum.component.of]
      rw [dif_neg hab, dif_neg hab, TensorProduct.zero_tmul]
      erw [map_zero, map_zero]
  obtain ⟨t, rfl⟩ := eU.symm.surjective x
  refine Eq.trans ?_ (congrArg rhs (eU.apply_symm_apply t).symm)
  refine LinearMap.congr_fun (f := lhs) (TensorProduct.ext' fun y w => ?_) t
  obtain ⟨s, rfl⟩ := e.symm.surjective y
  exact LinearMap.congr_fun (f := lhs ∘ₗ (TensorProduct.mk ℂ _ _).flip w ∘ₗ e.symm.toLinearMap)
    (g := rhs ∘ₗ (TensorProduct.mk ℂ _ _).flip w ∘ₗ e.symm.toLinearMap)
    (DirectSum.linearMap_ext ℂ fun b => LinearMap.ext fun z => key b z w) s

open Classical in
/-- **Handles respect disjoint unions, the glued surface second.** -/
theorem isHandleGlueing_sum_right
    {S S' T : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    {c' : Module.RaySpace (TangentSpace (𝓡 2) (T.sumInr S p : (T.union S).surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (T.sumInr S q : (T.union S).surface.carrier))}
    (G : S.Glueing p q c S')
    (G' : (T.union S).Glueing (T.sumInr S p) (T.sumInr S q) c' (T.union S')) (l : S'.points → Λ)
    (m : T.points → Λ)
    (ι : ∀ a, Labeled.mk (T.union S) (G'.label ((Labeled.mk T m).sum (Labeled.mk S' l)).label a) ⟶
      (Labeled.mk T m).sum (Labeled.mk S (G.label l a)))
    (hι : ∀ a, (ι a).toMorphism = Morphism.id (T.union S))
    (hG : ∀ y, G'.collapse y = Sum.map id G.collapse y)
    {e e'} (he : IsHandleGlueing φ hZ hfin G l e)
    (he' : IsHandleGlueing φ hZ hfin G' ((Labeled.mk T m).sum (Labeled.mk S' l)).label e')
    (x : (morphismFunctor hZ hfin).obj ((Labeled.mk T m).sum (Labeled.mk S' l))) (a : Λ) :
    unionEquiv hZ hfin (Labeled.mk T m) (Labeled.mk S (G.label l a))
        ((morphismFunctor hZ hfin).map (ι a) (e' x a)) =
      TensorProduct.map LinearMap.id
        (DirectSum.component ℂ Λ
          (fun b => (morphismFunctor hZ hfin).obj (Labeled.mk S (G.label l b))) a ∘ₗ e.toLinearMap)
        (unionEquiv hZ hfin (Labeled.mk T m) (Labeled.mk S' l) x) := by
  let F := morphismFunctor hZ hfin
  let eU := unionEquiv hZ hfin (Labeled.mk T m) (Labeled.mk S' l)
  let lhs : F.obj (Labeled.mk T m) ⊗[ℂ] F.obj (Labeled.mk S' l) →ₗ[ℂ]
      F.obj (Labeled.mk T m) ⊗[ℂ] F.obj (Labeled.mk S (G.label l a)) :=
    (unionEquiv hZ hfin (Labeled.mk T m) (Labeled.mk S (G.label l a))).toLinearMap ∘ₗ
      (F.map (ι a)).hom.hom ∘ₗ DirectSum.component ℂ Λ _ a ∘ₗ e'.toLinearMap ∘ₗ
        eU.symm.toLinearMap
  let rhs : F.obj (Labeled.mk T m) ⊗[ℂ] F.obj (Labeled.mk S' l) →ₗ[ℂ]
      F.obj (Labeled.mk T m) ⊗[ℂ] F.obj (Labeled.mk S (G.label l a)) :=
    TensorProduct.map LinearMap.id (DirectSum.component ℂ Λ _ a ∘ₗ e.toLinearMap)
  have key : ∀ b z w, lhs (w ⊗ₜ e.symm (DirectSum.lof ℂ Λ _ b z)) =
      rhs (w ⊗ₜ e.symm (DirectSum.lof ℂ Λ _ b z)) := by
    intro b z w
    obtain ⟨M, hM, eM⟩ := he b
    obtain ⟨M', hM', eM'⟩ := he' b
    obtain ⟨U, hU, eU'⟩ :=
      exists_unionEquiv_symm_eq hZ hfin (Labeled.mk T m) (Labeled.mk S' l)
    have hl : ∀ x, col (G'.label ((Labeled.mk T m).sum (Labeled.mk S' l)).label b
        (T.sumInr S x)) = col (G.label l b x) := fun x =>
      congrArg col (label_union_sumInr_of_glueing G l m b G' hG x)
    have hr : ∀ x, col (G'.label ((Labeled.mk T m).sum (Labeled.mk S' l)).label b
        (T.sumInl S x)) = col (m x) := fun x =>
      congrArg col (label_union_sumInl_of_glueing G l m b G' hG x)
    have hrK := sameRays_sum_decorate (δ T) (δ S) (δ (T.union S)) (K := univ) (KT := univ)
      (KU := univ)
      (colU := fun z => col (G'.label ((Labeled.mk T m).sum (Labeled.mk S' l)).label b z))
      (fun x _ => hr x) (fun x _ => hl x) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    obtain ⟨K, hK⟩ := exists_cylinder_of_preserves
      (S := (decorationOf δ col (Labeled.mk T m)).sum
        (decorationOf δ col (Labeled.mk S (G.label l b))))
      (T := decorationOf δ col (Labeled.mk (T.union S)
        (G'.label ((Labeled.mk T m).sum (Labeled.mk S' l)).label b)))
      (Diffeomorph.refl _ (T.union S).surface.carrier _)
      (Manifold.Orientation.Preserves.id _) hrK.map_refl
    obtain ⟨M'', hM'', hsq⟩ := exists_isHandleCobordism_sumInr G' (δ := δ S) (δ' := δ S')
      (δT := δ T) (δU := δ (T.union S)) (δU' := δ (T.union S'))
      (col := fun x => col (G.label l b x)) (colT := fun x => col (m x))
      (colU := fun z => col (G'.label ((Labeled.mk T m).sum (Labeled.mk S' l)).label b z))
      (colU' := fun z => col (((Labeled.mk T m).sum (Labeled.mk S' l)).label z))
      (φU := eqToHom (congrArg col (G'.label_left _ b)) ≫ (φ b).hom ≫
        eqToHom (congrArg (fun b => (col b)ᘁ) (G'.label_right _ b).symm))
      hZ hG hl hr (fun _ => rfl) (fun _ => rfl) (by simp [eqToHom_trans, eqToHom_trans_assoc])
      hM K hK U hU
    have hMM := hM'.map_eq hZ hM''
    -- the element as a value of the handle of the union
    let v := (map K).hom ((μ _ _).hom.hom (w ⊗ₜ z))
    have hx : (unionEquiv hZ hfin (Labeled.mk T m) (Labeled.mk S' l)).symm
        (w ⊗ₜ e.symm (DirectSum.lof ℂ Λ _ b z)) = e'.symm (DirectSum.lof ℂ Λ _ b v) := by
      refine (congrArg (fun y => eU.symm (w ⊗ₜ y)) (eM z)).trans
        ((eU' w _).trans (Eq.trans ?_ (eM' v).symm))
      refine Eq.trans ?_ (congrArg (fun f => f.hom v) hMM).symm
      exact congrArg (fun f => f.hom (w ⊗ₜ z)) hsq
    show unionEquiv hZ hfin _ _ (F.map (ι a)
        (DirectSum.component ℂ Λ _ a (e' (eU.symm (w ⊗ₜ e.symm (DirectSum.lof ℂ Λ _ b z)))))) =
      w ⊗ₜ DirectSum.component ℂ Λ _ a (e (e.symm (DirectSum.lof ℂ Λ _ b z)))
    erw [hx]
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    by_cases hab : b = a
    · subst hab
      erw [DirectSum.component.lof_self, DirectSum.component.lof_self]
      refine (LinearEquiv.eq_symm_apply _).1 ?_
      exact map_morphism_cylinder hZ hfin (X := Labeled.mk T m)
        (Y := Labeled.mk S (G.label l b)) (ι b) (hι b) hK w z
    · erw [DirectSum.component.of, DirectSum.component.of]
      rw [dif_neg hab, dif_neg hab, TensorProduct.tmul_zero]
      erw [map_zero, map_zero]
  obtain ⟨t, rfl⟩ := eU.symm.surjective x
  refine Eq.trans ?_ (congrArg rhs (eU.apply_symm_apply t).symm)
  refine LinearMap.congr_fun (f := lhs) (TensorProduct.ext' fun w y => ?_) t
  obtain ⟨s, rfl⟩ := e.symm.surjective y
  exact LinearMap.congr_fun (f := lhs ∘ₗ TensorProduct.mk ℂ _ _ w ∘ₗ e.symm.toLinearMap)
    (g := rhs ∘ₗ TensorProduct.mk ℂ _ _ w ∘ₗ e.symm.toLinearMap)
    (DirectSum.linearMap_ext ℂ fun b => LinearMap.ext fun z => key b z w) s

end FarTopology.ConformalBlocks

end
