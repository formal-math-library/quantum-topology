import Canon.TangleGeneral.Local.Proofs.DiagonalSing
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Yoneda
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange

/-!
# Degreewise local projections under a base

When the degrees of a cosimplicial diagram contain a common base `E` and project to one diagram
under it by local maps, the maps out of the latter which are a given map on the base are read by
a weak equivalence in the maps out of the products of the degrees with the simplices which are it
on the base: these are the diagonal of the fibres of the mapping spaces.

## Main definitions

* `TangleGeneral.Local.baseMap b`: the base times the simplices.
* `TangleGeneral.Local.fibreProjection`: restriction along the projection, on the fibres.

## Main results

* `TangleGeneral.Local.isWeakEquivalence_fibreProjection`: it is a weak equivalence.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Local

variable {N : ℕ} {A E Z : Diagram N} {D : SimplexCategory ⥤ Diagram N}
  (b : (Functor.const SimplexCategory).obj E ⟶ D) (c : E ⟶ Z)

/-- A common base of the degrees, times the simplices. -/
def baseMap : prism E ⟶ prismed D where
  app m := Functor.whiskerRight (b.app m) (tensorRight (SSet.stdSimplex.obj m))
  naturality m m' g := by
    ext K l ⟨z, t⟩
    refine Prod.ext ?_ rfl
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app (b.naturality g) K) l) z

/-- The maps out of the degrees which are `c` on the base, as a simplicial space. -/
def fibreMaps : SimplexCategoryᵒᵖ ⥤ SSet.{0} where
  obj a := pullback (mapSpace.precomp (b.app a.unop) Z) (SSet.const (X := Δ[0]) (mapSpace.ofHom c))
  map {a a'} f := pullback.map _ _ _ _ (mapSpace.precomp (D.map f.unop) Z) (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans ((congrArg (mapSpace.precomp · Z)
      ((Category.id_comp _).symm.trans (b.naturality f.unop))).trans
        (Canon.mapSpace.precomp_comp _ _ _))) (by simp)
  map_id a := pullback.hom_ext (by simp) (by simp)
  map_comp f g := pullback.hom_ext
    (by simp [pullback.map, pullback.lift_fst, pullback.lift_fst_assoc])
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Their inclusion in the maps out of the degrees. -/
def fibreMapsι : fibreMaps b c ⟶ degreeMaps D Z where
  app _ := pullback.fst _ _
  naturality _ _ _ := pullback.lift_fst _ _ _

variable (p : D ⟶ (Functor.const SimplexCategory).obj A) {bA : E ⟶ A}
  (h : ∀ m, b.app m ≫ p.app m = bA)

include h in
/-- Restriction along the projection respects the base. -/
theorem projection_base :
    mapSpace.precomp bA Z ≫ 𝟙 _ =
      (singMap (projection p) Z : mapSpace A Z ⟶ sing (prismed D) Z) ≫ singMap (baseMap b) Z := by
  rw [Category.comp_id]
  ext L φ
  exact ((congrArg (fun w ↦ Functor.whiskerRight w (tensorRight (SSet.stdSimplex.obj L.unop)) ≫ φ)
    (h L.unop).symm).trans (congrArg (· ≫ φ) (Functor.whiskerRight_comp _ _ _))).trans
      (Category.assoc _ _ _)

/-- **Restriction along the projection, on the fibres over `c`.** -/
def fibreProjection :
    pullback (mapSpace.precomp bA Z) (SSet.const (X := Δ[0]) (mapSpace.ofHom c)) ⟶
      pullback (singMap (baseMap b) Z : sing (prismed D) Z ⟶ mapSpace E Z)
        (SSet.const (X := Δ[0]) (mapSpace.ofHom c)) :=
  pullback.map _ _ _ _ (singMap (projection p) Z) (𝟙 _) (𝟙 _) (projection_base b p h)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The diagonal of the fibres, in the fibre of the maps out of the products. -/
def diagonalFibre : BisSet.diagonal.obj (Functor.uncurry.obj (fibreMaps b c)) ⟶
    pullback (singMap (baseMap b) Z : sing (prismed D) Z ⟶ mapSpace E Z)
      (SSet.const (X := Δ[0]) (mapSpace.ofHom c)) :=
  pullback.lift (BisSet.diagonal.map (Functor.uncurry.map (fibreMapsι b c)) ≫
      (diagonalDegreeMapsIso D Z).hom) (SSet.stdSimplex.isTerminalObj₀.from _) (by
    refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := mapSpace.precomp (b.app L.unop) Z)
      (g := SSet.const (X := Δ[0]) (mapSpace.ofHom c))) L) z)

/-- It is an isomorphism. -/
theorem isIso_diagonalFibre : IsIso (diagonalFibre b c) := by
  have : ∀ L, IsIso ((diagonalFibre b c).app L) := fun L ↦ by
    have sq₁ := (IsPullback.of_hasPullback (mapSpace.precomp (b.app L.unop) Z)
      (SSet.const (X := Δ[0]) (mapSpace.ofHom c))).map ((evaluation _ (Type 0)).obj L)
    have sq₂ := (IsPullback.of_hasPullback
      (singMap (baseMap b) Z : sing (prismed D) Z ⟶ mapSpace E Z)
      (SSet.const (X := Δ[0]) (mapSpace.ofHom c))).map ((evaluation _ (Type 0)).obj L)
    have e₁ : (diagonalFibre b c).app L ≫
        (pullback.fst (singMap (baseMap b) Z : sing (prismed D) Z ⟶ mapSpace E Z)
          (SSet.const (X := Δ[0]) (mapSpace.ofHom c))).app L =
        (pullback.fst (mapSpace.precomp (b.app L.unop) Z)
          (SSet.const (X := Δ[0]) (mapSpace.ofHom c))).app L :=
      NatTrans.congr_app (pullback.lift_fst _ _ _) L
    have e : (diagonalFibre b c).app L = (sq₁.isoIsPullback _ _ sq₂).hom :=
      sq₂.hom_ext (e₁.trans (IsPullback.isoIsPullback_hom_fst _ _ _ _).symm)
        (by
          refine ConcreteCategory.hom_ext _ _ fun _ ↦ ?_
          exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))
    rw [e]
    exact Iso.isIso_hom _
  exact NatIso.isIso_of_isIso_app _

/-- **The maps out of the projected diagram are read by a weak equivalence** in the fibres, for
a target and monic bases. -/
theorem isWeakEquivalence_fibreProjection [Mono bA] (hb : ∀ m, Mono (b.app m))
    (hp : ∀ m, IsLocal (p.app m)) (hZ : IsTarget Z) :
    Canon.IsWeakEquivalence (fibreProjection b c p h) := by
  let η : (Functor.const SimplexCategoryᵒᵖ).obj
      (pullback (mapSpace.precomp bA Z) (SSet.const (X := Δ[0]) (mapSpace.ofHom c))) ⟶
      fibreMaps b c :=
    { app := fun a ↦ pullback.map _ _ _ _ (mapSpace.precomp (p.app a.unop) Z) (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans ((congrArg (mapSpace.precomp · Z) (h a.unop).symm).trans
          (Canon.mapSpace.precomp_comp _ _ _))) (by simp)
      naturality := fun a a' f ↦ (Category.id_comp _).trans (by
        refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
        simp only [fibreMaps, Category.assoc, pullback.map, pullback.lift_fst,
          pullback.lift_fst_assoc]
        rw [← Canon.mapSpace.precomp_comp, show D.map f.unop ≫ p.app a.unop = p.app a'.unop from
          (p.naturality f.unop).trans (Category.comp_id _)]) }
  have hη : ∀ a, Canon.IsWeakEquivalence (η.app a) := fun a ↦ by
    have := hb a.unop
    have := Canon.mapSpace.fibration_precomp bA hZ.fibrant (Z := Z)
    have := Canon.mapSpace.fibration_precomp (b.app a.unop) hZ.fibrant (Z := Z)
    have := Canon.mapSpace.kanComplex hZ.fibrant (X := E)
    have := Canon.kanComplex_point.{0}
    have : SSet.KanComplex (mapSpace (((Functor.const SimplexCategory).obj E).obj a.unop) Z) :=
      Canon.mapSpace.kanComplex hZ.fibrant
    exact Canon.IsWeakEquivalence.pullback_map_left (hp a.unop Z hZ)
      (by rw [← Canon.mapSpace.precomp_comp, h]) _
  have hd := CobordismGeneral.isWeakEquivalence_diagonal_map η
    fun a ↦ (HigherCat.Bridge.isWeakEquivalence_iff _).1 (hη a)
  let u : pullback (mapSpace.precomp bA Z) (SSet.const (X := Δ[0]) (mapSpace.ofHom c)) ≅
      BisSet.diagonal.obj (Functor.uncurry.obj ((Functor.const SimplexCategoryᵒᵖ).obj
        (pullback (mapSpace.precomp bA Z) (SSet.const (X := Δ[0]) (mapSpace.ofHom c))))) :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl
  have key : fibreProjection b c p h =
      u.hom ≫ BisSet.diagonal.map (Functor.uncurry.map η) ≫ diagonalFibre b c := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [fibreProjection, diagonalFibre, pullback.map, pullback.lift_fst, Category.assoc]
    refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    have hfac : η.app L ≫ pullback.fst (mapSpace.precomp (b.app L.unop) Z)
        (SSet.const (X := Δ[0]) (mapSpace.ofHom c)) =
          pullback.fst _ _ ≫ mapSpace.precomp (p.app L.unop) Z := pullback.lift_fst _ _ _
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hfac L) z).symm
  have := isIso_diagonalFibre b c
  rw [key]
  exact (Canon.IsWeakEquivalence.of_isIso u.hom).comp
    (((HigherCat.Bridge.isWeakEquivalence_iff _).2 hd).comp
      (Canon.IsWeakEquivalence.of_isIso (diagonalFibre b c)))

end TangleGeneral.Local
