import Canon.InfinityCat.CorrespondenceFamily

/-!
# Families on correspondences along a functor of operators

A functor of categories of operators takes operations to operations.  Spaces over the operations of
the first with a map to spaces over those of the second restrict the family on correspondences,
pulled back along the functor.

## Main definitions

* `SatakeTheory.operationImage G π`: the operation under an operation.
* `SatakeTheory.restrictFamily p g hω hβ`: the restriction of families.
-/

universe u w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat

noncomputable section

namespace SatakeTheory

variable {O K : Type w} [Category.{0} O] [Category.{0} K]

/-- The image of an operation under a functor of categories of operators. -/
def operationImage (G : K ⥤ O) (π : O ⥤ FinPtd.{w}) : Operation (G ⋙ π) ⥤ Operation π where
  obj ρ := ⟨G.obj ρ.src, G.obj ρ.tgt, G.map ρ.hom, ρ.root⟩
  map f := ⟨G.map f.pre, G.map f.post, by rw [← G.map_comp, ← G.map_comp, f.fac], f.map_root⟩
  map_id _ := Operation.Hom.ext (G.map_id _) (G.map_id _)
  map_comp _ _ := Operation.Hom.ext (G.map_comp _ _) (G.map_comp _ _)

variable {G : K ⥤ O} {π : O ⥤ FinPtd.{w}} {n l : ℕ} {B E W W' : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {ω' : W' ⟶ nerve (Operation (G ⋙ π))} {β' : W' ⟶ B}

/-- The parts of a chain as parts of its image. -/
def partImage (σ : ComposableArrows K n) : SubOperation (G ⋙ π) σ ⥤ SubOperation π (σ ⋙ G) where
  obj x := ⟨x.first, x.level, x.last, x.first_le, x.le_last, x.root⟩
  map f := ⟨f.first_le, f.level_le, f.last_le, f.map_root⟩

variable (p : E ⟶ B ⊗ NFin.{w}) (g : W' ⟶ W)
  (hω : g ≫ ω = ω' ≫ nerveMap (operationImage G π)) (hβ : g ≫ β = β')

/-- The map from the points over the parts of a chain to those over the parts of its image. -/
def partPointsImage (σ : ComposableArrows K n) : partPoints ω' σ ⟶ partPoints ω (σ ⋙ G) :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap (partImage σ)) (pullback.snd _ _ ≫ g) (by
    rw [Category.assoc, Category.assoc, hω, ← pullback.condition_assoc]
    rfl)

include hβ in
theorem partPointsImage_base (σ : ComposableArrows K n) :
    partPointsImage g hω σ ≫ partPoints.base ω β (σ ⋙ G) = partPoints.base ω' β' σ := by
  refine (comp_lift _ _ _).trans (congrArg₂ lift ?_ ?_)
  · exact (pullback.lift_snd_assoc _ _ _ _).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hβ))
  · exact (pullback.lift_fst_assoc _ _ _ _).trans (Category.assoc _ _ _)

theorem partPointsImage_fst (σ : ComposableArrows K n) :
    partPointsImage g hω σ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap (partImage σ) :=
  pullback.lift_fst _ _ _

theorem partPointsImage_snd (σ : ComposableArrows K n) :
    partPointsImage g hω σ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ g :=
  pullback.lift_snd _ _ _

theorem partPointsImage_restrict (σ : ComposableArrows K n) (τ : Fin (l + 1) →o Fin (n + 1)) :
    (partPointsImage g hω (σ.whiskerLeft τ.monotone.functor) :
        partPoints ω' (σ.whiskerLeft τ.monotone.functor) ⟶
          partPoints ω (ComposableArrows.whiskerLeft (σ ⋙ G) τ.monotone.functor)) ≫
        partPoints.restrict ω (σ ⋙ G) τ =
      partPoints.restrict ω' σ τ ≫ partPointsImage g hω σ := by
  refine pullback.hom_ext (f := nerveMap (SubOperation.toOperation (σ ⋙ G))) (g := ω) ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (partPointsImage_fst g hω _))).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (partPointsImage_fst g hω σ))).symm
    refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ nerveMap (partImage σ)) (pullback.lift_fst _ _ _))).symm
    exact (Category.assoc _ _ _).trans (Category.assoc _ _ _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    refine (partPointsImage_snd g hω _).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (partPointsImage_snd g hω σ))).symm
    exact (congrArg (· ≫ g) (pullback.lift_snd _ _ _)).symm.trans (Category.assoc _ _ _)

include hβ in
theorem isCorrespondenceSection_image {σ : ComposableArrows K n} {s : partPoints ω (σ ⋙ G) ⟶ E}
    (h : IsCorrespondenceSection ω β p (σ ⋙ G) s) :
    IsCorrespondenceSection ω' β' p σ (partPointsImage g hω σ ≫ s) := by
  refine ⟨by rw [Category.assoc, h.1, partPointsImage_base g hω hβ], fun e he => h.2 _ ?_⟩
  have h₁ : partPointsImage g hω σ ≫ pullback.fst (nerveMap (SubOperation.toOperation (σ ⋙ G))) ω =
      pullback.fst _ ω' ≫ nerveMap (partImage σ) := pullback.lift_fst _ _ _
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋1⦌)) e
  rw [NatTrans.comp_app_apply] at h₂
  exact (congrArg SubOperation.IsLevelEdge h₂).mpr he

include hβ in
theorem isCorrespondenceSection_cast {σ : ComposableArrows K n} {τ : ComposableArrows O n}
    (h : τ = σ ⋙ G) {s : partPoints ω τ ⟶ E} (hs : IsCorrespondenceSection ω β p τ s) :
    IsCorrespondenceSection ω' β' p σ
      (partPointsImage g hω σ ≫ eqToHom (congrArg (partPoints ω) h.symm) ≫ s) := by
  subst h
  rw [eqToHom_refl, Category.id_comp]
  exact isCorrespondenceSection_image p g hω hβ hs

/-- A simplex of the family over the image of a chain, restricted. -/
def restrictSimplex {d : SimplexCategoryᵒᵖ} (σ : ComposableArrows K d.unop.len)
    (x : CorrespondenceSimplex ω β p d) (h : x.1 = σ ⋙ G) : CorrespondenceSimplex ω' β' p d :=
  ⟨σ, partPointsImage g hω σ ≫ eqToHom (congrArg (partPoints ω) h.symm) ≫ x.2.1,
    isCorrespondenceSection_cast p g hω hβ h x.2.2⟩

/-- The chain of operators under a simplex of the pulled back family is the image of its own. -/
theorem pulledBack_condition {d : SimplexCategoryᵒᵖ}
    (x : (pullback (correspondenceFamily.proj ω β p) (nerveMap G)).obj d) :
    ((pullback.fst (correspondenceFamily.proj ω β p) (nerveMap G)).app d x).1 =
      ((pullback.snd (correspondenceFamily.proj ω β p) (nerveMap G)).app d x :
        ComposableArrows K _) ⋙ G := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := correspondenceFamily.proj ω β p) (g := nerveMap G)) d) x
  exact h

theorem restrictSimplex_map {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (σ : ComposableArrows K d.unop.len) (x : CorrespondenceSimplex ω β p d) (h : x.1 = σ ⋙ G)
    (σ' : ComposableArrows K d'.unop.len) (x' : CorrespondenceSimplex ω β p d')
    (h' : x'.1 = σ' ⋙ G) (hσ : σ' = (nerve K).map θ σ)
    (hx : x' = (correspondenceFamily ω β p).map θ x) :
    restrictSimplex p g hω hβ σ' x' h' =
      (correspondenceFamily ω' β' p).map θ (restrictSimplex p g hω hβ σ x h) := by
  subst hσ hx
  obtain ⟨τ, s, hs⟩ := x
  obtain rfl : τ = σ ⋙ G := h
  refine CorrespondenceSimplex.ext ω' β' p rfl ?_
  refine Eq.trans ?_ (Category.id_comp _).symm
  change partPointsImage g hω _ ≫ 𝟙 _ ≫ partPoints.restrict ω (σ ⋙ G) θ.unop.toOrderHom ≫ s =
    partPoints.restrict ω' σ θ.unop.toOrderHom ≫ partPointsImage g hω σ ≫ 𝟙 _ ≫ s
  rw [Category.id_comp, Category.id_comp]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s)
    (partPointsImage_restrict g hω σ θ.unop.toOrderHom)).trans (Category.assoc _ _ _))

/-- The family, pulled back along a functor of operators and restricted to other points. -/
def restrictFamily : pullback (correspondenceFamily.proj ω β p) (nerveMap G) ⟶
    correspondenceFamily ω' β' p where
  app d := ↾fun x => restrictSimplex p g hω hβ _ _ (pulledBack_condition p x)
  naturality {d d'} θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact restrictSimplex_map p g hω hβ θ _ _ (pulledBack_condition p x) _ _
      (pulledBack_condition p _)
      (NatTrans.naturality_apply (pullback.snd (correspondenceFamily.proj ω β p) (nerveMap G)) θ x)
      (NatTrans.naturality_apply (pullback.fst (correspondenceFamily.proj ω β p) (nerveMap G)) θ x)

end SatakeTheory

end
