import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.CoreProduct
import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.Invariance

/-!
# The classifying diagram of a categorical pullback

The nerve of the groupoid of chains in a categorical pullback is the homotopy fibre product of the
nerves, also in families; over a thin category a point of such a product is known by its two
components.
-/

universe w

open CategoryTheory Simplicial Opposite Limits

namespace BraidedDualizability.BrTensModel.Universe

open Canon

variable {X Y Z : Type w} [Category.{w} X] [Category.{w} Y] [Category.{w} Z] (f : X ⥤ Z) (g : Y ⥤ Z)

/-- Chains in a categorical pullback are pairs of chains with isomorphic images, on cores. -/
abbrev coreChainsPullback (n : ℕ) : Core (ComposableArrows (CategoricalPullback f g) n) ⥤
    CategoricalPullback (f.mapComposableArrows n).core (g.mapComposableArrows n).core :=
  (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj
    ⟨((CategoricalPullback.π₁ f g).mapComposableArrows n).core,
      ((CategoricalPullback.π₂ f g).mapComposableArrows n).core,
      NatIso.ofComponents
        (fun s ↦ Core.isoMk (NatIso.ofComponents (fun i ↦ (s.of.obj i).iso) fun u ↦ (s.of.map u).w))
        fun u ↦ Core.hom_ext (NatTrans.ext (funext fun i ↦ (u.iso.hom.app i).w))⟩

/-- Chains in a categorical pullback are pairs of chains with isomorphic images. -/
theorem isEquivalence_coreChainsPullback (n : ℕ) : (coreChainsPullback f g n).IsEquivalence where
  faithful := ⟨fun h ↦ Core.hom_ext (NatTrans.ext (funext fun i ↦ CategoricalPullback.Hom.ext
    (NatTrans.congr_app (congrArg (fun t ↦ t.fst.iso.hom) h) i)
    (NatTrans.congr_app (congrArg (fun t ↦ t.snd.iso.hom) h) i)))⟩
  full := ⟨fun {s t} u ↦ ⟨⟨NatIso.ofComponents (fun i ↦ CategoricalPullback.mkIso
      (u.fst.iso.app i) (u.snd.iso.app i) (NatTrans.congr_app (congrArg (fun z ↦ z.iso.hom) u.w) i))
    (fun φ ↦ CategoricalPullback.Hom.ext (u.fst.iso.hom.naturality φ)
      (u.snd.iso.hom.naturality φ))⟩,
    CategoricalPullback.Hom.ext (Core.hom_ext (NatTrans.ext rfl))
      (Core.hom_ext (NatTrans.ext rfl))⟩⟩
  essSurj := ⟨fun q ↦ by
    let e : q.fst.of ⋙ f ≅ q.snd.of ⋙ g := q.iso.hom.iso
    let C : ComposableArrows (CategoricalPullback f g) n :=
      (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback f g _).obj
        ⟨q.fst.of, q.snd.of, e⟩
    refine ⟨⟨C⟩, ⟨CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_⟩⟩
    refine Core.hom_ext (NatTrans.ext (funext fun i ↦ ?_))
    change f.map (𝟙 _) ≫ (q.iso.hom.iso.hom.app i) = (e.hom.app i) ≫ g.map (𝟙 _)
    simp [e]
    exact Category.id_comp _⟩

/-- The comparison of the nerve of chains in a categorical pullback with the homotopy fibre
product. -/
noncomputable def coreNervePullback (n : ℕ) :
    haveI := kanComplex_nerve (Core (ComposableArrows Z n))
    nerve (Core (ComposableArrows (CategoricalPullback f g) n)) ⟶
      homotopyFiberProduct (nerveMap (f.mapComposableArrows n).core)
        (nerveMap (g.mapComposableArrows n).core) :=
  nerveMap (coreChainsPullback f g n) ≫ GroupoidNerve.toHomotopyFiberProduct _ _

/-- The nerve of chains in a categorical pullback is the homotopy fibre product. -/
theorem isWeakEquivalence_coreNervePullback (n : ℕ) :
    IsWeakEquivalence (coreNervePullback f g n) :=
  have := isEquivalence_coreChainsPullback f g n
  have := GroupoidNerve.isIso_toHomotopyFiberProduct (f.mapComposableArrows n).core
    (g.mapComposableArrows n).core
  (isWeakEquivalence_nerveMap _).comp (IsWeakEquivalence.of_isIso _)

/-- The comparisons in a family of categorical pullbacks. -/
theorem isWeakEquivalence_piLift_coreNervePullback (J : Type) (n : ℕ) :
    haveI := kanComplex_nerve (Core (ComposableArrows Z n))
    IsWeakEquivalence (Pi.lift fun j : J ↦
      nerveMap ((Pi.eval (fun _ : J ↦ CategoricalPullback f g) j).mapComposableArrows n).core ≫
        coreNervePullback f g n) := by
  have := kanComplex_nerve (Core (ComposableArrows Z n))
  let C := fun _ : J ↦ CategoricalPullback (f.mapComposableArrows n).core
    (g.mapComposableArrows n).core
  have := isEquivalence_coreChainsPullback f g n
  let F := coreChainsPi (fun _ : J ↦ CategoricalPullback f g) n ⋙
    Functor.pi fun _ : J ↦ coreChainsPullback f g n
  have := isEquivalence_coreChainsPi (fun _ : J ↦ CategoricalPullback f g) n
  have : (Functor.pi fun _ : J ↦ coreChainsPullback f g n).IsEquivalence :=
    (Equivalence.pi fun _ : J ↦ (coreChainsPullback f g n).asEquivalence).isEquivalence_functor
  have hi : IsIso (Pi.lift fun j ↦ (nerveMap (Pi.eval C j) : nerve (∀ j, C j) ⟶ nerve (C j))) :=
    isIso_nervePi C
  have ht := GroupoidNerve.isIso_toHomotopyFiberProduct (f.mapComposableArrows n).core
    (g.mapComposableArrows n).core
  let t : ∀ _ : J, nerve (CategoricalPullback (f.mapComposableArrows n).core
      (g.mapComposableArrows n).core) ⟶ homotopyFiberProduct
        (nerveMap (f.mapComposableArrows n).core) (nerveMap (g.mapComposableArrows n).core) :=
    fun _ ↦ GroupoidNerve.toHomotopyFiberProduct _ _
  have : IsIso (Limits.Pi.map t) := inferInstance
  have h := (isWeakEquivalence_nerveMap F).comp
    ((@IsWeakEquivalence.of_isIso _ _ _ hi).comp (IsWeakEquivalence.of_isIso (Limits.Pi.map t)))
  have e : (nerveMap F ≫
      (Pi.lift fun j ↦ (nerveMap (Pi.eval C j) : nerve (∀ j, C j) ⟶ nerve (C j))) ≫
      Limits.Pi.map t) = Pi.lift fun j : J ↦
      nerveMap ((Pi.eval (fun _ : J ↦ CategoricalPullback f g) j).mapComposableArrows n).core ≫
        coreNervePullback f g n :=
    Pi.hom_ext _ _ fun j ↦ by
      simp only [Category.assoc, Limits.Pi.map_π, Pi.lift_π, Pi.lift_π_assoc]
      rfl
  rwa [e] at h

/-- Over a thin category a simplex of the homotopy fibre product of nerves is known by its two
components. -/
theorem homotopyFiberProduct_ext_of_isThin [Quiver.IsThin Z] [SSet.KanComplex (nerve Z)]
    {S T : SSet.{w}} {p : S ⟶ nerve Z} {q : T ⟶ nerve Z} {l : SimplexCategoryᵒᵖ}
    (s t : (homotopyFiberProduct p q).obj l) (h₁ : s.fst = t.fst) (h₂ : s.snd = t.snd) : s = t := by
  refine HomotopyFiberProductSimplex.ext h₁ h₂ ?_
  obtain ⟨τ, hτ⟩ := GroupoidNerve.exists_path_eq (Z := Z) s.path s.path_zero s.path_one
  obtain ⟨τ', hτ'⟩ := GroupoidNerve.exists_path_eq (Z := Z) t.path
    (F := p.app l s.fst) (G := q.app l s.snd)
    (by rw [h₁]; exact t.path_zero) (by rw [h₂]; exact t.path_one)
  rw [← hτ, ← hτ', show τ = τ' from NatTrans.ext (funext fun _ ↦ Subsingleton.elim _ _)]

end BraidedDualizability.BrTensModel.Universe
