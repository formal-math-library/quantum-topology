/-
Constructions on diagrams of simplicial spaces whose simplices have countable supports.
-/
import Canon.Lemmas.HigherCat.HomotopyFiberProduct
import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.HigherCat.ArrowSpace
import Canon.PrTensor.FramedFieldTheory.Proofs.Engine.Sub

/-!
# Supported constructions

A simplicial-set-valued functor of diagrams is supported when, for every countable simplicial
set `P`, the maps from `P` into its values form a supported functor. Levels, finite products,
path spaces and homotopy fibre products are supported.

## Main definitions

* `BraidedDualizability.FFTEngine.IsSupportedSpace Φ`.
-/

universe v

open CategoryTheory Opposite Simplicial HigherCat MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Limits

namespace BraidedDualizability.FFTEngine

variable {n : ℕ}

/-- A functor with countably many components in supported functors is supported when they are
jointly injective and an element all whose components come from a subdiagram comes from it. -/
theorem IsSupported.of_components {ι : Type*} [Countable ι] {Φ : Diagram.{v} n ⥤ Type v}
    {Ψ : ι → Diagram.{v} n ⥤ Type v} (hΨ : ∀ i, IsSupported (Ψ i)) (η : ∀ i, Φ ⟶ Ψ i)
    (hinj : ∀ X (a b : Φ.obj X), (∀ i, (η i).app X a = (η i).app X b) → a = b)
    (hrange : ∀ (X Y : Diagram.{v} n) (α : Y ⟶ X), IsInjective α → ∀ a : Φ.obj X,
      (∀ i, (η i).app X a ∈ Set.range ((Ψ i).map α)) → a ∈ Set.range (Φ.map α)) :
    IsSupported Φ where
  injective α hα a b h := hinj _ a b fun i => (hΨ i).injective α hα (by
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, h])
  support X a := by
    choose T hT hs using fun i => (hΨ i).support X ((η i).app X a)
    exact ⟨⋃ i, T i, Set.countable_iUnion hT, fun Y α hα h => hrange X Y α hα a fun i =>
      hs i Y α hα ((Set.subset_iUnion T i).trans h)⟩

/-- The set-valued functor of maps from `P` into the values of `Φ`. -/
abbrev homsFrom (P : SSet.{v}) (Φ : Diagram.{v} n ⥤ SSet.{v}) : Diagram.{v} n ⥤ Type v :=
  Φ ⋙ coyoneda.obj (op P)

/-- A simplicial-set-valued functor of diagrams is supported when the maps into it from every
countable simplicial set form supported functors. -/
def IsSupportedSpace (Φ : Diagram.{v} n ⥤ SSet.{v}) : Prop :=
  ∀ P : SSet.{v}, (∀ j, Countable (P.obj j)) → IsSupported (homsFrom P Φ)

/-- The simplices of degree `j` of the values of `Φ`. -/
abbrev degree (Φ : Diagram.{v} n ⥤ SSet.{v}) (j : SimplexCategoryᵒᵖ) :
    Diagram.{v} n ⥤ Type v :=
  Φ ⋙ (evaluation SimplexCategoryᵒᵖ (Type v)).obj j

/-- A functor with supported simplices in every degree is supported. -/
theorem IsSupportedSpace.of_degree {Φ : Diagram.{v} n ⥤ SSet.{v}}
    (h : ∀ j, IsSupported (degree Φ j)) : IsSupportedSpace Φ := by
  intro P hP
  refine IsSupported.of_components (ι := Σ j, P.obj j) (Ψ := fun i => degree Φ i.1)
    (fun i => h i.1) (fun i => { app := fun X => ↾fun g : P ⟶ Φ.obj X => g.app i.1 i.2 })
    (fun X a b e => SSet.hom_ext fun j => ConcreteCategory.hom_ext _ _ fun p => e ⟨j, p⟩) ?_
  intro X Y α hα g hg
  choose y hy using hg
  let g' : P ⟶ Φ.obj Y :=
    { app := fun j => ↾fun p => y ⟨j, p⟩
      naturality := fun j j' ψ => ConcreteCategory.hom_ext _ _ fun p => (h j').injective α hα (by
        refine (hy ⟨j', P.map ψ p⟩).trans ?_
        refine (NatTrans.naturality_apply g ψ p).trans ?_
        refine Eq.trans ?_ (NatTrans.naturality_apply (Φ.map α) ψ (y ⟨j, p⟩)).symm
        exact congrArg _ (hy ⟨j, p⟩).symm) }
  exact ⟨g', SSet.hom_ext fun j => ConcreteCategory.hom_ext _ _ fun p => hy ⟨j, p⟩⟩

/-- The level at an index of Segal's category and a multi-index, as a functor of diagrams. -/
abbrev level (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    Diagram.{v} n ⥤ SSet.{v} :=
  (evaluation SegalGamma (NUpleSimplicialSpace.{v} n)).obj m ⋙
    (evaluation (Fin n → SimplexCategory)ᵒᵖ SSet.{v}).obj K

/-- The levels are supported. -/
theorem isSupportedSpace_level (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsSupportedSpace (level.{v} m K) :=
  IsSupportedSpace.of_degree fun j =>
    { injective := fun α hα => hα m K j
      support := fun X a => ⟨{⟨((m, K), j), a⟩}, Set.countable_singleton _, fun Y α _ h => by
        obtain ⟨⟨d, y⟩, hy⟩ := h (Set.mem_singleton _)
        obtain ⟨rfl, hy⟩ := Sigma.mk.inj_iff.1 hy
        exact ⟨y, eq_of_heq hy⟩⟩ }

variable {Φ Φ' : Diagram.{v} n ⥤ SSet.{v}}

/-- A natural isomorphism transports supported functors. -/
theorem IsSupportedSpace.of_iso (h : IsSupportedSpace Φ) (e : Φ' ≅ Φ) : IsSupportedSpace Φ' := by
  intro P hP
  refine IsSupported.of_components (ι := Unit) (Ψ := fun _ => homsFrom P Φ) (fun _ => h P hP)
    (fun _ => { app := fun X => ↾fun g : P ⟶ Φ'.obj X => g ≫ e.hom.app X
                naturality := fun X Y α => ConcreteCategory.hom_ext _ _ fun g => by simp })
    (fun X a b he => (cancel_mono (e.hom.app X)).1 (he ())) ?_
  intro X Y α _ a ha
  obtain ⟨g, hg⟩ := ha ()
  exact ⟨g ≫ e.inv.app Y, (cancel_mono (e.hom.app X)).1 ((by simp : _ = g ≫ Φ.map α).trans hg)⟩

/-- The path spaces of the values of `Φ`. -/
noncomputable abbrev paths (Φ : Diagram.{v} n ⥤ SSet.{v}) : Diagram.{v} n ⥤ SSet.{v} :=
  Φ ⋙ ihom (Δ[1] : SSet.{v})

theorem countable_stdSimplex_obj (a : SimplexCategory) (j : SimplexCategoryᵒᵖ) :
    Countable ((SSet.stdSimplex.obj a : SSet.{v}).obj j) :=
  SSet.stdSimplex.objEquiv.injective.countable

theorem countable_tensor {P Q : SSet.{v}} (hP : ∀ j, Countable (P.obj j))
    (hQ : ∀ j, Countable (Q.obj j)) (j : SimplexCategoryᵒᵖ) : Countable ((P ⊗ Q).obj j) :=
  have := hP j
  have := hQ j
  inferInstanceAs (Countable (P.obj j × Q.obj j))

/-- Path spaces of supported functors are supported. -/
theorem IsSupportedSpace.paths (h : IsSupportedSpace Φ) : IsSupportedSpace (paths Φ) := by
  intro P hP
  refine IsSupported.of_components (ι := Unit) (Ψ := fun _ => homsFrom ((Δ[1] : SSet.{v}) ⊗ P) Φ)
    (fun _ => h _ (countable_tensor (countable_stdSimplex_obj _) hP))
    (fun _ => { app := fun X => ↾fun g : P ⟶ (ihom Δ[1]).obj (Φ.obj X) => uncurry g
                naturality := fun X Y α => ConcreteCategory.hom_ext _ _ fun g =>
                  uncurry_natural_right g _ })
    (fun X a b he => uncurry_injective (he ())) ?_
  intro X Y α _ a ha
  obtain ⟨g, hg⟩ := ha ()
  exact ⟨curry g, uncurry_injective ((uncurry_natural_right (curry g) (Φ.map α)).trans
    ((congrArg (· ≫ Φ.map α) (uncurry_curry g)).trans hg))⟩

/-- The levelwise homotopy fibre products of supported functors are supported. -/
theorem IsSupportedSpace.hoPullback {F G H : Diagram.{v} n ⥤ SSet.{v}} (hF : IsSupportedSpace F)
    (hG : IsSupportedSpace G) (hH : IsSupportedSpace H) (f : F ⟶ H) (g : G ⟶ H) :
    IsSupportedSpace (hoPullbackFunctor f g) := by
  intro P hP
  let η₀ : homsFrom P (hoPullbackFunctor f g) ⟶ homsFrom P F :=
    { app := fun X => ↾fun a : P ⟶ _ => a ≫ hoPullback.fst (f.app X) (g.app X)
      naturality := fun X Y α => ConcreteCategory.hom_ext _ _ fun a : P ⟶ _ =>
        (Category.assoc _ _ _).trans ((congrArg (a ≫ ·)
          (hoPullback.map_fst _ _ _ (f.naturality α).symm
            (g.naturality α).symm)).trans (Category.assoc _ _ _).symm) }
  let η₁ : homsFrom P (hoPullbackFunctor f g) ⟶ homsFrom P G :=
    { app := fun X => ↾fun a : P ⟶ _ => a ≫ hoPullback.snd (f.app X) (g.app X)
      naturality := fun X Y α => ConcreteCategory.hom_ext _ _ fun a : P ⟶ _ =>
        (Category.assoc _ _ _).trans ((congrArg (a ≫ ·)
          (hoPullback.map_snd _ _ _ (f.naturality α).symm
            (g.naturality α).symm)).trans (Category.assoc _ _ _).symm) }
  let η₂ : homsFrom P (hoPullbackFunctor f g) ⟶ homsFrom P (FFTEngine.paths H) :=
    { app := fun X => ↾fun a : P ⟶ _ => a ≫ hoPullback.path (f.app X) (g.app X)
      naturality := fun X Y α => ConcreteCategory.hom_ext _ _ fun a : P ⟶ _ =>
        (Category.assoc _ _ _).trans ((congrArg (a ≫ ·)
          (hoPullback.map_path _ _ _ (f.naturality α).symm
            (g.naturality α).symm)).trans (Category.assoc _ _ _).symm) }
  refine IsSupported.of_components (ι := Option Bool)
    (Ψ := fun i => match i with
      | none => homsFrom P F
      | some false => homsFrom P G
      | some true => homsFrom P (FFTEngine.paths H))
    (fun i => match i with
      | none => hF P hP
      | some false => hG P hP
      | some true => hH.paths P hP)
    (fun i => match i with
      | none => η₀
      | some false => η₁
      | some true => η₂)
    (fun X a b h => hoPullback.hom_ext (h none) (h (some false)) (h (some true))) ?_
  intro X Y α hα (a : P ⟶ HigherCat.hoPullback (f.app X) (g.app X)) ha
  obtain ⟨(x : P ⟶ F.obj Y), hx⟩ := ha none
  obtain ⟨(y : P ⟶ G.obj Y), hy⟩ := ha (some false)
  obtain ⟨(p : P ⟶ pathSpace (H.obj Y)), hp⟩ := ha (some true)
  change x ≫ F.map α = a ≫ hoPullback.fst _ _ at hx
  change y ≫ G.map α = a ≫ hoPullback.snd _ _ at hy
  change p ≫ (ihom Δ[1]).map (H.map α) = a ≫ hoPullback.path _ _ at hp
  have h₀ : x ≫ f.app Y = p ≫ pathSpace.ev _ 0 := (hH P hP).injective α hα (by
    change (x ≫ f.app Y) ≫ H.map α = (p ≫ pathSpace.ev _ 0) ≫ H.map α
    rw [Category.assoc, Category.assoc, ← f.naturality, reassoc_of% hx,
      ← pathSpace.map_ev, reassoc_of% hp]
    exact congrArg (a ≫ ·) (hoPullback.condition₀ _ _))
  have h₁ : y ≫ g.app Y = p ≫ pathSpace.ev _ 1 := (hH P hP).injective α hα (by
    change (y ≫ g.app Y) ≫ H.map α = (p ≫ pathSpace.ev _ 1) ≫ H.map α
    rw [Category.assoc, Category.assoc, ← g.naturality, reassoc_of% hy,
      ← pathSpace.map_ev, reassoc_of% hp]
    exact congrArg (a ≫ ·) (hoPullback.condition₁ _ _))
  refine ⟨hoPullback.mk x y p h₀ h₁, ?_⟩
  change hoPullback.mk x y p h₀ h₁ ≫
    hoPullback.map (F.map α) (G.map α) (H.map α) (f.naturality α).symm (g.naturality α).symm = a
  apply hoPullback.hom_ext <;> simp [hx, hy, hp]

/-- The levelwise product of a family of simplicial-set-valued functors of diagrams. -/
noncomputable def piSpace {ι : Type} (F : ι → Diagram.{v} n ⥤ SSet.{v}) :
    Diagram.{v} n ⥤ SSet.{v} where
  obj X := ∏ᶜ fun i => (F i).obj X
  map α := Limits.Pi.map fun i => (F i).map α
  map_id X := Pi.hom_ext _ _ fun i => by simp
  map_comp α β := Pi.hom_ext _ _ fun i => by simp

/-- The product over a countable type of supported functors is supported. -/
theorem IsSupportedSpace.pi {ι : Type} [Countable ι] {F : ι → Diagram.{v} n ⥤ SSet.{v}}
    (hF : ∀ i, IsSupportedSpace (F i)) : IsSupportedSpace (piSpace F) := by
  intro P hP
  refine IsSupported.of_components (Ψ := fun i => homsFrom P (F i)) (fun i => hF i P hP)
    (fun i =>
      { app := fun X => ↾fun a : P ⟶ ∏ᶜ fun j => (F j).obj X =>
          a ≫ Limits.Pi.π (fun j => (F j).obj X) i
        naturality := fun X Y α => ConcreteCategory.hom_ext _ _
          fun a : P ⟶ ∏ᶜ fun j => (F j).obj X =>
            (Category.assoc _ _ _).trans ((congrArg (a ≫ ·)
              (Limits.Pi.map_π (fun j => (F j).map α) i)).trans (Category.assoc _ _ _).symm) })
    (fun X a b h => Pi.hom_ext _ _ h) ?_
  intro X Y α _ a ha
  choose y hy using ha
  refine ⟨Limits.Pi.lift y, Pi.hom_ext _ _ fun i => ?_⟩
  change (Limits.Pi.lift y ≫ Limits.Pi.map _) ≫ Limits.Pi.π _ i = _
  rw [Category.assoc, Limits.Pi.map_π, Limits.Pi.lift_π_assoc]
  exact hy i

end BraidedDualizability.FFTEngine
