/-
Homotopy fibre products over a marked space, marked with its marks.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PinnedRows

/-!
# Marked homotopy fibre products

Let `θ : E ⟶ Z` be a map out of a marked bisimplicial space and `φ : Y ⟶ Z` an equivalence on the
row of objects. The homotopy fibre product `hoPullbackRows θ φ`, whose points are a point of `E`,
a point of `Y` and a path between their images, is marked with the marks of `E`. When `φ` is full
and faithful on the row of 1-morphisms the projection to `E` is bijective on classes of arrows
there; after restricting `Y` along a component inclusion it stays injective on cells.

## Main definitions and results

* `BraidedDualizability.FramedPart.fibreMark`, `isMarked_hoPullbackRows`, `fibreMarkMap`
* `BraidedDualizability.FramedPart.fibreInclusion`, `mem_range_fibreInclusion`
* `BraidedDualizability.FramedPart.bijective_mapπ₀_hoPullbackFunctor_fst`,
  `injective_cell_fibreMarkMap`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink

namespace BraidedDualizability.FramedPart

section Row

variable {A B B' C : SimplicialObject SSet.{u}} (f : A ⟶ C) (g : B ⟶ C) (ι : B' ⟶ B)

/-- A map full and faithful on arrows pulls back to a map bijective on classes of arrows. -/
theorem bijective_mapπ₀_hoPullbackFunctor_fst (sA : IsSegalSpace A) (sB : IsSegalSpace B)
    (sC : IsSegalSpace C)
    (hg : IsHomotopyPullback (g.app (op ⦋1⦌)) (endsMap B) (endsMap C)
      (g.app (op ⦋0⦌) ⊗ₘ g.app (op ⦋0⦌)))
    (x y : ((hoPullbackFunctor f g) _⦋0⦌) _⦋0⦌) :
    Function.Bijective (SSet.mapπ₀ (mapSpace.map (hoPullbackFunctor.fst f g) x y)) := by
  let u : hoPullbackFunctor f g ⟶ hoPullbackFunctor f (𝟙 C) :=
    hoPullbackFunctor.map (𝟙 A) g (𝟙 C) ((Category.comp_id f).trans (Category.id_comp f).symm) rfl
  have e : u ≫ hoPullbackFunctor.fst f (𝟙 C) = hoPullbackFunctor.fst f g :=
    (hoPullbackFunctor.map_fst _ _ _ _ _).trans (Category.comp_id _)
  have := sA.kanComplex_obj (op ⦋0⦌); have := sA.kanComplex_obj (op ⦋1⦌)
  have := sC.kanComplex_obj (op ⦋0⦌); have := sC.kanComplex_obj (op ⦋1⦌)
  have sW := isSegalSpace_hoPullbackFunctor f g sA sC sB
  have sW' := isSegalSpace_hoPullbackFunctor f (𝟙 C) sA sC sC
  have := sW.kanComplex_obj (op ⦋0⦌); have := sW.kanComplex_obj (op ⦋1⦌)
  have := sW'.kanComplex_obj (op ⦋0⦌); have := sW'.kanComplex_obj (op ⦋1⦌)
  have := kanComplex_tensor ((hoPullbackFunctor f g) _⦋0⦌) ((hoPullbackFunctor f g) _⦋0⦌)
  have := kanComplex_tensor ((hoPullbackFunctor f (𝟙 C)) _⦋0⦌)
    ((hoPullbackFunctor f (𝟙 C)) _⦋0⦌)
  have := kanComplex_tensor (A _⦋0⦌) (A _⦋0⦌)
  have hu := isHomotopyPullback_endsMap_hoPullbackFunctor (f := f) (g := 𝟙 C) (f' := f) (g' := g)
    ((Category.comp_id f).trans (Category.id_comp f).symm) rfl sA.kanComplex_obj sC.kanComplex_obj
    sC.kanComplex_obj sA.kanComplex_obj sB.kanComplex_obj sC.kanComplex_obj
    (isHomotopyPullback_endsMap_of_isWeakEquivalence (𝟙 A) (isWeakEquivalence_id _)
      (isWeakEquivalence_id _)) hg
    (isHomotopyPullback_endsMap_of_isWeakEquivalence (𝟙 C) (isWeakEquivalence_id _)
      (isWeakEquivalence_id _))
  have hv := isHomotopyPullback_endsMap_of_isWeakEquivalence (hoPullbackFunctor.fst f (𝟙 C))
    (isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence (f.app (op ⦋0⦌))
      (g := (𝟙 C : C ⟶ C).app (op ⦋0⦌)) (isWeakEquivalence_id _))
    (isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence (f.app (op ⦋1⦌))
      (g := (𝟙 C : C ⟶ C).app (op ⦋1⦌)) (isWeakEquivalence_id _))
  have h₁ : IsWeakEquivalence (mapSpace.map u x y) :=
    isWeakEquivalence_fibre_of_isHomotopyPullback hu _ _ _ _
  have h₂ : ∀ p q, IsWeakEquivalence (mapSpace.map (hoPullbackFunctor.fst f (𝟙 C)) p q) :=
    fun _ _ => isWeakEquivalence_fibre_of_isHomotopyPullback hv _ _ _ _
  exact (congrArg (fun t => Function.Bijective (SSet.mapπ₀ (mapSpace.map t x y))) e).mp
    (bijective_mapπ₀_mapSpace_map_comp _ _ h₁.bijective_mapπ₀ (h₂ _ _).bijective_mapπ₀)

/-- Classes of arrows along a composite of a component inclusion and a map bijective on them are
injective. -/
theorem injective_mapπ₀_comp_of_componentInclusion {X X' X'' : SimplicialObject SSet.{u}}
    {u : X' ⟶ X} (hu : ∀ l, IsComponentInclusion (u.app l)) (sX : IsSegalSpace X) {v : X ⟶ X''}
    (hv : ∀ x y, Function.Bijective (SSet.mapπ₀ (mapSpace.map v x y)))
    (x y : (X' _⦋0⦌) _⦋0⦌) :
    Function.Injective (SSet.mapπ₀ (mapSpace.map (u ≫ v) x y)) := by
  have := kanComplex_mapSpace (fun n => sX.kanComplex_obj (op ⦋n⦌))
    ((u.app (op ⦋0⦌)).app (op ⦋0⦌) x) ((u.app (op ⦋0⦌)).app (op ⦋0⦌) y)
  rw [← mapSpace.map_comp]
  intro c c' e
  refine injective_mapπ₀_of_componentInclusion (isComponentInclusion_mapSpace_map hu x y)
    ((hv _ _).1 ?_)
  exact (SSet.mapπ₀_comp_apply _ _ c).symm.trans (e.trans (SSet.mapπ₀_comp_apply _ _ c'))

end Row

variable {E Y Y' Z : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : E _⦋0⦌ ⟶ discreteSpace S} {θ : E ⟶ Z} {φ : Y ⟶ Z} {ψ : Y ⟶ Z} {ι : Y' ⟶ Y}

/-- The marks of a homotopy fibre product over a marked space: those of the point of the marked
space. -/
noncomputable def fibreMark (σ : E _⦋0⦌ ⟶ discreteSpace S) (θ : E ⟶ Z) (φ : Y ⟶ Z) :
    (hoPullbackRows θ φ) _⦋0⦌ ⟶ discreteSpace S :=
  (hoPullbackRows.fst θ φ).app (op ⦋0⦌) ≫ σ

/-- A homotopy fibre product of a marked space along an equivalence on the row of objects is
marked. -/
theorem isMarked_hoPullbackRows (h : IsMarked σ) (hr : ∀ a, IsSegalSpace (Y.obj a))
    (hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)) (hrZ : ∀ a, IsSegalSpace (Z.obj a))
    (hcZ : ∀ b, IsSegalSpace (Z ⋙ (evaluation _ _).obj b))
    (h₀ : ∀ b, IsWeakEquivalence ((φ.app (op ⦋0⦌)).app b)) : IsMarked (fibreMark σ θ φ) where
  row a := isSegalSpace_hoPullbackFunctor (θ.app a) (φ.app a) (h.row a) (hrZ a) (hr a)
  column b := isSegalSpace_hoPullbackFunctor
    (Functor.whiskerRight θ ((evaluation _ _).obj b))
    (Functor.whiskerRight φ ((evaluation _ _).obj b)) (h.column b) (hcZ b) (hc b)
  mark b :=
    have := (h.row (op ⦋0⦌)).kanComplex_obj b
    have := (hr (op ⦋0⦌)).kanComplex_obj b
    have := (hrZ (op ⦋0⦌)).kanComplex_obj b
    (isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence _ (h₀ b)).comp (h.mark b)

/-- A component inclusion surjective on the row of objects followed by an equivalence there is an
equivalence there. -/
theorem isWeakEquivalence_comp_of_componentInclusion
    (hι : ∀ b, IsComponentInclusion ((ι.app (op ⦋0⦌)).app b))
    (hι₀ : ∀ b, Function.Surjective (((ι.app (op ⦋0⦌)).app b).app (op ⦋0⦌)))
    (hψ : ∀ b, IsWeakEquivalence ((ψ.app (op ⦋0⦌)).app b)) (b : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (((ι ≫ ψ).app (op ⦋0⦌)).app b) :=
  have := (hι b).isIso (hι₀ b)
  (isWeakEquivalence_of_isIso ((ι.app (op ⦋0⦌)).app b)).comp (hψ b)

/-- The projection of a marked homotopy fibre product to the marked space, with the same
marks. -/
noncomputable def fibreMarkMap (hW : IsMarked (fibreMark σ θ φ)) (h : IsMarked σ) :
    MarkMap hW h where
  space := hoPullbackRows.fst θ φ
  marks := id
  markOf_mapPoint _ := rfl

/-- A point of the marked space and one of the other space with images in one component give a
point of the homotopy fibre product. -/
theorem exists_fibrePoint (hrZ : ∀ a, IsSegalSpace (Z.obj a)) {a : ℕ} (e : levelPoint E a)
    (d : levelPoint Y a) (h : SSet.π₀.mk (mapPoint θ e) = SSet.π₀.mk (mapPoint φ d)) :
    ∃ w : levelPoint (hoPullbackRows θ φ) a,
      mapPoint (hoPullbackRows.fst θ φ) w = e ∧ mapPoint (hoPullbackRows.snd θ φ) w = d := by
  have := (hrZ (op ⦋a⦌)).kanComplex_obj (op ⦋0⦌)
  obtain ⟨c, h₀, h₁⟩ :=
    (pathSpace.exists_hom_iff_nonempty_edge _ _).2 (nonempty_edge_of_π₀_mk_eq _ h)
  refine ⟨SSet.yonedaEquiv (hoPullback.mk (f := (θ.app (op ⦋a⦌)).app (op ⦋0⦌))
    (g := (φ.app (op ⦋a⦌)).app (op ⦋0⦌)) (SSet.const e) (SSet.const d) c
    (by rw [SSet.const_comp]; exact h₀.symm) (by rw [SSet.const_comp]; exact h₁.symm)), ?_, ?_⟩
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (hoPullback.mk_fst _ _ _ _ _)).trans (SSet.yonedaEquiv_const e))
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (hoPullback.mk_snd _ _ _ _ _)).trans (SSet.yonedaEquiv_const d))

variable (θ ψ ι)

/-- The map of homotopy fibre products along a map of the second spaces. -/
noncomputable def fibreInclusion : hoPullbackRows θ (ι ≫ ψ) ⟶ hoPullbackRows θ ψ :=
  hoPullbackRows.map (𝟙 E) ι (𝟙 Z) ((Category.comp_id θ).trans (Category.id_comp θ).symm)
    (Category.comp_id _)

/-- The map along a map of the second spaces keeps the point of the marked space. -/
theorem fibreInclusion_fst :
    fibreInclusion θ ψ ι ≫ hoPullbackRows.fst θ ψ = hoPullbackRows.fst θ (ι ≫ ψ) :=
  NatTrans.ext (funext fun a => (hoPullbackFunctor.map_fst _ _ _
    (congrArg (fun t => t.app a) ((Category.comp_id θ).trans (Category.id_comp θ).symm))
    (congrArg (fun t => t.app a) (Category.comp_id (ι ≫ ψ)))).trans (Category.comp_id _))

/-- The map along a map of the second spaces moves the second points by it. -/
theorem fibreInclusion_snd :
    fibreInclusion θ ψ ι ≫ hoPullbackRows.snd θ ψ = hoPullbackRows.snd θ (ι ≫ ψ) ≫ ι :=
  NatTrans.ext (funext fun a => NatTrans.ext (funext fun b => hoPullback.map_snd _ _ _
    (congrArg (fun t => (t.app a).app b) ((Category.comp_id θ).trans (Category.id_comp θ).symm))
    (congrArg (fun t => (t.app a).app b) (Category.comp_id (ι ≫ ψ)))))

/-- Along a component inclusion the map of homotopy fibre products is one. -/
theorem isComponentInclusion_fibreInclusion
    (hι : ∀ a b, IsComponentInclusion ((ι.app a).app b)) (a b : SimplexCategoryᵒᵖ) :
    IsComponentInclusion (((fibreInclusion θ ψ ι).app a).app b) :=
  (IsComponentInclusion.of_isIso (𝟙 ((E.obj a).obj b))).hoPullback_map (hι a b)
    (.of_isIso (𝟙 ((Z.obj a).obj b)))
    (congrArg (fun t => (t.app a).app b) ((Category.comp_id θ).trans (Category.id_comp θ).symm))
    (congrArg (fun t => (t.app a).app b) (Category.comp_id (ι ≫ ψ)))

/-- A point over the part lies in the image. -/
theorem mem_range_fibreInclusion (hι : ∀ a b, IsComponentInclusion ((ι.app a).app b))
    {a b : SimplexCategoryᵒᵖ} (w : (((hoPullbackRows θ ψ).obj a).obj b) _⦋0⦌)
    (hw : (((hoPullbackRows.snd θ ψ).app a).app b).app (op ⦋0⦌) w ∈
      Set.range (((ι.app a).app b).app (op ⦋0⦌))) :
    w ∈ Set.range ((((fibreInclusion θ ψ ι).app a).app b).app (op ⦋0⦌)) := by
  obtain ⟨k, hk⟩ := IsComponentInclusion.exists_lift_hoPullback
    (.of_isIso (𝟙 ((E.obj a).obj b))) (hι a b) (.of_isIso (𝟙 ((Z.obj a).obj b)))
    (congrArg (fun t => (t.app a).app b) ((Category.comp_id θ).trans (Category.id_comp θ).symm))
    (congrArg (fun t => (t.app a).app b) (Category.comp_id (ι ≫ ψ)))
    (SSet.yonedaEquiv.symm w) (fun t => ⟨_, rfl⟩)
    (fun t => by
      erw [symm_comp_eq_const]
      exact (const_app_vertex _ t).symm ▸ hw)
  exact ⟨SSet.yonedaEquiv k, (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv hk).trans (Equiv.apply_symm_apply _ _))⟩

variable {θ ψ ι}
variable (hr : ∀ a, IsSegalSpace (Y.obj a)) (hrZ : ∀ a, IsSegalSpace (Z.obj a))
  (hψ : IsHomotopyPullback ((ψ.app (op ⦋1⦌)).app (op ⦋1⦌)) (endsMap (Y.obj (op ⦋1⦌)))
    (endsMap (Z.obj (op ⦋1⦌)))
    ((ψ.app (op ⦋1⦌)).app (op ⦋0⦌) ⊗ₘ (ψ.app (op ⦋1⦌)).app (op ⦋0⦌)))
  {h : IsMarked σ}

include hr hrZ hψ

variable (hι : ∀ a b, IsComponentInclusion ((ι.app a).app b))
  {hW : IsMarked (fibreMark σ θ (ι ≫ ψ))} {a b : MarkedBicat hW}

include hι

/-- **Injectivity.** Over a part the projection is injective on cells. -/
theorem injective_cell_fibreMarkMap (f g : MarkedArr hW a b) :
    Function.Injective fun α : f.point ⟶ g.point => (fibreMarkMap hW h).cell α :=
  (congrArg (fun t : hoPullbackRows θ (ι ≫ ψ) ⟶ E =>
    Function.Injective (SSet.mapπ₀ (mapSpace.map (t.app (op ⦋1⦌)) f.edge g.edge)))
      (fibreInclusion_fst θ ψ ι)).mp
    (injective_mapπ₀_comp_of_componentInclusion
      (isComponentInclusion_fibreInclusion θ ψ ι hι _)
      (isSegalSpace_hoPullbackFunctor _ _ (h.row _) (hrZ _) (hr _))
      (bijective_mapπ₀_hoPullbackFunctor_fst (θ.app (op ⦋1⦌)) (ψ.app (op ⦋1⦌)) (h.row _) (hr _)
        (hrZ _) hψ) f.edge g.edge)

end BraidedDualizability.FramedPart
