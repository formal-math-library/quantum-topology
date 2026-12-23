/-
Pure subdiagrams of symmetric monoidal complete Segal spaces.
-/
import Canon.HigherCat.GammaComplete
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.InvertibleComponent
import Canon.PrTensor.FramedFieldTheory.Proofs.Engine.ComponentLift

/-!
# Pure subdiagrams of symmetric monoidal complete Segal spaces

The Segal, globularity, completeness and symmetric monoidal conditions ask that natural maps of
supported constructions be weak equivalences, so they pass to pure subdiagrams.

## Main results

* `BraidedDualizability.FFTEngine.isSymmetricMonoidalComplete_sub`
-/

universe v

open CategoryTheory Opposite Simplicial HigherCat MonoidalCategory CartesianMonoidalCategory
  Limits

namespace BraidedDualizability.FFTEngine

variable {n : ℕ}

/-- The value at an object of Segal's category, as a functor of diagrams. -/
abbrev value (m : SegalGamma) : Diagram.{v} n ⥤ NUpleSimplicialSpace.{v} n :=
  (evaluation SegalGamma (NUpleSimplicialSpace.{v} n)).obj m

/-- A slice of a value, as a functor of diagrams. -/
abbrev sliceOf (m : SegalGamma) (i : Fin n) (K : Fin n → SimplexCategory) :
    Diagram.{v} n ⥤ SimplicialObject SSet.{v} :=
  value m ⋙ (Functor.whiskeringLeft _ _ SSet.{v}).obj (sliceFunctor i K).op

/-- A level of a slice, as a functor of diagrams. -/
abbrev sliceLevel (m : SegalGamma) (i : Fin n) (K : Fin n → SimplexCategory)
    (j : SimplexCategoryᵒᵖ) : Diagram.{v} n ⥤ SSet.{v} :=
  sliceOf m i K ⋙ (evaluation SimplexCategoryᵒᵖ SSet.{v}).obj j

/-- A structure map of a slice, as a natural map. -/
abbrev sliceMap (m : SegalGamma) (i : Fin n) (K : Fin n → SimplexCategory)
    {j j' : SimplexCategoryᵒᵖ} (φ : j ⟶ j') : sliceLevel.{v} m i K j ⟶ sliceLevel m i K j' :=
  Functor.whiskerLeft (sliceOf m i K) ((evaluation SimplexCategoryᵒᵖ SSet.{v}).map φ)

theorem isSupportedSpace_sliceLevel (m : SegalGamma) (i : Fin n) (K : Fin n → SimplexCategory)
    (j : SimplexCategoryᵒᵖ) : IsSupportedSpace (sliceLevel.{v} m i K j) :=
  isSupportedSpace_level m (op ((sliceFunctor i K).obj j.unop))

variable {X : Diagram.{v} n} {B : Set (El X)} (hB : IsPureSet B)

section Square

variable {F₀ F₁ F₂ F₃ : Diagram.{v} n ⥤ SSet.{v}}

include hB in
/-- A natural square of supported functors that is a homotopy pullback square of Kan complexes
at the whole diagram is one at a pure subdiagram. -/
theorem isHomotopyPullback_sub (h₀ : IsSupportedSpace F₀) (h₁ : IsSupportedSpace F₁)
    (h₂ : IsSupportedSpace F₂) (h₃ : IsSupportedSpace F₃) (a : F₀ ⟶ F₁) (b : F₀ ⟶ F₂)
    (f : F₁ ⟶ F₃) (g : F₂ ⟶ F₃) [SSet.KanComplex (F₀.obj X)] [SSet.KanComplex (F₁.obj X)]
    [SSet.KanComplex (F₂.obj X)] [SSet.KanComplex (F₃.obj X)] (w : a ≫ f = b ≫ g)
    (h : IsHomotopyPullback (a.app X) (b.app X) (f.app X) (g.app X)) :
    IsHomotopyPullback (a.app (sub B hB.isClosedSet)) (b.app (sub B hB.isClosedSet))
      (f.app (sub B hB.isClosedSet)) (g.app (sub B hB.isClosedSet)) := by
  have hw : ∀ Y, a.app Y ≫ f.app Y = b.app Y ≫ g.app Y := fun Y => NatTrans.congr_app w Y
  let τ : F₀ ⟶ hoPullbackFunctor f g :=
    { app := fun Y => hoPullback.lift (hw Y)
      naturality := fun Y Z α => by
        change F₀.map α ≫ _ = _ ≫ hoPullback.map (F₁.map α) (F₂.map α) (F₃.map α)
          (f.naturality α).symm (g.naturality α).symm
        rw [hoPullback.comp_lift]
        apply hoPullback.hom_ext
        · simp
        · simp
        · simp [pathSpace.const_map] }
  have := kanComplex_sub hB h₁
  have := kanComplex_sub hB h₂
  have := kanComplex_sub hB h₃
  have : SSet.KanComplex ((hoPullbackFunctor f g).obj X) :=
    kanComplex_hoPullback (f.app X) (g.app X)
  exact (isHomotopyPullback_iff (hw _)).2
    (isWeakEquivalence_sub hB h₀ (h₁.hoPullback h₂ h₃ f g) τ ((isHomotopyPullback_iff (hw X)).1 h))

end Square

include hB in
/-- A slice of a pure subdiagram is a Segal space when the slice of the diagram is one. -/
theorem isSegalSpace_slice_sub {m : SegalGamma} {i : Fin n} {K : Fin n → SimplexCategory}
    (h : IsSegalSpace ((X.obj m).slice i K)) :
    IsSegalSpace (((sub B hB.isClosedSet).obj m).slice i K) := by
  have : ∀ j, SSet.KanComplex ((sliceLevel m i K j).obj X) := fun ⟨⟨j⟩⟩ => h.1 j
  refine ⟨fun j => kanComplex_sub hB (isSupportedSpace_sliceLevel m i K (op ⦋j⦌)),
    fun p q => ?_⟩
  refine isHomotopyPullback_sub hB (isSupportedSpace_sliceLevel m i K _)
    (isSupportedSpace_sliceLevel m i K _) (isSupportedSpace_sliceLevel m i K _)
    (isSupportedSpace_sliceLevel m i K _)
    (sliceMap m i K (SimplexCategory.subinterval (n := p + q) 0 p (by omega)).op)
    (sliceMap m i K (SimplexCategory.subinterval (n := p + q) p q le_rfl).op)
    (sliceMap m i K (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p)).op)
    (sliceMap m i K (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0).op) ?_ (h.2 p q)
  ext Y : 2
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, evaluation_map_app, ← Functor.map_comp,
    ← op_comp]
  congr 2
  ext t : 3
  fin_cases t
  refine Fin.ext ?_
  simp [SimplexCategory.subinterval]
  show p = 0 + p
  omega

include hB in
/-- The arrows of a slice of a pure subdiagram that are invertible there form the union of
components used by completeness. -/
theorem isCompleteSegalSpace_slice_sub {m : SegalGamma} {i : Fin n} {K : Fin n → SimplexCategory}
    (h : IsCompleteSegalSpace ((X.obj m).slice i K)) :
    IsCompleteSegalSpace (((sub B hB.isClosedSet).obj m).slice i K) := by
  have hS := isSegalSpace_slice_sub hB h.1
  have : ∀ j, SSet.KanComplex ((sliceLevel m i K j).obj X) := fun ⟨⟨j⟩⟩ => h.1.1 j
  let Y := ((sub B hB.isClosedSet).obj m).slice i K
  let Z := (X.obj m).slice i K
  let α : Y ⟶ Z := (sliceOf m i K).map (subι B hB.isClosedSet)
  let c : (invSpace Y : SSet.{v}) ⟶ (invSpace Z : SSet.{v}) :=
    SSet.Subcomplex.lift ((invSpace Y).ι ≫ α.app (op ⦋1⦌)) (range_le_invSpace _ fun t =>
      (isInvertible_of_mem_invSpace t.2).map α)
  refine ⟨hS, @isWeakEquivalence_lift_sub _ _ _ hB _ _ (isSupportedSpace_sliceLevel m i K (op ⦋0⦌))
    (isSupportedSpace_sliceLevel m i K (op ⦋1⦌)) (sliceMap m i K (SimplexCategory.σ 0).op)
    _ _ (invSpace Z) (invSpace Y) (kanComplex_invSpace h.1.1) (kanComplex_invSpace hS.1) c (SSet.Subcomplex.lift_ι _ _) ?_ (toInvSpace Z) (SSet.Subcomplex.lift_ι _ _)
    (toInvSpace Y) (SSet.Subcomplex.lift_ι _ _) h.2⟩
  intro T g hg
  refine range_le_invSpace (X := ((sub B hB.isClosedSet).obj m).slice i K) g fun t => ?_
  obtain ⟨y, hy, hty⟩ := hg t
  exact (isInvertible_congr_of_π₀_mk_eq hS.1 hty).2 (isInvertible_of_mem_invSpace hy)

include hB in
/-- A level of a pure subdiagram is a Kan complex when the level of the diagram is one. -/
theorem kanComplex_obj_sub {m : SegalGamma} {K : (Fin n → SimplexCategory)ᵒᵖ}
    (h : SSet.KanComplex ((X.obj m).obj K)) :
    SSet.KanComplex (((sub B hB.isClosedSet).obj m).obj K) :=
  have : SSet.KanComplex ((level m K).obj X) := h
  kanComplex_sub hB (isSupportedSpace_level m K)

include hB in
/-- A structure map of a pure subdiagram is a weak equivalence of Kan complexes when the one of
the diagram is. -/
theorem isWeakEquivalence_map_sub {m : SegalGamma} {K L : (Fin n → SimplexCategory)ᵒᵖ} (φ : K ⟶ L)
    (hK : SSet.KanComplex ((X.obj m).obj K)) (hL : SSet.KanComplex ((X.obj m).obj L))
    (h : IsWeakEquivalence ((X.obj m).map φ)) :
    IsWeakEquivalence (((sub B hB.isClosedSet).obj m).map φ) :=
  have : SSet.KanComplex ((level m K).obj X) := hK
  have : SSet.KanComplex ((level m L).obj X) := hL
  isWeakEquivalence_sub hB (isSupportedSpace_level m K) (isSupportedSpace_level m L)
    (Functor.whiskerLeft (value m) ((evaluation _ SSet.{v}).map φ)) h

include hB in
/-- The values of a pure subdiagram are n-fold Segal spaces when those of the diagram are. -/
theorem isNFoldSegal_sub {m : SegalGamma} (hK : ∀ K, SSet.KanComplex ((X.obj m).obj K))
    (h : IsNFoldSegal (X.obj m)) : IsNFoldSegal ((sub B hB.isClosedSet).obj m) :=
  ⟨fun i K => isSegalSpace_slice_sub hB (h.1 i K), fun i K L =>
    isWeakEquivalence_map_sub hB _ (hK _) (hK _) (h.2 i K L)⟩

include hB in
/-- A pure subdiagram of a symmetric monoidal n-fold Segal space with Kan levels is one. -/
theorem isSymmetricMonoidal_sub (hK : ∀ m K, SSet.KanComplex ((X.obj m).obj K))
    (h : IsSymmetricMonoidal X) : IsSymmetricMonoidal (sub B hB.isClosedSet) := by
  refine ⟨fun m => isNFoldSegal_sub hB (hK m) (h.1 m), fun m K => ?_⟩
  let τ : level.{v} (n := n) (m : ℕ) K ⟶ piSpace fun _ : Fin m => level (1 : ℕ) K :=
    { app := fun Y => Limits.Pi.lift fun β => (Y.map (SegalGamma.segalMorphism m β)).app K
      naturality := fun Y Z α => Pi.hom_ext _ _ fun β => by
        change ((α.app _).app K ≫ _) ≫ _ = (_ ≫ Limits.Pi.map _) ≫ _
        simp only [Category.assoc, Limits.Pi.map_π, Limits.Pi.lift_π, Limits.Pi.lift_π_assoc]
        exact (congrArg (fun t => t.app K) (α.naturality _)).symm }
  have : SSet.KanComplex ((level (m : ℕ) K).obj X) := hK _ K
  have : SSet.KanComplex ((piSpace fun _ : Fin m => level.{v} (n := n) (1 : ℕ) K).obj X) :=
    @kanComplex_pi _ (fun _ : Fin m => (level.{v} (n := n) (1 : ℕ) K).obj X) fun _ => hK _ K
  exact isWeakEquivalence_sub hB (isSupportedSpace_level _ _)
    (IsSupportedSpace.pi fun _ => isSupportedSpace_level _ _) τ (h.2 m K)

include hB in
/-- The values of a pure subdiagram are complete n-fold Segal spaces when those of the diagram
are. -/
theorem isCompleteNFoldSegal_sub {m : SegalGamma} (h : IsCompleteNFoldSegal (X.obj m)) :
    IsCompleteNFoldSegal ((sub B hB.isClosedSet).obj m) :=
  ⟨isNFoldSegal_sub hB (fun K => h.2.1 K.unop) h.1,
    fun K => kanComplex_obj_sub hB (h.2.1 K),
    fun i K => isCompleteSegalSpace_slice_sub hB (h.2.2 i K)⟩

include hB in
/-- A pure subdiagram of a symmetric monoidal complete n-fold Segal space is one. -/
theorem isSymmetricMonoidalComplete_sub (h : IsSymmetricMonoidalComplete X) :
    IsSymmetricMonoidalComplete (sub B hB.isClosedSet) :=
  ⟨isSymmetricMonoidal_sub hB (fun m K => (h.2 m).2.1 K.unop) h.1,
    fun m => isCompleteNFoldSegal_sub hB (h.2 m)⟩

end BraidedDualizability.FFTEngine
