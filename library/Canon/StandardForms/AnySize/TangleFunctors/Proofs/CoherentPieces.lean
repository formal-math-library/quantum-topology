import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Comparison.UliftWeakEquivalence
import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Criterion
import Canon.Lemmas.CobordismGeneral.Localisation.SmallUniverse
import Canon.Lemmas.HigherCat.UnderlyingSegalGlobular
import Canon.Lemmas.StandardForms.AnySize.CoherentHomLift

/-!
# Coherent transformations into a large diagram are decided on small pieces

The homotopy coherent transformations out of a lifted small diagram into a diagram of any universe
use only a small part of the target at a time.  So what the small diagrams inside the target say of
them holds for the whole target: that they are essentially constant, and that evaluation at a
vertex is a weak equivalence.

## Main definitions

* `StandardForms.AnySize.LiftedPiece T Z`: the small diagram `Z` is a part of the target that
  contains the simplices in `T`.

## Main results

* `StandardForms.AnySize.isEssentiallyConstant_coherentHom_of_liftedPieces`
* `StandardForms.AnySize.isWeakEquivalence_evalAt_of_liftedPieces`
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat
open CobordismGeneral.Localisation CobordismLurie.AnyUniverse

noncomputable section

namespace StandardForms.AnySize

variable {D : Type} [SmallCategory D]

/-- The simplices of a diagram of simplicial sets, at all levels. -/
abbrev DiagramSimplex (G : D ⥤ SSet.{w}) : Type w :=
  Σ (d : D) (m : SimplexCategoryᵒᵖ), (G.obj d).obj m

variable {G : D ⥤ SSet.{w}} {T : Set (DiagramSimplex G)} {Z : D ⥤ SSet.{0}}

/-- The small diagram `Z` as a piece of a large diagram that contains the simplices in `T`: an
injective map from the lift of `Z` whose image contains `T`. -/
structure LiftedPiece (T : Set (DiagramSimplex G)) (Z : D ⥤ SSet.{0}) where
  /-- The map from the lift to the large diagram. -/
  incl : Z ⋙ SSet.uliftFunctor.{w, 0} ⟶ G
  /-- The map is injective at every level. -/
  mono (d : D) : Mono (incl.app d)
  /-- Its image contains the given simplices. -/
  mem_range : ∀ t ∈ T, t.2.2 ∈ (SSet.Subcomplex.range (incl.app t.1)).obj t.2.1

/-- A map to a level of a large diagram with values in a small piece comes from that piece. -/
theorem LiftedPiece.exists_comp_eq (S : LiftedPiece T Z) {K : SSet.{w}} {d : D} (t : K ⟶ G.obj d)
    (h : ∀ m (a : K.obj m), (⟨d, m, t.app m a⟩ : DiagramSimplex G) ∈ T) :
    ∃ t' : K ⟶ (Z ⋙ SSet.uliftFunctor.{w, 0}).obj d, t' ≫ S.incl.app d = t := by
  have := S.mono d
  refine ⟨SSet.Subcomplex.lift t (B := SSet.Subcomplex.range (S.incl.app d)) ?_ ≫
    inv (SSet.Subcomplex.toRange (S.incl.app d)), ?_⟩
  · rintro m _ ⟨a, rfl⟩
    exact S.mem_range _ (h m a)
  · rw [Category.assoc, (IsIso.inv_comp_eq _).2 (SSet.Subcomplex.toRange_ι _).symm]
    rfl

/-- A map from a small simplicial set to the coherent transformations out of a small diagram comes
from each small piece of the target with a certain small set of simplices. -/
theorem exists_liftedPiece_support {A : D ⥤ SSet.{w}} (hA : ∀ d m, Small.{0} ((A.obj d).obj m))
    {K : SSet.{w}} (hK : ∀ m, Small.{0} (K.obj m)) (s : K ⟶ coherentNat A G) :
    ∃ T : Set (DiagramSimplex G), Small.{0} T ∧ ∀ T' Z, T ⊆ T' → ∀ S : LiftedPiece T' Z,
      ∃ s' : K ⟶ coherentNat A _, s' ≫ coherentNat.postcomp A S.incl = s := by
  let E := Σ (m : SimplexCategoryᵒᵖ) (_ : K.obj m) (n : ℕ) (σ : ComposableArrows D n)
    (m' : SimplexCategoryᵒᵖ), (A.obj σ.left ⊗ Δ[n] ⊗ SSet.stdSimplex.obj m.unop : SSet.{w}).obj m'
  have (m : SimplexCategoryᵒᵖ) (n : ℕ) (σ : ComposableArrows D n) (m' : SimplexCategoryᵒᵖ) :
      Small.{0} ((A.obj σ.left ⊗ Δ[n] ⊗ SSet.stdSimplex.obj m.unop : SSet.{w}).obj m') :=
    have := hA σ.left m'
    have := small_stdSimplex_obj.{w} ⦋n⦌ m'
    have := small_stdSimplex_obj.{w} m.unop m'
    inferInstanceAs (Small.{0} ((A.obj σ.left).obj m' ×
      ((SSet.stdSimplex.obj ⦋n⦌ : SSet.{w}).obj m' ×
        (SSet.stdSimplex.obj m.unop : SSet.{w}).obj m')))
  refine ⟨Set.range fun e : E =>
    ⟨e.2.2.2.1.right, e.2.2.2.2.1, ((s.app e.1 e.2.1).1 e.2.2.1 e.2.2.2.1).app _ e.2.2.2.2.2⟩,
    inferInstance, fun T' Z hle S => ?_⟩
  choose φ hφ using fun m (a : K.obj m) n σ => S.exists_comp_eq ((s.app m a).1 n σ)
    fun m' z => hle ⟨⟨m, a, n, σ, m', z⟩, rfl⟩
  have := S.mono
  have hc (m) (a : K.obj m) : CoherentFamily.IsCoherent fun n σ => φ m a n σ := fun k n θ σ => by
    refine (cancel_mono (S.incl.app σ.right)).1 (Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (hφ m a n σ))).symm)
    refine Eq.trans ?_ ((s.app m a).2 k n θ σ)
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ?_))
    exact (congrArg (_ ≫ ·) (S.incl.naturality _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ G.map _) (hφ _ _ _ _)))
  refine ⟨{ app := fun m => ↾fun a => ⟨fun n σ => φ m a n σ, hc m a⟩
            naturality := fun m m' f => ConcreteCategory.hom_ext _ _ fun a => ?_ }, ?_⟩
  · refine Subtype.ext (funext fun n => funext fun σ => (cancel_mono (S.incl.app σ.right)).1 ?_)
    refine (hφ m' _ n σ).trans ((congrFun (congrFun (congrArg Subtype.val
      (NatTrans.naturality_apply s f a)) n) σ).trans ?_)
    exact (congrArg (A.obj σ.left ◁ (Δ[n] ◁ SSet.stdSimplex.map f.unop) ≫ ·)
      (hφ m a n σ).symm).trans (Category.assoc _ _ _).symm
  · exact SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun a => Subtype.ext (funext fun n =>
      funext fun σ => hφ m a n σ)

/-- **Reduction to small pieces**: a map `f` to a Kan complex from the coherent transformations out
of a small diagram into Kan levels is a weak equivalence when each small set of simplices of the
target lies in a small piece with such a map `f'`, which `f` extends injectively, and maps from
small simplicial sets to the Kan complex come from all small pieces with certain simplices. -/
theorem isWeakEquivalence_of_liftedPieces {A : D ⥤ SSet.{w}}
    (hA : ∀ d m, Small.{0} ((A.obj d).obj m)) (hG : ∀ d, SSet.KanComplex (G.obj d)) {B : SSet.{w}}
    [SSet.KanComplex B] {f : coherentNat A G ⟶ B} {B' : (D ⥤ SSet.{0}) → SSet.{w}}
    {f' : ∀ Z, coherentNat A (Z ⋙ SSet.uliftFunctor.{w, 0}) ⟶ B' Z}
    {q : ∀ T Z, LiftedPiece (G := G) T Z → (B' Z ⟶ B)}
    (e : ∀ T Z S, coherentNat.postcomp A S.incl ≫ f = f' Z ≫ q T Z S) (hq : ∀ T Z S, Mono (q T Z S))
    (hB : ∀ K : SSet.{w}, (∀ m, Small.{0} (K.obj m)) → ∀ t : K ⟶ B, ∃ T : Set (DiagramSimplex G),
      Small.{0} T ∧ ∀ T' Z, T ⊆ T' → ∀ S, ∃ t' : K ⟶ B' Z, t' ≫ q T' Z S = t)
    (h : ∀ T : Set (DiagramSimplex G), Small.{0} T → ∃ Z, Nonempty (LiftedPiece T Z) ∧
      (∀ d, SSet.KanComplex (Z.obj d)) ∧ SSet.KanComplex (B' Z) ∧ IsWeakEquivalence (f' Z)) :
    IsWeakEquivalence f := by
  have : SSet.KanComplex (coherentNat A G) := Bridge.kanComplex_coherentNat _ hG
  refine isWeakEquivalence_of_factors _ fun l σ τ w => ?_
  have hΔ : ∀ m, Small.{0} ((Δ[l] : SSet.{w}).obj m) := small_stdSimplex_obj ⦋l⦌
  obtain ⟨T₁, _, h₁⟩ := exists_liftedPiece_support hA (fun m => have := hΔ m; inferInstance) σ
  obtain ⟨T₂, _, h₂⟩ := hB _ hΔ τ
  obtain ⟨Z, ⟨S⟩, hZ, hBZ, hf⟩ := h (T₁ ∪ T₂) inferInstance
  obtain ⟨σ', rfl⟩ := h₁ _ Z Set.subset_union_left S
  obtain ⟨τ', rfl⟩ := h₂ _ Z Set.subset_union_right S
  have := hq _ Z S
  exact ⟨_, _, Bridge.kanComplex_coherentNat _
      fun d => have := hZ d; kanComplex_ulift.{w} (Z.obj d),
    hBZ, f' Z, _, q _ Z S, hf, e _ Z S, σ', τ', rfl, rfl, (cancel_mono (q _ Z S)).1 (by
      rw [Category.assoc, ← e, ← Category.assoc, w, Category.assoc])⟩

variable {n : ℕ} (P : D ⥤ (Fin n → SimplexCategory)ᵒᵖ) {F : D ⥤ SSet.{0}}

/-- A lifted diagram times a walking cell is small. -/
theorem small_tensor_cell (F : D ⥤ SSet.{0}) (k : Fin n → SimplexCategory) (d : D)
    (m : SimplexCategoryᵒᵖ) : Small.{0} ((((F ⋙ SSet.uliftFunctor.{w, 0}) ⊗
      (P ⋙ (NUpleSimplicialSpace.cell.{w} n).obj k)).obj d).obj m) :=
  inferInstanceAs (Small.{0} (ULift.{w} ((F.obj d).obj m) ×
    ULift.{w} (Quot (NUpleSimplicialSpace.CellRel (l := (P.obj d).unop) (k := k)))))

/-- **Essential constancy is decided on small pieces**: the coherent transformations out of a lifted
small diagram into Kan levels are essentially constant when each small set of simplices of the
target lies in a small piece with Kan levels for which they are. -/
theorem isEssentiallyConstant_coherentHom_of_liftedPieces (hG : ∀ d, SSet.KanComplex (G.obj d))
    (h : ∀ T : Set (DiagramSimplex G), Small.{0} T → ∃ Z, Nonempty (LiftedPiece T Z) ∧
      (∀ d, SSet.KanComplex (Z.obj d)) ∧ IsEssentiallyConstant (coherentHom P F Z)) :
    IsEssentiallyConstant (coherentHom P (F ⋙ SSet.uliftFunctor.{w, 0}) G) := fun k => by
  have : SSet.KanComplex ((coherentHom P (F ⋙ SSet.uliftFunctor.{w, 0}) G).obj (op k)) :=
    Bridge.kanComplex_coherentNat _ hG
  refine isWeakEquivalence_of_liftedPieces (small_tensor_cell P F _) hG
    (fun _ _ S => coherentNat.precomp_postcomp _ S.incl) (fun _ _ S => ?_)
    (fun _ hK t => exists_liftedPiece_support (small_tensor_cell P F _) hK t) fun T hT => ?_
  · have := S.mono
    exact ⟨fun s t e => SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun a => Subtype.ext
      (funext fun j => funext fun σ => (cancel_mono (S.incl.app σ.right)).1
        (congrArg (fun φ => (φ.app m a).1 j σ) e))⟩
  · obtain ⟨Z, hS, hZ, hc⟩ := h T hT
    exact ⟨Z, hS, hZ, Bridge.kanComplex_coherentNat _ fun d => have := hZ d; kanComplex_ulift _,
      IsEssentiallyConstant.of_iso (coherentHomLift P F Z)
        (fun k => isWeakEquivalence_uliftFunctor_map (hc k)) k⟩

/-- **That evaluation is a weak equivalence is decided on small pieces**, for the coherent
transformations out of a lifted small diagram into Kan levels. -/
theorem isWeakEquivalence_evalAt_of_liftedPieces (hG : ∀ d, SSet.KanComplex (G.obj d)) (d : D)
    (x : F.obj d _⦋0⦌)
    (h : ∀ T : Set (DiagramSimplex G), Small.{0} T → ∃ Z, Nonempty (LiftedPiece T Z) ∧
      (∀ d, SSet.KanComplex (Z.obj d)) ∧
        IsWeakEquivalence (coherentHom.evalAt P (F := F) (G := Z) d x)) :
    IsWeakEquivalence (coherentHom.evalAt P (F := F ⋙ SSet.uliftFunctor.{w, 0}) (G := G) d
      (ULift.up x)) := by
  have := hG d
  refine isWeakEquivalence_of_liftedPieces (small_tensor_cell P F _) hG
    (fun _ _ S => coherentNat.postcomp_evalAt S.incl d _) (fun _ _ S => S.mono d)
    (fun K hK t => ⟨Set.range fun p : Σ m, K.obj m => ⟨d, p.1, t.app p.1 p.2⟩, inferInstance,
      fun T' Z hle S => S.exists_comp_eq t fun m a => hle ⟨⟨m, a⟩, rfl⟩⟩) fun T hT => ?_
  obtain ⟨Z, hS, hZ, he⟩ := h T hT
  have := hZ d
  exact ⟨Z, hS, hZ, kanComplex_ulift.{w} (Z.obj d),
    IsWeakEquivalence.of_comp_left (isWeakEquivalence_of_isIso
      ((coherentHomLift.{w} P F Z).hom.app (op (zeroIndex n))))
    ((congrArg IsWeakEquivalence (coherentHomLift_evalAt P Z d x)).mpr
      (isWeakEquivalence_uliftFunctor_map he))⟩

end StandardForms.AnySize
