import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.PathHom
import Canon.PrTensor.Presentation.Proofs.Model4.Small.HoSmall
import Canon.PrTensor.Presentation.Proofs.Model4.Small.Hull

/-!
# Homotopy fibre products of homotopically small Kan complexes

A homotopically small Kan complex has a small subcomplex including by a weak equivalence and
containing any given small family of simplices. Hence homotopy fibre products of homotopically
small Kan complexes are homotopically small.

## Main results

* `BraidedDualizability.BrTensModel.Small.exists_smallModel`
* `BraidedDualizability.BrTensModel.Small.IsHoSmall.hoPullback`
* `BraidedDualizability.BrTensModel.Small.IsHoSmall.tensor`
* `BraidedDualizability.BrTensModel.Small.isHoSmall_discrete`
-/

universe w v

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

namespace BraidedDualizability.BrTensModel.Small

variable {X Y Z : SSet.{v}}

/-- A homotopically small Kan complex has a Kan subcomplex with small sets of simplices that
contains given small sets of simplices and includes by a weak homotopy equivalence. -/
theorem exists_smallModel [SSet.KanComplex X] (hX : IsHoSmall.{w} X)
    (T : ∀ m, Set (X.obj m)) (hT : ∀ m, _root_.Small.{w} (T m)) :
    ∃ E : X.Subcomplex, (∀ m, _root_.Small.{w} (E.obj m)) ∧ (∀ m, T m ⊆ E.obj m) ∧
      SSet.KanComplex (E : SSet.{v}) ∧ HigherCat.IsWeakEquivalence E.ι := by
  let D : Discrete PUnit.{1} ⥤ SSet.{v} := (Functor.const _).obj X
  have : ∀ j, SSet.KanComplex (D.obj j) := fun _ => inferInstanceAs (SSet.KanComplex X)
  obtain ⟨K, hK, hTK, hKan, hι⟩ := exists_hull (D := D) (fun _ => hX) (fun _ m => T m)
    (fun _ m => hT m)
  exact ⟨K.sub ⟨⟨⟩⟩, hK _, fun m => hTK _ m, hKan _, hι _⟩

/-- The homotopy fibre product of homotopically small Kan complexes is homotopically small. -/
theorem IsHoSmall.hoPullback [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z]
    (hX : IsHoSmall.{w} X) (hY : IsHoSmall.{w} Y) (hZ : IsHoSmall.{w} Z) (f : X ⟶ Z)
    (g : Y ⟶ Z) : IsHoSmall.{w} (HigherCat.hoPullback f g) := by
  obtain ⟨A, hA, -, hAK, hAι⟩ := exists_smallModel hX (fun _ => ∅) fun _ =>
    inferInstanceAs (_root_.Small.{w} (∅ : Set _))
  obtain ⟨B, hB, -, hBK, hBι⟩ := exists_smallModel hY (fun _ => ∅) fun _ =>
    inferInstanceAs (_root_.Small.{w} (∅ : Set _))
  have : ∀ m, _root_.Small.{w} (A.obj m) := hA
  have : ∀ m, _root_.Small.{w} (B.obj m) := hB
  obtain ⟨C, hC, hTC, hCK, hCι⟩ := exists_smallModel hZ
    (fun m => (f.app m) '' A.obj m ∪ (g.app m) '' B.obj m) fun m => inferInstance
  let f' : (A : SSet.{v}) ⟶ C := Subfunctor.lift (A.ι ≫ f) (by
    rintro m _ ⟨x, rfl⟩
    exact hTC m (Or.inl ⟨x.1, x.2, rfl⟩))
  let g' : (B : SSet.{v}) ⟶ C := Subfunctor.lift (B.ι ≫ g) (by
    rintro m _ ⟨x, rfl⟩
    exact hTC m (Or.inr ⟨x.1, x.2, rfl⟩))
  have := kanComplex_hoPullback f' g'
  have := kanComplex_hoPullback f g
  refine (isHoSmall_congr (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hAι hBι hCι
    (f := f') (g := g') (f' := f) (g' := g) rfl rfl)).1 (isHoSmall_of_small fun n => ?_)
  have : ∀ m, _root_.Small.{w} (C.obj m) := hC
  have : _root_.Small.{w} ((Δ[1] : SSet.{v}) ⊗ Δ[n] ⟶ (C : SSet.{v})) :=
    small_of_injective (β := ∀ m, ((Δ[1] : SSet.{v}) ⊗ Δ[n]).obj m → C.obj m)
      (f := fun p m x => p.app m x) fun p p' h => by
        ext m x
        exact congrFun (congrFun h m) x
  refine small_of_injective (β := A.obj (op ⦋n⦌) × B.obj (op ⦋n⦌) ×
      ((Δ[1] : SSet.{v}) ⊗ Δ[n] ⟶ (C : SSet.{v})))
    (f := fun s => ((hoPullback.fst f' g').app _ s, (hoPullback.snd f' g').app _ s,
      MonoidalClosed.uncurry (SSet.yonedaEquiv.symm s ≫ hoPullback.path f' g'))) fun s s' h => ?_
  apply SSet.yonedaEquiv.symm.injective
  have hh := Prod.ext_iff.1 h
  have hh' := Prod.ext_iff.1 hh.2
  have key : ∀ {W : SSet.{v}} (φ : HigherCat.hoPullback f' g' ⟶ W),
      SSet.yonedaEquiv.symm s ≫ φ = SSet.yonedaEquiv.symm (φ.app _ s) ∧
      SSet.yonedaEquiv.symm s' ≫ φ = SSet.yonedaEquiv.symm (φ.app _ s') := fun φ =>
    ⟨SSet.yonedaEquiv_symm_comp _ _, SSet.yonedaEquiv_symm_comp _ _⟩
  refine hoPullback.hom_ext ?_ ?_ (MonoidalClosed.uncurry_injective hh'.2)
  · rw [(key _).1, (key _).2]
    exact congrArg _ hh.1
  · rw [(key _).1, (key _).2]
    exact congrArg _ hh'.1

/-- A discrete simplicial set on a small type is homotopically small. -/
theorem isHoSmall_discrete (S : Type v) [_root_.Small.{w} S] :
    IsHoSmall.{w} ((SimplicialObject.const (Type v)).obj S : SSet.{v}) :=
  isHoSmall_of_small fun _ => inferInstanceAs (_root_.Small.{w} S)

/-- The product of two homotopically small Kan complexes is homotopically small. -/
theorem IsHoSmall.tensor [SSet.KanComplex X] [SSet.KanComplex Y] (hX : IsHoSmall.{w} X)
    (hY : IsHoSmall.{w} Y) : IsHoSmall.{w} (X ⊗ Y) := by
  refine isHoSmall_iff.2 fun n b => ?_
  obtain ⟨R, hR, -, hR'⟩ := isHoSmall_iff.1 hX n (b ≫ fst X Y)
  obtain ⟨S, hS, -, hS'⟩ := isHoSmall_iff.1 hY n (b ≫ snd X Y)
  have := kanComplex_tensor X Y
  refine exists_small_representatives (S := R × S)
    (fun e s => RelHomotopic ∂Δ[n].ι (s.1 : Δ[n] ⟶ X) (e ≫ fst X Y) ∧
      RelHomotopic ∂Δ[n].ι (s.2 : Δ[n] ⟶ Y) (e ≫ snd X Y)) ?_ ?_
  · intro e he
    obtain ⟨r, hr, hre⟩ := hR' (e ≫ fst X Y) (by rw [reassoc_of% he])
    obtain ⟨s, hs, hse⟩ := hS' (e ≫ snd X Y) (by rw [reassoc_of% he])
    exact ⟨(⟨r, hr⟩, ⟨s, hs⟩), hre, hse⟩
  · rintro e e' - - s ⟨h₁, h₂⟩ ⟨h₁', h₂'⟩
    obtain ⟨H, H₀, H₁, Hr⟩ := h₁.symm.trans h₁'
    obtain ⟨G, G₀, G₁, Gr⟩ := h₂.symm.trans h₂'
    refine ⟨lift H G, ?_, ?_, ?_⟩
    · ext : 1
      · simpa using H₀
      · simpa using G₀
    · ext : 1
      · simpa using H₁
      · simpa using G₁
    · ext : 1
      · simpa using Hr
      · simpa using Gr

end BraidedDualizability.BrTensModel.Small
