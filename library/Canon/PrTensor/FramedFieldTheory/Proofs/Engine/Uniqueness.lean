/-
A framed field theory is determined by its value at the point.
-/
import Canon.Bordism.Higher.CobordismHypothesis.Proofs
import Canon.Bordism.Higher.PointEvaluation
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.UnitEnds
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.HigherCat.CoherentFibration
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.KanEdge
import Canon.PrTensor.FramedFieldTheory.Proofs.Engine.Descent
import Canon.PrTensor.FramedFieldTheory.Proofs.Engine.Lift
import Canon.PrTensor.FramedFieldTheory.Proofs.Engine.Truncation

/-!
# A framed field theory is determined by its value at the point

In universe zero this is the first part of the cobordism hypothesis. A theory with values in a
larger universe factors through a small subdiagram of the truncation of its target.

## Main results

* `BraidedDualizability.FFTEngine.eq_of_evalPoint`
-/

universe v

open CategoryTheory Opposite Simplicial MonoidalCategory HigherCat HigherBord
  HigherCat.NUpleSimplicialSpace

namespace BraidedDualizability.FFTEngine

/-- A coherent transformation with all values in the image of an injective map factors through
it. -/
theorem exists_postcomp_eq {D : Type} [SmallCategory D] {F G' G : D ⥤ SSet.{v}} (β : G' ⟶ G)
    (hβ : ∀ d j, Function.Injective ((β.app d).app j)) (φ : (coherentNat F G) _⦋0⦌)
    (h : ∀ k σ j x, (φ.1 k σ).app j x ∈ Set.range ((β.app σ.right).app j)) :
    ∃ ψ : (coherentNat F G') _⦋0⦌, (coherentNat.postcomp F β).app _ ψ = φ := by
  choose y hy using h
  let ψ : CoherentFamily F G' (SSet.stdSimplex.obj ⦋0⦌ : SSet.{v}) := fun k σ =>
    { app := fun j => ↾fun x => y k σ j x
      naturality := fun j j' g => ConcreteCategory.hom_ext _ _ fun x => hβ _ _ (by
        refine (hy k σ j' _).trans ((NatTrans.naturality_apply (φ.1 k σ) g x).trans ?_)
        exact (congrArg _ (hy k σ j x).symm).trans
          (NatTrans.naturality_apply (β.app σ.right) g _).symm) }
  have hψ : ψ.postcomp β = φ.1 := funext fun k => funext fun σ =>
    SSet.hom_ext fun j => ConcreteCategory.hom_ext _ _ fun x => hy k σ j x
  refine ⟨⟨ψ, fun k l θ σ => SSet.hom_ext fun j => ConcreteCategory.hom_ext _ _ fun x =>
    hβ _ _ ?_⟩, Subtype.ext hψ⟩
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (β.naturality (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k)))))) j) _).trans ?_
  exact (congrArg _ (hy k _ j _)).trans ((ConcreteCategory.congr_hom
    (NatTrans.congr_app (φ.2 k l θ σ) j) x).trans (hy l σ j _).symm)

/-- Fully dualizable objects joined by an edge are joined among the fully dualizable ones. -/
theorem nonempty_edge_fullyDualizableCore {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{v} n}
    (hC : IsSymmetricMonoidalComplete C) (a b : (fullyDualizableCore C hC : SSet.{v}) _⦋0⦌)
    (h : Nonempty (SSet.Edge ((fullyDualizableCore C hC).ι.app _ a)
      ((fullyDualizableCore C hC).ι.app _ b))) : Nonempty (SSet.Edge a b) := by
  obtain ⟨e⟩ := h
  refine ⟨SSet.Edge.mk ⟨e.edge, fun w => ?_⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)⟩
  have ha : IsFullyDualizable C a.1 := by simpa using a.2 (𝟙 _)
  have hb : IsFullyDualizable C b.1 := by simpa using b.2 (𝟙 _)
  obtain ⟨i, rfl⟩ : ∃ i : Fin 2, w = SimplexCategory.δ i := by
    obtain ⟨i, rfl⟩ : ∃ i : Fin 2, w = SimplexCategory.const ⦋0⦌ ⦋1⦌ i :=
      ⟨w.toOrderHom 0, SimplexCategory.eq_const_of_zero w⟩
    fin_cases i
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  fin_cases i
  · exact e.tgt_eq.symm ▸ hb
  · exact e.src_eq.symm ▸ ha

/-- In universe zero theories with joined values at the point are joined. -/
theorem nonempty_edge_of_evalPoint {n : ℕ} (hn : 1 ≤ n)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (hC : IsSymmetricMonoidalComplete C)
    (w w' : (symmMonoidalFun (PBordFrGamma n n) C).Obj)
    (h : Nonempty (SSet.Edge ((PBordFrGamma.evalPoint n C).app (op ⦋0⦌) w)
      ((PBordFrGamma.evalPoint n C).app (op ⦋0⦌) w'))) :
    Nonempty (SSet.Edge (X := (symmMonoidalFun (PBordFrGamma n n) C).core) w w') := by
  obtain ⟨φ, hφ, hw⟩ := ((cobordism_hypothesis_framed_proved n C hC).1 hn).2
  have hφ' : ∀ z, (fullyDualizableCore C hC).ι.app _ (φ.app (op ⦋0⦌) z) =
      (PBordFrGamma.evalPoint n C).app (op ⦋0⦌) z := fun z =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hφ _) z
  rw [← hφ' w, ← hφ' w'] at h
  obtain ⟨e⟩ := nonempty_edge_fullyDualizableCore hC _ _ h
  have : SSet.KanComplex (symmMonoidalFun (PBordFrGamma n n) C).core :=
    coherentNat.kanComplex_of_kanComplex fun d => (hC.2 d.1).2.1 d.2.unop
  exact nonempty_edge_of_π₀_mk_eq _ (hw.bijective_mapπ₀.1
    ((SSet.mapπ₀_mk _ _).trans ((SSet.π₀.sound e).trans (SSet.mapπ₀_mk _ _).symm)))

/-- An edge in universe zero is one in the larger universe. -/
theorem π₀_mk_up_eq {K : SSet.{0}} {a b : K _⦋0⦌} (h : Nonempty (SSet.Edge a b)) :
    SSet.π₀.mk (X := SSet.uliftFunctor.{v, 0}.obj K) (ULift.up a) =
      SSet.π₀.mk (X := SSet.uliftFunctor.{v, 0}.obj K) (ULift.up b) := by
  obtain ⟨e⟩ := h
  exact SSet.π₀.sound (SSet.Edge.mk (X := SSet.uliftFunctor.{v, 0}.obj K) (ULift.up e.edge)
    (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq))

/-- Evaluation commutes with a map of targets. -/
theorem postcomp_evalObj {n : ℕ} {P C C' : SegalGamma ⥤ NUpleSimplicialSpace.{v} n} (ε : C ⟶ C')
    (p : (P.obj (1 : ℕ)).Obj) :
    (coherentNat.postcomp _ (Functor.uncurry.map ε) :
        (symmMonoidalFun P C).core ⟶ (symmMonoidalFun P C').core) ≫
          symmMonoidalFun.evalObj C' p =
      symmMonoidalFun.evalObj C p ≫ (ε.app (1 : ℕ)).app (op (zeroIndex n)) := by
  rw [symmMonoidalFun.evalObj_eq, symmMonoidalFun.evalObj_eq]
  exact coherentNat.postcomp_evalAt _ _ _

/-- The values of a theory on lifted framed bordisms form a small set. -/
theorem small_values {n : ℕ} {P : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} {T : Diagram.{v} n}
    (W : (symmMonoidalFun (liftGamma.{v} P) T).Obj) :
    Small.{0} (Set.range fun a : Σ k : ℕ, Σ σ : ComposableArrows (Index n) k,
      Σ j : SimplexCategoryᵒᵖ, ((sourceDiagram (liftGamma.{v} P)).obj σ.left ⊗
        (Δ[k] : SSet.{v}) ⊗ (Δ[0] : SSet.{v})).obj j =>
      (⟨((a.2.1.right.1, a.2.1.right.2), a.2.2.1),
        (W.1 a.1 a.2.1).app a.2.2.1 a.2.2.2⟩ : El T)) := by
  have : ∀ (k : ℕ) (σ : ComposableArrows (Index n) k) (j : SimplexCategoryᵒᵖ),
      Small.{0} (((sourceDiagram (liftGamma.{v} P)).obj σ.left ⊗
        (Δ[k] : SSet.{v}) ⊗ (Δ[0] : SSet.{v})).obj j) := fun k σ j => by
    have : Small.{0} ((SSet.uliftFunctor.{v, 0}.obj ((P.obj σ.left.1).obj σ.left.2)).obj j) :=
      inferInstanceAs (Small.{0} (ULift.{v} (((P.obj σ.left.1).obj σ.left.2).obj j)))
    have : Small.{0} ((((NUpleSimplicialSpace.cell.{v} n).obj (zeroIndex n)).obj σ.left.2).obj j) :=
      have := subsingleton_cellZero.{v} n σ.left.2 j
      inferInstance
    have := CobordismGeneral.Localisation.small_stdSimplex_obj.{v} ⦋k⦌ j
    have := CobordismGeneral.Localisation.small_stdSimplex_obj.{v} ⦋0⦌ j
    exact inferInstanceAs (Small.{0}
      (((SSet.uliftFunctor.{v, 0}.obj ((P.obj σ.left.1).obj σ.left.2)).obj j ×
        (((NUpleSimplicialSpace.cell.{v} n).obj (zeroIndex n)).obj σ.left.2).obj j) ×
          (Δ[k] : SSet.{v}).obj j × (Δ[0] : SSet.{v}).obj j))
  exact small_range _

/-- In a lifted target theories with joined values at the point are joined. -/
theorem π₀_mk_eq_of_evalPoint_lift {n : ℕ} (hn : 1 ≤ n) {C : Diagram.{0} n}
    (hC : IsSymmetricMonoidalComplete C)
    (W W' : (symmMonoidalFun (liftGamma.{v} (PBordFrGamma n n)) (liftGamma.{v} C)).Obj)
    (h : Nonempty (SSet.Edge (X := ((liftGamma.{v} C).obj (1 : ℕ)).core)
      ((symmMonoidalFun.evalObj (liftGamma.{v} C) (ULift.up (PBordFrGamma.point n))).app (op ⦋0⦌) W)
      ((symmMonoidalFun.evalObj (liftGamma.{v} C) (ULift.up (PBordFrGamma.point n))).app
        (op ⦋0⦌) W'))) :
    SSet.π₀.mk (X := (symmMonoidalFun (liftGamma.{v} (PBordFrGamma n n)) (liftGamma C)).core) W =
      SSet.π₀.mk (X := (symmMonoidalFun (liftGamma.{v} (PBordFrGamma n n)) (liftGamma C)).core)
        W' := by
  let κ := liftCore.{v} (PBordFrGamma n n) C
  have hs : Function.Surjective (κ.app (op ⦋0⦌)) :=
    ((CategoryTheory.isIso_iff_bijective _).1 inferInstance).2
  obtain ⟨⟨w⟩, rfl⟩ := hs W
  obtain ⟨⟨w'⟩, rfl⟩ := hs W'
  have hw : ∀ z, (symmMonoidalFun.evalObj (liftGamma.{v} C)
        (ULift.up (PBordFrGamma.point n))).app (op ⦋0⦌) (κ.app (op ⦋0⦌) (ULift.up z :
        (SSet.uliftFunctor.{v, 0}.obj (symmMonoidalFun (PBordFrGamma n n) C).core) _⦋0⦌)) =
      ULift.up ((PBordFrGamma.evalPoint n C).app (op ⦋0⦌) z) := fun z =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (liftCore_evalObj (PBordFrGamma n n) C
      (PBordFrGamma.point n)) (op ⦋0⦌)) (ULift.up z :
        (SSet.uliftFunctor.{v, 0}.obj (symmMonoidalFun (PBordFrGamma n n) C).core) _⦋0⦌)
  rw [hw, hw] at h
  obtain ⟨e⟩ := h
  have hw₀ : Nonempty (SSet.Edge ((PBordFrGamma.evalPoint n C).app (op ⦋0⦌) w)
      ((PBordFrGamma.evalPoint n C).app (op ⦋0⦌) w')) :=
    ⟨SSet.Edge.mk e.edge.down (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq)⟩
  exact (SSet.mapπ₀_mk κ _).symm.trans ((congrArg (SSet.mapπ₀ κ)
    (π₀_mk_up_eq.{v} (nonempty_edge_of_evalPoint hn hC w w' hw₀))).trans (SSet.mapπ₀_mk κ _))

/-- A simplex among the images under a map of diagrams is an image. -/
theorem mem_range_of_elMap {n : ℕ} {X Y : Diagram.{v} n} (ι : Y ⟶ X) {m : SegalGamma}
    {K : (Fin n → SimplexCategory)ᵒᵖ} {q : SimplexCategoryᵒᵖ}
    {x : ((X.obj m).obj K).obj q} (h : (⟨((m, K), q), x⟩ : El X) ∈ Set.range (elMap ι)) :
    x ∈ Set.range (((ι.app m).app K).app q) := by
  obtain ⟨⟨d, y⟩, hy⟩ := h
  obtain ⟨rfl, hy⟩ := Sigma.mk.inj_iff.1 hy
  exact ⟨y, eq_of_heq hy⟩

/-- Into a symmetric monoidal complete space, theories with joined values at the point are
joined. -/
theorem π₀_mk_eq_of_evalPoint_obj {n : ℕ} (hn : 1 ≤ n) {T : Diagram.{v} n}
    (hT : IsSymmetricMonoidalComplete T)
    (W W' : (symmMonoidalFun (liftGamma.{v} (PBordFrGamma n n)) T).Obj)
    (h : SSet.π₀.mk (X := (T.obj (1 : ℕ)).core)
        ((symmMonoidalFun.evalObj T (ULift.up (PBordFrGamma.point n))).app (op ⦋0⦌) W) =
      SSet.π₀.mk (X := (T.obj (1 : ℕ)).core)
        ((symmMonoidalFun.evalObj T (ULift.up (PBordFrGamma.point n))).app (op ⦋0⦌) W')) :
    SSet.π₀.mk (X := (symmMonoidalFun (liftGamma.{v} (PBordFrGamma n n)) T).core) W =
      SSet.π₀.mk (X := (symmMonoidalFun (liftGamma.{v} (PBordFrGamma n n)) T).core) W' := by
  have : SSet.KanComplex (T.obj (1 : ℕ)).core := (hT.2 (1 : ℕ)).2.1 (zeroIndex n)
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ h
  have := small_values W
  have := small_values W'
  let x : El T := ⟨((((1 : ℕ) : SegalGamma), op (zeroIndex n)), op ⦋1⦌), e.edge⟩
  obtain ⟨C, ι, hι, hS, hC, -⟩ := exists_pure_descent (insert x ((Set.range fun a :
      Σ k : ℕ, Σ σ : ComposableArrows (Index n) k, Σ j : SimplexCategoryᵒᵖ,
        ((sourceDiagram (liftGamma.{v} (PBordFrGamma n n))).obj σ.left ⊗
          (Δ[k] : SSet.{v}) ⊗ (Δ[0] : SSet.{v})).obj j =>
      (⟨((a.2.1.right.1, a.2.1.right.2), a.2.2.1),
        (W.1 a.1 a.2.1).app a.2.2.1 a.2.2.2⟩ : El T)) ∪ Set.range fun a :
      Σ k : ℕ, Σ σ : ComposableArrows (Index n) k, Σ j : SimplexCategoryᵒᵖ,
        ((sourceDiagram (liftGamma.{v} (PBordFrGamma n n))).obj σ.left ⊗
          (Δ[k] : SSet.{v}) ⊗ (Δ[0] : SSet.{v})).obj j =>
      (⟨((a.2.1.right.1, a.2.1.right.2), a.2.2.1),
        (W'.1 a.1 a.2.1).app a.2.2.1 a.2.2.2⟩ : El T)))
  have hβ : ∀ d j, Function.Injective (((Functor.uncurry.map ι).app d).app j) :=
    fun d j => hι d.1 d.2 j
  obtain ⟨W₀, rfl⟩ := exists_postcomp_eq _ hβ W fun k σ j a =>
    mem_range_of_elMap ι (m := σ.right.1) (K := σ.right.2)
      (hS (Or.inr (Or.inl ⟨⟨k, σ, j, a⟩, rfl⟩)))
  obtain ⟨W₀', rfl⟩ := exists_postcomp_eq _ hβ W' fun k σ j a =>
    mem_range_of_elMap ι (m := σ.right.1) (K := σ.right.2)
      (hS (Or.inr (Or.inr ⟨⟨k, σ, j, a⟩, rfl⟩)))
  let p : ((liftGamma.{v} (PBordFrGamma n n)).obj (1 : ℕ)).Obj :=
    ULift.up (PBordFrGamma.point n)
  have hev : ∀ V, (symmMonoidalFun.evalObj T p).app (op ⦋0⦌)
      ((coherentNat.postcomp _ (Functor.uncurry.map ι)).app (op ⦋0⦌) V) =
      ((ι.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌)
        ((symmMonoidalFun.evalObj (liftGamma.{v} C) p).app (op ⦋0⦌) V) := fun V =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (postcomp_evalObj ι p) (op ⦋0⦌)) V
  obtain ⟨y, hy⟩ := mem_range_of_elMap ι (hS (Or.inl rfl))
  have h₀ : Nonempty (SSet.Edge (X := ((liftGamma.{v} C).obj (1 : ℕ)).core)
      ((symmMonoidalFun.evalObj (liftGamma.{v} C) p).app (op ⦋0⦌) W₀)
      ((symmMonoidalFun.evalObj (liftGamma.{v} C) p).app (op ⦋0⦌) W₀')) := by
    refine ⟨SSet.Edge.mk y (hι _ _ _ ?_) (hι _ _ _ ?_)⟩
    · exact (NatTrans.naturality_apply _ _ _).trans ((congrArg _ hy).trans
        (e.src_eq.trans (hev W₀)))
    · exact (NatTrans.naturality_apply _ _ _).trans ((congrArg _ hy).trans
        (e.tgt_eq.trans (hev W₀')))
  exact (SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ _)
    (π₀_mk_eq_of_evalPoint_lift hn (hC hT) W₀ W₀' h₀)).trans (SSet.mapπ₀_mk _ _))

section Truncated

variable {n : ℕ} {X : SegalGamma ⥤ NUpleSimplicialSpace.{v} n}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} (n + 1)}

/-- Maps out of an extension are joined when their maps into the truncation are. -/
theorem π₀_mk_eq_of_up (Z Z' : (symmMonoidalFun (X ⋙ extensionFunctor n) A).Obj)
    (h : SSet.π₀.mk (X := (symmMonoidalFun X (trunc A)).core)
        ((up (X := X) (A := A)).app (op ⦋0⦌) Z) =
      SSet.π₀.mk (X := (symmMonoidalFun X (trunc A)).core)
        ((up (X := X) (A := A)).app (op ⦋0⦌) Z')) :
    SSet.π₀.mk (X := (symmMonoidalFun (X ⋙ extensionFunctor n) A).core) Z =
      SSet.π₀.mk (X := (symmMonoidalFun (X ⋙ extensionFunctor n) A).core) Z' :=
  (π₀_mk_down_up Z).symm.trans (((SSet.mapπ₀_mk _ _).symm.trans
    ((congrArg (SSet.mapπ₀ (down (X := X) (A := A))) h).trans (SSet.mapπ₀_mk _ _))).trans
      (π₀_mk_down_up Z'))

/-- Values of maps into the truncation are joined when those of the maps out of the extension
are. -/
theorem π₀_mk_evalObj_up (p : (X.obj (1 : ℕ)).Obj)
    (Z Z' : (symmMonoidalFun (X ⋙ extensionFunctor n) A).Obj)
    (h : SSet.π₀.mk (X := (A.obj (1 : ℕ)).core)
        ((symmMonoidalFun.evalObj (A := X ⋙ extensionFunctor n) A p).app (op ⦋0⦌) Z) =
      SSet.π₀.mk (X := (A.obj (1 : ℕ)).core)
        ((symmMonoidalFun.evalObj (A := X ⋙ extensionFunctor n) A p).app (op ⦋0⦌) Z')) :
    SSet.π₀.mk (X := ((trunc A).obj (1 : ℕ)).core) ((symmMonoidalFun.evalObj (trunc A) p).app
        (op ⦋0⦌) ((up (X := X) (A := A)).app (op ⦋0⦌) Z)) =
      SSet.π₀.mk (X := ((trunc A).obj (1 : ℕ)).core) ((symmMonoidalFun.evalObj (trunc A) p).app
        (op ⦋0⦌) ((up (X := X) (A := A)).app (op ⦋0⦌) Z')) := by
  have hu := fun V : (symmMonoidalFun (X ⋙ extensionFunctor n) A).Obj =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (up_evalObj (X := X) (A := A) p) (op ⦋0⦌)) V
  have : IsIso (fromTrunc A) := isIso_fromTrunc A
  refine (isWeakEquivalence_of_isIso (fromTrunc A)).bijective_mapπ₀.1 ?_
  exact (SSet.mapπ₀_mk _ _).trans (((congrArg SSet.π₀.mk (hu Z)).trans
    (h.trans (congrArg SSet.π₀.mk (hu Z')).symm)).trans (SSet.mapπ₀_mk _ _).symm)

end Truncated

/-- **A theory is determined by its value at the point**, with values in any universe in a
symmetric monoidal complete space of one direction more. -/
theorem π₀_mk_eq_of_evalPoint {n : ℕ} (hn : 1 ≤ n)
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} (n + 1)} (hA : IsSymmetricMonoidalComplete A)
    (Z Z' : (symmMonoidalFun (liftGamma.{v} (PBordFrGamma n n) ⋙ extensionFunctor n) A).Obj)
    (h : IsEquivalentObj (A.obj (1 : ℕ))
      ((symmMonoidalFun.evalObj A (ULift.up (PBordFrGamma.point n))).app (op ⦋0⦌) Z)
      ((symmMonoidalFun.evalObj A (ULift.up (PBordFrGamma.point n))).app (op ⦋0⦌) Z')) :
    SSet.π₀.mk (X := (symmMonoidalFun
        (liftGamma.{v} (PBordFrGamma n n) ⋙ extensionFunctor n) A).core) Z =
      SSet.π₀.mk (X := (symmMonoidalFun
        (liftGamma.{v} (PBordFrGamma n n) ⋙ extensionFunctor n) A).core) Z' :=
  π₀_mk_eq_of_up Z Z' (π₀_mk_eq_of_evalPoint_obj hn
    (BraidedDualizability.isSymmetricMonoidalComplete_comp_truncation hA) _ _
    (π₀_mk_evalObj_up (X := liftGamma.{v} (PBordFrGamma n n))
      (ULift.up (PBordFrGamma.point n)) Z Z'
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 (1 : ℕ)) _ _).1 h)))

/-- **A theory is determined up to equivalence by its value at the point.** -/
theorem eq_of_evalPoint {n : ℕ} (hn : 1 ≤ n)
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} (n + 1)} (hA : IsSymmetricMonoidalComplete A)
    (Z Z' : (symmMonoidalFun (liftGamma.{v} (PBordFrGamma n n) ⋙ extensionFunctor n) A).Obj)
    (h : IsEquivalentObj (A.obj (1 : ℕ))
      ((symmMonoidalFun.evalObj A (ULift.up (PBordFrGamma.point n))).app (op ⦋0⦌) Z)
      ((symmMonoidalFun.evalObj A (ULift.up (PBordFrGamma.point n))).app (op ⦋0⦌) Z')) :
    IsEquivalentObj (symmMonoidalFun (liftGamma.{v} (PBordFrGamma n n) ⋙ extensionFunctor n) A)
      Z Z' := by
  have : SSet.KanComplex ((symmMonoidalFun
      (liftGamma.{v} (PBordFrGamma n n) ⋙ extensionFunctor n) A).obj (op (zeroIndex (n + 1)))) :=
    coherentNat.kanComplex_of_kanComplex fun d => (hA.2 d.1).2.1 d.2.unop
  exact isEquivalentObj_of_nonempty_edge _
    (nonempty_edge_of_π₀_mk_eq _ (π₀_mk_eq_of_evalPoint hn hA Z Z' h))

end BraidedDualizability.FFTEngine
