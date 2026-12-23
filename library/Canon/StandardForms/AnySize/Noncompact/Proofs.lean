import Canon.Lemmas.CobordismProgram.CalabiYau.CellFace
import Canon.Lemmas.HigherCat.CoherentFibration
import Canon.StandardForms.AnySize.Noncompact.Proofs.OrientedPoint
import Canon.StandardForms.AnySize.Noncompact.Statements
import Canon.StandardForms.AnySize.Proofs.CutValues

/-!
# The noncompact cobordism hypothesis, any size: proof

The Calabi–Yau objects of the target are the pairs whose values at the cuts of circles are counits,
which small pieces of the target decide.  These are lifts of small targets, where the theorem is
proved.

## Main results

* `StandardForms.AnySize.noncompact_oriented_proved`: the theorem.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherBord Bundle CobordismProgram
open CobordismLurie (liftGamma)
open CobordismLurie.AnyUniverse
open HigherCat.NUpleSimplicialSpace (truncation)

noncomputable section

namespace StandardForms.AnySize

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- Two vertices of a space lie in the same path component if their lifts do so in an isomorphic
copy of the lifted space. -/
theorem π₀_mk_eq_of_lift {K : SSet.{0}} {L : SSet.{w}} (β : SSet.uliftFunctor.{w, 0}.obj K ≅ L)
    {a b : K _⦋0⦌} (h : SSet.π₀.mk (β.hom.app (op ⦋0⦌) (ULift.up a)) =
      SSet.π₀.mk (β.hom.app (op ⦋0⦌) (ULift.up b))) : SSet.π₀.mk a = SSet.π₀.mk b :=
  (bijective_mapπ₀_uliftπ₀ β.hom).1 h

/-- A property of the vertices of a construction which maps of targets keep, and which descends from
the diagram of a target to that of a piece, descends from the target to all copies of the piece. -/
theorem of_curriedIncl {n : ℕ} {G : (SegalGamma ⥤ NUpleSimplicialSpace.{w} n) ⥤ SSet.{w}}
    {P : ∀ C, (G.obj C) _⦋0⦌ → Prop}
    (hmap : ∀ {C C'} (g : C ⟶ C') s, P C s → P C' ((G.map g).app _ s))
    {C Z : SegalGamma ⥤ NUpleSimplicialSpace.{w} n} {Y : SubDiagram (Functor.uncurry.obj C)}
    (hY : ∀ s, P _ ((G.map (Functor.curry.map Y.incl)).app _ s) → P Y.curried s)
    (e : Z ≅ Y.curried) {z : (G.obj Z) _⦋0⦌}
    (h : P C ((G.map (e.hom ≫ Y.curriedIncl)).app _ z)) : P Z z := by
  have hc : ∀ {A B D} (f : A ⟶ B) (g : B ⟶ D) (s : (G.obj A) _⦋0⦌),
      (G.map g).app _ ((G.map f).app _ s) = (G.map (f ≫ g)).app _ s := fun f g s =>
    (congrArg (fun t => t.app (op ⦋0⦌) s) (G.map_comp f g)).symm
  let u := Functor.currying.unitIso.hom.app C
  have h₁ := (congrArg (P _) ((hc (e.hom ≫ Y.curriedIncl) u z).trans
    (hc e.hom (Functor.curry.map Y.incl) z).symm)).mp (hmap u _ h)
  exact (congrArg (P Z) (congrArg (fun t => t.app (op ⦋0⦌) z) (G.mapIso e).hom_inv_id)).mp
    (hmap e.inv _ (hY _ h₁))

variable {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

section Small

variable {Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hZ : IsSymmetricMonoidalComplete Z)

include hZ

/-- At the lift of a small target, that the values of a pair at cuts are counits only depends on its
path component. -/
theorem hasCutCounits_iff_of_π₀_eq {x y : ((discPairsFrom.{w} E).obj (liftGamma.{w} Z)) _⦋0⦌}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    HasCutCounits E (liftGamma.{w} Z) x ↔ HasCutCounits E (liftGamma.{w} Z) y := by
  have hβ := (isIso_iff_bijective ((discPairsLift E Z hZ).hom.app (op ⦋0⦌))).1 inferInstance
  obtain ⟨x, rfl⟩ := hβ.2 x
  obtain ⟨y, rfl⟩ := hβ.2 y
  exact (hasCutCounits_discPairsLift hZ x.down).trans
    ((isCounitLift_iff_of_π₀_eq E Z hZ (π₀_mk_eq_of_lift _ h)).trans
      (hasCutCounits_discPairsLift hZ y.down).symm)

open scoped SSet.modelCategoryQuillen in
/-- The pairs for the lift of a small target form a Kan complex. -/
theorem kanComplex_discPairsFrom_liftGamma :
    SSet.KanComplex ((discPairsFrom.{w} E).obj (liftGamma.{w} Z)) := by
  have := fibration_lift_cellFace E Z fun d => (hZ.2 d.1).2.1 d.2.unop
  have : HomotopicalAlgebra.Fibration (circleLifts.theory E Z hZ) :=
    fibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : SSet.KanComplex (symmMonoidalFun (oneDimensional E) (Z ⋙ truncation 1 1)).core :=
    coherentNat.kanComplex_of_kanComplex fun d => (hZ.2 d.1).2.1 _
  have : SSet.KanComplex (circleLifts E Z hZ) :=
    HomotopicalAlgebra.isFibrant_of_fibration (circleLifts.theory E Z hZ)
  have := CobordismGeneral.Localisation.kanComplex_ulift.{w} (circleLifts E Z hZ)
  exact (kanComplex_of_isIso (discPairsLift E Z hZ).inv : SSet.KanComplex (fillingPairs E _))

end Small

variable [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]

/-- **Calabi–Yau objects by their counits**: the values of theories at oriented points are
dualizable, so a pair is a Calabi–Yau object if its values at the cuts of circles are counits. -/
theorem mem_calabiYauSpace_iff_hasCutCounits (hE : IsOrientationBundle 2 E)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 2} (hC : IsSymmetricMonoidalComplete C)
    {Δ : SimplexCategoryᵒᵖ} (s : (fillingPairs E C).obj Δ) :
    s.1 ∈ (calabiYauSpace hE hC).obj Δ ↔
      s ∈ (fullOn (fillingPairs E C) (HasCutCounits E C)).obj Δ := by
  refine (and_iff_right s.2).trans (forall_congr' fun i => (and_iff_right fun p b => ?_).trans
    (forall₃_congr fun k T hT => ⟨?_, ?_⟩))
  · obtain ⟨ψ, hψ, -⟩ := exists_equivalence_orientedPoint hE hC p b
    rw [← hψ]
    exact fullOn_ι_app (P := CobordismLow.IsDualizable
      (isSymmetricMonoidalComplete_truncationOne hC).1) (ψ.app (op ⦋0⦌) _)
  · rintro ⟨u, v, q, e, hu, hv, hq, hvq, ht, a, h⟩
    exact ⟨u, v, q, e, hu, hv, hq, hvq, a, ht, h⟩
  · rintro ⟨u, v, q, e, hu, hv, hq, hvq, a, ht, h⟩
    exact ⟨u, v, q, e, hu, hv, hq, hvq, ht, a, h⟩

/-- The Calabi–Yau objects are the pairs whose values at the cuts of circles are counits. -/
def calabiYauSpaceIso (hE : IsOrientationBundle 2 E)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 2} (hC : IsSymmetricMonoidalComplete C) :
    (fullOn (fillingPairs E C) (HasCutCounits E C) : SSet.{w}) ≅ (calabiYauSpace hE hC : SSet.{w})
    where
  hom := { app := fun _ => ↾fun s =>
    ⟨s.1.1, (mem_calabiYauSpace_iff_hasCutCounits hE hC s.1).2 s.2⟩ }
  inv := { app := fun _ => ↾fun s =>
    ⟨⟨s.1, s.2.1⟩, (mem_calabiYauSpace_iff_hasCutCounits hE hC ⟨s.1, s.2.1⟩).1 s.2⟩ }

/-- At the lift of a small target evaluation at the discs is a weak equivalence onto the pairs whose
values at cuts are counits. -/
theorem exists_equivalence_hasCutCounits_liftGamma (hE : IsOrientationBundle 2 E)
    {Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hZ : IsSymmetricMonoidalComplete Z) :
    ∃ φ : (functorsFrom.{w} (ncPart E)).obj (liftGamma.{w} Z) ⟶
        (fullOn ((discPairsFrom.{w} E).obj (liftGamma.{w} Z)) (HasCutCounits E _) : SSet.{w}),
      φ ≫ (fullOn _ (HasCutCounits E (liftGamma.{w} Z))).ι =
          (evalDiscsNat.{w} E).app (liftGamma.{w} Z) ∧ IsWeakEquivalence φ := by
  obtain ⟨φ, hφ, hφw, -⟩ := noncompact_cobordism_hypothesis_proved hE Z hZ
  exact exists_equivalence_fullOn_lift (P₀ := IsCounitLift E Z hZ) ⟨φ, hφ, hφw⟩
    ((symmMonoidalFunLiftIso (ncPart E) Z).app (op (zeroIndex 2))) (discPairsLift E Z hZ)
    (liftIso_evalFillings E Z hZ) fun b => hasCutCounits_discPairsLift hZ b.down

/-- **Theories on the noncompact surfaces**: evaluation at the discs is a weak equivalence onto the
Calabi–Yau objects. -/
theorem exists_equivalence_calabiYauSpace (hE : IsOrientationBundle 2 E)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 2} (hC : IsSymmetricMonoidalComplete C) :
    ∃ φ : (symmMonoidalFun (liftGamma.{w} (ncPart E)) C).core ⟶ (calabiYauSpace hE hC : SSet.{w}),
      φ ≫ (calabiYauSpace hE hC).ι = liftedEvalDiscs E C hC ∧ IsWeakEquivalence φ := by
  suffices h : ∃ φ : (symmMonoidalFun (liftGamma.{w} (ncPart E)) C).core ⟶
      (fullOn (fillingPairs E C) (HasCutCounits E C) : SSet.{w}),
      φ ≫ (fullOn _ (HasCutCounits E C)).ι = evalFillings E C ∧ IsWeakEquivalence φ by
    obtain ⟨φ, hφ, hφw⟩ := h
    exact ⟨φ ≫ (calabiYauSpaceIso hE hC).hom, congrArg (· ≫ (agreement (boundaryValues E C)
      (cellEnds C _)).ι) hφ, IsWeakEquivalence.comp hφw (isWeakEquivalence_of_isIso _)⟩
  refine HasSmallSupport.exists_equivalence_fullOn (hasSmallSupport_functorsFrom (ncPart E))
    (hasSmallSupport_discPairsFrom E) (evalDiscsNat E) hC (HasCutCounits E C)
    (fun Z _ => HasCutCounits E (liftGamma.{w} Z)) ?_ ?_ ?_ ?_
  · exact fun Z hZ x y => hasCutCounits_iff_of_π₀_eq hZ
  · exact fun Z hZ => ⟨KeepsKan.coherentFrom _ _
      (hasKanLevels_liftGamma fun m k => (hZ.2 m).2.1 k.unop),
      kanComplex_discPairsFrom_liftGamma hZ, exists_equivalence_hasCutCounits_liftGamma hE hZ⟩
  · exact fun Z hZ g s h => h.map g
  · exact fun s hs => ⟨⊥, fun c => inferInstanceAs (Small.{0} (∅ : Set _)), fun Y _ hY Z _ e z hz =>
      of_curriedIncl (P := HasCutCounits E) (fun g _ h => h.map g) (fun _ h => .of_incl hY h) e
        (hz.symm ▸ hs)⟩

/-- **The noncompact cobordism hypothesis, for targets of any size.**

Route: Lurie's Theorem 4.2.11, for small targets
`CobordismProgram.noncompact_cobordism_hypothesis_proved`.
Departure: the source says nothing of the size of the target; targets of any universe are reduced
to small pieces by `StandardForms.AnySize.HasSmallSupport.exists_equivalence_fullOn`, and Calabi–Yau
objects to them by `StandardForms.AnySize.HasCutCounits.of_incl`. -/
theorem noncompact_oriented_proved {X : Type} [TopologicalSpace X] [T2Space X]
    [Topology.CWComplex (Set.univ : Set X)] {E : X → Type}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] (hE : IsOrientationBundle 2 E)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 2) (hC : IsSymmetricMonoidalComplete C) :
    ∃ φ : (symmMonoidalFun (liftGamma.{w} (PBordStrNcGamma (EuclideanSpace ℝ (Fin 2)) E)) C).core ⟶
        (calabiYauSpace hE hC : SSet.{w}),
      φ ≫ (calabiYauSpace hE hC).ι = liftedEvalDiscs E C hC ∧
        IsWeakEquivalence φ ∧
      ∀ (x : X) (b : OrthonormalBasis (Fin 2) ℝ (E x)),
        ∃ ψ : (symmMonoidalFun (liftGamma.{w}
            (PBordStrNcGamma (EuclideanSpace ℝ (Fin 2)) E ⋙ NUpleSimplicialSpace.truncation 1 1))
            (C ⋙ NUpleSimplicialSpace.truncation 1 1)).core ⟶
            (CobordismLow.dualizableCore (isSymmetricMonoidalComplete_truncationOne hC) :
              SSet.{w}),
          ψ ≫ (CobordismLow.dualizableCore (isSymmetricMonoidalComplete_truncationOne hC)).ι =
              liftedEvalOrientedPoint E C x b ∧
            IsWeakEquivalence ψ := by
  obtain ⟨φ, hφ, hφw⟩ := exists_equivalence_calabiYauSpace hE hC
  exact ⟨φ, hφ, hφw, exists_equivalence_orientedPoint hE hC⟩

end StandardForms.AnySize
