import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.TwistAtTuple
import Canon.Lemmas.SatakeTheory.ChangedSheaf
import Canon.Lemmas.SatakeTheory.HeckeColourSheaf
import Canon.Lemmas.SatakeTheory.RestrictFamily
import Canon.SatakeTheory.DisjointLocus

/-!
# Half-twisted sheaves and the points over the disjoint locus

A half-twisted sheaf on the global spaces over a tuple under `P` is a section over their points.  It
can be changed at a point off the disjoint locus of the colours of `P` without changing it over the
locus.

## Main definitions

* `SatakeTheory.DisjointLocusSanity.locusPoints σ`: the points over the locus among all points over
  the chain `σ`.
* `SatakeTheory.DisjointLocusSanity.operators f M`, `sheaf f M`: the operators under a sheaf of a
  family, and its sheaf on the global spaces.

## Main results

* `SatakeTheory.DisjointLocusSanity.exists_underPoint`: when a point is over the locus.
* `SatakeTheory.DisjointLocusSanity.exists_ne_of_not_mem`: changing a sheaf off the locus.
-/

noncomputable section

namespace SatakeTheory.DisjointLocusSanity

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
  LanglandsStatement.HeckeActionOperad

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio @χ} {P : HeckeActionOperad.{u + 1}}

/-- The points over the parts of a chain in the disjoint locus, as points of the global spaces. -/
abbrev locusPoints {n : ℕ} (σ : ComposableArrows (Under P) n) :
    partPoints (disjointLocus.toOperation @χ hχ P) σ ⟶
      partPoints (globalOperations @χ hχ) (σ ⋙ Under.forget P) :=
  partPointsImage _ (disjointLocus.toPoint_operations @χ hχ P) σ

/-- A point over the parts of a tuple is over the locus when its chain is. -/
theorem exists_underPoint {σ : ComposableArrows (Under P) 0}
    (z : (partPoints (globalOperations @χ hχ) (σ ⋙ Under.forget P)) _⦋0⦌) :
    ∃ v : (underPoints @χ hχ P) _⦋0⦌, underPoints.chain v = partChain @χ hχ z ∧
      (underPoints.operation v).tgt = σ.left ∧
      (v ∈ (disjointLocus @χ hχ P).obj _ ↔ z ∈ Set.range ((locusPoints σ).app (op ⦋0⦌))) := by
  let g : underPoints @χ hχ P ⟶ _ := pullback.snd _ _
  have hω : g ≫ globalOperations @χ hχ =
      pullback.fst _ _ ≫ nerveMap (operationImage (Under.forget P) HeckeActionOperad.toFinPtd) :=
    pullback.condition.symm
  have := isIso_partPointsImage g hω (IsPullback.of_hasPullback _ _) σ
  obtain ⟨z, rfl⟩ : ∃ y, (partPointsImage g hω σ).app _ y = z :=
    ((isIso_iff_bijective ((partPointsImage g hω σ).app (op ⦋0⦌))).1 inferInstance).2 z
  let q := (pullback.fst _ _ : partPoints (pullback.fst _ _ :
    underPoints @χ hχ P ⟶ nerve (UnderOperation P)) σ ⟶ _).app _ z
  let v := (pullback.snd _ _ : partPoints (pullback.fst _ _) σ ⟶ underPoints @χ hχ P).app _ z
  have hqv : (nerveMap (SubOperation.toOperation σ)).app _ q = (pullback.fst _ _ :
      underPoints @χ hχ P ⟶ nerve (UnderOperation P)).app _ v :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := nerveMap (SubOperation.toOperation σ)) (g := (pullback.fst _ _ :
        underPoints @χ hχ P ⟶ nerve (UnderOperation P)))) (op ⦋0⦌)) z
  have hq : (pullback.fst _ _ : partPoints (globalOperations @χ hχ) _ ⟶ _).app _
      ((partPointsImage g hω σ).app _ z) = (nerveMap (partImage σ)).app _ q :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (partPointsImage_fst g hω σ) (op ⦋0⦌)) z
  have hv : (pullback.snd _ _ : partPoints (globalOperations @χ hχ) _ ⟶ _).app _
      ((partPointsImage g hω σ).app _ z) = g.app _ v :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (partPointsImage_snd g hω σ) (op ⦋0⦌)) z
  refine ⟨v, ?_, ?_, fun hm => ?_, ?_⟩
  · exact congrArg (fun w => ((pullback.fst _ _ ≫ globalAutomorphicPoints.toChains @χ hχ).app _ w :
      ComposableArrows _ 0).left) hv.symm
  · refine (congrArg (fun o : ComposableArrows (UnderOperation P) 0 => o.left.tgt) hqv).symm.trans
      (congrArg σ.obj (Subsingleton.elim (α := Fin 1) _ _))
  · obtain ⟨y, h₁, h₂⟩ := exists_pullback_app (r₁ := nerveMap (SubOperation.toOperation σ))
      (r₂ := disjointLocus.toOperation @χ hχ P) (n := 0) q ⟨v, hm⟩ hqv
    refine ⟨y, pullback_app_ext ?_ ?_⟩
    · refine Eq.trans ?_ hq.symm
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (partPointsImage_fst
        _ (disjointLocus.toPoint_operations @χ hχ P) σ) (op ⦋0⦌)) y).trans ?_
      exact congrArg ((nerveMap (partImage σ)).app _) h₁
    · refine Eq.trans ?_ hv.symm
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (partPointsImage_snd
        _ (disjointLocus.toPoint_operations @χ hχ P) σ) (op ⦋0⦌)) y).trans ?_
      exact congrArg ((disjointLocus.toPoint @χ hχ P).app _) h₂
  · rintro ⟨y, hy⟩
    have h₁ := (ConcreteCategory.congr_hom (NatTrans.congr_app (partPointsImage_fst
      _ (disjointLocus.toPoint_operations @χ hχ P) σ) (op ⦋0⦌)) y).symm.trans ((congrArg
        ((pullback.fst _ _ : partPoints (globalOperations @χ hχ) _ ⟶ _).app _) hy).trans hq)
    have h₂ := (ConcreteCategory.congr_hom (NatTrans.congr_app (partPointsImage_snd
      _ (disjointLocus.toPoint_operations @χ hχ P) σ) (op ⦋0⦌)) y).symm.trans ((congrArg
        ((pullback.snd _ _ : partPoints (globalOperations @χ hχ) _ ⟶ _).app _) hy).trans hv)
    have h₃ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := nerveMap (SubOperation.toOperation σ)) (g := disjointLocus.toOperation @χ hχ P))
        (op ⦋0⦌)) y
    let w := (pullback.snd (nerveMap (SubOperation.toOperation σ))
      (disjointLocus.toOperation @χ hχ P)).app _ y
    have hw : v = w.1 := pullback_app_ext
      (hqv.symm.trans ((congrArg ((nerveMap (SubOperation.toOperation σ)).app _)
        (congrArg ((nerveMap (partPreimage σ)).app _) h₁).symm).trans h₃)) h₂.symm
    exact hw ▸ w.2

/-- All sheaves on the global spaces, over the operators. -/
abbrev allSheaves (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio @χ) : SSet.{u + 1} :=
  correspondenceFamily (globalOperations @χ hχ) (pullback.snd _ _) (moduleFamilyProj k)

variable [CharZero k]

section Values

variable {Z : SSet.{u + 1}} (f : Z ⟶ globalAutomorphicFamily @χ hχ) {n : ℕ}
  (M : (pullback (f ≫ globalAutomorphicFamily.proj @χ hχ) (nerveMap (Under.forget P)) :
    SSet.{u + 1}) _⦋n⦌)

/-- The operators under a sheaf of the family `f`. -/
def operators : ComposableArrows (Under P) n :=
  (pullback.snd _ _ : _ ⟶ nerve (Under P)).app _ M

/-- A sheaf of the family `f`, as a sheaf on the global spaces. -/
def sheaf : (allSheaves @χ hχ) _⦋n⦌ :=
  (f.app _ ((pullback.fst _ _ : _ ⟶ Z).app _ M)).1

end Values

variable (χ hχ P) in
/-- The half-twisted sheaves over the tuples under `P`. -/
abbrev sheavesUnder : SSet.{u + 1} :=
  pullback (𝟙 _ ≫ globalAutomorphicFamily.proj @χ hχ) (nerveMap (Under.forget P))

/-- A section over the points of a tuple is a half-twisted sheaf. -/
def IsHalfTwistedSection {τ : ComposableArrows HeckeActionOperad.{u + 1} 0}
    (s : partPoints (globalOperations @χ hχ) τ ⟶ moduleFamily k) : Prop :=
  ∃ hs, (⟨τ, s, hs⟩ : (globalHeckeSheaves @χ hχ) _⦋0⦌) ∈ (globalAutomorphicFamily @χ hχ).obj _

/-- A half-twisted sheaf over a tuple under `P`, in a family through it. -/
theorem exists_sheaf_eq {Z : SSet.{u + 1}} {f : Z ⟶ globalAutomorphicFamily @χ hχ} {z : Z _⦋0⦌}
    {σ : ComposableArrows (Under P) 0}
    (h : (globalAutomorphicFamily.proj @χ hχ).app _ (f.app _ z) = σ ⋙ Under.forget P) :
    ∃ M, operators f M = σ ∧ sheaf f M = (f.app _ z).1 := by
  obtain ⟨M, h₁, h₂⟩ := exists_pullback_app (r₁ := f ≫ globalAutomorphicFamily.proj @χ hχ)
    (r₂ := nerveMap (Under.forget P)) (n := 0) z σ h
  exact ⟨M, h₂, congrArg (fun y => (f.app _ y).1) h₁⟩

/-- A half-twisted sheaf over a tuple with a point off the locus can be changed without changing it
over the locus. -/
theorem exists_ne_of_not_mem {σ : ComposableArrows (Under P) 0}
    {s : partPoints (globalOperations @χ hχ) (σ ⋙ Under.forget P) ⟶ moduleFamily k}
    (h : IsHalfTwistedSection s)
    {z : (partPoints (globalOperations @χ hχ) (σ ⋙ Under.forget P)) _⦋0⦌}
    (hz : z ∉ Set.range ((locusPoints σ).app (op ⦋0⦌))) :
    ∃ t : partPoints (globalOperations @χ hχ) (σ ⋙ Under.forget P) ⟶ moduleFamily k,
      IsHalfTwistedSection t ∧ locusPoints σ ≫ t = locusPoints σ ≫ s ∧ t ≠ s := by
  obtain ⟨hs, h⟩ := h
  obtain ⟨t, ht, hm, hA, hne, -⟩ :=
    (LanglandsTheory.isClosedUnderEquivalences_globalAutomorphic @χ hχ).exists_ne
      ((vertex_mem_fullSubcomplex_iff _).1 h)
      (A := SSet.Subcomplex.range (locusPoints σ)) hz
  exact ⟨t, ⟨ht, (vertex_mem_fullSubcomplex_iff _).2 hm⟩,
    congrArg (SSet.Subcomplex.toRange (locusPoints σ) ≫ ·) hA, fun e => hne (by rw [e])⟩

end SatakeTheory.DisjointLocusSanity

end
