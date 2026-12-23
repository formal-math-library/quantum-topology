import Canon.LanglandsStatement.GlobalAutomorphicFamily
import Canon.SatakeTheory.OperatorChange

/-!
# Sheaves over the locus where the points of several colours are disjoint

Operations that start in a tuple `P` of colours remember which labels of their output come from
which colour of `P`.  The spaces over them have an open locus where no point that comes from one
colour of `P` meets a point that comes from another, and the sheaves on the spaces restrict to it.

## Main definitions

* `SatakeTheory.pointsFrom a c f`: the points of a chain that come from a colour.
* `SatakeTheory.disjointLocus χ hχ P`: the points over the disjoint locus.
* `SatakeTheory.disjointFamily χ hχ P`: the sheaves on them.
* `SatakeTheory.disjointRestriction χ hχ P f`: the restriction of the sheaves of a family `f` to it.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
  LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio @χ}

/-- The points of a chain that come from the colour `a`, for a map of a tuple of colours to the
tuple of the output: at the module those of the labels where the colour acts, at a colour those of
the labels to which its labels go, at a scalar none. -/
def pointsFrom {P : HeckeActionOperad.{u + 1}} (a : Fin P.points.index.card)
    (c : HeckeChain @χ hχ) (f : P ⟶ ((HeckeChain.toBase @χ hχ).obj c).1.tgt) :
    Set (testScheme ((HeckeChain.toBase @χ hχ).obj c).2 ⟶ X) :=
  match c, f with
  | .left A, f => {x | ∃ l i, f.act a = some l ∧ A.chain.points (l i) = x}
  | .right (.inl B), f => {x | ∃ h i,
      B.point.chain.points (B.colourChain.label (f.points.label a B.operation.root h i)) = x}
  | .right (.inr _), _ => ∅

/-- Points of a chain that come from different colours have disjoint graphs. -/
def AreColoursDisjoint {P : HeckeActionOperad.{u + 1}} (c : HeckeChain @χ hχ)
    (f : P ⟶ ((HeckeChain.toBase @χ hχ).obj c).1.tgt) : Prop :=
  ∀ a b, a ≠ b → ∀ x ∈ pointsFrom a c f, ∀ y ∈ pointsFrom b c f,
    LiesOffGraphs (fun _ : PUnit.{1} => x.left) (𝟙 _) y.left

variable (χ hχ) (P : HeckeActionOperad.{u + 1})

/-- The operations under a tuple of colours. -/
abbrev UnderOperation : Type (u + 1) :=
  Operation (Under.forget P ⋙ HeckeActionOperad.toFinPtd)

variable [CharZero k]

/-- The dg points over the operations under a tuple of colours. -/
abbrev underPoints : SSet.{u + 1} :=
  pullback (nerveMap (operationImage (Under.forget P) HeckeActionOperad.toFinPtd))
    (globalOperations @χ hχ)

variable {χ hχ P}

/-- The chain of a point. -/
def underPoints.chain (v : (underPoints @χ hχ P) _⦋0⦌) : HeckeChain @χ hχ :=
  ((pullback.snd _ _ ≫ pullback.fst _ _ ≫ globalAutomorphicPoints.toChains @χ hχ :
    underPoints @χ hχ P ⟶ _).app _ v : ComposableArrows _ 0).left

/-- The operation of a point. -/
def underPoints.operation (v : (underPoints @χ hχ P) _⦋0⦌) : UnderOperation P :=
  ((pullback.fst _ _ : underPoints @χ hχ P ⟶ _).app _ v : ComposableArrows _ 0).left

omit [CharZero k] in
/-- The chain of a point lies over its operation. -/
theorem underPoints.toBase_chain (v : (underPoints @χ hχ P) _⦋0⦌) :
    ((HeckeChain.toBase @χ hχ).obj (chain v)).1 = (operationImage _ _).obj (operation v) := by
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := nerveMap (operationImage (Under.forget P) HeckeActionOperad.toFinPtd))
    (g := globalOperations @χ hχ)) (op ⦋0⦌)) v
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := reducedHeckeChains (k := k)) (g := nerveMap (HeckeChain.toBase @χ hχ))) (op ⦋0⦌))
    (((pullback.snd _ _ ≫ pullback.fst _ _ :
      underPoints @χ hχ P ⟶ (globalAutomorphicPoints @χ hχ).left)).app _ v)
  have h₃ := congrArg (fun z : ComposableArrows (HeckeOperationWithAlgebra k) 0 => z.left.1) h₂
  have h₄ := congrArg (fun z : ComposableArrows HeckeOperation.{u} 0 => z.left) h₁
  exact h₃.symm.trans h₄.symm

/-- The colours of `P` in the tuple of the output of the chain of a point. -/
def underPoints.colours (v : (underPoints @χ hχ P) _⦋0⦌) :
    P ⟶ ((HeckeChain.toBase @χ hχ).obj (chain v)).1.tgt :=
  (operation v).tgt.hom ≫ eqToHom (congrArg Operation.tgt (toBase_chain v).symm)

variable (χ hχ P)

/-- The points of the global spaces over the locus where the points of the curve that come from
different colours of `P` have disjoint graphs.

See more: glc-ii-kac-moody-fle p.257 ; zhu-intro-affine-grassmannians p.44
Convention: the locus is pulled back to all the spaces over the operations that start in `P`; points that come from one colour may meet. -/
def disjointLocus : (underPoints @χ hχ P).Subcomplex :=
  InfinityCat.fullSubcomplex _
    {v | AreColoursDisjoint (underPoints.chain v) (underPoints.colours v)}

/-- The operation of a point over the disjoint locus. -/
abbrev disjointLocus.toOperation :
    (disjointLocus @χ hχ P : SSet.{u + 1}) ⟶ nerve (UnderOperation P) :=
  (disjointLocus @χ hχ P).ι ≫ pullback.fst _ _

/-- The dg point under a point over the disjoint locus. -/
abbrev disjointLocus.toPoint :
    (disjointLocus @χ hχ P : SSet.{u + 1}) ⟶
      dgPointsOver (globalAutomorphicPoints.toAlgebras @χ hχ) :=
  (disjointLocus @χ hχ P).ι ≫ pullback.snd _ _

omit [CharZero k] in
/-- The dg point under a point over the disjoint locus lies over the image of its operation. -/
theorem disjointLocus.toPoint_operations : disjointLocus.toPoint @χ hχ P ≫ globalOperations @χ hχ =
    disjointLocus.toOperation @χ hχ P ≫ nerveMap (operationImage _ _) :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition.symm).trans
    (Category.assoc _ _ _).symm)

/-- All sheaves on the global spaces over the disjoint locus, over the operations that start in
`P`. -/
def disjointFamily : SSet.{u + 1} :=
  correspondenceFamily (disjointLocus.toOperation @χ hχ P)
    (disjointLocus.toPoint @χ hχ P ≫ pullback.snd _ _) (moduleFamilyProj k)

/-- They lie over the operators under `P`. -/
def disjointFamily.proj : disjointFamily @χ hχ P ⟶ nerve (Under P) :=
  correspondenceFamily.proj _ _ _

/-- The restriction of a family of half-twisted sheaves to the disjoint locus. -/
def disjointFamily.restrict {Z : SSet.{u + 1}} (f : Z ⟶ globalAutomorphicFamily @χ hχ) :
    pullback (f ≫ globalAutomorphicFamily.proj @χ hχ) (nerveMap (Under.forget P)) ⟶
      disjointFamily @χ hχ P :=
  pullback.lift (pullback.fst _ _ ≫ f ≫ (globalAutomorphicFamily @χ hχ).ι) (pullback.snd _ _)
      (by simpa using pullback.condition) ≫
    restrictFamily (moduleFamilyProj k) (disjointLocus.toPoint @χ hχ P)
      (disjointLocus.toPoint_operations @χ hχ P) rfl

/-- The restriction keeps the operators. -/
theorem disjointFamily.restrict_proj {Z : SSet.{u + 1}}
    (f : Z ⟶ globalAutomorphicFamily @χ hχ) :
    disjointFamily.restrict @χ hχ P f ≫ disjointFamily.proj @χ hχ P = pullback.snd _ _ :=
  (Category.assoc _ _ _).trans (pullback.lift_snd _ _ _)

/-- **Restriction to the disjoint locus**: the sheaves of the family `f` are restricted to the locus
where the points that come from different colours of `P` are disjoint.

See more: fargues-scholze-geometrization p.189 ; zhu-intro-affine-grassmannians p.72
Convention: a family over the operations that start in `P`, under the base change of `f`; it has all the sheaves on the locus, where the first source's functor goes to the variant there of its Satake category, and the map pulls sheaves back along the inclusion of the locus; `f` may be any family of half-twisted crystals, the source's being its Satake category, and no finiteness is asked beyond that of `f`. -/
def disjointRestriction {Z : SSet.{u + 1}} (f : Z ⟶ globalAutomorphicFamily @χ hχ) :
    Under (Over.mk (pullback.snd (f ≫ globalAutomorphicFamily.proj @χ hχ)
      (nerveMap (Under.forget P)))) :=
  Under.mk (Over.homMk (disjointFamily.restrict @χ hχ P f) (disjointFamily.restrict_proj @χ hχ P f) :
    Over.mk (pullback.snd _ _) ⟶ Over.mk (disjointFamily.proj @χ hχ P))

end SatakeTheory

end
