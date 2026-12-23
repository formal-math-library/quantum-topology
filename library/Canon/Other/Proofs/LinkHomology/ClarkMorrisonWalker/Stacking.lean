import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Surface

/-!
# The seams and regions of stacked disoriented surfaces

When a surface is put on top of another, seams are joined at the marks of the middle diagram and
regions along its circles and intervals. The seams of the stack are the classes of seams so
joined; the regions are the amalgamated regions, with the middle circles forgotten.
-/

namespace Canon.ClarkMorrisonWalker

open BarNatan Sum Relation

variable {S T U : DisorientedSmoothing}

namespace DisorientedSurface

variable (f : DisorientedSurface S T) (g : DisorientedSurface T U)

/-- A seam of the lower surface and one of the upper end in the same middle mark. -/
def SeamsJoined : f.Seam ⊕ g.Seam → f.Seam ⊕ g.Seam → Prop := fun a b =>
  ∃ m, a = inl (f.seamOf (inr m)) ∧ b = inr (g.seamOf (inl m))

/-- The seams of the stack: classes of seams joined at middle marks.

-/
abbrev StackedSeam : Type :=
  Quot (f.SeamsJoined g)

noncomputable instance : DecidableEq (f.StackedSeam g) :=
  Classical.decEq _

noncomputable instance : Fintype (f.StackedSeam g) :=
  Fintype.ofSurjective (Quot.mk _) Quot.mk_surjective

/-- The marks of the two stacked surfaces. -/
abbrev StackMark (S T U : DisorientedSmoothing) : Type :=
  (S.Mark ⊕ T.Mark) ⊕ (T.Mark ⊕ U.Mark)

/-- An outer mark among all marks of the stack. -/
def outerMark : S.Mark ⊕ U.Mark → StackMark S T U :=
  Sum.map inl inr

/-- The seam of the stack through a mark. -/
def stackedSeamAt : StackMark S T U → f.StackedSeam g :=
  Sum.elim (fun m => Quot.mk _ (inl (f.seamOf m))) fun m => Quot.mk _ (inr (g.seamOf m))

/-- The seam of the stack that ends in an outer mark. -/
def stackedSeamOf (m : S.Mark ⊕ U.Mark) : f.StackedSeam g :=
  stackedSeamAt f g (outerMark m)

/-- The atoms of the stack: circles of the three diagrams and sides of stacked seams. -/
abbrev StackAtom : Type :=
  S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ f.StackedSeam g × Bool))

/-- The atoms of the lower surface in the stack. -/
def lowerAtom : SurfaceAtom S T f.Seam → StackAtom f g :=
  Sum.map id (Sum.map id fun x => inr (Quot.mk _ (inl x.1), x.2))

/-- The atoms of the upper surface in the stack. -/
def upperAtom : SurfaceAtom T U g.Seam → StackAtom f g :=
  inr ∘ Sum.map id (Sum.map id fun x => (Quot.mk _ (inr x.1), x.2))

/-- The atoms that stay when the middle circles are forgotten. -/
def outerAtom : SurfaceAtom S U (f.StackedSeam g) → StackAtom f g :=
  Sum.map id inr

/-- The pieces from which the regions of the stack are glued. -/
noncomputable def stackPieces : Multiset (ComponentData (StackAtom f g)) :=
  f.regions.map (ComponentData.map (lowerAtom f g)) +
    g.regions.map (ComponentData.map (upperAtom f g))

/-- The regions of the stack: the pieces of both surfaces are amalgamated along the middle circles
and the sides of the joined seams, and the middle circles are forgotten.

-/
noncomputable def stackedRegions : Multiset (ComponentData (SurfaceAtom S U (f.StackedSeam g))) :=
  (amalgamate (stackPieces f g)).map (ComponentData.comap (outerAtom f g))

end DisorientedSurface

end Canon.ClarkMorrisonWalker
