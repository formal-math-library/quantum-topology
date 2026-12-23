import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Surface

/-!
# Dotted disoriented cobordisms

A dotted disoriented cobordism is an abstract disoriented surface whose regions may carry dots, up
to homeomorphism relative to the boundary.
-/

namespace Canon.ClarkMorrisonWalker

open DisorientedSurface

/-- A dotted disoriented cobordism: a cobordism with dots in the sense of Bar-Natan, in the
disoriented setting of Clark, Morrison and Walker, so an abstract disoriented surface with a number
of dots on each region, up to homeomorphism relative to the boundary. Their disoriented cobordisms
are the classes of surfaces satisfying `DisorientedSurface.IsUndotted`.



-/
def DottedDisorientedCobordism (S T : DisorientedSmoothing) : Type 1 :=
  Quotient (DisorientedSurface.setoid S T)

namespace DottedDisorientedCobordism

variable {S T U : DisorientedSmoothing}

/-- The class of a surface. -/
def mk (Y : DisorientedSurface S T) : DottedDisorientedCobordism S T :=
  Quotient.mk _ Y

/-- Every cobordism is the class of a surface. -/
theorem exists_mk_eq (f : DottedDisorientedCobordism S T) : ∃ Y, mk Y = f :=
  Quotient.exists_rep f

/-- Homeomorphic surfaces are the same cobordism. -/
theorem mk_eq_mk_iff {Y Y' : DisorientedSurface S T} : mk Y = mk Y' ↔ Y.IsHomeomorphic Y' :=
  Quotient.eq

end DottedDisorientedCobordism

end Canon.ClarkMorrisonWalker
