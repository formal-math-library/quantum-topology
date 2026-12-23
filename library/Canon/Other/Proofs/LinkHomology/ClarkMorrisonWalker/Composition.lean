import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.SurfaceGenus

/-!
# Stacking disoriented surfaces

Disoriented surfaces compose by putting one on top of another along the common diagram.
-/

namespace Canon.ClarkMorrisonWalker

variable {S T U : DisorientedSmoothing}

namespace DisorientedSurface

/-- The surface `g` put on top of `f`: seams are joined at the middle marks and regions along the
middle circles and intervals.



-/
noncomputable def stack (f : DisorientedSurface S T) (g : DisorientedSurface T U) :
    DisorientedSurface S U where
  Seam := f.StackedSeam g
  seamOf := stackedSeamOf f g
  card_ends_le := card_stackedEnds_le f g
  card_entries_eq := card_stackedEntries_eq f g
  regions := stackedRegions f g
  countP_eq_one := countP_stackedRegions f g
  isRegion _ hp := isRegion_stackedRegions f g hp

end DisorientedSurface

end Canon.ClarkMorrisonWalker
