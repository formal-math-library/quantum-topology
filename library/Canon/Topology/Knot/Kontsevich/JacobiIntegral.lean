import Canon.Topology.Knot.Kontsevich.Integral

/-!
# Chord series as series of Jacobi diagrams

A series of chord diagrams on a skeleton, such as the framed Kontsevich integral of a framed
tangle, gives degree by degree a series of Jacobi diagrams.
-/

noncomputable section

/-- The framed Kontsevich integral in the completed space of Jacobi diagrams, from its values `z`
in chord diagrams: degree by degree the class of the chord combination among Jacobi diagrams. -/
def FramedTangle.jacobiKontsevichIntegral {X : TangleSkeleton} (z : ∀ n, X.ChordModule ℂ n) :
    JacobiSpace.Completion ℂ X Empty :=
  fun n => JacobiSpace.ofChordModule ℂ X n (z n)
