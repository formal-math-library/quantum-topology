import Canon.Topology.Knot.TriplyGraded.ShuffleRecursion

namespace TriplyGraded.ShuffleRecursionEmptyCase

theorem insertZeroes_nil_nil : TriplyGraded.insertZeroes [] [] rfl = [] := by
  simp [TriplyGraded.insertZeroes]

theorem shuffleCoeff_nil_nil {K : Type*} [CommRing K] (a t : K) :
    TriplyGraded.shuffleCoeff a t [] [] rfl = 1 := by
  simp [TriplyGraded.shuffleCoeff, TriplyGraded.shuffleCoeffAux]

end TriplyGraded.ShuffleRecursionEmptyCase
