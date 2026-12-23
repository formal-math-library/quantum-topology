import Canon.Topology.Knot.Braid.Group


namespace BraidGroup

def torusBraid (m : ℕ) (n : ℤ) : BraidGroup m :=
  ((List.finRange (m - 1)).map sigma).prod ^ n


end BraidGroup
