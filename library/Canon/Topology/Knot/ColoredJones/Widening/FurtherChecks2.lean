import Canon.Topology.Knot.ColoredJones

namespace ColoredJones

/-- The quantum integer is `{m} = s^m - s^{-m}` for the principal square root
`s = quarterPow q 2` of `q`, with no hypothesis on `q` (at `q = 0` both sides vanish).
Catalogue: qt-not-quantum-integer-3. -/
theorem quantumBracket_eq_zpow (q : ℂ) (m : ℤ) :
    quantumBracket q m = quarterPow q 2 ^ m - quarterPow q 2 ^ (-m) := by
  rw [quantumBracket, quarterPow, quarterPow, quarterPow, ← Complex.cpow_int_mul,
    ← Complex.cpow_int_mul]
  congr 2
  · push_cast
    ring
  · push_cast
    ring

/-- The principal-branch bracket `quantumBracket q m` is the quantum integer
`ColoredJones.quantumInteger` of the square root `s = quarterPow q 2` of `q`. -/
theorem quantumBracket_eq_quantumInteger (q : ℂ) (m : ℤ) :
    quantumBracket q m = quantumInteger (quarterPow q 2) m :=
  quantumBracket_eq_zpow q m

end ColoredJones
