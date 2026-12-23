import Mathlib.Order.Fin.Basic

namespace BraidGroup

/-- A band letter on `n` strands: a pair `(t, s)` of strands with `s < t`. The band letters are
the generating symbols `a_{ts}` of the band-generator presentation of the positive braid monoid
`B_n^+`, one for each pair of distinct strands, the larger strand written first.

See more: standard textbooks
Convention: strands are numbered from 0, so the letter `(t, s)` is the source's symbol a_{t+1,s+1}; for `n ≤ 1`, below the source's range `n ≥ 2`, there is no letter. -/
abbrev BandLetter (n : ℕ) : Type := {p : Fin n × Fin n // p.2 < p.1}

end BraidGroup
