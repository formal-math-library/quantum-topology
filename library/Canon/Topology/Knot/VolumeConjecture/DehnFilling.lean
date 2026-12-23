import Canon.Analysis.SpecialFunctions.Dilogarithm

noncomputable section

open Complex

namespace FigureEightKnot










/-- Murakami's potential function `H(ζ, η) = Li₂(1/(ζη)) - Li₂(ζ/η) + log ζ · log η` for the
figure-eight knot: `Li₂` is the dilogarithm `Complex.dilog` and `log` is the principal branch of
the complex logarithm.

Convention: a total function; the source takes nonzero `ζ`, `η` with neither `1/(ζη)` nor `ζ/η` a real number `≥ 1`, and elsewhere the same formula is read with `x / 0 = 0`, `log 0 = 0` and the values of `Complex.dilog` on its cut.

See more: murakami-intro-volume-conjecture p.31 -/
def potentialFunction (ζ η : ℂ) : ℂ :=
  dilog (1 / (ζ * η)) - dilog (ζ / η) + log ζ * log η

end FigureEightKnot
