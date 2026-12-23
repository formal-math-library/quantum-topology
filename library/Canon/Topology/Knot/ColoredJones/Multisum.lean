import Canon.Topology.Knot.ColoredJones.QuantumTrace

noncomputable section

namespace QuantumSlTwo

/-- The part-arc labels just above the crossing of the letter `l = (i, ε)` (`σ_{i+1}^{±1}`) with
angle variable `k`, from the labels `ℓ` just below it: the incoming labels `a = ℓ i`,
`b = ℓ (i + 1)` become `b + k`, `a - k` at `σ_{i+1}` and `b - k`, `a + k` at `σ_{i+1}⁻¹` (the
consistency relation of Lemma 3.6); the other strands keep their labels.
See more: garoufalidis-le-q-holonomic, §3.2, unnumbered (prose after Lemma 3.6).
Catalogue: qt-not-notation-b-i-k-x-j-k-y-j-k-for-part-arc-labels. -/
def crossingLabels {m : ℕ} (l : Fin (m - 1) × Bool) (k : ℤ) (ℓ : Fin m → ℤ) : Fin m → ℤ :=
  fun p => ℓ (strandSwap l.1 p) +
    if (p : ℕ) = l.1 then (if l.2 then k else -k)
    else if (p : ℕ) = l.1 + 1 then (if l.2 then -k else k) else 0

/-- The part-arc labels at the top of a word of letters with angle variables, from the labels `ℓ`
at its bottom; the last letter is the bottom crossing, as in `braidWordRep`.
See more: garoufalidis-le-q-holonomic, §3.2, unnumbered (prose after Lemma 3.6).
Catalogue: qt-not-notation-b-i-k-x-j-k-y-j-k-for-part-arc-labels. -/
def climbLabels {m : ℕ} : List ((Fin (m - 1) × Bool) × ℤ) → (Fin m → ℤ) → Fin m → ℤ
  | [], ℓ => ℓ
  | x :: d, ℓ => crossingLabels x.1 x.2 (climbLabels d ℓ)

/-- The braid word `w` with the angle variable `k_j` of a coloring placed at its `j`-th letter.
See more: garoufalidis-le-q-holonomic, §3.2, unnumbered (prose after Lemma 3.6).
Catalogue: qt-not-notation-b-i-k-x-j-k-y-j-k-for-part-arc-labels. -/
def angledWord {m : ℕ} (w : List (Fin (m - 1) × Bool)) (k : Fin w.length → ℕ) :
    List ((Fin (m - 1) × Bool) × ℤ) :=
  List.ofFn fun j => (w.get j, (k j : ℤ))

/-- The labels of the incoming (bottom) part-arcs of `β` in the extension of Lemma 3.6 of a
coloring `k` of the long knot `K′`: the `(m + 1)`-fold iterate, from `0`, of climbing the braid,
closing strands `1, …, m` and labelling the lower-left incoming part-arc `0`.
See more: garoufalidis-le-q-holonomic, §3.2, unnumbered (prose after Lemma 3.6).
Catalogue: qt-not-notation-b-i-k-x-j-k-y-j-k-for-part-arc-labels. -/
def incomingPartArcLabels {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool))
    (h : ∀ j, Equiv.Perm.SameCycle (GeometricBraid.ofWord w).perm 0 j)
    (k : GeometricBraid.LongKnotColoring w h) : Fin (m + 1) → ℤ :=
  (fun ℓ => Function.update (climbLabels (angledWord w k) ℓ) 0 0)^[m + 1] 0

/-- `b_i(k)`: the label of the top part-arc of strand `i` of `β` (strands numbered from `0`)
under the coloring `k` of the long knot `K′` of the braid word `w`.
See more: garoufalidis-le-q-holonomic, §3.2, unnumbered (prose after Lemma 3.6).
Catalogue: qt-not-notation-b-i-k-x-j-k-y-j-k-for-part-arc-labels. -/
def topPartArcLabel {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool))
    (h : ∀ j, Equiv.Perm.SameCycle (GeometricBraid.ofWord w).perm 0 j)
    (k : GeometricBraid.LongKnotColoring w h) (i : Fin (m + 1)) : ℤ :=
  climbLabels (angledWord w k) (incomingPartArcLabels w h k) i

/-- `x_j(k)`: the label of the left incoming part-arc at the `j`-th crossing (letter) of `K′`.
See more: garoufalidis-le-q-holonomic, §3.2, unnumbered (prose after Lemma 3.6).
Catalogue: qt-not-notation-b-i-k-x-j-k-y-j-k-for-part-arc-labels. -/
def leftIncomingLabel {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool))
    (h : ∀ j, Equiv.Perm.SameCycle (GeometricBraid.ofWord w).perm 0 j)
    (k : GeometricBraid.LongKnotColoring w h) (j : Fin w.length) : ℤ :=
  climbLabels ((angledWord w k).drop (j + 1)) (incomingPartArcLabels w h k)
    ⟨(w.get j).1, by have := (w.get j).1.isLt; omega⟩

/-- `y_j(k)`: the label of the right incoming part-arc at the `j`-th crossing (letter) of `K′`.
See more: garoufalidis-le-q-holonomic, §3.2, unnumbered (prose after Lemma 3.6).
Catalogue: qt-not-notation-b-i-k-x-j-k-y-j-k-for-part-arc-labels. -/
def rightIncomingLabel {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool))
    (h : ∀ j, Equiv.Perm.SameCycle (GeometricBraid.ofWord w).perm 0 j)
    (k : GeometricBraid.LongKnotColoring w h) (j : Fin w.length) : ℤ :=
  climbLabels ((angledWord w k).drop (j + 1)) (incomingPartArcLabels w h k)
    ⟨(w.get j).1 + 1, by have := (w.get j).1.isLt; omega⟩

/-- The summand `F_w(n, k) = ∏_{i=2}^{m+1} v^{2 b_i(k) + 1 - n} ∏_{j} f_{sgn ε_j}(n, n; x_j(k),
y_j(k), k_j)` of the long knot `K′` of the braid word `w` at color `n` and coloring `k`; the
weight is the eigenvalue of `K⁻¹` on the closed strands (the source prints `v^{n/2 - b_i(k)}`).
DIFFERENCE FROM THE PRINTED FORMULA. P. 1266 prints the summand with the weight
`v^{n/2 - b_i(k)}` (there `m` is the number of strands, and `f` has four arguments where
p. 1262 defines it with five: the library gives the angle `k_j` as the fifth). The library's
weight is `v^{2 b_i(k) + 1 - n}`, the eigenvalue of the `K⁻¹` of p. 1264 on `e_{b_i(k)} ∈ V(n)`.
A CHECK (not proved here): two strands, one crossing of either sign, `n = 1`.
`V(1) ⊗ V(1)` is a line, `K = 1` on it, and the one entry of `B±` is `f±(1, 1; 0, 0, 0) = 1`, so
the broken quantum trace is `1`, in the printed form and in the library's. At `k = 0` every
label is `0`; for `k ≥ 1` the factor `f±` vanishes (`[0; k] = 0`, resp. `{0}_k = 0`). So
`∑_k F_w(1, k)` is `v^{1/2}` with the printed weight and `1` with the library's: with the
printed weight, the identity on that page between the broken trace and the sum reads
`1 = v^{1/2}`.
COLOUR 0. At `n = 0` the summand need not vanish, where the broken trace is 0 (not proved here): for the empty word on one strand both products are empty and the summand is 1. The
page (p. 1266) states that identity and Proposition 3.7 with no range of `n`; the identity is
meant for `n ≥ 1`.
See more: garoufalidis-le-q-holonomic, §3.2, unnumbered (prose immediately before Proposition 3.7).
Catalogue: qt-con-the-summand-f-w-n-k. -/
def multisumSummand {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool))
    (h : ∀ j, Equiv.Perm.SameCycle (GeometricBraid.ofWord w).perm 0 j) (n : ℕ)
    (k : GeometricBraid.LongKnotColoring w h) : RatFunc ℚ :=
  (∏ i : Fin m, RatFunc.X ^ (2 * (2 * topPartArcLabel w h k i.succ + 1 - (n : ℤ)))) *
    ∏ j, (if (w.get j).2 then fPlus else fMinus) n n (leftIncomingLabel w h k j)
      (rightIncomingLabel w h k j) (k j)

/-- Habiro's cyclotomic basis function `S(n, k) = {n + k - 1}_{2k-1} / (v - v⁻¹)`, equal to
`∏_{i=n-k+1}^{n+k-1} (v^i - v^{-i}) / (v - v⁻¹)` for `k ≥ 1` and to `0` at `k = 0`.
See more: garoufalidis-le-q-holonomic, §4, unnumbered (prose stating Habiro's cyclotomic expansion).
Catalogue: qt-def-the-cyclotomic-basis-function-s-n-k. -/
def cyclotomicBasis (n k : ℕ) : RatFunc ℚ :=
  qFalling ((n : ℤ) + k - 1) (2 * (k : ℤ) - 1) / qBracket 1

/-- Climbing the empty word leaves the labels unchanged.
See more: garoufalidis-le-q-holonomic, §3.2, unnumbered (prose after Lemma 3.6).
Catalogue: qt-not-notation-b-i-k-x-j-k-y-j-k-for-part-arc-labels. -/
@[simp] theorem climbLabels_nil {m : ℕ} (ℓ : Fin m → ℤ) : climbLabels [] ℓ = ℓ := rfl

/-- Climbing `x :: d` crosses `x` after climbing `d`.
See more: garoufalidis-le-q-holonomic, §3.2, unnumbered (prose after Lemma 3.6).
Catalogue: qt-not-notation-b-i-k-x-j-k-y-j-k-for-part-arc-labels. -/
@[simp] theorem climbLabels_cons {m : ℕ} (x : (Fin (m - 1) × Bool) × ℤ)
    (d : List ((Fin (m - 1) × Bool) × ℤ)) (ℓ : Fin m → ℤ) :
    climbLabels (x :: d) ℓ = crossingLabels x.1 x.2 (climbLabels d ℓ) := rfl

end QuantumSlTwo
