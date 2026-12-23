/-
The partial Kontsevich integral of a cable: the framed integral of the cable restricted to the
chords that join points of one winding of the cabled component and of the other components.
-/
import Canon.Kontsevich.FinalFramedTangle

/-!
# The partial Kontsevich integral of a cable

The cable `K` of a framed tangle `T` along a closed component `y` replaces `y` by a closed curve
that runs `p` times along it. The framed Kontsevich integral of `K` is computed from the chords
that join points of a part `T'` of `K`: one of the `p` windings, together with the other components.
This file defines the integral over these chords.

The framed integral is the one of `Kontsevich.finalFramedTangleIntegral`, before its normalisation
at the maxima: the integral of the tangle without its framing, in which an isolated chord counts
for nothing, times the exponentials of the isolated chords on the components. It is defined for
every tangle. The integral over the chords between a tangle and a shifted copy of it gives the same
for closed components, but it diverges, when the copy approaches the tangle, if a component has both
ends at the top or both ends at the bottom.

## Main definitions

* `ComplementaryLemmas.cablePartialIntegral`: the partial integral `Z'` of a cable. Its ingredients carry
  its name:
  * `ComplementaryLemmas.cablePartialIntegral.coefficient`: the coefficient of a chord diagram in the
    integral over the chords with both feet on a given part of the tangle;
  * `ComplementaryLemmas.cablePartialIntegral.unframedTerm`: the term of degree `d` of this integral
    without framing;
  * `ComplementaryLemmas.cablePartialIntegral.part`: the part `T'` of a cable;
  * `ComplementaryLemmas.cablePartialIntegral.exponent`: the coefficients of the isolated chords;
  * `ComplementaryLemmas.cablePartialIntegral.term`: the term of degree `d` of `Z'`.
-/

noncomputable section

namespace ComplementaryLemmas

open Kontsevich

namespace cablePartialIntegral

open Jacobi MeasureTheory Set finalFramedTangleIntegral
open stringLinkIntegral (IsFeetOf)

variable {a c : ℕ}

/-- The coefficient of the chord diagram with the feet `W` in the Kontsevich integral of the tangle
`K` over the pairings all of whose chords have both feet on the part `S` of the tangle: the points
of the `i`-th component whose parameters lie in `S i`. The formula is that of
`Kontsevich.finalFramedTangleIntegral.coefficient`, which is the case in which `S` is the whole
tangle. -/
def coefficient (K : TangleB a c) (S : Fin (a + c) → Set ℝ) (d : ℕ)
    (W : Fin (a + c) → List (Fin d × Bool)) : ℂ :=
  ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d *
    ∫ τ in {τ : Fin d → ℝ | StrictAnti τ ∧ ∀ j, IsRegularLevel K (τ j)},
      ∑ᶠ P ∈ {P : Fin d → (Fin (a + c) × ℝ) × (Fin (a + c) × ℝ) |
          (∀ j, IsChord K (τ j) (P j) ∧ (P j).1.2 ∈ S (P j).1.1 ∧ (P j).2.2 ∈ S (P j).2.1) ∧
            IsFeetOf P W},
        ∏ j, (sign K (P j).1 * sign K (P j).2 * chordForm K (P j))

/-- The part of degree `d` of the Kontsevich integral of `K` over the chords with both feet on the
part `S`, without framing: the sum of the chord diagrams on the components, deframed, with their
coefficients. The deframing of a diagram with an isolated chord is zero. -/
def unframedTerm (K : TangleB a c) (S : Fin (a + c) → Set ℝ) (d : ℕ) : TangleSpace ℂ (kind a c) :=
  ∑ᶠ W : Fin (a + c) → List (Fin d × Bool), coefficient K S d W • deframed (kind a c) W

/-- The part `T'` of a cable along its closed component `y`, which runs `p` times along the curve
that was cabled: the points of `y` with their parameters in `[0, 1 / p)`, one winding, and all
points of the other components. -/
def part (a : ℕ) (y : Fin c) (p : ℕ+) : Fin (a + c) → Set ℝ :=
  Function.update (parameters a c) (Fin.natAdd a y) (Ico 0 (1 / (p : ℝ)))

/-- The coefficient of the isolated chord on the `i`-th component in the partial integral of a cable
with the framing numbers `w`: half the framing number, and on the cabled component `y` the part
`1 / p ^ 2` of this, since an isolated chord on one winding stands for `p ^ 2` chords between the
`p` windings. -/
def exponent (w : Fin (a + c) → ℤ) (y : Fin c) (p : ℕ+) (i : Fin (a + c)) : ℂ :=
  if i = Fin.natAdd a y then (w i : ℂ) / (2 * (p : ℂ) ^ 2) else (w i : ℂ) / 2

/-- The term of degree `d` of the partial integral of a cable: the integral without framing over the
chords with both feet on the part `T'`, acted on along every component by the exponential of the
isolated chord with its coefficient. -/
def term (K : TangleB a c) (w : Fin (a + c) → ℤ) (y : Fin c) (p : ℕ+) :
    ℕ → TangleSpace ℂ (kind a c) :=
  (List.finRange (a + c)).foldr
    (fun i z => act (kind a c) i (kind_eq a c i) (fun e => ofChordSpace ℂ
      (framedIntegral.expTheta (exponent w y p i) e : ChordDiagram.Space ℂ 1)) z)
    (unframedTerm K (part a y p))

theorem unframedTerm_mem_degreePart (K : TangleB a c) (S : Fin (a + c) → Set ℝ) (d : ℕ) :
    unframedTerm K S d ∈ TangleSpace.degreePart ℂ (kind a c) d := by
  refine finsum_induction _ (Submodule.zero_mem _) (fun _ _ hx hy => Submodule.add_mem _ hx hy) ?_
  exact fun W => Submodule.smul_mem _ _ (deframed_mem_degreePart _ W)

theorem term_mem_degreePart (K : TangleB a c) (w : Fin (a + c) → ℤ) (y : Fin c) (p : ℕ+) (d : ℕ) :
    term K w y p d ∈ TangleSpace.degreePart ℂ (kind a c) d := by
  unfold term
  induction List.finRange (a + c) generalizing d with
  | nil => exact unframedTerm_mem_degreePart K _ d
  | cons i l ih =>
    exact act_mem_degreePart _ i _
      (fun e => ofChordSpace_mem_degreePart ℂ e _ (SetLike.coe_mem _)) ih d

end cablePartialIntegral

open Jacobi in
/-- The partial integral `Z'` of a cable. The framed tangle `K` in its box, with the framing numbers
`w`, is a cable of a framed tangle `T` along a closed component: its closed component `y` runs `p`
times along that component of `T`, which it replaces. The part `T'` of `K` consists of the points of
`y` with parameters in `[0, 1 / p)`, which are one winding, and of the other components. Then `Z'`
is the framed Kontsevich integral of `K` over the pairings all of whose chords have both feet on
`T'`. As in `Kontsevich.finalFramedTangleIntegral`, before the normalisation at the maxima, this is

`Z' = Z(K, T') · ∏_i exp (x_i Θ_i)`,

where `Z(K, T')` is the integral over these pairings for the tangle without its framing, a series of
framed diagrams through the deframing, and `Θ_i` is the isolated chord on the `i`-th component. Its
coefficient `x_i` is half the framing number `w i`, and on the component `y` the part `1 / p ^ 2` of
this: each of the `p ^ 2` lifts of an isolated chord on one winding to the `p` windings has the same
share in the framing of `K`, as the windings approach each other.

In the proof of the formula for cables the integral of `K` is the image of `Z'` under the `p`-fold
cabling of diagrams, and `Z'` tends to the integral of `T` joined with `exp (q Θ / (2 p))` on the
component `y`, as the windings approach that component of `T`.

See more: cdm-vassiliev-book p.270
See more: standard textbooks
Convention: for coprime `p`, `q`, with `p` the number of windings; kept for every framed tangle `K`, cable or not; isolated chords have the coefficients that the integral takes in the limit of the proof, finite also if a component has both ends at the top; diagrams are Jacobi diagrams modulo STU. -/
def cablePartialIntegral {a c : ℕ} (K : TangleB a c) (w : Fin (a + c) → ℤ) (y : Fin c) (p : ℕ+) :
    GradedCompletion.space
      (TangleSpace.degreePart ℂ (finalFramedTangleIntegral.kind a c)) :=
  ⟨cablePartialIntegral.term K w y p, cablePartialIntegral.term_mem_degreePart K w y p⟩

end ComplementaryLemmas

end
