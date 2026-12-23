import Canon.Knot.Framed
import Canon.Knot.PairLinkingNumber
import Canon.Knot.Transverse

/-!
# The contact framing of a transverse link

The planes of the standard contact structure of `ℝ³` have the nowhere-zero section
`∂_x + y ∂_z`.  Along a transverse link this section is nowhere tangent to the link, so that it
frames the link.  Pushing the components off along it gives a matrix of linking numbers, in which
the self-linking numbers of the components stand on the diagonal and whose sum is the self-linking
number of the transverse link.

## Main definitions

* `Published.Contact.contactFraming L hL`: the framed link that a transverse link `L` becomes.
* `Published.Contact.contactLinkingNumber L i j`: the linking number of the component `i` with the
  component `j` pushed off along the section.
-/

open Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published.Contact

variable {n : ℕ}

/-- The **contact framing** of a transverse link `L` in `ℝ³`: the framed link whose curves are those
of `L` and whose normal field is the nowhere-zero section `∂_x + y ∂_z` of the contact planes,
restricted to `L`.  The field is nowhere tangent to the link because the link is transverse to the
planes.

See more: standard textbooks
Convention: of the nowhere-zero sections of the contact planes over `ℝ³` the section `∂_x + y ∂_z` is taken; every other one gives an isotopic framed link. -/
def contactFraming (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hL : L.IsTransverse) :
    Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n where
  toLink := L
  framing i t := Knot.contactSection (L i t)
  contDiff_framing' i := by
    have h : ContDiff ℝ ∞ (L i) := (L.contMDiff i).contDiff
    rw [contDiff_euclidean] at h ⊢
    intro k
    fin_cases k
    · exact contDiff_const
    · exact contDiff_const
    · exact h 1
  periodic_framing' i t := congrArg Knot.contactSection (L.periodic i t)
  not_tangent' i t c h := by
    have h0 : Knot.standardContactForm (L i t) (Knot.contactSection (L i t)) = 0 := by
      simp [Knot.standardContactForm, Knot.contactSection]
    rw [h, map_smul, smul_eq_mul, mul_eq_zero, or_iff_left (hL i t).ne'] at h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    simp [h0, Knot.contactSection] at h1

/-- The linking number of the component `i` of a transverse link `L` in `ℝ³` with its component `j`
pushed off a little along the section `∂_x + y ∂_z` of the contact planes: the value that
`lk (L_i, L_j + ε (∂_x + y ∂_z))` has for all small `ε > 0`.  For different components it is their
linking number, and for `i = j` it is the self-linking number of the transverse knot `L_i`.

See more: standard textbooks
Convention: the value for all small `ε > 0` is written as the limit of integers for `ε → 0` from above; a link that is not transverse need not have one, and then the number is arbitrary. -/
def contactLinkingNumber (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i j : Fin n) : ℤ :=
  limUnder (𝓝[>] (0 : ℝ)) fun ε : ℝ =>
    Knot.lk (L i) fun t => L j t + ε • Knot.contactSection (L j t)

end Published.Contact
