/-
The family of Kauffman-bracket quantum field theories of an admissible sequence of roots.
-/
import Canon.Skein.WRT.Asymptotic
import Canon.WRT.TQFT

/-!
# The theories `(V_n, Z_n)` of an admissible sequence

An admissible sequence `θ` has a root of unity `A_n = exp (iπθ_n)` of order `2 p_n` for every
index `n`, hence a theory of Blanchet, Habegger, Masbaum and Vogel with index `p_n` for every `n`:
a vector space for each surface, a vector in it for each 3-manifold bounded by the surface, and
linear maps for the cobordisms.

## Main definitions

* `WRT.AdmissibleSequence.stateSpace θ n S`: the space `V_n(S)`.
* `WRT.AdmissibleSequence.wrtInvariant θ n M L`: the vector `Z_n(M, L)`.
* `WRT.AdmissibleSequence.IsCobordismMap θ n W K T`: the linear map `T` is `Z_n(W, K)`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace WRT.AdmissibleSequence

variable (θ : AdmissibleSequence)

/-- The vector space `V_n(S)` that the theory of the sequence `θ` at index `n` gives to the closed
surface `S`: the space of Blanchet, Habegger, Masbaum and Vogel with index `p_n` at the root
`A_n = exp (iπθ_n)`.

See more: marche-sqrt-minus-one p.13
See more: marche-sqrt-minus-one p.13
Convention: the index starts at 0, so `n` here is the source's `n + 1`; surfaces carry Walker's Lagrangian subspaces, in place of `p₁`-structures, as in `WRT.StateSpace`. -/
abbrev stateSpace (n : ℕ) (S : BordismB.ExtendedSurface) : Type 1 :=
  WRT.StateSpace (θ.p n) (θ.root n) S

/-- The vector `Z_n(M, L)` of the 3-manifold `M` bounded by the surface `S`, with the framed link
`L` in it, in the space `V_n(S)`.  For a closed manifold, `S` is empty.

See more: marche-sqrt-minus-one p.13
See more: marche-sqrt-minus-one p.13
Convention: a manifold bounded by `S` is an extended bordism to `S` from a surface without points; it has an integer weight for the framing anomaly and may carry a framed link. -/
def wrtInvariant (n : ℕ) {S E : BordismB.ExtendedSurface} [IsEmpty E.surface.carrier]
    (M : BordismB.ExtendedBordismB E S)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) : θ.stateSpace n S :=
  WRT.StateSpace.mk _ _ M L

/-- The linear map `T : V_n(S) → V_n(S')` is the map `Z_n(W, K)` of the cobordism `W` from `S` to
`S'` with the framed link `K` in it: it carries the vector of a 3-manifold bounded by `S` to the
vector of what is obtained by gluing `W` to it, the link `K` being added to its link.

See more: marche-sqrt-minus-one p.13
See more: marche-sqrt-minus-one p.13
Convention: a relation; the vectors `Z_n(M, L)` span `V_n(S)`, so it fixes the value of `T` at every vector whose gluing with `W` exists; that there is such a map is part of the theorem of Blanchet, Habegger, Masbaum and Vogel. -/
def IsCobordismMap (n : ℕ) {S S' : BordismB.ExtendedSurface}
    (W : BordismB.ExtendedBordismB S S')
    (K : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier)
    (T : θ.stateSpace n S →ₗ[ℂ] θ.stateSpace n S') : Prop :=
  ∀ (E : BordismB.ExtendedSurface) (_ : IsEmpty E.surface.carrier)
    (M : BordismB.ExtendedBordismB E S)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier)
    (X : BordismB.ExtendedBordismB E S')
    (LX : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
    (j₁ : M.toBordismB.carrier → X.toBordismB.carrier)
    (j₂ : W.toBordismB.carrier → X.toBordismB.carrier),
    M.IsGluing W X j₁ j₂ →
    (LX : Set X.toBordismB.carrier) =
      j₁ '' (L : Set M.toBordismB.carrier) ∪ j₂ '' (K : Set W.toBordismB.carrier) →
    T (θ.wrtInvariant n M L) = θ.wrtInvariant n X LX

end WRT.AdmissibleSequence
