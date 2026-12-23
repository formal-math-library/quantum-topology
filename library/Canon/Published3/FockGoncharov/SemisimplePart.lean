/-
The semisimple part of the monodromy of a framed local system about a puncture.
-/
import Canon.FockGoncharov.HigherTeichmuller.FramedLocalSystem
import Canon.Surface.PieceChart

/-!
# The semisimple part of the monodromy about a puncture

An element of `PGL_m(K)` that fixes a complete flag acts by a scalar on each of the `m` successive
quotients of the flag.  These scalars, up to a common factor, are its image in the Cartan group, the
quotient of the stabiliser of the flag by the unipotent radical.  The monodromy of a framed local
system about a puncture fixes the flag of the framing, and its image in the Cartan group is called
its semisimple part: the eigenvalues of the monodromy, in the order that the framing gives them.

## Main definitions

* `Published3.IsFlagSpectrum A F t`: the element `A` fixes the flag `F` and has on its quotients the
  eigenvalues `t`.
* `Published3.HasPunctureSpectrum o L p t`: the semisimple part of the monodromy of `L` about the
  puncture `p` of the surface with the orientation `o`.
-/

open FockGoncharov Matrix Metric
open scoped ContDiff Manifold MatrixGroups

namespace Published3

universe u v

variable {K : Type v} [Field K] {m : ℕ}

/-- The element `A` of `PGL_m(K)` fixes the complete flag `F`, and some representative of `A` acts
on the successive quotients of `F` by the scalars `t 0, …, t (m - 1)`: in a basis whose vectors span
the members of `F` successively, the columns of `g`, the representative has an upper triangular
matrix `b` with the diagonal `t`.

See more: fock-goncharov-moduli-local-systems p.106
Convention: a point of the Cartan group of `PGL_m`, the torus of diagonal matrices up to scalars, is given by the entries `t` of any representative. -/
def IsFlagSpectrum (A : PGL(m, K)) (F : Flag K m) (t : Fin m → K) : Prop :=
  ∃ g b : GL (Fin m) K, (g : Flag K m) = F ∧ b ∈ HigherTeichmuller.borelUpper m K ∧
    ProjGenLinGroup.mk (g * b * g⁻¹) = A ∧ ∀ i, (b : Matrix (Fin m) (Fin m) K) i i = t i

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {P : Finset M}

/-- The coordinate `e` of the oriented surface is one about the puncture `p`: its origin is `p`, it
preserves the orientation there, and it covers the closed unit disc, in which `p` is the only
puncture. -/
def IsPunctureCoordinate (o : Manifold.Orientation I M) (p : P) (e : OpenPartialHomeomorph M ℂ) :
    Prop :=
  e.symm 0 = p ∧ Surface.PreservesOrientationAt o e.symm 0 ∧ closedBall 0 1 ⊆ e.target ∧
    ∀ z ∈ closedBall (0 : ℂ) 1, e.symm z ∈ P → z = 0

/-- The **semisimple part of the monodromy** of the framed local system `L` about the puncture `p`
of an oriented surface, enhanced by the framing: the eigenvalues `t` of the parallel transport along
a small circle about `p`, in the order given by the flag of the framing, up to a common factor.  The
circle is the unit circle of a coordinate about `p` such that the flags of the framing are flat on
the punctured unit disc, and it runs round `p` once in the positive sense.  So `t` is the value at
`L` of the map from the moduli space of framed `PGL_m`-local systems to the Cartan group that
belongs to `p`.

See more: fock-goncharov-moduli-local-systems p.106
See more: goncharov-shen-donaldson-thomas-trasnsformations p.66
Convention: the sense is that of the orientation, counterclockwise about `p`; a point of the Cartan group of `PGL_m` is given by the entries `t` of any representative. -/
def HasPunctureSpectrum (o : Manifold.Orientation I M) (L : FramedLocalSystem K m P) (p : P)
    (t : Fin m → K) : Prop :=
  ∃ e : OpenPartialHomeomorph M ℂ, IsPunctureCoordinate o p e ∧
    (∀ (x y : ↥((P : Set M)ᶜ)) (γ : Path x y), (∀ s, (γ s : M) ∈ e.symm '' closedBall 0 1) →
      L.flag p y = transport L.localSystem γ • L.flag p x) ∧
    ∃ (x : ↥((P : Set M)ᶜ)) (γ : Path x x),
      (∀ s : unitInterval, (γ s : M) = e.symm (Circle.exp (2 * Real.pi * s))) ∧
        IsFlagSpectrum (transport L.localSystem γ) (L.flag p x) t

end Published3
