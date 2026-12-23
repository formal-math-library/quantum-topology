import Canon.RepresentationTheory.QuantumGroup.SixJ.Symbol
import Canon.Topology.Triangulation.Ideal


noncomputable section

open QuantumGroup

universe u

namespace TuraevViro

abbrev TetrahedronEdge : Type := {p : Sym2 (Fin 4) // ¬p.IsDiag}

def tetrahedronEdge (k l : Fin 4) (h : k ≠ l := by decide) : TetrahedronEdge :=
  ⟨s(k, l), Sym2.mk_isDiag_iff.not.mpr h⟩

def faceEdge (a : Fin 4) (b c : Fin 3) (h : b ≠ c := by decide) : TetrahedronEdge :=
  tetrahedronEdge (a.succAbove b) (a.succAbove c) (Fin.succAbove_right_injective.ne h)

def IsAdmissibleTetrahedronColoring (r : ℕ) (c : TetrahedronEdge → ℕ) : Prop :=
  ∀ a : Fin 4,
    IsAdmissibleColorTriple r (c (faceEdge a 0 1)) (c (faceEdge a 1 2)) (c (faceEdge a 0 2))

end TuraevViro

namespace TetrahedralGluing

open TuraevViro

variable {τ : Type u} (g : TetrahedralGluing τ)

def EdgeGlued (x y : τ × TetrahedronEdge) : Prop :=
  ∃ a : Fin 4, a ∉ (x.2 : Sym2 (Fin 4)) ∧ (g.partner (x.1, a)).1 = y.1 ∧
    (y.2 : Sym2 (Fin 4)) = (x.2 : Sym2 (Fin 4)).map (g.vertexMap (x.1, a))

def Edge : Type u := Quot g.EdgeGlued

def edge (t : τ) (k l : Fin 4) (h : k ≠ l := by decide) : g.Edge :=
  Quot.mk g.EdgeGlued (t, tetrahedronEdge k l h)

def tetrahedronColoring (c : g.Edge → ℕ) (t : τ) : TetrahedronEdge → ℕ :=
  fun e => c (Quot.mk g.EdgeGlued (t, e))

def IsAdmissibleColoring (r : ℕ) (c : g.Edge → ℕ) : Prop :=
  ∀ t : τ, IsAdmissibleTetrahedronColoring r (g.tetrahedronColoring c t)

/-- The weight `|e|_c` of the edge `e` of a coloured triangulation: the quantum dimension
`(-1)^i [i + 1]` at `q` of its colour `i = c e`.

See more: detcherry-kalfagianni-yang-tv-volume p.22
See more: detcherry-kalfagianni-yang-tv-volume p.9
See more: detcherry-kalfagianni-yang-tv-volume p.10
Convention: stated for any unit `q` and any colouring, without a level: the page's case is `q` a root of unity of level `r` and `c` admissible at level `r`, the same formula; colours are the naturals `i`, twice the spins. -/
def edgeWeight (q : ℂˣ) (c : g.Edge → ℕ) (e : g.Edge) : ℂ := colorWeight q (c e)

def faceWeight (q : ℂˣ) (c : g.Edge → ℕ) (t : τ) (a : Fin 4) : ℂ :=
  let c' := g.tetrahedronColoring c t
  trihedralCoefficient q (c' (faceEdge a 0 1)) (c' (faceEdge a 1 2)) (c' (faceEdge a 0 2))

/-- The weight `|f|_c = ⟨i, j, k⟩` of the face of the tetrahedron `t` opposite its vertex `a`: the
theta symbol of the colours of its three edges. It goes with `sixJTetrahedronWeight`, and it is
not the trihedral weight `faceWeight` that goes with `tetrahedronWeight`; the tests relate the two
pairs.

See more: detcherry-kalfagianni-yang-tv-volume p.22
See more: detcherry-kalfagianni-yang-tv-volume p.9
See more: detcherry-kalfagianni-yang-tv-volume p.10
See more: detcherry-kalfagianni-yang-tv-volume p.22
Convention: the normalisation of the source's Appendix A, `(-1)^((i+j+k)/2) [x]![y]![z]!/[(i+j+k)/2+1]!`, not that of its Section 2; any unit `q` and any colouring, the page's case being `c` admissible at level `r`, with the same formula; colours are the naturals `i`, twice the spins. -/
def thetaFaceWeight (q : ℂˣ) (c : g.Edge → ℕ) (t : τ) (a : Fin 4) : ℂ :=
  let c' := g.tetrahedronColoring c t
  thetaSymbol q (c' (faceEdge a 0 1)) (c' (faceEdge a 1 2)) (c' (faceEdge a 0 2))

def tetrahedronWeight (q : ℂˣ) (c : g.Edge → ℕ) (t : τ) : ℂ :=
  let c' := g.tetrahedronColoring c t
  tetrahedralCoefficient q (c' (tetrahedronEdge 0 1)) (c' (tetrahedronEdge 0 2))
    (c' (tetrahedronEdge 1 2)) (c' (tetrahedronEdge 2 3)) (c' (tetrahedronEdge 1 3))
    (c' (tetrahedronEdge 0 3))

def sixJTetrahedronWeight (q : ℂˣ) (c : g.Edge → ℕ) (t : τ) : ℂ :=
  let c' := g.tetrahedronColoring c t
  sixJSymbol q (c' (tetrahedronEdge 0 1)) (c' (tetrahedronEdge 0 2)) (c' (tetrahedronEdge 1 2))
    (c' (tetrahedronEdge 2 3)) (c' (tetrahedronEdge 1 3)) (c' (tetrahedronEdge 0 3))

def spinTetrahedronWeight (q : ℂˣ) (c : g.Edge → ℕ) (t : τ) : ℂ :=
  let c' : TetrahedronEdge → ℚ := fun e => (g.tetrahedronColoring c t e : ℚ) / 2
  spinSixJSymbol q (c' (tetrahedronEdge 0 1)) (c' (tetrahedronEdge 0 2))
    (c' (tetrahedronEdge 1 2)) (c' (tetrahedronEdge 2 3)) (c' (tetrahedronEdge 1 3))
    (c' (tetrahedronEdge 0 3))

end TetrahedralGluing
