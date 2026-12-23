import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.CubeEdge
import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.Homology
import Mathlib.Data.PEquiv

/-!
# Local maps of Khovanov–Rozansky cubes

Where two marked link diagrams differ in a disc only, each of their cubes is the tensor product
of a factor for the inside and one common factor for the outside. The maps of the movie steps are
the tensor products of the identity of the outside with maps of the inside, up to homotopy.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

/-- A marking of a link diagram, the diagram being taken as a tangle without boundary. -/
abbrev LinkMarking (D : LinkDiagram) : Type := Marking (VirtualTangleDiagram.ofLinkDiagram D)

namespace LinkMarking

variable {D : LinkDiagram} (μ : LinkMarking D) (n : ℕ)

/-- A chain of the cube of a marked link diagram. -/
abbrev Chain : Type := Finset (Fin D.numCrossings) → Finset (Fin μ.numRows) → μ.Ring

/-- The differential of each factorization in the cube. -/
def totalDifferential : μ.Chain →ₗ[ℚ] μ.Chain :=
  LinearMap.pi fun s =>
    ((koszulDifferential (μ.first n s) (μ.second s)).restrictScalars ℚ).comp (LinearMap.proj s)

/-- The signed sum of the edges of the cube. -/
def edgeDifferential : μ.Chain →ₗ[ℚ] μ.Chain :=
  LinearMap.pi fun s => ∑ c,
    if (c ∈ s ↔ D.isPositive c = false) then
      (Marking.edgeSign (VirtualTangleDiagram.ofLinkDiagram D) s c : ℚ) •
        ((μ.neighbourMap n s c).restrictScalars ℚ).comp (LinearMap.proj (symmDiff s {c}))
    else 0

/-- The chains of parity `p`, homological degree `i` and quantum degree `j`. -/
def part (p : ZMod 2) (i j : ℤ) : Set μ.Chain :=
  {v | ∀ s S a b, ((v s S).coeff a).coeff b ≠ 0 →
    (S.card : ZMod 2) = p ∧ resolutionHeight D s = i ∧
      2 * (a.degree : ℤ) + (∑ r ∈ S, μ.rowDegree n s r) - s.card + resolutionShift n D s = j}

/-- Exterior multiplication by the row `r` in each resolution. -/
def rowUp (r : Fin μ.numRows) : μ.Chain →ₗ[ℚ] μ.Chain :=
  LinearMap.pi fun s =>
    ((koszulDifferential (R := μ.Ring) (Pi.single r 1) 0).restrictScalars ℚ).comp
      (LinearMap.proj s)

/-- Contraction with the row `r` in each resolution. -/
def rowDown (r : Fin μ.numRows) : μ.Chain →ₗ[ℚ] μ.Chain :=
  LinearMap.pi fun s =>
    ((koszulDifferential (R := μ.Ring) 0 (Pi.single r 1)).restrictScalars ℚ).comp
      (LinearMap.proj s)

/-- The map that makes the crossing `c` wide, with the sign of an edge of the cube and the
identity on the rows. -/
def wideUp (c : Fin D.numCrossings) : μ.Chain →ₗ[ℚ] μ.Chain :=
  LinearMap.pi fun s =>
    if c ∈ s then
      (Marking.edgeSign (VirtualTangleDiagram.ofLinkDiagram D) s c : ℚ) •
        LinearMap.proj (s.erase c)
    else 0

/-- The map that makes the crossing `c` smoothed, with the sign of an edge of the cube and the
identity on the rows. -/
def wideDown (c : Fin D.numCrossings) : μ.Chain →ₗ[ℚ] μ.Chain :=
  LinearMap.pi fun s =>
    if c ∈ s then 0 else
      (Marking.edgeSign (VirtualTangleDiagram.ofLinkDiagram D) s c : ℚ) •
        LinearMap.proj (insert c s)

/-- The mark lies on the point `z` of the diagram, a slot naming the edge at it. -/
def MarkLiesOn : μ.InternalMark →
    (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles → Prop
  | .inl m, .inl y => m.1.1 = .inl y ∨ m.1.1 = .inl (D.edge y)
  | .inr m, .inr k => m.1 = k
  | _, _ => False

end LinkMarking

/-- Two marked link diagrams with a matching of a part of each with a part of the other, called
their common outside, so that each complex is the tensor product of one common factor with a
factor for the inside, the rest. Partial bijections match crossings with their signs and the marks
at their four slots, and arcs with their two marks.


-/
structure DiagramMatching (D D' : LinkDiagram) where
  /-- The marks on the first diagram. -/
  marking : LinkMarking D
  /-- The marks on the second diagram. -/
  marking' : LinkMarking D'
  circleMarks_pos : ∀ k, 0 < marking.circleMarks k
  circleMarks_pos' : ∀ k, 0 < marking'.circleMarks k
  /-- The crossings outside. -/
  crossings : Fin D.numCrossings ≃. Fin D'.numCrossings
  /-- The marks outside or on the boundary of the disc. -/
  marks : marking.InternalMark ≃. marking'.InternalMark
  /-- The arcs outside. -/
  arcs : Fin marking.arcs.length ≃. Fin marking'.arcs.length
  isPositive_eq : ∀ c c', c' ∈ crossings c → D'.isPositive c' = D.isPositive c
  slot_eq : ∀ c c', c' ∈ crossings c → ∀ k : Fin 4, ∃ m m', m' ∈ marks m ∧
    marking.slotVariable (c, k) = MvPolynomial.X m ∧
    marking'.slotVariable (c', k) = MvPolynomial.X m'
  arc_eq : ∀ j j', j' ∈ arcs j → ∃ m m' l l', m' ∈ marks m ∧ l' ∈ marks l ∧
    marking.arcs.get j = (MvPolynomial.X m, MvPolynomial.X l) ∧
    marking'.arcs.get j' = (MvPolynomial.X m', MvPolynomial.X l')

namespace DiagramMatching

variable {D D' : LinkDiagram} (L : DiagramMatching D D') (n : ℕ)

/-- The same matching, from the second diagram to the first. -/
def symm : DiagramMatching D' D where
  marking := L.marking'
  marking' := L.marking
  circleMarks_pos := L.circleMarks_pos'
  circleMarks_pos' := L.circleMarks_pos
  crossings := L.crossings.symm
  marks := L.marks.symm
  arcs := L.arcs.symm
  isPositive_eq c c' h := (L.isPositive_eq c' c ((PEquiv.mem_iff_mem _).1 h)).symm
  slot_eq c c' h k :=
    have ⟨m, m', hm, hs, hs'⟩ := L.slot_eq c' c ((PEquiv.mem_iff_mem _).1 h) k
    ⟨m', m, (PEquiv.mem_iff_mem _).2 hm, hs', hs⟩
  arc_eq j j' h :=
    have ⟨m, m', l, l', hm, hl, hs, hs'⟩ := L.arc_eq j' j ((PEquiv.mem_iff_mem _).1 h)
    ⟨m', m, l', l, (PEquiv.mem_iff_mem _).2 hm, (PEquiv.mem_iff_mem _).2 hl, hs', hs⟩

/-- The matching of the first diagram with itself with the same outside. -/
def source : DiagramMatching D D where
  marking := L.marking
  marking' := L.marking
  circleMarks_pos := L.circleMarks_pos
  circleMarks_pos' := L.circleMarks_pos
  crossings := L.crossings.trans L.crossings.symm
  marks := L.marks.trans L.marks.symm
  arcs := L.arcs.trans L.arcs.symm
  isPositive_eq c c' h := by
    obtain ⟨d, hd, hd'⟩ := (PEquiv.mem_trans _ _ _ _).1 h
    rw [PEquiv.inj L.crossings hd ((PEquiv.mem_iff_mem _).1 hd')]
  slot_eq c c' h k := by
    obtain ⟨d, hd, hd'⟩ := (PEquiv.mem_trans _ _ _ _).1 h
    obtain rfl := PEquiv.inj L.crossings hd ((PEquiv.mem_iff_mem _).1 hd')
    obtain ⟨m, m', hm, hs, -⟩ := L.slot_eq c d hd k
    exact ⟨m, m, (PEquiv.mem_trans _ _ _ _).2 ⟨m', hm, (PEquiv.mem_iff_mem _).2 hm⟩, hs, hs⟩
  arc_eq j j' h := by
    obtain ⟨d, hd, hd'⟩ := (PEquiv.mem_trans _ _ _ _).1 h
    obtain rfl := PEquiv.inj L.arcs hd ((PEquiv.mem_iff_mem _).1 hd')
    obtain ⟨m, m', l, l', hm, hl, hs, -⟩ := L.arc_eq j d hd
    exact ⟨m, m, l, l, (PEquiv.mem_trans _ _ _ _).2 ⟨m', hm, (PEquiv.mem_iff_mem _).2 hm⟩,
      (PEquiv.mem_trans _ _ _ _).2 ⟨l', hl, (PEquiv.mem_iff_mem _).2 hl⟩, hs, hs⟩

/-- A row outside of the first diagram and the same row of the second. -/
def RowsMatch (r : Fin L.marking.numRows) (r' : Fin L.marking'.numRows) : Prop :=
  (∃ c c' t, c' ∈ L.crossings c ∧ r = Fin.castAdd _ (finProdFinEquiv (c, t)) ∧
      r' = Fin.castAdd _ (finProdFinEquiv (c', t))) ∨
    ∃ j j', j' ∈ L.arcs j ∧ r = Fin.natAdd _ j ∧ r' = Fin.natAdd _ j'

/-- The map is linear over the factor outside, as the tensor product of the identity outside with a
map inside of parity `p` and of homological parity `h` is: it commutes, with the signs of a tensor
product, with the marks and rows outside and with the changes of resolution at the crossings
outside. -/
def IsOutsideLinear (p h : ZMod 2) (f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain) : Prop :=
  (∀ m m', m' ∈ L.marks m → ∀ v, f ((MvPolynomial.X m : L.marking.Ring) • v) =
      (MvPolynomial.X m' : L.marking'.Ring) • f v) ∧
  (∀ r r', L.RowsMatch r r' →
    f ∘ₗ L.marking.rowUp r = (-1 : ℚ) ^ p.val • L.marking'.rowUp r' ∘ₗ f ∧
    f ∘ₗ L.marking.rowDown r = (-1 : ℚ) ^ p.val • L.marking'.rowDown r' ∘ₗ f) ∧
  ∀ c c', c' ∈ L.crossings c →
    f ∘ₗ L.marking.wideUp c = (-1 : ℚ) ^ h.val • L.marking'.wideUp c' ∘ₗ f ∧
    f ∘ₗ L.marking.wideDown c = (-1 : ℚ) ^ h.val • L.marking'.wideDown c' ∘ₗ f

/-- The map has parity `p`, homological degree `h` and quantum degree `q`. -/
def IsHomogeneous (p : ZMod 2) (h q : ℤ) (f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain) : Prop :=
  ∀ p₀ i j, Set.MapsTo f (L.marking.part n p₀ i j) (L.marking'.part n (p₀ + p) (i + h) (j + q))

/-- The map `f`, of parity `p` and quantum degree `q`, is a morphism of complexes of factorizations
relative to the common outside, as a map of the insides tensored with the identity of the outside
is: it commutes with the factorizations, and with the edges of the cube up to a homotopy of
factorizations, and it and that homotopy are linear over the factor outside, with Koszul signs.

Marks inside impose nothing. With no outside these are all maps of complexes for links; `(p, q)`
is the shift of the target and odd maps anticommute. -/
def IsChainMap (p : ZMod 2) (q : ℤ) (f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain) : Prop :=
  L.IsOutsideLinear p 0 f ∧ L.IsHomogeneous n p 0 q f ∧
  L.marking'.totalDifferential n ∘ₗ f = (-1 : ℚ) ^ p.val • f ∘ₗ L.marking.totalDifferential n ∧
  ∃ K, L.IsOutsideLinear (p + 1) 1 K ∧ L.IsHomogeneous n (p + 1) 1 (q - (n + 1)) K ∧
    L.marking'.edgeDifferential n ∘ₗ f - f ∘ₗ L.marking.edgeDifferential n =
      L.marking'.totalDifferential n ∘ₗ K +
        (-1 : ℚ) ^ p.val • K ∘ₗ L.marking.totalDifferential n

/-- The map is zero in the homotopy category of complexes of factorizations relative to the common
outside.

There is a homotopy `h` along the complex, each component a morphism of factorizations, and in
each height a homotopy `K` of factorizations, both linear over the factor outside. -/
def IsNullHomotopic (p : ZMod 2) (q : ℤ) (f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain) : Prop :=
  ∃ h K,
    L.IsOutsideLinear p 1 h ∧ L.IsHomogeneous n p (-1) q h ∧
    L.marking'.totalDifferential n ∘ₗ h = (-1 : ℚ) ^ p.val • h ∘ₗ L.marking.totalDifferential n ∧
    L.IsOutsideLinear (p + 1) 0 K ∧ L.IsHomogeneous n (p + 1) 0 (q - (n + 1)) K ∧
    f = L.marking'.edgeDifferential n ∘ₗ h + h ∘ₗ L.marking.edgeDifferential n +
      (L.marking'.totalDifferential n ∘ₗ K +
        (-1 : ℚ) ^ p.val • K ∘ₗ L.marking.totalDifferential n)

/-- A chain map that is an isomorphism in that homotopy category, by an inverse of the same kind.

Its degree is `0` and its parity `p`, as for the map of a move; a composite there and back is
compared with the identity over the same outside. -/
def IsHomotopyEquivalence (p : ZMod 2) (f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain) : Prop :=
  L.IsChainMap n p 0 f ∧ ∃ g, L.symm.IsChainMap n p 0 g ∧
    L.source.IsNullHomotopic n 0 0 (g ∘ₗ f - LinearMap.id) ∧
    L.symm.source.IsNullHomotopic n 0 0 (f ∘ₗ g - LinearMap.id)

end DiagramMatching

end Canon.LinkHomology.KhovanovRozansky
