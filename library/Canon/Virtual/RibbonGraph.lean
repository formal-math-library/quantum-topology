/-
The ribbon graph of the black regions of a checkerboard coloured virtual link diagram.
-/
import Canon.Combinatorics.RibbonGraph.BollobasRiordan
import Canon.Lemmas.Perm.FirstReturn
import Canon.Virtual.BlackRegion

/-!
# The ribbon graph of a checkerboard coloured virtual link diagram

The black regions on the surface of the diagram are discs; a small band across each classical
crossing joins the two black corners there.

## Main definitions

* `Virtual.LinkDiagram.ribbonGraph`: the ribbon graph of the black regions.
* `Virtual.LinkDiagram.negativeEdges`: the edges with the sign `-`.
-/

namespace Virtual.LinkDiagram

variable {D : LinkDiagram} {χ : D.code.Dart → Bool}

/-- The first black corner at a classical crossing met on the walk after `d`, sought for `k`
steps. -/
def cornerAfter (D : LinkDiagram) : ℕ → D.code.Dart → D.code.Dart
  | 0, d => d
  | k + 1, d => if D.isVirtual (D.nextCorner d).1 then cornerAfter D k (D.nextCorner d)
      else D.nextCorner d

/-- If the walk comes to a classical crossing within `k` steps, `cornerAfter` finds the first. -/
theorem cornerAfter_spec (D : LinkDiagram) : ∀ (k : ℕ) (d : D.code.Dart) (j : ℕ), 0 < j → j ≤ k →
    D.isVirtual ((D.nextCorner ^ j) d).1 = false →
    ∃ i, 0 < i ∧ D.cornerAfter k d = (D.nextCorner ^ i) d ∧
      D.isVirtual ((D.nextCorner ^ i) d).1 = false ∧
      ∀ l, 0 < l → l < i → D.isVirtual ((D.nextCorner ^ l) d).1 ≠ false := by
  intro k
  induction k with
  | zero => intro d j hj hjk; omega
  | succ k ih =>
    intro d j hj hjk hv
    by_cases h : D.isVirtual (D.nextCorner d).1 = false
    · refine ⟨1, Nat.one_pos, ?_, by simpa using h, fun l hl hl' => by omega⟩
      simp [cornerAfter, h]
    · have hj2 : 2 ≤ j := by
        by_contra hlt
        obtain rfl : j = 1 := by omega
        exact h (by simpa using hv)
      have e : ∀ l, (D.nextCorner ^ l) (D.nextCorner d) = (D.nextCorner ^ (l + 1)) d := fun l => by
        rw [pow_succ, Equiv.Perm.mul_apply]
      obtain ⟨i, hi, h1, h2, h3⟩ := ih (D.nextCorner d) (j - 1) (by omega) (by omega)
        (by rw [e, Nat.sub_add_cancel hj]; exact hv)
      refine ⟨i + 1, by omega, ?_, by rw [← e]; exact h2, fun l hl hli => ?_⟩
      · rw [← e, ← h1]
        simp [cornerAfter, h]
      · rcases Nat.lt_or_ge l 2 with hl2 | hl2
        · obtain rfl : l = 1 := by omega
          simpa using h
        · have := h3 (l - 1) (by omega) (by omega)
          rw [e, Nat.sub_add_cancel hl] at this
          exact this

/-- From a corner at a classical crossing the walk returns to one within one more step than
there are darts. -/
theorem exists_cornerAfter (D : LinkDiagram) (d : D.code.Dart) (hd : D.isVirtual d.1 = false) :
    ∃ j, 0 < j ∧ j ≤ 4 * D.code.numCrossings + 1 ∧
      D.isVirtual ((D.nextCorner ^ j) d).1 = false := by
  obtain ⟨j, hj, hle, hj'⟩ := (Equiv.Perm.SameCycle.refl D.nextCorner d).exists_pow_eq
  refine ⟨j, hj, hle.trans ?_, by rw [hj']; exact hd⟩
  have h := Finset.card_le_univ (D.nextCorner.cycleOf d).support
  have h4 : Fintype.card D.code.Dart = 4 * D.code.numCrossings := by
    simp [Diagram.PD.Dart, Diagram.PD.Crossing, Fintype.card_prod, ZMod.card, Nat.mul_comm]
  omega

/-- The next black corner on the boundary of a black region. -/
def nextBlackCorner (hχ : D.IsCheckerboardColouring χ) (h : D.BlackCorner χ) : D.BlackCorner χ :=
  ⟨D.cornerAfter (4 * D.code.numCrossings + 1) h.1, by
    obtain ⟨j, hj, hjk, hv⟩ := D.exists_cornerAfter h.1 h.2.1
    obtain ⟨i, -, e, hi, -⟩ := D.cornerAfter_spec _ h.1 j hj hjk hv
    rw [e]
    refine ⟨hi, ?_⟩
    clear e hi
    induction i with
    | zero => exact h.2.2
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, hχ.1, ih]⟩

/-- The next black corner is the first return of the walk to the black corners. -/
theorem nextBlackCorner_spec (hχ : D.IsCheckerboardColouring χ) (h : D.BlackCorner χ) :
    ∃ i, 0 < i ∧ (nextBlackCorner hχ h).1 = (D.nextCorner ^ i) h.1 ∧
      ∀ l, 0 < l → l < i →
        ¬(D.isVirtual ((D.nextCorner ^ l) h.1).1 = false ∧ χ ((D.nextCorner ^ l) h.1) = true) := by
  obtain ⟨j, hj, hjk, hv⟩ := D.exists_cornerAfter h.1 h.2.1
  obtain ⟨i, hi, e, -, hmin⟩ := D.cornerAfter_spec _ h.1 j hj hjk hv
  exact ⟨i, hi, e, fun l hl hli hh => hmin l hl hli hh.1⟩

/-- Different black corners have different successors. -/
theorem nextBlackCorner_injective (hχ : D.IsCheckerboardColouring χ) :
    Function.Injective (nextBlackCorner hχ) := by
  intro a b hab
  obtain ⟨i, hi, ea, ha⟩ := nextBlackCorner_spec hχ a
  obtain ⟨j, hj, eb, hb⟩ := nextBlackCorner_spec hχ b
  rw [congrArg Subtype.val hab, eb] at ea
  rcases lt_trichotomy i j with hlt | rfl | hlt
  · rw [show j = i + (j - i) by omega, pow_add, Equiv.Perm.mul_apply] at ea
    exact (hb (j - i) (by omega) (by omega) ((Equiv.injective _ ea).symm ▸ a.2)).elim
  · exact Subtype.ext ((Equiv.injective _ ea).symm)
  · rw [show i = j + (i - j) by omega, pow_add, Equiv.Perm.mul_apply] at ea
    exact (ha (i - j) (by omega) (by omega) ((Equiv.injective _ ea) ▸ b.2)).elim

/-- The cyclic order of the black corners around the black regions. -/
noncomputable def cornerPerm (hχ : D.IsCheckerboardColouring χ) :
    Equiv.Perm (D.BlackCorner χ) :=
  Equiv.ofBijective (nextBlackCorner hχ)
    (Finite.injective_iff_bijective.1 (nextBlackCorner_injective hχ))

/-- The black region at a black corner. -/
def regionAt (hχ : D.IsCheckerboardColouring χ) (h : D.BlackCorner χ) : BlackRegion hχ :=
  Sum.inl (Quotient.mk _ ⟨h.1, h.2.2⟩)

/-- The cyclic order is a first-return map of the walk to the black corners. -/
theorem isFirstReturn_cornerPerm (hχ : D.IsCheckerboardColouring χ) :
    D.nextCorner.IsFirstReturn {d | D.isVirtual d.1 = false ∧ χ d = true}
      (cornerPerm hχ : D.BlackCorner χ → D.BlackCorner χ) :=
  nextBlackCorner_spec hχ

/-- The ribbon graph of a checkerboard coloured virtual link diagram.  Its vertices are the
closures of the black regions on the surface of the diagram, its edges small bands across the
classical crossings, each joining the two black corners of its crossing, so that an edge is a
loop when these lie in one region.  The half-edges are the black corners at the classical
crossings; at a vertex they follow one another as along the boundary of the region with the
region on the right, for the orientation of the surface.

See more: standard textbooks
Convention: the ribbon graph of Chmutov–Pak of the chosen colour, black; each component without crossings gives one black disc, a vertex without half-edges; all regions are walked in one sense of the oriented surface. -/
noncomputable def ribbonGraph (D : LinkDiagram) (χ : D.code.Dart → Bool)
    (hχ : D.IsCheckerboardColouring χ) :
    Combinatorics.RibbonGraph (BlackRegion hχ) (D.BlackCorner χ) where
  vert := regionAt hχ
  flip h := ⟨D.code.opp h.1, h.2.1, (hχ.apply_opp h.2.1).trans h.2.2⟩
  flip_flip h := by
    obtain ⟨⟨c, i⟩, _⟩ := h
    refine Subtype.ext (Prod.ext rfl ?_)
    show i + 2 + 2 = i
    rw [add_assoc, show (2 : ZMod 4) + 2 = 0 by decide, add_zero]
  flip_ne h e := by
    obtain ⟨⟨c, i⟩, _⟩ := h
    have e' : i + 2 = i := congrArg (fun x => x.1.2) e
    exact absurd (add_eq_left.mp e') (by decide)
  next := cornerPerm hχ
  vert_next h := by
    refine congrArg Sum.inl (Quotient.sound ?_)
    refine Equiv.Perm.sameCycle_subtypePerm.2 ?_
    obtain ⟨i, -, e, -⟩ := nextBlackCorner_spec hχ h
    show D.nextCorner.SameCycle (nextBlackCorner hχ h).1 h.1
    rw [e]
    exact Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl _ _)
  exists_pow_next_eq h h' e := by
    have e' : (blackWalk hχ).SameCycle ⟨h.1, h.2.2⟩ ⟨h'.1, h'.2.2⟩ :=
      Quotient.exact (Sum.inl.inj e)
    unfold blackWalk at e'
    have e'' := Equiv.Perm.sameCycle_subtypePerm.1 e'
    exact (((isFirstReturn_cornerPerm hχ).sameCycle_iff h h').2 e'').exists_nat_pow_eq

/-- The edges of the ribbon graph with the sign `-`: those of the crossings at which the
`A`-smoothing does not join the two black corners.  The `A`-smoothing joins the `A`-regions, the
two corners swept when the over strand is turned counterclockwise up to the under strand, so these
are the crossings at which the black corners are not the `A`-regions.  The corner of a dart
`(c, i)` lies between `(c, i - 1)` and `(c, i)`; it is cut off, not joined to the opposite corner,
exactly when the smoothing arc at `(c, i)` leads to `(c, i - 1)`.

See more: standard textbooks
Convention: an edge is positive when its black corners are the A-regions, as the A-smoothing then joins them; this may be the opposite of the sign printed by Chmutov–Pak. -/
def negativeEdges (D : LinkDiagram) (χ : D.code.Dart → Bool)
    (hχ : D.IsCheckerboardColouring χ) : Set (D.ribbonGraph χ hχ).Edge :=
  (D.ribbonGraph χ hχ).edgeOf ''
    {h | D.code.smooth (fun _ => false) h.1 = (h.1.1, h.1.2 - 1)}

end Virtual.LinkDiagram
