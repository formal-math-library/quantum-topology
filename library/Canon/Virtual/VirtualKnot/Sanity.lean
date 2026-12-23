/-
Tests: virtual knots.
-/
import Canon.Virtual.VirtualKnot
import Canon.Virtual.VirtualLink.Sanity
import Canon.GaussDiagram.VirtualMoves.Sanity

/-!
# Tests: virtual knots

A virtual knot is the class of a Gauss diagram on one circle.  The tests say when two Gauss
diagrams have the same class: exactly if renumberings and Reidemeister moves on Gauss diagrams
join them, which is the same as a chain of renumberings and of the moves `VΩ1`, `VΩ2`, `VΩ3` in
either direction.  Every virtual knot has a Gauss diagram, and the virtual knots correspond to the
virtual links with one component.

They compute with small diagrams.  A kink, two crossed arrows of opposite signs, a diagram that
no plane curve gives, and a trefoil diagram with one crossing changed all have the class of the
diagram without arrows, the unknot.  The virtual trefoil, two crossed arrows of one sign, is not
the unknot and not a trefoil, the two virtual trefoils differ, so the signs count, and exchanging
two neighbouring tails, the forbidden move, changes the virtual knot.

A quantity that no step changes is a function on virtual knots, such as the odd writhe; the
number of arrows and the writhe are not.  Knots in space have virtual knots: the class of the
Gauss diagram of a plane diagram depends only on the isotopy class of the knot.
-/

namespace Virtual

open GaussDiagramB

/-! ### Classes of Gauss diagrams -/

/-- Two Gauss diagrams on one circle have the same virtual knot exactly if a chain of renumberings
and Reidemeister moves on Gauss diagrams joins them. -/
theorem VirtualKnot.ofDiagram_eq_iff {D D' : GaussDiagramB 1} :
    VirtualKnot.ofDiagram D = VirtualKnot.ofDiagram D' ↔ D.VirtualEquiv D' :=
  quotMk_virtualEquiv_eq_iff

/-- A virtual knot is a Gauss diagram considered up to the moves `VΩ1`, `VΩ2`, `VΩ3`: two Gauss
diagrams have the same virtual knot exactly if they are joined by a finite chain of steps, each a
renumbering of the arrows or one of these moves, inserting or deleting arrows. -/
theorem VirtualKnot.ofDiagram_eq_iff_eqvGen {D D' : GaussDiagramB 1} :
    VirtualKnot.ofDiagram D = VirtualKnot.ofDiagram D' ↔
      Relation.EqvGen (fun A B : GaussDiagramB 1 => A.Iso B ∨ A.IsVirtualReidemeisterMove B)
        D D' :=
  VirtualKnot.ofDiagram_eq_iff.trans virtualEquiv_iff_eqvGen_isVirtualReidemeisterMove

/-- Every virtual knot is the class of a Gauss diagram. -/
theorem VirtualKnot.exists_ofDiagram_eq (K : VirtualKnot) :
    ∃ D : GaussDiagramB 1, VirtualKnot.ofDiagram D = K :=
  Quot.exists_rep K

/-- The virtual knots are the virtual links with one component: a bijection sends each virtual
knot to the virtual link whose Gauss diagrams are the diagrams in its class. -/
theorem VirtualKnot.exists_equiv_virtualLink :
    ∃ e : VirtualKnot ≃ VirtualLink 1,
      ∀ (K : VirtualKnot) (D : GaussDiagramB 1),
        D ∈ (e K).diagrams ↔ VirtualKnot.ofDiagram D = K := by
  obtain ⟨e, he⟩ := VirtualLink.exists_equiv_quot (n := 1)
  exact ⟨e.symm, fun K D => (he (e.symm K) D).trans
    ⟨fun h => h.symm.trans (e.apply_symm_apply K),
      fun h => (e.apply_symm_apply K).trans h.symm⟩⟩

/-! ### Diagrams of the unknot -/

/-- A kink of either sign does not change the virtual knot: the diagram with one kink is a
diagram of the unknot. -/
theorem VirtualKnot.ofDiagram_kink (s : ℤˣ) :
    VirtualKnot.ofDiagram (kinkDiagram s) = VirtualKnot.ofDiagram unknotDiagram :=
  VirtualKnot.ofDiagram_eq_iff.2 (virtualEquiv_kink_unknot s)

/-- Two crossed arrows of opposite signs, which no plane diagram gives, are a diagram of the
unknot. -/
theorem VirtualKnot.ofDiagram_crossedBigon (s : ℤˣ) :
    VirtualKnot.ofDiagram (crossedBigonDiagram s (-s)) =
      VirtualKnot.ofDiagram unknotDiagram :=
  VirtualKnot.ofDiagram_eq_iff.2 (virtualEquiv_unknot_crossedBigon s).symm

/-- The trefoil diagram with one crossing changed is a diagram of the unknot. -/
theorem VirtualKnot.ofDiagram_changedTrefoil :
    VirtualKnot.ofDiagram (changedTrefoilDiagram ![1, -1, 1]) =
      VirtualKnot.ofDiagram unknotDiagram :=
  VirtualKnot.ofDiagram_eq_iff.2 virtualEquiv_changedTrefoil_unknot

/-! ### Different virtual knots -/

/-- Virtual knots are not all trivial: the virtual trefoil, two crossed arrows of one sign, is
not the unknot. -/
theorem VirtualKnot.ofDiagram_crossed_ne_unknot (s : ℤˣ) :
    VirtualKnot.ofDiagram (crossedDiagram s) ≠ VirtualKnot.ofDiagram unknotDiagram :=
  fun h => not_virtualEquiv_crossed_unknot s (VirtualKnot.ofDiagram_eq_iff.1 h)

/-- The virtual trefoil is not a trefoil. -/
theorem VirtualKnot.ofDiagram_crossed_ne_trefoil (s t : ℤˣ) :
    VirtualKnot.ofDiagram (crossedDiagram s) ≠ VirtualKnot.ofDiagram (trefoilDiagram t) :=
  fun h => (not_virtualEquiv_crossed_trefoil s t).1 (VirtualKnot.ofDiagram_eq_iff.1 h)

/-- The signs of the arrows count: the two virtual trefoils are different virtual knots. -/
theorem VirtualKnot.ofDiagram_crossed_ne_crossed_neg :
    VirtualKnot.ofDiagram (crossedDiagram 1) ≠ VirtualKnot.ofDiagram (crossedDiagram (-1)) :=
  fun h => (not_virtualEquiv_crossed_trefoil 1 1).2 (VirtualKnot.ofDiagram_eq_iff.1 h)

/-- Exchanging two neighbouring tails, the forbidden move, changes the virtual knot: it turns the
virtual trefoil into a diagram of the unknot. -/
theorem VirtualKnot.ofDiagram_crossed_ne_nested (s : ℤˣ) :
    VirtualKnot.ofDiagram (crossedDiagram s) ≠ VirtualKnot.ofDiagram (nestedDiagram s) ∧
      VirtualKnot.ofDiagram (nestedDiagram s) = VirtualKnot.ofDiagram unknotDiagram :=
  ⟨fun h => not_virtualEquiv_crossed_nested s (VirtualKnot.ofDiagram_eq_iff.1 h),
    VirtualKnot.ofDiagram_eq_iff.2 (virtualEquiv_nested_unknot s)⟩

/-! ### Invariants -/

/-- A quantity of Gauss diagrams that no renumbering and no move changes is a function of the
virtual knot. -/
theorem VirtualKnot.exists_lift {α : Type*} (f : GaussDiagramB 1 → α)
    (hf : ∀ D D' : GaussDiagramB 1, VirtualEquiv.Step D D' → f D = f D') :
    ∃ g : VirtualKnot → α, ∀ D : GaussDiagramB 1, g (VirtualKnot.ofDiagram D) = f D :=
  exists_forall_quotMk_virtualEquiv f hf

/-- The odd writhe is an invariant of virtual knots. -/
theorem VirtualKnot.exists_oddWrithe :
    ∃ w : VirtualKnot → ℤ,
      ∀ D : GaussDiagramB 1, w (VirtualKnot.ofDiagram D) = D.oddWrithe :=
  ⟨Quot.lift oddWrithe fun _ _ h => h.oddWrithe_eq, fun _ => rfl⟩

/-- The number of arrows is not a function of the virtual knot. -/
theorem VirtualKnot.not_exists_arrows :
    ¬ ∃ g : VirtualKnot → ℕ,
      ∀ D : GaussDiagramB 1, g (VirtualKnot.ofDiagram D) = D.arrows := by
  rintro ⟨g, hg⟩
  have h := congrArg g (VirtualKnot.ofDiagram_kink 1)
  rw [hg, hg] at h
  exact absurd h (by decide)

/-- The writhe is not a function of the virtual knot. -/
theorem VirtualKnot.not_exists_writhe :
    ¬ ∃ g : VirtualKnot → ℤ,
      ∀ D : GaussDiagramB 1, g (VirtualKnot.ofDiagram D) = D.writhe := by
  rintro ⟨g, hg⟩
  have h := congrArg g (VirtualKnot.ofDiagram_kink 1)
  rw [hg, hg] at h
  exact absurd h (by decide)

/-! ### Knots in space -/

open scoped Manifold

/-- Knots in space have virtual knots.  There is a map from the isotopy classes of knots in `ℝ³`
to the virtual knots that sends the class of a knot `L` to the virtual knot of `G` whenever `G` is
a Gauss diagram of a plane diagram of `L`. -/
theorem VirtualKnot.exists_map_knot :
    ∃ φ : Quot (Knot.Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) → VirtualKnot,
      ∀ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
        (D : Diagram.PlaneDiagram 1) (G : GaussDiagramB 1),
        D.IsDiagramOf L → D.HasGaussDiagram G → φ (Quot.mk _ L) = VirtualKnot.ofDiagram G := by
  obtain ⟨-, φ, hφ⟩ := exists_map_isotopic_realizableEquiv (n := 1)
  let ψ : Quot (RealizableEquiv (n := 1)) → VirtualKnot :=
    Quot.lift (fun G => VirtualKnot.ofDiagram G) fun G G' h => Quot.sound h.virtualEquiv
  exact ⟨fun c => ψ (φ c), fun L D G hD hG => congrArg ψ (hφ L D G hD hG)⟩

end Virtual
