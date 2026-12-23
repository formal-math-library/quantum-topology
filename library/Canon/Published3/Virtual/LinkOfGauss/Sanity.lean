import Canon.Published3.Virtual.LinkOfGauss
import Canon.Published3.Virtual.GaussMoves.Sanity
import Canon.Virtual.VirtualKnot

/-!
# Tests for the virtual link of a Gauss diagram and for virtual knots
-/

namespace Published3

open LinkGaussDiagram GaussDiagram

/-! ### The virtual link of a Gauss diagram -/

/-- Two Gauss diagrams have the same virtual link exactly if isomorphisms and the three moves,
each in either direction, join them. -/
theorem toVirtualLink_eq_iff (A B : LinkGaussDiagram) :
    toVirtualLink A = toVirtualLink B ↔
      Relation.EqvGen (fun A B => IsIso A B ∨ IsFirstMove A B ∨ IsSecondMove A B ∨ IsThirdMove A B)
        A B :=
  virtualLink_mk_eq_iff A B

/-- Every virtual link comes from a Gauss diagram. -/
theorem toVirtualLink_surjective : Function.Surjective toVirtualLink :=
  Quot.exists_rep

/-- A circle with a kink is the trivial knot. -/
theorem toVirtualLink_kink (s : ℤˣ) : toVirtualLink (kink s) = toVirtualLink (circles 1) :=
  (toVirtualLink_eq_iff _ _).2 (.rel _ _ (Or.inr (Or.inl (isFirstMove_kink s))))

/-- Trivial links with different numbers of circles differ. -/
theorem toVirtualLink_circles_injective :
    Function.Injective fun n => toVirtualLink (circles n) := by
  intro m n h
  have h1 := congrArg VirtualLink.numCircles h
  have h2 : ∀ A, VirtualLink.numCircles (toVirtualLink A) = A.numCircles :=
    VirtualLink.numCircles_ofDiagram
  simpa only [h2, numCircles_circles] using h1

/-- The virtual trefoil, two crossing arrows of one sign, is not the trivial knot and not the
trefoil. -/
theorem toVirtualLink_crossed_ne (s t : ℤˣ) :
    toVirtualLink (crossed s s) ≠ toVirtualLink (circles 1) ∧
      toVirtualLink (crossed s s) ≠ toVirtualLink (trefoil t) := by
  have h0 : ∀ A, VirtualLink.oddWrithe (toVirtualLink A) = A.oddWrithe :=
    VirtualLink.oddWrithe_ofDiagram
  have h1 : ((s : ℤ) + s) ≠ 0 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> decide
  constructor
  · intro h
    have h2 := congrArg VirtualLink.oddWrithe h
    rw [h0, h0, ← unlink_eq_circles, oddWrithe_crossed, oddWrithe_unlink] at h2
    exact h1 h2
  · intro h
    have h2 := congrArg VirtualLink.oddWrithe h
    rw [h0, h0, oddWrithe_crossed, oddWrithe_trefoil] at h2
    exact h1 h2

/-- The signs of the arrows count: the two virtual trefoils differ. -/
theorem toVirtualLink_crossed_injective :
    Function.Injective fun s : ℤˣ => toVirtualLink (crossed s s) :=
  VirtualLink.ofDiagram_crossed_injective

/-- The library's virtual links with numbered circles are the same: two Gauss diagrams on `n`
numbered circles are joined by renumberings and moves exactly if they have the same virtual
link. -/
theorem virtualEquiv_iff_toVirtualLink_eq {n : ℕ} (D D' : GaussDiagramB n) :
    D.VirtualEquiv D' ↔ toVirtualLink D.toLinkGauss = toVirtualLink D'.toLinkGauss := by
  refine ⟨GaussDiagramB.quot_toLinkGauss_eq_of_virtualEquiv, fun h => ?_⟩
  have hstep : ∀ {E F : GaussDiagramB n}, GaussDiagramB.VirtualEquiv.Step E F → E.VirtualEquiv F :=
    fun h => Relation.EqvGen.rel _ _ h
  have hiso : ∀ {E F : GaussDiagramB n}, IsIso E.toLinkGauss F.toLinkGauss → E.VirtualEquiv F :=
    fun h => hstep (Or.inl (iso_iff_isIso_toLinkGauss.2 h))
  have htrans : ∀ {E F G : GaussDiagramB n}, E.VirtualEquiv F → F.VirtualEquiv G →
      E.VirtualEquiv G := fun h h' => Relation.EqvGen.trans _ _ _ h h'
  have hsymm : ∀ {E F : GaussDiagramB n}, E.VirtualEquiv F → F.VirtualEquiv E :=
    fun h => Relation.EqvGen.symm _ _ h
  -- the numbered diagrams of two joined diagrams are joined, and there are such diagrams
  have key : ∀ A B, Relation.EqvGen
      (fun A B => IsIso A B ∨ IsFirstMove A B ∨ IsSecondMove A B ∨ IsThirdMove A B) A B →
        A.numCircles = B.numCircles ∧ ∀ E F : GaussDiagramB n, E.toLinkGauss = A →
          F.toLinkGauss = B → E.VirtualEquiv F := by
    intro A B h
    induction h with
    | rel A B h =>
      constructor
      · rcases h with h | h | h | h
        · exact h.numCircles_eq
        · exact h.numCircles_eq.symm
        · exact h.numCircles_eq.symm
        · exact h.numCircles_eq.2.symm
      · rintro E F rfl rfl
        rcases h with h | h | h | h
        · exact hiso h
        · obtain ⟨G, hG, h⟩ := isFirstMove_toLinkGauss_iff.1 h
          exact htrans (hsymm (hstep (Or.inr (Or.inl h)))) (hstep (Or.inl hG))
        · obtain ⟨G, hG, h⟩ := isSecondMove_toLinkGauss_iff.1 h
          exact htrans (hsymm (hstep (Or.inr (Or.inr (Or.inl h))))) (hstep (Or.inl hG))
        · obtain ⟨G, h, hG⟩ := isThirdMove_toLinkGauss_iff.1 h
          exact htrans (hstep (Or.inr (Or.inr (Or.inr h)))) (hstep (Or.inl hG))
    | refl A =>
      refine ⟨rfl, ?_⟩
      rintro E F rfl h
      exact hiso (h ▸ IsIso.refl _)
    | symm A B _ ih =>
      exact ⟨ih.1.symm, fun E F hE hF => hsymm (ih.2 F E hF hE)⟩
    | trans A B C _ _ ih ih' =>
      refine ⟨ih.1.trans ih'.1, fun E F hE hF => ?_⟩
      obtain ⟨G, hG⟩ := exists_toLinkGauss_eq (n := n) B
        (by rw [← ih.1, ← hE, GaussDiagramB.numCircles_toLinkGauss])
      exact htrans (ih.2 E G hE hG) (ih'.2 G F hG hF)
  exact (key _ _ ((toVirtualLink_eq_iff _ _).1 h)).2 D D' rfl rfl

/-! ### Virtual knots -/

/-- The virtual link of a Gauss diagram is a virtual knot exactly if the diagram has one circle. -/
theorem isVirtualKnot_toVirtualLink_iff (A : LinkGaussDiagram) :
    IsVirtualKnot (toVirtualLink A) ↔ A.numCircles = 1 := by
  constructor
  · rintro ⟨B, hB, h⟩
    have h1 := congrArg VirtualLink.numCircles h
    have h2 : ∀ A, VirtualLink.numCircles (toVirtualLink A) = A.numCircles :=
      VirtualLink.numCircles_ofDiagram
    rw [h2, h2, hB] at h1
    exact h1.symm
  · exact fun h => ⟨A, h, rfl⟩

/-- The trivial link with `n` components is a virtual knot only for `n = 1`. -/
theorem isVirtualKnot_circles_iff (n : ℕ) : IsVirtualKnot (toVirtualLink (circles n)) ↔ n = 1 := by
  rw [isVirtualKnot_toVirtualLink_iff, numCircles_circles]

/-- The trefoil and the virtual trefoil are virtual knots; the Hopf link and the virtual Hopf
link, one arrow between two circles, are not. -/
theorem isVirtualKnot_examples (s : ℤˣ) :
    IsVirtualKnot (toVirtualLink (trefoil s)) ∧ IsVirtualKnot (toVirtualLink (crossed s s)) ∧
      ¬ IsVirtualKnot (toVirtualLink (hopf s)) ∧
      ¬ IsVirtualKnot (toVirtualLink (virtualHopf s)) := by
  simp only [isVirtualKnot_toVirtualLink_iff, numCircles_trefoil, numCircles_crossed,
    numCircles_hopf, numCircles_virtualHopf]
  decide

/-- The virtual knots among the virtual links are the library's virtual knots, the classes of Gauss
diagrams on one circle. -/
theorem exists_virtualKnot_equiv :
    ∃ e : Virtual.VirtualKnot ≃ {V : VirtualLink // IsVirtualKnot V},
      ∀ D : GaussDiagramB 1,
        (e (Virtual.VirtualKnot.ofDiagram D)).1 = toVirtualLink D.toLinkGauss := by
  let f : Virtual.VirtualKnot → {V : VirtualLink // IsVirtualKnot V} :=
    Quot.lift (fun D => ⟨toVirtualLink D.toLinkGauss, D.toLinkGauss, D.numCircles_toLinkGauss, rfl⟩)
      fun D D' h => Subtype.ext ((virtualEquiv_iff_toVirtualLink_eq D D').1 h)
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, fun D => rfl⟩
  · rintro ⟨D⟩ ⟨D'⟩ h
    exact Quot.sound ((virtualEquiv_iff_toVirtualLink_eq D D').2 (congrArg Subtype.val h))
  · rintro ⟨_, A, hA, rfl⟩
    obtain ⟨D, rfl⟩ := exists_toLinkGauss_eq A hA
    exact ⟨Virtual.VirtualKnot.ofDiagram D, rfl⟩

end Published3
