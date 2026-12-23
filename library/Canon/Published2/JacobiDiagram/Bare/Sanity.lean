import Canon.Published2.JacobiDiagram.Bare
import Canon.Jacobi.StringLinkAlgebra
import Canon.Lemmas.Jacobi.LowDegree
import Canon.Lemmas.Jacobi.ProductLaws
import Canon.Lemmas.Jacobi.SmallDiagrams

/-!
# Tests for the bare skeleton

The bare skeleton has no vertices and is the only diagram of degree zero; its class is the unit of
stacking and of the connected sum, is not zero, and differs from the class of a chord.
-/

namespace Published2.JacobiDiagram.BareSanity

open Jacobi Jacobi.TangleDiagram Jacobi.TangleSpace

variable {S : Type}

/-- The bare skeleton is the empty diagram of the library. -/
theorem bare_eq_empty : bare S = TangleDiagram.empty S := rfl

/-- The bare skeleton has neither trivalent vertices nor legs. -/
theorem bare_isEmpty : IsEmpty (bare S).V ∧ IsEmpty (bare S).L :=
  ⟨inferInstanceAs (IsEmpty Empty), inferInstanceAs (IsEmpty Empty)⟩

/-- No component of the bare skeleton carries a leg. -/
theorem bare_legs (s : S) : (bare S).legs s = [] := rfl

/-- The bare skeleton has degree zero. -/
theorem bare_degree : (bare S).degree = 0 := degree_empty

/-- Every diagram of degree zero is the bare skeleton. -/
theorem iso_bare_iff (κ : S → SiteKind) (D : TangleDiagram S) :
    Iso κ (bare S) D ↔ D.degree = 0 := by
  refine ⟨fun ⟨f, g, _, _⟩ => ?_, fun h => D.iso_empty_of_degree_eq_zero h⟩
  change (Fintype.card D.V + Fintype.card D.L) / 2 = 0
  rw [← Fintype.card_congr f, ← Fintype.card_congr g]
  exact bare_degree

variable (k : Type*) [CommRing k]

/-- The class of the bare skeleton of `n` strands is the unit of the algebra of diagrams on `n`
strands. -/
theorem bareClass_strands (n : ℕ) :
    bareClass k (stringLinkKinds n) = (1 : stringLinkAlgebra k n) := rfl

/-- The empty circle is a unit for the connected sum. -/
theorem connSum_bareClass [Invertible (2 : k)] (x : ClosedSpace k) :
    connSum k (fun _ : Unit => SiteKind.circle) () (Or.inr rfl)
        (bareClass k fun _ : Unit => SiteKind.circle) x = x ∧
      connSum k (fun _ : Unit => SiteKind.circle) () (Or.inr rfl) x
        (bareClass k fun _ : Unit => SiteKind.circle) = x :=
  ⟨connSum_empty_left k _ _ _ x, connSum_empty_right k x⟩

/-- The class of the bare skeleton is not zero. -/
theorem bareClass_ne_zero [Nontrivial k] (κ : S → SiteKind) : bareClass k κ ≠ 0 :=
  of_ne_zero_of_card_eq_zero k κ (bare S) rfl

/-- The circle with one chord is another element than the empty circle. -/
theorem bareClass_ne_chord [Nontrivial k] :
    bareClass k (fun _ : Unit => SiteKind.circle) ≠
      of k (fun _ : Unit => SiteKind.circle) SmallDiagram.strut :=
  of_ne_of_numLegs_ne k _ (bare Unit) SmallDiagram.strut rfl rfl
    fun h => absurd (congrFun h ()) (by decide)

/-- On a skeleton without components every diagram is a multiple of the empty one. -/
theorem exists_eq_smul_bareClass (x : TangleSpace k (stringLinkKinds 0)) :
    ∃ c : k, x = c • bareClass k (stringLinkKinds 0) := by
  induction x using TangleSpace.induction_on with
  | h0 => exact ⟨0, (zero_smul k _).symm⟩
  | hof D =>
    have hL : IsEmpty D.L := ⟨fun l => (D.legs_cover l).elim fun s _ => s.elim0⟩
    have hV : IsEmpty D.V := ⟨fun v => (D.linked_leg v).elim fun l _ => hL.elim l⟩
    refine ⟨1, ?_⟩
    rw [one_smul]
    refine of_iso (D.iso_empty_of_degree_eq_zero ?_)
    unfold degree
    rw [Fintype.card_eq_zero, Fintype.card_eq_zero]
  | hadd x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, (add_smul a b _).symm⟩
  | hsmul r x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨r * a, (mul_smul r a _).symm⟩

end Published2.JacobiDiagram.BareSanity
