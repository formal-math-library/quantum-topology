import Canon.GroupTheory.Coxeter.Basic
import Mathlib.Algebra.Group.Commutator
import Mathlib.Algebra.Group.End
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Constructions

abbrev BraidGroup (n : ℕ) : Type := (CoxeterMatrix.A (n - 1)).BraidGroup

namespace BraidGroup

variable {n : ℕ}

def sigma (i : Fin (n - 1)) : BraidGroup n := CoxeterMatrix.braidGenerator _ i

def halfTwist (n : ℕ) : BraidGroup n :=
  ((List.finRange (n - 1)).map fun j : Fin (n - 1) =>
    (((List.finRange (n - 1)).filter fun i : Fin (n - 1) =>
      i.val + j.val < n - 1).map sigma).prod).prod

def fullTwist (n : ℕ) : BraidGroup n := halfTwist n ^ 2

def shiftAut (n : ℕ) : MulAut (BraidGroup n) :=
  MulAut.conj ((List.finRange (n - 1)).map fun i : Fin (n - 1) => sigma i.rev).prod⁻¹

def puncturedDisc (P : Finset ℂ) : Set ℂ := Metric.closedBall 0 1 \ ↑P

end BraidGroup

def UnorderedConfigTwo (X : Type*) : Type _ :=
  Quot fun p q : {p : X × X // p.1 ≠ p.2} => q.1 = p.1.swap

instance (X : Type*) [TopologicalSpace X] : TopologicalSpace (UnorderedConfigTwo X) :=
  inferInstanceAs (TopologicalSpace (Quot _))

def UnorderedConfigTwo.mk {X : Type*} (x y : X) (h : x ≠ y) : UnorderedConfigTwo X :=
  Quot.mk _ ⟨(x, y), h⟩

namespace BraidGroup

def configBasepoint (P : Finset ℂ) (hP : ↑P ⊆ Metric.ball (0 : ℂ) 1) (d₁ d₂ : ℂ)
    (h₁ : ‖d₁‖ = 1) (h₂ : ‖d₂‖ = 1) (hd : d₁ ≠ d₂) : UnorderedConfigTwo (puncturedDisc P) :=
  .mk ⟨d₁, by simp only [Metric.mem_closedBall, dist_zero_right, h₁, le_refl],
      fun h : d₁ ∈ (↑P : Set ℂ) => by
        simpa only [Metric.mem_ball, dist_zero_right, h₁, lt_self_iff_false] using hP h⟩
    ⟨d₂, by simp only [Metric.mem_closedBall, dist_zero_right, h₂, le_refl],
      fun h : d₂ ∈ (↑P : Set ℂ) => by
        simpa only [Metric.mem_ball, dist_zero_right, h₂, lt_self_iff_false] using hP h⟩
    fun h : (_ : puncturedDisc P) = _ => hd (congrArg Subtype.val h)

end BraidGroup

open scoped commutatorElement

def rightConj {G : Type*} [Group G] (x y : G) : G := MulAut.conj y⁻¹ x

def rightCommutator {G : Type*} [Group G] (x y : G) : G := ⁅x⁻¹, y⁻¹⁆
