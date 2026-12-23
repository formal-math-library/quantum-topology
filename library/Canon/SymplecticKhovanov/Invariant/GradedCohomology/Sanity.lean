/-
Tests of symplectic Khovanov cohomology as a graded module.
-/
import Canon.Lemmas.Supplements.SymplecticKhovanov.CochainCohomology
import Canon.SymplecticKhovanov.Invariant.GradedCohomology
import Canon.SymplecticKhovanov.Invariant.Sanity

/-!
# Tests of symplectic Khovanov cohomology as a graded module

* For every coherent system of orientations the generators span a cochain complex.  One such complex
  decides, whichever it is.  So all data have a cohomology over every commutative ring, and it is
  unique up to isomorphism.
* Modulo two it is the cohomology without signs.
* The unknot, on one strand: there are data, and their cohomologies are the graded modules that are
  the ring in the degrees `-1` and `1` and vanish in the others.
* The trefoil, over a field of characteristic zero: there are data, and their cohomologies are the
  graded vector spaces of the dimensions one, two and one in the degrees `-1`, `-3` and `-6`, so not
  those of the mirror image.
* All braid words, over such a field: the Khovanov homology of the closure, with its two gradings
  made one.
-/

namespace SymplecticKhovanov.GradedCohomologyTest

open Braid Diagram InvariantTest
open HeegaardFloer (CoherentOrientation)
open scoped DirectSum

section General

variable {n : ℕ} {β : BraidGroup n} (D : InvariantData n β) (R : Type) [CommRing R]

/-- **One system of orientations decides, whichever it is:** the graded modules are those that are
isomorphic to `SymplecticKhovanov.InvariantData.cohomologyOver`. -/
theorem isCohomologyOver_iff
    (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet)
    (V : ℤ → ModuleCat R) :
    D.IsCohomologyOver R V ↔ ∀ k, Nonempty (D.cohomologyOver R o k ≃ₗ[R] V k) :=
  Supplements.isCohomologyOver_iff D o

/-- **The generators span a cochain complex** for every system of orientations. -/
theorem exists_floerComplex
    (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet) :
    ∃ (C : CochainComplex (ModuleCat.{0} R) ℤ)
      (e : ∀ i, C.X i ≃ₗ[R] Finsupp.supported R R {x | D.floer.HasDegree x i}),
      ∀ i c, (e (i + 1) (C.d i (i + 1) c) : D.floer.Generator →₀ R) =
        D.floer.differentialOver R o (e i c) :=
  have ⟨h₀, h₁⟩ := isSpherePower_lagrangians D
  Supplements.exists_cochainComplex
    (EmbeddedKahler.SignedFloerSanity.differentialOver_comp_self h₀ h₁ R o)
    (FurtherNotions.KahlerFloer.map_differentialOver_le o R)

/-- **One such complex decides, whichever it is.** -/
theorem isCohomologyOver_iff_homology
    (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet)
    {C : CochainComplex (ModuleCat.{0} R) ℤ}
    (e : ∀ i, C.X i ≃ₗ[R] Finsupp.supported R R {x | D.floer.HasDegree x i})
    (he : ∀ i c, (e (i + 1) (C.d i (i + 1) c) : D.floer.Generator →₀ R) =
      D.floer.differentialOver R o (e i c)) (V : ℤ → ModuleCat R) :
    D.IsCohomologyOver R V ↔ ∀ k, Nonempty (C.homology (floerDegree β k) ≅ V k) := by
  rw [isCohomologyOver_iff D R o]
  refine forall_congr' fun k => ?_
  obtain ⟨f⟩ := Supplements.nonempty_homology_equiv_gradedCohomology e he (floerDegree β k)
  exact ⟨fun ⟨i⟩ => ⟨(f.trans i).toModuleIso⟩, fun ⟨i⟩ => ⟨f.symm.trans i.toLinearEquiv⟩⟩

/-- **All data have a cohomology** over every commutative ring, **unique up to isomorphism**. -/
theorem exists_isCohomologyOver : ∃ V, D.IsCohomologyOver R V ∧
    ∀ W : ℤ → ModuleCat R, D.IsCohomologyOver R W ↔ ∀ k, Nonempty (V k ≃ₗ[R] W k) := by
  obtain ⟨o⟩ := (cohomologyOver_orientations D).1
  exact ⟨fun k => .of R (D.cohomologyOver R o k),
    (isCohomologyOver_iff D R o _).2 fun k => ⟨.refl R _⟩, isCohomologyOver_iff D R o⟩

end General

/-- **Modulo two** it is the cohomology without signs. -/
theorem isCohomologyOver_zmod_two_iff {n : ℕ} {β : BraidGroup n} (D : InvariantData n β)
    (V : ℤ → ModuleCat (ZMod 2)) :
    D.IsCohomologyOver (ZMod 2) V ↔ ∀ k, Nonempty (D.cohomology k ≃ₗ[ZMod 2] V k) := by
  obtain ⟨o⟩ := (cohomologyOver_orientations D).1
  rw [isCohomologyOver_iff D _ o]
  exact forall_congr' fun k =>
    have ⟨e⟩ := cohomologyOver_zmod_two D o k
    ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩, fun ⟨f⟩ => ⟨e.trans f⟩⟩

/-- **The unknot on one strand:** the graded modules that are the ring in the degrees `-1` and `1`
and vanish in the others. -/
theorem isCohomologyOver_one_strand_iff {β : BraidGroup 1} (D : InvariantData 1 β) (R : Type)
    [CommRing R] (V : ℤ → ModuleCat R) :
    D.IsCohomologyOver R V ↔ ∀ k, (k = -1 ∨ k = 1 → Nonempty (V k ≃ₗ[R] R)) ∧
      (k ≠ -1 → k ≠ 1 → Subsingleton (V k)) := by
  obtain ⟨o⟩ := (cohomologyOver_orientations D).1
  rw [isCohomologyOver_iff D R o]
  refine forall_congr' fun k => ?_
  have h := cohomologyOver_one_strand D R o k
  refine ⟨fun ⟨e⟩ => ⟨fun hk => ⟨e.symm.trans (h.1 hk).some⟩, fun h1 h2 =>
    have := h.2 h1 h2
    e.symm.injective.subsingleton⟩, fun ⟨h1, h2⟩ => ?_⟩
  by_cases hk : k = -1 ∨ k = 1
  · exact ⟨(h.1 hk).some.trans (h1 hk).some.symm⟩
  · rw [not_or] at hk
    have := h.2 hk.1 hk.2
    have := h2 hk.1 hk.2
    exact ⟨.ofSubsingleton _ _⟩

/-- **There are data for the unknot,** and their cohomology is the ring in the degrees `-1` and
`1`. -/
theorem exists_isCohomologyOver_unknot (R : Type) [CommRing R] : ∃ D : InvariantData 1 1,
    D.IsCohomologyOver R fun k => if k = -1 ∨ k = 1 then .of R R else .of R PUnit := by
  obtain ⟨D⟩ := nonempty_data (1 : BraidGroup 1)
  refine ⟨D, (isCohomologyOver_one_strand_iff D R _).2 fun k => ⟨fun hk => ?_, fun h1 h2 => ?_⟩⟩
  · rw [if_pos hk]
    exact ⟨.refl R R⟩
  · rw [if_neg (not_or.2 ⟨h1, h2⟩)]
    exact inferInstanceAs (Subsingleton PUnit)

/-- **The trefoil,** as the closure of three equal crossings on two strands: over a field of
characteristic zero the graded vector spaces of the dimensions one, two and one in the degrees `-1`,
`-3` and `-6`. -/
theorem isCohomologyOver_trefoil_iff (F : Type) [Field F] [CharZero F]
    (D : InvariantData 2 (BraidGroup.σ 0 ^ 3)) (V : ℤ → ModuleCat F) :
    D.IsCohomologyOver F V ↔ ∀ k, Module.Finite F (V k) ∧ Module.finrank F (V k) =
      if k = -1 ∨ k = -6 then 1 else if k = -3 then 2 else 0 := by
  obtain ⟨o⟩ := (cohomologyOver_orientations D).1
  rw [isCohomologyOver_iff D F o]
  refine forall_congr' fun k => ?_
  obtain ⟨h, hk⟩ := finrank_cohomologyOver_trefoil F D o k
  exact ⟨fun ⟨e⟩ => ⟨.equiv e, e.finrank_eq.symm.trans hk⟩, fun ⟨_, h'⟩ =>
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (hk.trans h'.symm)⟩

/-- **There are data for the trefoil,** and their cohomology over a field of characteristic zero
has these dimensions. -/
theorem exists_isCohomologyOver_trefoil (F : Type) [Field F] [CharZero F] :
    ∃ D : InvariantData 2 (BraidGroup.σ 0 ^ 3), D.IsCohomologyOver F fun k =>
      .of F (Fin (if k = -1 ∨ k = -6 then 1 else if k = -3 then 2 else 0) → F) := by
  obtain ⟨D⟩ := nonempty_data (BraidGroup.σ 0 ^ 3 : BraidGroup 2)
  exact ⟨D, (isCohomologyOver_trefoil_iff F D _).2 fun k =>
    ⟨inferInstanceAs (Module.Finite F (Fin _ → F)), Module.finrank_fin_fun F⟩⟩

/-- **Khovanov homology:** over a field of characteristic zero the cohomology of the braid of a word
is the Khovanov homology of the closure, collected in the bidegrees `(i, i - k)`. -/
theorem isCohomologyOver_closure {n : ℕ} (hn : 1 ≤ n) (w : List (Fin (n - 1) × Bool)) (F : Type)
    [Field F] [CharZero F] (D : InvariantData n (BraidGroup.mk n (FreeGroup.mk w))) :
    D.IsCohomologyOver F fun k => .of F
      (⨁ i : ℤ, KhovanovB.homology F (closureDiagram w) (closureOrientation w) i (i - k)) := by
  obtain ⟨o⟩ := (cohomologyOver_orientations D).1
  exact (isCohomologyOver_iff D F o _).2 (cohomologyOver_closure hn w F D o)

end SymplecticKhovanov.GradedCohomologyTest
