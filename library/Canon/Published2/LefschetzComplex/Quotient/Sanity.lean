import Canon.Published2.LefschetzComplex.InfiniteChains.Sanity
import Canon.Published2.LefschetzComplex.Quotient
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Tests for quotients of cell complexes

The projection to the quotient is a chain map, and the chains of the quotient are the coinvariants
of the chains. The quotient of the line by the translations is the circle: its edge is a cycle.
-/

namespace Published2.QuotientTests

open LefschetzComplex Finsupp InfiniteChainsTests

universe u v w

section General

variable {R : Type u} [CommRing R] {K : LefschetzComplex.{u, v} R} {G : Type w} [Group G]
  [∀ n, MulAction G (K.Cell n)] (h : K.IsCellular G)

/-- The orbit of a cell, a cell of the quotient. -/
def orbit {n : ℕ} (a : K.Cell n) : (quotient h).Cell n :=
  Quotient.mk (MulAction.orbitRel G (K.Cell n)) a

/-- The projection of the chains of a complex to the chains of its quotient. -/
noncomputable def projection (n : ℕ) : (K.Cell n →₀ R) →ₗ[R] ((quotient h).Cell n →₀ R) :=
  lmapDomain R R (orbit h)

theorem projection_single (n : ℕ) (a : K.Cell n) (r : R) :
    projection h n (single a r) = single (orbit h a) r :=
  mapDomain_single

/-- The projection commutes with the boundary maps. -/
theorem boundary_projection (n : ℕ) (x : K.Cell (n + 1) →₀ R) :
    (quotient h).boundary n (projection h (n + 1) x) = projection h n (K.boundary n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single a r =>
    rw [projection_single, boundary_single, boundary_single, map_smul]
    rfl

/-- The projection is onto. -/
theorem projection_surjective (n : ℕ) : Function.Surjective (projection h n) :=
  mapDomain_surjective Quotient.mk_surjective

/-- The kernel of the projection is spanned by the differences `g a - a`, for cells `a`: the chains
of the quotient are the coinvariants of the chains of the complex. -/
theorem ker_projection (n : ℕ) : LinearMap.ker (projection h n) = Submodule.span R
    (Set.range fun p : G × K.Cell n => single (p.1 • p.2) (1 : R) - single p.2 1) := by
  apply le_antisymm
  · set N := Submodule.span R
      (Set.range fun p : G × K.Cell n => single (p.1 • p.2) (1 : R) - single p.2 1) with hN
    let F : ((quotient h).Cell n →₀ R) →ₗ[R] (K.Cell n →₀ R) ⧸ N :=
      linearCombination R (Quotient.lift (fun a => N.mkQ (single a 1)) (by
        rintro _ a ⟨g, rfl⟩
        exact (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨(g, a), rfl⟩)))
    have hF : F ∘ₗ projection h n = N.mkQ := by
      refine lhom_ext' fun a => LinearMap.ext_ring ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, lsingle_apply, projection_single]
      exact (linearCombination_single R _ _).trans (one_smul R _)
    rw [← N.ker_mkQ, ← hF]
    exact LinearMap.ker_le_ker_comp _ _
  · rw [Submodule.span_le]
    rintro _ ⟨⟨g, a⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, projection_single, projection_single,
      sub_eq_zero]
    exact congrArg (fun b => single b (1 : R)) (Quotient.sound ⟨g, rfl⟩)

end General

section Circle

/-- The incidence numbers of the line. -/
theorem line_incidence_apply {n : ℕ} (a : line.Cell (n + 1)) (b : line.Cell n) :
    line.incidence n a b = (if a.1 + 1 = b.1 then 1 else 0) - if a.1 = b.1 then 1 else 0 := by
  simp [single_apply, Subtype.ext_iff]

/-- The translations of the line by integers, as an action on its cells. -/
local instance translation (n : ℕ) : MulAction (Multiplicative ℤ) (line.Cell n) where
  smul g a := ⟨g.toAdd + a.1, a.2⟩
  one_smul a := Subtype.ext (zero_add a.1)
  mul_smul g k a := Subtype.ext (add_assoc g.toAdd k.toAdd a.1)

/-- The translations respect the incidence numbers. -/
theorem translation_isCellular : line.IsCellular (Multiplicative ℤ) := by
  intro n g a b
  rw [line_incidence_apply, line_incidence_apply]
  change (if g.toAdd + a.1 + 1 = g.toAdd + b.1 then 1 else 0) -
    (if g.toAdd + a.1 = g.toAdd + b.1 then 1 else 0) = _
  simp only [add_assoc, add_right_inj]

/-- The quotient of the line by the translations is a circle: it has one vertex, and its edge is a
cycle. -/
theorem circle : Subsingleton ((quotient translation_isCellular).Cell 0) ∧
    (quotient translation_isCellular).boundary 0 = 0 := by
  have h (a b : (quotient translation_isCellular).Cell 0) : a = b := by
    induction a using Quotient.inductionOn with | _ a
    induction b using Quotient.inductionOn with | _ b
    exact Quotient.sound ⟨Multiplicative.ofAdd (a.1 - b.1), Subtype.ext (sub_add_cancel a.1 b.1)⟩
  refine ⟨⟨h⟩, lhom_ext' fun a => LinearMap.ext_ring ?_⟩
  induction a using Quotient.inductionOn with | _ a
  refine (boundary_single (quotient translation_isCellular) 0 _ 1).trans ((one_smul ℤ _).trans ?_)
  refine (map_sub (projection translation_isCellular 0) _ _).trans (sub_eq_zero.2 ?_)
  rw [projection_single, projection_single]
  exact congrArg (fun b => single b (1 : ℤ)) (h _ _)

end Circle

end Published2.QuotientTests
