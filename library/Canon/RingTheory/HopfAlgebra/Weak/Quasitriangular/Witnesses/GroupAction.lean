import Canon.Lemmas.ComplementaryLemmas.WeakHopf.GroupActionCohomology

/-!
# The cohomology of a pair of weak Hopf algebras given by a group action

A finite group `G` acts on a finite set `X`. The functions on `G` with values in the matrices over `X`
form a weak Hopf algebra `A`, in which those with diagonal values form the subalgebra `B`. If the order
of `G` is invertible, the first cohomology of the pair vanishes: every cocycle of degree one is the
coboundary of a `0`-cochain. This `0`-cochain commutes with `B`, but in general not with `A`.
-/

open WeakHopfAlgebra ComplementaryLemmas.WeakHopf

namespace WeakHopfAlgebra.QuasitriangularWitnesses

attribute [local instance] actionWeakHopfAlgebra

variable {G X R : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype X] [DecidableEq X]
  [MulAction G X] [CommRing R]

/-- The first cohomology of the pair `B ⊆ A` vanishes if the order of the group is invertible. -/
theorem subsingleton_coHochschildCohomology_one [Invertible (Fintype.card G : R)] :
    Subsingleton (CoHochschildCohomology R (diagonalSubalgebra G X R) 1) := by
  refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun f _ => ?_)
  obtain ⟨z, hz, hc, h⟩ := exists_commute_eq_sub_antipode f.2
  exact ⟨⟨z, Submodule.mem_inf.2 ⟨hz, (Subalgebra.mem_centralizer_iff R).2 hc⟩⟩, h.symm⟩

/-- If `G` moves the point `x`, the element `p - S(p)` for the constant function `p` with the diagonal
matrix unit of `x` as its value is a cocycle of the pair `B ⊆ A`. It is not the coboundary of a
`0`-cochain that commutes with `A`, because such a cochain is fixed by the antipode. -/
theorem sub_antipode_mem_cocycles_and_ne [Nontrivial R] {g : G} {x : X} (hx : g • x ≠ x) :
    (targetIdempotent G R x - antipode R (targetIdempotent G R x) : G → Matrix X X R) ∈
        coHochschildCocycles R (diagonalSubalgebra G X R) 1 ∧
      ∀ z ∈ coHochschildCochains R (G → Matrix X X R) ⊤ 0,
        coHochschildDifferential R (G → Matrix X X R) 0 z ≠
          targetIdempotent G R x - antipode R (targetIdempotent G R x) := by
  refine ⟨sub_antipode_mem_cocycles x, fun (z : G → Matrix X X R) hz h =>
    antipode_targetIdempotent_ne (R := R) hx ?_⟩
  have hc : antipode R z = z := antipode_eq_of_mem_center (Submodule.mem_inf.1 hz).1
    (Subalgebra.mem_center_iff.2 fun a =>
      (Subalgebra.mem_centralizer_iff R).1 (Submodule.mem_inf.1 hz).2 a Algebra.mem_top)
  have h₀ : (z - antipode R z : G → Matrix X X R) = _ := h
  rw [hc, sub_self] at h₀
  exact (sub_eq_zero.1 h₀.symm).symm

end WeakHopfAlgebra.QuasitriangularWitnesses
