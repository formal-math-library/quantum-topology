import Canon.Lemmas.Links2.LefschetzComplex

/-!
# The quotient of a cell complex by a group

Let a group act on a cell complex by automorphisms. The orbits of cells are then the cells of a
complex, the quotient. Its chains are the coinvariants of the chains of the given complex.

## Main definitions

* `LefschetzComplex.quotient`: the complex of the orbits of cells.
-/

universe u v w

namespace Published2.LefschetzComplex

variable {R : Type u} [CommRing R] {K : LefschetzComplex.{u, v} R} {G : Type w} [Group G]
  [∀ n, MulAction G (K.Cell n)]

/-- The **quotient** of a Lefschetz complex by a group of automorphisms. Its cells are the orbits of
cells, and the incidence number of the orbits of `a` and of `b` is the sum of the incidence numbers
`[a : b']` over all cells `b'` in the orbit of `b`.

Original citation: Brown, Cohomology of Groups.
See more: Mrozek, Conley-Morse-Forman theory for combinatorial multivector fields, arXiv:1506.00018,
Definition 5.1; Kubica–Mrozek, Lefschetz complexes as finite topological spaces, arXiv:1903.05934,
Section 2.3 -/
noncomputable def quotient (h : K.IsCellular G) : LefschetzComplex.{u, v} R where
  Cell n := MulAction.orbitRel.Quotient G (K.Cell n)
  incidence n := Quotient.lift
    (fun a => (K.incidence n a).mapDomain (Quotient.mk (MulAction.orbitRel G (K.Cell n))))
    (by
      rintro _ a ⟨g, rfl⟩
      dsimp only
      rw [h.incidence_smul, ← Finsupp.mapDomain_comp]
      exact congrArg (fun f => (K.incidence n a).mapDomain f)
        (funext fun b => Quotient.sound ⟨g, rfl⟩))
  sum_incidence n a c := by
    induction a using Quotient.inductionOn with | _ a
    have key := congrArg
      (Finsupp.lapply c ∘ₗ Finsupp.lmapDomain R R (Quotient.mk (MulAction.orbitRel G (K.Cell n))))
      (K.boundary_boundary n (Finsupp.single a 1))
    rw [boundary_single, one_smul, boundary, Finsupp.linearCombination_apply, map_finsuppSum,
      map_zero] at key
    simp only [map_smul] at key
    dsimp only [Quotient.lift_mk]
    rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
    exact key

end Published2.LefschetzComplex
