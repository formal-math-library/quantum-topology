import Canon.Lemmas.Links.Coxeter.DehnTwist

/-!
# The representation of Crisp and Paris

If the entries of a Coxeter matrix off the diagonal are `2` or `3`, then its Artin group acts on the
free groupoid on the graph of the matrix, with each standard generator acting by the corresponding
Dehn twist. Crisp and Paris use this action to prove the conjecture of Tits on the squares of the
generators.
-/

open CategoryTheory

namespace Published.Coxeter.CrispParis

/-- The representation of the Artin group of a Coxeter matrix with entries `2` and `3` off the
diagonal by automorphisms of the free groupoid on the graph of the matrix: the standard generator
at `s` acts by the Dehn twist at `s`.
See more: crisp-paris-solution-conjecture-tits p.6 -/
noncomputable def representation {S : Type*} [LinearOrder S] {M : CoxeterMatrix S}
    (hM : ∀ s t, s ≠ t → M s t = 2 ∨ M s t = 3) :
    M.BraidGroup →* Aut (Grpd.of (Quiver.FreeGroupoid (Graph M))) :=
  PresentedGroup.toGroup (f := fun s => twist M s 1) <| by
    rintro _ ⟨⟨s, t⟩, rfl⟩
    simpa [CoxeterMatrix.braidRelation, map_list_prod, Function.comp_def, mul_inv_eq_one] using
      braidRelationsHold_twist hM s t

end Published.Coxeter.CrispParis
