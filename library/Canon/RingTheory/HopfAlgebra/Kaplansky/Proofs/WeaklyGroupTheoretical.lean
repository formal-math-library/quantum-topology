/-
Kaplansky's sixth conjecture for weakly group-theoretical categories of representations.
-/
import Canon.Hopf.FDRep.Tensor
import Canon.Lemmas.FurtherProofs.StrongFrobenius.WeaklyGroupTheoretical
import Canon.RingTheory.HopfAlgebra.Kaplansky.Proofs.TwoPrimes

/-!
# Semisimple Hopf algebras with a weakly group-theoretical category of representations

A semisimple Hopf algebra whose fusion category of representations is weakly group-theoretical is of
Frobenius type (`isOfFrobeniusType_of_isWeaklyGroupTheoretical`).  This is a special case of
Kaplansky's sixth conjecture, due to Etingof, Nikshych and Ostrik; the conjecture itself is not
proved here.
-/

namespace ConjectureProofs.Kaplansky

open CategoryTheory HopfAlgebra Module MonoidalCategory TensorCat TensorProduct

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H]

section Forget

variable (k H) [Bialgebra k H]

/-- The forgetful functor from the representations of a bialgebra to vector spaces. -/
def forget : Hopf.FDRep k H ⥤ FGModuleCat.{u} k where
  obj M := FGModuleCat.of k M.V
  map f := FGModuleCat.ofHom f.1

/-- The forgetful functor is monoidal, with identities as structure isomorphisms. -/
noncomputable instance : (forget k H).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ =>
        ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl))
      μIso_hom_natural_right := fun _ _ =>
        ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl))
      associativity := fun _ _ _ =>
        ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl))
      left_unitality := fun _ =>
        ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl))
      right_unitality := fun _ =>
        ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)) }

instance : (forget k H).Additive where
  map_add := rfl

end Forget

variable [HopfAlgebra k H]

/-- The Frobenius–Perron dimension of a representation is the dimension of its space. -/
theorem FPdim_fdRep [IsFusion k (Hopf.FDRep k H)] (M : Hopf.FDRep k H) :
    FPdim M = finrank k M.V := by
  have : IsFusion k (FGModuleCat.{u} k) := fgModuleCat_isFusion
  have := preservesFiniteLimits_of_isSemisimple k (forget k H)
  have := preservesFiniteColimits_of_isSemisimple k (forget k H)
  rw [← FrobeniusPerron.FPdim_map_obj k k (forget k H) M]
  exact FrobeniusPerron.FPdim_fgModuleCat k _

variable [IsAlgClosed k] [FiniteDimensional k H] [IsSemisimpleRing H]

variable (k H) in
/-- The Frobenius–Perron dimension of the category of representations of a semisimple Hopf algebra
is the dimension of the algebra. -/
theorem FPdimCat_fdRep [IsFusion k (Hopf.FDRep k H)] :
    FPdimCat k (Hopf.FDRep k H) = finrank k H := by
  obtain ⟨N, d, hd0, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k H
  have hd : ∀ j, 0 < d j := fun j => (hd0 j).pos
  have hs := Hopf.FDRep.simple_block e hd
  rw [FPdimCat, SimpleClass.finsum_out_eq_sum_of_complete (Hopf.FDRep.block e)
    (fun i j h => Hopf.FDRep.eq_of_iso_block e hd h)
    (fun M _ => Hopf.FDRep.exists_iso_block_of_simple e hd M) (fun M => FPdim M ^ 2)
    (fun X Y _ _ ⟨φ⟩ => by rw [FrobeniusPerron.FPdim_eq_of_iso φ]), e.toLinearEquiv.finrank_eq,
    finrank_pi_fintype]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [FPdim_fdRep, Hopf.FDRep.finrank_block, finrank_matrix, Fintype.card_fin, finrank_self,
    mul_one, sq, Nat.cast_mul]

/-- **Kaplansky's sixth conjecture for weakly group-theoretical categories of representations**
(Etingof, Nikshych and Ostrik): a semisimple Hopf algebra whose fusion category of representations
is Morita equivalent to a nilpotent one is of Frobenius type. This is a special case of
`HopfAlgebra.isOfFrobeniusType_of_isSemisimpleRing`, not a proof of it.

Route: the published proof builds the Drinfeld centre from the vector spaces by gradings and
equivariantisations, shows that each step keeps the strong Frobenius property, and descends from the
centre to the category. Departures: the centre is not used; the induction is on the nilpotent
category and concerns the bimodules over all its connected special Frobenius algebras
(`FurtherProofs.StrongFrobenius.hasIntegralWeights_of_isAlgebraDual`). The place of an
equivariantisation is taken by an algebra whose part of degree `1` is the unit object, with Schur's
relations for the stabiliser of a simple constituent
(`FurtherProofs.StrongFrobenius.exists_isIntegral_sq_mul_moduleWeight`), and that of the
normalised dimensions by their squares (`FurtherProofs.StrongFrobenius.moduleWeight`). -/
theorem isOfFrobeniusType_of_isWeaklyGroupTheoretical [CharZero k]
    (h : IsWeaklyGroupTheoretical k (Hopf.FDRep k H)) : Algebra.IsOfFrobeniusType k H := by
  have := h.1
  intro V _ _ _ _ hV
  have : FiniteDimensional k V := Module.Finite.trans H V
  have hw := FurtherProofs.StrongFrobenius.hasIntegralWeights_of_isWeaklyGroupTheoretical.{u, u,
    max (u + 1) v} h
  let M := Hopf.FDRep.ofRep (Algebra.lsmul k k V : H →ₐ[k] Module.End k V)
  have hM : Simple M := simple_ofRep_lsmul V
  have hint := hw.isIntegral_FPdimCat_div_FPdim k M
  rw [FPdimCat_fdRep, FPdim_fdRep, (Hopf.FDRep.ofRepEquiv
    (Algebra.lsmul k k V : H →ₐ[k] Module.End k V)).finrank_eq.symm] at hint
  have := IsSimpleModule.nontrivial H V
  exact_mod_cast dvd_of_isIntegral_intCast_div (n := finrank k H) (d := finrank k V)
    (Nat.cast_ne_zero.2 Module.finrank_pos.ne') (by simpa only [Int.cast_natCast] using hint)

end ConjectureProofs.Kaplansky
