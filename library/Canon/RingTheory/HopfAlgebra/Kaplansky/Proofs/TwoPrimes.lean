/-
Kaplansky's sixth conjecture in dimensions with at most two prime divisors.
-/
import Canon.Lemmas.Hopf.LarsonRadford
import Canon.Lemmas.QuasiHopf.Dimension
import Canon.Lemmas.FurtherProofs.StrongFrobenius.TwoPrimes
import Canon.Lemmas.TensorCat.StrongFrobenius.Core
import Canon.RingTheory.HopfAlgebra.Kaplansky

/-!
# Semisimple Hopf algebras of dimension `p ^ a * q ^ b` are of Frobenius type

This is a special case of Kaplansky's sixth conjecture, due to Etingof, Nikshych and Ostrik; the
conjecture itself is not proved here. The proof is for quasi-Hopf algebras
(`isOfFrobeniusType_of_isQuasiHopf`), and a Hopf algebra is the case of the associator `1`.
-/

namespace ConjectureProofs.Kaplansky

open CategoryTheory HopfAlgebra Module TensorCat TensorProduct

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H]

/-- A simple module that is finite-dimensional over the field is a simple object of the category of
representations. -/
theorem simple_ofRep_lsmul [Algebra k H] (V : Type v) [AddCommGroup V] [Module k V] [Module H V]
    [IsScalarTower k H V] [FiniteDimensional k V] [IsSimpleModule H V] :
    Simple (Hopf.FDRep.ofRep (Algebra.lsmul k k V : H →ₐ[k] Module.End k V)) := by
  let e := Hopf.FDRep.ofRepEquiv (Algebra.lsmul k k V : H →ₐ[k] Module.End k V)
  have := IsSimpleModule.nontrivial H V
  refine (Hopf.FDRep.simple_iff _).2 ⟨e.symm.toEquiv.nontrivial, fun W hW => ?_⟩
  let W' : Submodule H V :=
    { W.comap e.toLinearMap with
      smul_mem' := fun a x hx => by
        change e (a • x) ∈ W
        exact (Hopf.FDRep.ofRep_ρ_apply (Algebra.lsmul k k V : H →ₐ[k] Module.End k V) a x) ▸
          hW a _ hx }
  rcases eq_bot_or_eq_top W' with h | h
  · refine Or.inl (eq_bot_iff.2 fun x hx => ?_)
    have h1 : e.symm x ∈ W' := by
      change e (e.symm x) ∈ W
      rwa [e.apply_symm_apply]
    rw [h] at h1
    exact (Submodule.mem_bot k).2 (e.symm.map_eq_zero_iff.1 ((Submodule.mem_bot H).1 h1))
  · refine Or.inr (eq_top_iff.2 fun x _ => ?_)
    have h1 : e.symm x ∈ W' := h ▸ Submodule.mem_top
    change e (e.symm x) ∈ W at h1
    rwa [e.apply_symm_apply] at h1

variable [IsAlgClosed k] [CharZero k]

/-- A semisimple quasi-Hopf algebra of dimension `p ^ a * q ^ b`, for primes `p` and `q`, is of
Frobenius type. -/
theorem isOfFrobeniusType_of_isQuasiHopf [Algebra k H] [FiniteDimensional k H] [IsSemisimpleRing H]
    {Q : Hopf.QuasiBialgebra k H} (hQ : Q.IsQuasiHopf) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (a b : ℕ) (hd : finrank k H = p ^ a * q ^ b) : Algebra.IsOfFrobeniusType k H := by
  intro V _ _ _ _ hV
  have : FiniteDimensional k V := Module.Finite.trans H V
  obtain ⟨N, d, hd0, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k H
  have : IsFusion k (Hopf.QuasiBialgebra.Rep Q) :=
    Hopf.QuasiBialgebra.Rep.isFusion e hQ fun j => (hd0 j).pos
  have hdim : FPdimCat k (Hopf.QuasiBialgebra.Rep Q) = finrank k H := by
    rw [Hopf.QuasiBialgebra.Rep.FPdimCat_eq Q e fun j => (hd0 j).pos, e.toLinearEquiv.finrank_eq,
      Module.finrank_pi_fintype]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq, Nat.cast_mul]
  have hw := FurtherProofs.StrongFrobenius.hasIntegralWeights_of_FPdimCat_eq.{u, u, max (u + 1) v}
    k (a + b) (Hopf.QuasiBialgebra.Rep Q) p q a b hp hq rfl (by rw [hdim, hd]; push_cast; rfl)
  let M : Hopf.QuasiBialgebra.Rep Q :=
    Hopf.FDRep.ofRep (Algebra.lsmul k k V : H →ₐ[k] Module.End k V)
  have hM : Simple M := simple_ofRep_lsmul V
  have hint := hw.isIntegral_FPdimCat_div_FPdim k M
  have hMV : FPdim M = finrank k V := by
    rw [Hopf.QuasiBialgebra.Rep.FPdim_eq_finrank]
    exact congrArg Nat.cast
      (Hopf.FDRep.ofRepEquiv (Algebra.lsmul k k V : H →ₐ[k] Module.End k V)).finrank_eq.symm
  rw [hdim, hMV] at hint
  have := IsSimpleModule.nontrivial H V
  exact_mod_cast dvd_of_isIntegral_intCast_div (n := finrank k H) (d := finrank k V)
    (Nat.cast_ne_zero.2 Module.finrank_pos.ne') (by simpa only [Int.cast_natCast] using hint)

variable (k H) in
/-- A semisimple Hopf algebra is a quasi-Hopf algebra with associator `1`. -/
theorem exists_isQuasiHopf [HopfAlgebra k H] [FiniteDimensional k H] [IsSemisimpleRing H] :
    ∃ Q : Hopf.QuasiBialgebra k H, Q.IsQuasiHopf := by
  have hl (h : H) := Coalgebra.rTensor_counit_comul (R := k) h
  have hr (h : H) := Coalgebra.lTensor_counit_comul (R := k) h
  let Q : Hopf.QuasiBialgebra k H :=
    { comul := Bialgebra.comulAlgHom k H
      counit := Bialgebra.counitAlgHom k H
      associator := 1
      comul_associator := fun h => by
        rw [Units.val_one, mul_one, one_mul]
        exact Coalgebra.coassoc_symm_apply (R := k) h
      pentagon := by
        simp only [Units.val_one, map_one, mul_one, one_mul]
        rfl
      counit_comul := fun h =>
        (congrArg (Algebra.TensorProduct.lid k H) (hl h)).trans (by simp)
      comul_counit := fun h =>
        (congrArg (Algebra.TensorProduct.rid k k H) (hr h)).trans (by simp)
      counit_associator := by simp }
  have h1 : Hopf.mulInsertTwo (antipode k) (1 : H) LinearMap.id =
      LinearMap.mul' k H ∘ₗ (antipode k).rTensor H := by ext; simp
  have h2 : Hopf.mulInsertTwo LinearMap.id (1 : H) (antipode k) =
      LinearMap.mul' k H ∘ₗ (antipode k).lTensor H := by ext; simp
  refine ⟨Q, antipode k, 1, 1, ⟨antipode_one, antipode_mul_antidistrib, fun a => ?_, fun a => ?_,
    ?_, ?_⟩, (Hopf.isInvolutory_of_isSemisimpleRing k H).bijective⟩
  · rw [h1, ← Algebra.algebraMap_eq_smul_one]
    exact mul_antipode_rTensor_comul_apply a
  · rw [h2, ← Algebra.algebraMap_eq_smul_one]
    exact mul_antipode_lTensor_comul_apply a
  · simp [Q, Algebra.TensorProduct.one_def, Hopf.mulInsertThree_tmul]
  · simp [Q, Algebra.TensorProduct.one_def, Hopf.mulInsertThree_tmul]

/-- **Kaplansky's sixth conjecture in dimension `p ^ a * q ^ b`** (Etingof, Nikshych and Ostrik): a
semisimple Hopf algebra whose dimension has at most two prime divisors is of Frobenius type. This is
a special case of `HopfAlgebra.isOfFrobeniusType_of_isSemisimpleRing`, not a proof of it.

Route: the published proof shows that the representations form a solvable fusion category and that
solvable fusion categories have the strong Frobenius property, by induction along
equivariantisations and graded extensions. Departures: the induction is on the dimension and uses an
invertible object of prime order of the centre whose braiding with itself is trivial;
equivariantisations are replaced by the graded category of bimodules over the algebra of that
object, and the normalised dimensions of a module category by their squares
(`FurtherProofs.StrongFrobenius.moduleWeight`). -/
theorem isOfFrobeniusType_of_finrank_eq_prime_pow_mul_prime_pow [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (a b : ℕ)
    (hd : finrank k H = p ^ a * q ^ b) : Algebra.IsOfFrobeniusType k H :=
  let ⟨_, hQ⟩ := exists_isQuasiHopf k H
  isOfFrobeniusType_of_isQuasiHopf hQ hp hq a b hd

end ConjectureProofs.Kaplansky
