/-
Tests of elementary expansions of based chain complexes.
-/
import Canon.Algebra.Homology.WhiteheadTorsion
import Canon.Lemmas.Links2.ElementaryExpansion.Matrix
import Canon.Published2.ElementaryExpansion
import Mathlib.Algebra.Homology.QuasiIso

/-!
# Tests of elementary expansions

The boundary of a new upper element is the lower element of its pair, the lower elements are cycles,
and the boundaries of the old basis elements are unchanged, so the matrix of the differential has an
identity block beside the old matrix.  The homology is the one of the given chain complex.  The
result is the direct sum with a simple chain complex in the sense of the library, whose complexes
are indexed by the integers.
-/

namespace Published2.ElementaryExpansionSanity

noncomputable section

open CategoryTheory ElementaryExpansion
open scoped ZeroObject

universe u

variable {R : Type u}

section Ring

variable [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ) {ι : ℕ → Type*}
  (c : ∀ m, Module.Basis (ι m) R (C.X m)) (r : ℕ →₀ ℕ) (m : ℕ)

/-- The differential of an elementary expansion. -/
theorem d_apply (x : (expand C r).X (m + 1)) :
    ((expand C r).d (m + 1) m).hom x = ((C.d (m + 1) m).hom x.1, 0, x.2.1) :=
  expand_d_apply r m x

/-- The basis elements of the given complex. -/
theorem basis_inl (i : ι m) : basis c r m (.inl i) = (c m i, 0, 0) :=
  ElementaryExpansion.basis_inl c r m i

/-- The upper elements. -/
theorem basis_upper (i : Fin (upper r m)) :
    basis c r m (.inr (.inl i)) = (0, Pi.single i 1, 0) :=
  ElementaryExpansion.basis_upper c r m i

/-- The lower elements. -/
theorem basis_lower (i : Fin (r m)) : basis c r m (.inr (.inr i)) = (0, 0, Pi.single i 1) :=
  ElementaryExpansion.basis_lower c r m i

/-- The boundary of the upper element of a pair is its lower element. -/
theorem d_upper (i : Fin (r m)) :
    ((expand C r).d (m + 1) m).hom (basis c r (m + 1) (.inr (.inl i))) =
      basis c r m (.inr (.inr i)) :=
  ElementaryExpansion.d_upper c r m i

/-- The lower elements are cycles. -/
theorem d_lower (i : Fin (r (m + 1))) :
    ((expand C r).d (m + 1) m).hom (basis c r (m + 1) (.inr (.inr i))) = 0 :=
  ElementaryExpansion.d_lower c r m i

/-- The boundaries of the old basis elements are unchanged. -/
theorem d_old (i : ι (m + 1)) :
    ((expand C r).d (m + 1) m).hom (basis c r (m + 1) (.inl i)) =
      ((C.d (m + 1) m).hom (c (m + 1) i), 0, 0) :=
  ElementaryExpansion.d_old c r m i

end Ring

section CommRing

variable [CommRing R] (C : ChainComplex (ModuleCat.{u} R) ℕ) {ι : ℕ → Type*} [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (ι m)] (c : ∀ m, Module.Basis (ι m) R (C.X m)) (r : ℕ →₀ ℕ) (m : ℕ)

/-- The matrix of the differential: beside the matrix of the given differential there is an identity
matrix, which takes the upper elements in degree `m + 1` to the lower elements in degree `m`. -/
theorem toMatrix_d :
    LinearMap.toMatrix (basis c r (m + 1)) (basis c r m) ((expand C r).d (m + 1) m).hom =
      .fromBlocks (LinearMap.toMatrix (c (m + 1)) (c m) (C.d (m + 1) m).hom) 0 0
        (.fromBlocks 0 0 1 0) :=
  toMatrix_expand_d c r m

end CommRing

/-! ### Homology -/

section Homology

variable [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ) (r : ℕ →₀ ℕ)

/-- An elementary expansion does not change the homology: the projection `(x, a, b) ↦ x` to the
given chain complex induces isomorphisms. -/
theorem exists_quasiIso :
    ∃ p : expand C r ⟶ C, QuasiIso p ∧ ∀ m (x : (expand C r).X m), (p.f m).hom x = x.1 :=
  ⟨projection C r, inferInstanceAs (QuasiIso (homotopyEquiv C r).hom), fun _ _ => rfl⟩

/-- A simple chain complex, the expansion of zero, is acyclic. -/
theorem acyclic_simple : (expand (0 : ChainComplex (ModuleCat.{u} R) ℕ) r).Acyclic := by
  obtain ⟨p, hp, -⟩ := exists_quasiIso (0 : ChainComplex (ModuleCat.{u} R) ℕ) r
  exact fun i => (exactAt_iff_of_quasiIsoAt p i).2
    (HomologicalComplex.acyclic_of_isZero _ (Limits.isZero_zero _) i)

end Homology

/-! ### The simple chain complexes of the library -/

/-- There are upper elements in finitely many degrees only. -/
theorem finite_support_upper (r : ℕ →₀ ℕ) :
    (Function.support fun n : ℤ => upper r n.toNat).Finite := by
  refine (r.hasFiniteSupport.image fun k : ℕ => (k + 1 : ℤ)).subset fun n hn => ?_
  obtain ⟨k, hk⟩ | h : (∃ k : ℕ, n = k + 1) ∨ n.toNat = 0 := by
    rcases h : n.toNat with _ | k
    exacts [.inr rfl, .inl ⟨k, by lia⟩]
  · refine ⟨k, ?_, hk.symm⟩
    rwa [Function.mem_support, hk, show (k + 1 : ℤ).toNat = k + 1 from rfl] at hn
  · exact absurd (show upper r n.toNat = 0 by rw [h]) hn

/-- The direct sum with a simple chain complex, in the sense of the library, has the same chains
and the same differential in the degrees `m ≥ 0`. -/
theorem sum_simple_d_apply [Ring R] (C : BasedChainComplex R) (r : ℕ →₀ ℕ) (m : ℕ)
    (x : C.complex.X (m + 1)) (a : Fin (r m) → Rᵐᵒᵖ) (b : Fin (r (m + 1)) → Rᵐᵒᵖ) :
    ((C.sum (.simple (fun n => upper r n.toNat) (finite_support_upper r))).complex.d
      (m + 1) m).hom (x, a, b) = ((C.complex.d (m + 1) m).hom x, 0, a) := by
  refine Prod.ext rfl ?_
  let k : ℤ → ℕ := fun n => upper r n.toNat
  exact congrArg (fun f => f.hom (a, b)) (ChainComplex.of_d
    (fun m : ℤ => ModuleCat.of Rᵐᵒᵖ ((Fin (k m) → Rᵐᵒᵖ) × (Fin (k (m + 1)) → Rᵐᵒᵖ)))
    (fun m => ModuleCat.ofHom ((LinearMap.inr Rᵐᵒᵖ _ _).comp (LinearMap.fst Rᵐᵒᵖ _ _))) (m : ℤ))

end

end Published2.ElementaryExpansionSanity
