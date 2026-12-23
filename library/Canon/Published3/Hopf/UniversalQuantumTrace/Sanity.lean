import Canon.Published3.Hopf.UniversalQuantumTrace
import Canon.Lemmas.Hopf.AdjointCoinvariants
import Canon.Lemmas.Hopf.NicholsTwo
import Canon.Lemmas.Hopf.QuantumTrace
import Canon.Lemmas.Hopf.Sweedler

/-!
# Tests for the universal quantum trace

* It is cyclic up to the square of the antipode, it is invariant under the adjoint action, and it
  is universal with this property; in particular the quantum trace in a representation, taken at a
  pivotal element, factors through it in exactly one way.
* For a commutative Hopf algebra it is injective; for a group algebra it identifies two group
  elements exactly when they are conjugate.
* For Sweedler's algebra its kernel is the plane of `x` and `g x`.
* For Nichols' algebra `E(2)` it vanishes at `c x y` and not at `x y`: it is not the projection to
  the quotient by the commutators, which does the opposite.
-/

namespace Published3.UniversalQuantumTraceSanity

open HopfAlgebra

section General

variable {R A : Type*} [CommRing R] [Ring A] [HopfAlgebra R A]

/-- The universal quantum trace is onto, and its kernel is spanned by the elements
`x * y - y * S (S x)`. -/
theorem surjective_and_ker :
    Function.Surjective (universalQuantumTrace R A) ∧
      LinearMap.ker (universalQuantumTrace R A) =
        Submodule.span R (Set.range fun p : A × A => p.1 * p.2 - p.2 * antipode R (antipode R p.1)) :=
  ⟨Submodule.mkQ_surjective _, (Submodule.ker_mkQ _).trans Hopf.span_adjoint_sub_eq⟩

/-- The adjoint action is trivial after the universal quantum trace:
`tr_q (x ▷ y) = ε x * tr_q y`. -/
theorem apply_adjoint (x y : A) :
    universalQuantumTrace R A (Hopf.adjoint R x y) =
      Coalgebra.counit (R := R) x • universalQuantumTrace R A y := by
  rw [← map_smul, ← sub_eq_zero, ← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨(x, y), rfl⟩)

/-- The universal quantum trace is cyclic up to the square of the antipode. -/
theorem apply_mul (x y : A) :
    universalQuantumTrace R A (x * y) =
      universalQuantumTrace R A (y * antipode R (antipode R x)) :=
  (Hopf.map_adjoint_eq_counit_smul_iff _).1 apply_adjoint x y

/-- The universal property: a linear map that is cyclic up to the square of the antipode factors
in exactly one way through the universal quantum trace. -/
theorem existsUnique_factor {M : Type*} [AddCommGroup M] [Module R M] (f : A →ₗ[R] M)
    (hf : ∀ x y : A, f (x * y) = f (y * antipode R (antipode R x))) :
    ∃! t : (A ⧸ adjointRelations R A) →ₗ[R] M, t ∘ₗ universalQuantumTrace R A = f := by
  have h : adjointRelations R A ≤ LinearMap.ker f := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨x, y⟩, rfl⟩
    simp [(Hopf.map_adjoint_eq_counit_smul_iff f).2 hf x y]
  refine ⟨(adjointRelations R A).liftQ f h, Submodule.liftQ_mkQ _ f h, fun t ht => ?_⟩
  exact Submodule.linearMap_qext _ (ht.trans (Submodule.liftQ_mkQ _ f h).symm)

/-- The quantum trace `x ↦ Tr_V (g x)` in a representation, taken at a pivotal element `g`,
factors in exactly one way through the universal quantum trace. -/
theorem existsUnique_quantumCharacter {V : Type*} [AddCommGroup V] [Module R V]
    [Module.Free R V] [Module.Finite R V] {g : A} (hg : Hopf.IsPivotalElem R g)
    (ρ : A →ₐ[R] Module.End R V) :
    ∃! t : (A ⧸ adjointRelations R A) →ₗ[R] R,
      ∀ x : A, t (universalQuantumTrace R A x) = LinearMap.trace R V (ρ (g * x)) := by
  obtain ⟨t, ht, hu⟩ := existsUnique_factor (Hopf.quantumCharacter ρ g)
    ((Hopf.map_adjoint_eq_counit_smul_iff _).1 fun x y => hg.isAdInvariant_quantumCharacter ρ x y)
  exact ⟨t, fun x => LinearMap.congr_fun ht x, fun s hs => hu s (LinearMap.ext hs)⟩

end General

/-- For a commutative Hopf algebra the universal quantum trace is injective. -/
theorem injective_of_commutative {R A : Type*} [CommRing R] [CommRing A] [HopfAlgebra R A] :
    Function.Injective (universalQuantumTrace R A) := by
  obtain ⟨t, ht, -⟩ := existsUnique_factor (LinearMap.id : A →ₗ[R] A)
    ((Hopf.map_adjoint_eq_counit_smul_iff _).1 fun x y => Hopf.adjoint_of_commutative x y)
  exact Function.LeftInverse.injective fun x => LinearMap.congr_fun ht x

/-- For a group algebra two group elements have the same universal quantum trace exactly when they
are conjugate. -/
theorem group_eq_iff {R G : Type*} [CommRing R] [Nontrivial R] [Group G] (g h : G) :
    universalQuantumTrace R (MonoidAlgebra R G) (MonoidAlgebra.of R G g) =
      universalQuantumTrace R (MonoidAlgebra R G) (MonoidAlgebra.of R G h) ↔ IsConj g h := by
  classical
  constructor
  · intro e
    let f : MonoidAlgebra R G →ₗ[R] R :=
      (MonoidAlgebra.basis G R).constr R fun k => if IsConj g k then 1 else 0
    have hf : ∀ k : G, f (MonoidAlgebra.of R G k) = if IsConj g k then 1 else 0 := fun k => by
      rw [MonoidAlgebra.of_apply, ← MonoidAlgebra.basis_apply]
      exact (MonoidAlgebra.basis G R).constr_basis R _ k
    have hinv : Hopf.IsAdInvariant R f := (Hopf.isAdInvariant_monoidAlgebra_iff f).2 fun a b => by
      rw [hf, hf]
      have hab : IsConj b (a * b * a⁻¹) := isConj_iff.2 ⟨a, rfl⟩
      simp only [show IsConj g (a * b * a⁻¹) ↔ IsConj g b from
        ⟨fun q => q.trans hab.symm, fun q => q.trans hab⟩]
    obtain ⟨t, ht, -⟩ := existsUnique_factor f
      ((Hopf.map_adjoint_eq_counit_smul_iff _).1 fun x y => hinv x y)
    have e' : f (MonoidAlgebra.of R G g) = f (MonoidAlgebra.of R G h) := by
      rw [← ht, LinearMap.comp_apply, LinearMap.comp_apply, e]
    rw [hf, hf, if_pos (IsConj.refl g)] at e'
    by_contra hne
    rw [if_neg hne] at e'
    exact one_ne_zero e'
  · intro e
    obtain ⟨a, rfl⟩ := isConj_iff.1 e
    rw [← Hopf.adjoint_of_of, apply_adjoint,
      (MonoidAlgebra.isGroupLikeElem_of (R := R) a).counit_eq_one, one_smul]

/-- An element whose universal quantum trace, over the rationals, is its own negative lies in the
kernel. -/
theorem eq_zero_of_eq_neg {A : Type*} [Ring A] [HopfAlgebra ℚ A] {a : A}
    (h : universalQuantumTrace ℚ A a = -universalQuantumTrace ℚ A a) :
    universalQuantumTrace ℚ A a = 0 := by
  have h2 : (2 : ℚ) • universalQuantumTrace ℚ A a = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.1 h
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

section Sweedler

open Hopf.Sweedler

/-- In Sweedler's algebra the kernel of the universal quantum trace is the plane of `x` and
`g x`. -/
theorem sweedler_ker (a : Hopf.Sweedler ℚ) :
    universalQuantumTrace ℚ (Hopf.Sweedler ℚ) a = 0 ↔ a.coeffOne = 0 ∧ a.coeffG = 0 := by
  have hx : universalQuantumTrace ℚ (Hopf.Sweedler ℚ) x = 0 := by
    exact eq_zero_of_eq_neg (by simpa using apply_mul (R := ℚ) (x : Hopf.Sweedler ℚ) 1)
  have hgx : universalQuantumTrace ℚ (Hopf.Sweedler ℚ) gx = 0 := by
    exact eq_zero_of_eq_neg (by simpa using apply_mul (R := ℚ) (gx : Hopf.Sweedler ℚ) 1)
  constructor
  · intro h
    have key : ∀ f : Hopf.Sweedler ℚ →ₗ[ℚ] ℚ,
        (∀ x y, f (x * y) = f (y * antipode ℚ (antipode ℚ x))) → f a = 0 := fun f hf => by
      obtain ⟨t, ht, -⟩ := existsUnique_factor f hf
      rw [← ht, LinearMap.comp_apply, h, map_zero]
    exact ⟨key coeffOneLin fun x y => by simp [antipode_antipode_apply]; ring,
      key coeffGLin fun x y => by simp [antipode_antipode_apply]; ring⟩
  · rintro ⟨h1, h2⟩
    rw [eq_sum a]
    simp [h1, h2, hx, hgx]

end Sweedler

section Nichols

open Hopf.NicholsTwo

/-- In Nichols' algebra `E(2)` the universal quantum trace vanishes at `c x y`. -/
theorem nichols_cxy : universalQuantumTrace ℚ (Hopf.NicholsTwo ℚ) (c * x * y) = 0 := by
  have h := apply_mul (R := ℚ) (x : Hopf.NicholsTwo ℚ) (c * y)
  rw [c_mul_x, cx_mul_y]
  exact eq_zero_of_eq_neg (by simpa using h.symm)

/-- In Nichols' algebra `E(2)` the universal quantum trace does not vanish at `x y`, which is half
of the commutator of `x` and `y`. -/
theorem nichols_xy : universalQuantumTrace ℚ (Hopf.NicholsTwo ℚ) (x * y) ≠ 0 ∧
    (x * y - y * x : Hopf.NicholsTwo ℚ) = (2 : ℚ) • (x * y) := by
  constructor
  · intro h
    obtain ⟨t, ht, -⟩ := existsUnique_factor (coeffXYLin : Hopf.NicholsTwo ℚ →ₗ[ℚ] ℚ) coeffXY_mul
    have h' := LinearMap.congr_fun ht (x * y)
    rw [LinearMap.comp_apply, h, map_zero] at h'
    simp at h'
  · ext <;> norm_num

end Nichols

end Published3.UniversalQuantumTraceSanity
