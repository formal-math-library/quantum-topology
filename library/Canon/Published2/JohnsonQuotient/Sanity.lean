/-
Tests for the target of the Johnson homomorphism of a closed surface.
-/
import Canon.LinearAlgebra.SymplecticGroup.Similitude
import Canon.Published2.JohnsonQuotient
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Tests for the quotient of the third exterior power by the symplectic module

The canonical element depends only on the symplectic form.  In genus at least two the standard
embedding is injective, which gives the rank of the quotient over a field; three vectors of a
Lagrangian part of the basis have a class other than zero.
-/

namespace Published2.JohnsonQuotient.Sanity

open Module

variable {R H ι : Type*} [CommRing R] [AddCommGroup H] [Module R H] [Fintype ι]

/-- The canonical element is the same for all symplectic bases of a bilinear form. -/
theorem omega_eq_omega [DecidableEq ι] {Q : LinearMap.BilinForm R H} {b b' : Basis (ι ⊕ ι) R H}
    (hb : Q.IsSymplecticBasis b) (hb' : Q.IsSymplecticBasis b') : omega b = omega b' := by
  have e : Matrix.J ι R = -Matrix.fromBlocks 0 1 (-1) 0 := by
    rw [Matrix.J, Matrix.fromBlocks_neg, neg_zero, neg_neg]
  have hG {c : Basis (ι ⊕ ι) R H} (hc : Q.IsSymplecticBasis c) :
      LinearMap.BilinForm.toMatrix c Q = -Matrix.J ι R := by
    rw [e, neg_neg]
    ext x y
    rw [LinearMap.BilinForm.toMatrix_apply, hc x y]
  have hA : b.toMatrix b' ∈ Matrix.symplecticGroup ι R := by
    have h := LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b b' Q
    rw [hG hb, hG hb', mul_neg, neg_mul, neg_inj] at h
    exact SymplecticGroup.mem_iff'.2 h
  refine (map_toLin_omega b ⟨_, hA⟩).symm.trans ?_
  rw [omega, map_sum, omega]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [exteriorPower.map_apply_ιMulti]
  congr 1
  ext j
  fin_cases j
  · exact (Matrix.toLin_self b b _ _).trans (b.sum_toMatrix_smul_self b' (.inl i))
  · exact (Matrix.toLin_self b b _ _).trans (b.sum_toMatrix_smul_self b' (.inr i))

/-- The standard embedding sends `h` to `∑ h ∧ aᵢ ∧ bᵢ`. -/
theorem wedgeOmega_apply (b : Basis (ι ⊕ ι) R H) (h : H) :
    wedgeOmega b h = ∑ i, exteriorPower.ιMulti R 3 ![h, b (.inl i), b (.inr i)] := by
  refine Subtype.ext ?_
  change ExteriorAlgebra.ι R h * (omega b : ExteriorAlgebra R H) = _
  rw [omega, Submodule.coe_sum, Submodule.coe_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [ExteriorAlgebra.ιMulti_apply]

/-- In the quotient `∑ h ∧ aᵢ ∧ bᵢ` is zero. -/
theorem sum_tripleClass (b : Basis (ι ⊕ ι) R H) (h : H) :
    ∑ i, tripleClass b ![h, b (.inl i), b (.inr i)] = 0 := by
  refine (map_sum (omegaWedge b).mkQ _ _).symm.trans ?_
  exact (congrArg (omegaWedge b).mkQ (wedgeOmega_apply b h).symm).trans
    ((Submodule.Quotient.mk_eq_zero _).2 ⟨h, rfl⟩)

/-- Two elements of the third exterior power have the same class in the quotient when they differ by
an element of `ω ∧ H`. -/
theorem exists_surjective (b : Basis (ι ⊕ ι) R H) : ∃ f : ⋀[R]^3 H → TripleQuotient b,
    Function.Surjective f ∧ ∀ x y, f x = f y ↔ x - y ∈ omegaWedge b :=
  ⟨(omegaWedge b).mkQ, (omegaWedge b).mkQ_surjective, fun _ _ => Submodule.Quotient.eq _⟩

/-- The classes of products of three vectors span the quotient. -/
theorem span_tripleClass (b : Basis (ι ⊕ ι) R H) :
    Submodule.span R (Set.range (tripleClass b)) = ⊤ := by
  have h : Set.range (tripleClass b) =
      (omegaWedge b).mkQ '' Set.range (exteriorPower.ιMulti R 3 (M := H)) :=
    Set.range_comp (omegaWedge b).mkQ (exteriorPower.ιMulti R 3 (M := H))
  rw [h, Submodule.span_image, exteriorPower.ιMulti_span, Submodule.map_top, Submodule.range_mkQ]

/-- A linear form on the third exterior power given by three coordinates. -/
private noncomputable def triplePairing (b : Basis (ι ⊕ ι) R H) (x y z : ι ⊕ ι) :
    ⋀[R]^3 H →ₗ[R] R :=
  exteriorPower.pairingDual R H 3 (exteriorPower.ιMulti R 3 ![b.coord x, b.coord y, b.coord z])

/-- In genus at least two the standard embedding is injective. -/
theorem wedgeOmega_injective [Nontrivial ι] (b : Basis (ι ⊕ ι) R H) :
    Function.Injective (wedgeOmega b) := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun h hh => b.ext_elem fun j => ?_
  obtain ⟨i, hi⟩ := exists_ne (j.elim id id)
  have hl : (.inl i : ι ⊕ ι) ≠ j := fun e => hi (congrArg (Sum.elim id id) e)
  have hr : (.inr i : ι ⊕ ι) ≠ j := fun e => hi (congrArg (Sum.elim id id) e)
  have h₁ : triplePairing b j (.inl i) (.inr i) (wedgeOmega b h) = b.repr h j := by
    rw [wedgeOmega_apply, map_sum, Finset.sum_eq_single i]
    · simp [triplePairing, Matrix.det_fin_three, hl, hr]
    · intro k _ hk
      simp [triplePairing, Matrix.det_fin_three, Finsupp.single_apply, hk]
    · exact fun hi => absurd (Finset.mem_univ i) hi
  rw [← h₁, hh]
  simp

/-- Over a field and in genus `g ≥ 2`, the quotient has dimension `(2g choose 3) - 2g`; in
particular it is zero for `g = 2`. -/
theorem finrank_tripleQuotient {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Nontrivial ι]
    (b : Basis (ι ⊕ ι) K V) :
    finrank K (TripleQuotient b) + 2 * Fintype.card ι = (2 * Fintype.card ι).choose 3 := by
  have := b.finiteDimensional_of_finite
  have h : finrank K V = 2 * Fintype.card ι := by
    rw [finrank_eq_card_basis b, Fintype.card_sum, two_mul]
  rw [← h, ← exteriorPower.finrank_eq, ← (omegaWedge b).finrank_quotient_add_finrank]
  exact congrArg _ (LinearMap.finrank_range_of_inj (wedgeOmega_injective b)).symm

/-- In genus at least three the product `a₁ ∧ a₂ ∧ a₃` of three vectors of a symplectic basis has a
class other than zero. -/
theorem tripleClass_ne_zero [Nontrivial R] (b : Basis (ι ⊕ ι) R H) {i j k : ι} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) : tripleClass b ![b (.inl i), b (.inl j), b (.inl k)] ≠ 0 := by
  classical
  intro h
  obtain ⟨v, hv⟩ := (Submodule.Quotient.mk_eq_zero (omegaWedge b)).1 h
  have h₁ := congrArg (triplePairing b (.inl i) (.inl j) (.inl k)) hv
  rw [wedgeOmega_apply, map_sum, Finset.sum_eq_zero fun l _ => by
    simp [triplePairing, Matrix.det_fin_three]] at h₁
  refine one_ne_zero (α := R) (Eq.trans ?_ h₁.symm)
  simp [triplePairing, Matrix.det_fin_three, hij, hik, hjk]

/-- A symplectic matrix acts on the class of `u ∧ v ∧ w` by acting on `u`, `v` and `w`. -/
theorem symplecticAction_tripleClass [DecidableEq ι] (b : Basis (ι ⊕ ι) R H)
    (A : Matrix.symplecticGroup ι R) (u : Fin 3 → H) :
    symplecticAction b A (tripleClass b u) = tripleClass b fun i => Matrix.toLin b b A.1 (u i) :=
  congrArg (omegaWedge b).mkQ (exteriorPower.map_apply_ιMulti _ _)

end Published2.JohnsonQuotient.Sanity
