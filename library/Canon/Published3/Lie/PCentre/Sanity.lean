import Canon.Published3.Lie.PCentre
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.HeightOne.PowerFamily
import Canon.Lemmas.Links3.Lie.Jacobson

/-!
# Tests for the `p`-centre

The central element `x ^ p - x^[p]` is semilinear in `x`, so the elements of a basis generate the
`p`-centre. It acts on a representation as the difference of the two `p`-th powers. For the Lie
algebra of all matrices the polynomials in the central elements of the elementary matrices are
independent.
-/

namespace Published3.PCentreSanity

open LieAlgebra UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L] {p : ℕ} [Fact p.Prime] [CharP k p]

/-- In a representation `ρ` the element `x ^ p - x^[p]` acts by `ρ(x) ^ p - ρ(x^[p])`. -/
theorem lift_pCentralElement {P : L → L} (hP : ∀ x, ad k L (P x) = ad k L x ^ p) {A : Type*} [Ring A]
    [Algebra k A] (ρ : L →ₗ⁅k⁆ A) (x : L) :
    lift k ρ (pCentralElement hP x) = ρ x ^ p - ρ (P x) := by
  simp [pCentralElement]

omit [Fact p.Prime] [CharP k p] in
/-- Homomorphisms of Lie algebras keep Jacobson's sum. -/
theorem map_jacobsonSum {M : Type*} [LieRing M] [LieAlgebra k M] (φ : L →ₗ⁅k⁆ M) (x y : L) :
    φ (jacobsonSum k p x y) = jacobsonSum k p (φ x) (φ y) := by
  have h : ∀ l : List Bool, φ (l.foldr (fun b z => ⁅if b then x else y, z⁆) x) =
      l.foldr (fun b z => ⁅if b then φ x else φ y, z⁆) (φ x) := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, List.foldr_cons, LieHom.map_lie, ih, apply_ite φ]
  simp only [jacobsonSum, map_sum, map_smul, h]

section Restricted

variable (f : PMap k L p)

/-- **Semilinearity** on a restricted Lie algebra: multiples. -/
theorem pCentralElement_smul (c : k) (x : L) :
    pCentralElement f.ad_map' (c • x) = c ^ p • pCentralElement f.ad_map' x := by
  refine Subtype.ext ?_
  change ι k (c • x) ^ p - ι k (f.toFun (c • x)) = c ^ p • (ι k x ^ p - ι k (f.toFun x))
  rw [f.map_smul', map_smul, map_smul, smul_pow, smul_sub]

/-- **Semilinearity** on a restricted Lie algebra: sums. -/
theorem pCentralElement_add (x y : L) :
    pCentralElement f.ad_map' (x + y) =
      pCentralElement f.ad_map' x + pCentralElement f.ad_map' y := by
  refine Subtype.ext ?_
  change ι k (x + y) ^ p - ι k (f.toFun (x + y)) =
    ι k x ^ p - ι k (f.toFun x) + (ι k y ^ p - ι k (f.toFun y))
  rw [f.map_add', map_add, map_add, map_add, map_jacobsonSum, Jacobson.add_pow_eq (k := k)]
  abel

/-- **A basis generates the `p`-centre**: the values of the homomorphism are the polynomials in all
the central elements `x ^ p - x^[p]`. -/
theorem range_pCentreHom {ι : Type*} (b : Module.Basis ι k L) :
    (pCentreHom f.ad_map' b).range = Algebra.adjoin k (Set.range (pCentralElement f.ad_map')) := by
  rw [pCentreHom, ← Algebra.adjoin_range_eq_range_aeval]
  refine le_antisymm (Algebra.adjoin_mono (Set.range_comp_subset_range b (pCentralElement _)))
    (Algebra.adjoin_le ?_)
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ Submodule.span k (Set.range b) := b.mem_span x
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact Algebra.subset_adjoin ⟨i, rfl⟩
  | zero =>
    have h := pCentralElement_smul f 0 (0 : L)
    rw [smul_zero, zero_pow (Fact.out : p.Prime).ne_zero, zero_smul] at h
    rw [h]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [pCentralElement_add]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [pCentralElement_smul]
    exact Subalgebra.smul_mem _ hx _

end Restricted

section Matrix

open GarsideBaxter.FiniteGeneration

/-- For matrices with `X^[p] = X ^ p` this is the element that the library has. -/
theorem pCentralElement_matrix {m : Type} [Fintype m] [DecidableEq m] (X : Matrix m m k) :
    (pCentralElement (Jacobson.powerMap k (Matrix m m k) p).ad_map' X :
      UniversalEnvelopingAlgebra k (Matrix m m k)) = glCentralElement p X :=
  rfl

/-- **The `p`-centre of all matrices** is the polynomial ring in the central elements of the
elementary matrices: there are no relations between them. -/
theorem pCentreHom_matrix_injective {m : Type} [Fintype m] [DecidableEq m] :
    Function.Injective
      (pCentreHom (Jacobson.powerMap k (Matrix m m k) p).ad_map' (Matrix.stdBasis k m m)) := by
  let R := AddMonoidAlgebra k (((m × m) →₀ ℕ) × (PEmpty.{1} →₀ ℤ))
  let j : MvPolynomial (m × m) k →ₐ[k] R :=
    AddMonoidAlgebra.mapDomainAlgHom k k (AddMonoidHom.inl ((m × m) →₀ ℕ) (PEmpty.{1} →₀ ℤ))
  have hj : Function.Injective j :=
    AddMonoidAlgebra.mapDomain_injective fun a b h => congrArg Prod.fst h
  have h1 : glMonomial k m (restrictedExponent p (0 : m × m → Fin p)) = 1 := by
    have h : restrictedExponent p (0 : m × m → Fin p) = 0 := by
      ext v
      simp [restrictedExponent]
    rw [h, glMonomial, LinearEquiv.symm_apply_eq]
    exact (glValue_one (k := k) (m := m)).symm
  have h2 : Function.Injective (glCentralHom k m p) := by
    intro r r' hr
    have h := (bijective_glCentral_combination (k := k) (m := m) p).1
      (a₁ := Finsupp.single 0 r) (a₂ := Finsupp.single 0 r') (by simp [h1, hr])
    exact Finsupp.single_injective _ h
  have h3 : pCentreHom (Jacobson.powerMap k (Matrix m m k) p).ad_map' (Matrix.stdBasis k m m) =
      (glCentralHom k m p).comp j := by
    refine MvPolynomial.algHom_ext fun v => ?_
    have hv : j (MvPolynomial.X v) = AddMonoidAlgebra.single (Finsupp.single v 1, 0) 1 :=
      AddMonoidAlgebra.mapDomain_single
    rw [AlgHom.comp_apply, hv, glCentralHom_single,
      Finsupp.prod_single_index (h := fun v e => glCentralFamily k m p v ^ e) (pow_zero _), pow_one,
      pCentreHom, MvPolynomial.aeval_X, Matrix.stdBasis_eq_single]
    rfl
  rw [h3]
  exact h2.comp hj

end Matrix

end Published3.PCentreSanity
