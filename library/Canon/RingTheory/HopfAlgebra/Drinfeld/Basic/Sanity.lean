import Canon.RingTheory.HopfAlgebra.Drinfeld.Basic
import Canon.Hopf.Dual
import Canon.Lemmas.Hopf.FunctionGroup
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.Algebra.QuaternionBasis
import Mathlib.Tactic.Linarith
import Canon.Aliases.AlgebraC

namespace AliasAgreement.AlgebraC
open CategoryTheory

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: qt-def-antipode. -/
theorem hopfAlgebra_antipode_agreement {R A : Type*} [CommSemiring R] [Semiring A]
    [HopfAlgebra R A] (S : A →ₗ[R] A) :
    (LinearMap.mul' R A ∘ₗ S.rTensor A ∘ₗ Coalgebra.comul =
        Algebra.linearMap R A ∘ₗ Coalgebra.counit ∧
      LinearMap.mul' R A ∘ₗ S.lTensor A ∘ₗ Coalgebra.comul =
        Algebra.linearMap R A ∘ₗ Coalgebra.counit) ↔
    S = HopfAlgebra.antipode R := by
  first
  | exact Aliases.AlgebraC.hopfAlgebra_antipode_agreement
      (S := S)
  | exact Aliases.AlgebraC.hopfAlgebra_antipode_agreement
      (S := S) ..
  | (apply Aliases.AlgebraC.hopfAlgebra_antipode_agreement <;> assumption)

end AliasAgreement.AlgebraC

noncomputable section

universe u

open CategoryTheory Opposite TensorProduct WithConv

namespace HopfAlgebra

variable (R : Type u) [CommRing R]

/-- The antipode of the group algebra `R[G]` sends `g` to `g⁻¹`.
Catalogue: qt-def-antipode. -/
theorem antipode_groupAlgebra_single {G : Type u} [Group G] (g : G) :
    antipode R (MonoidAlgebra.single g (1 : R)) = MonoidAlgebra.single g⁻¹ 1 := by
  rw [MonoidAlgebra.antipode_single, antipode_one]

/-- In any Hopf algebra the antipode is `-1` on primitive elements,
`Δp = p ⊗ 1 + 1 ⊗ p ⟹ S(p) = -p`.
Catalogue: qt-def-antipode. -/
theorem antipode_of_primitive {A : Type u} [Ring A] [HopfAlgebra R A] (p : A)
    (hp : Coalgebra.comul (R := R) p = p ⊗ₜ[R] 1 + 1 ⊗ₜ[R] p) :
    antipode R p = -p := by
  have h1 := Coalgebra.rTensor_counit_comul (R := R) p
  rw [hp] at h1
  simp at h1
  have h2 := mul_antipode_rTensor_comul_apply (R := R) p
  rw [hp] at h2
  simp at h2
  have h3 : algebraMap R A (Coalgebra.counit p) = 0 := by
    simpa [Algebra.algebraMap_eq_smul_one] using congrArg (TensorProduct.lid R A) h1
  rw [h3] at h2
  exact eq_neg_of_add_eq_zero_left h2

/-- Degenerate case: the antipode of the trivial Hopf algebra `R` is the identity.
Catalogue: qt-def-antipode. -/
theorem antipode_self : antipode R (A := R) = LinearMap.id := rfl

/-- The multiplicative group `𝔾_m = Spec R[T, T⁻¹]` as an affine group over `R`. -/
abbrev multiplicativeGroup : Grp (CommAlgCat.{u} R)ᵒᵖ :=
  Grp.mk (op (CommAlgCat.of R (LaurentPolynomial R)))

/-- On `Fun(𝔾_m)` the antipode, pulled back from inversion, sends `T^n` to `T^{-n}`.
Catalogue: qt-con-hopf-algebra-of-functions-on-a-group. -/
theorem functionAlgebra_antipode_T (n : ℤ) :
    antipode R (A := FunctionAlgebra R (multiplicativeGroup R)) (LaurentPolynomial.T n) =
      LaurentPolynomial.T (-n) :=
  LaurentPolynomial.antipode_T n

/-- On `Fun(𝔾_m)` the comultiplication, pulled back from multiplication, makes `T^n` group-like.
Catalogue: qt-con-hopf-algebra-of-functions-on-a-group. -/
theorem functionAlgebra_comul_T (n : ℤ) :
    Coalgebra.comul (R := R) (A := FunctionAlgebra R (multiplicativeGroup R))
      (LaurentPolynomial.T n) = LaurentPolynomial.T n ⊗ₜ[R] LaurentPolynomial.T n :=
  LaurentPolynomial.comul_T n

/-- The group `μ₂ = Spec R[ℤ/2]` of square roots of one, as an affine group over `R`. -/
abbrev muTwoGroup : Grp (CommAlgCat.{u} R)ᵒᵖ :=
  Grp.mk (op (CommAlgCat.of R (MonoidAlgebra R (Multiplicative (ZMod 2)))))

/-- `μ₂` has two-dimensional functions: `Fun(μ₂) = R[T] / (T² - 1)`. -/
theorem finrank_functionAlgebra_muTwo :
    Module.finrank ℚ (FunctionAlgebra ℚ (muTwoGroup ℚ)) = 2 := by
  show Module.finrank ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) = 2
  rw [Module.finrank_eq_card_basis
    (MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℚ)]
  rfl

section FiniteGroup

attribute [local instance] Hadic.FunctionMonoid.hopfAlgebra

/-- A finite group as a constant affine group scheme over `R`, with coordinate ring the
functions `G → R`. -/
abbrev constantGroup (G : Type u) [Group G] [Fintype G] [DecidableEq G] :
    Grp (CommAlgCat.{u} R)ᵒᵖ :=
  Grp.mk (op (CommAlgCat.of R (G → R)))

/-- The set-theoretic case for a finite group is given back: `Fun(G)` consists of all functions
`f : G → R`, with `ε(f) = f(1)`, `S(f)(g) = f(g⁻¹)` and `Δ(f)(g, h) = f(g h)`, the value at
`(g, h)` of a tensor `a ⊗ b` being `a(g) b(h)`. -/
theorem functionAlgebra_constantGroup (G : Type u) [Group G] [Fintype G] [DecidableEq G]
    (f : G → R) (g h : G) :
    Coalgebra.counit (R := R) (A := FunctionAlgebra R (constantGroup R G)) f = f 1 ∧
      antipode R (A := FunctionAlgebra R (constantGroup R G)) f = (fun x => f x⁻¹) ∧
      Algebra.TensorProduct.lift (Pi.evalAlgHom R (fun _ : G => R) g)
        (Pi.evalAlgHom R (fun _ : G => R) h) (fun _ _ => Commute.all _ _)
        (Coalgebra.comul (R := R) (A := FunctionAlgebra R (constantGroup R G)) f) = f (g * h) :=
  ⟨rfl, rfl, Hadic.FunctionMonoid.lift_eval_comul f g h⟩

end FiniteGroup

/-- Degenerate case: for the trivial affine group `Spec R` (the group object on
`op (CommAlgCat.of R R)`), the counit and the antipode of `Fun(G) = R` are the identity of `R`.
Catalogue: qt-con-hopf-algebra-of-functions-on-a-group. -/
theorem functionAlgebra_trivial_counit_antipode :
    Coalgebra.counit (R := R) (A := FunctionAlgebra R (Grp.trivial _)) = LinearMap.id ∧
      antipode R (A := FunctionAlgebra R (Grp.trivial _)) = LinearMap.id :=
  ⟨rfl, rfl⟩

/-- In a commutative Hopf algebra the antipode is also a skew antipode (`S' = S`).
Catalogue: qt-def-skew-antipode. -/
theorem isSkewAntipode_antipode_of_comm {A : Type u} [CommRing A] [HopfAlgebra R A] :
    Bialgebra.IsSkewAntipode R (antipode R (A := A)) := by
  have h : LinearMap.mul' R A ∘ₗ (TensorProduct.comm R A A).toLinearMap = LinearMap.mul' R A :=
    TensorProduct.ext' fun a b => by simp [mul_comm]
  refine ⟨?_, ?_⟩ <;> rw [← LinearMap.comp_assoc, h]
  exacts [mul_antipode_rTensor_comul, mul_antipode_lTensor_comul]

/-- Non-instance: the zero map is not a skew antipode of the trivial Hopf algebra `ℚ`.
Catalogue: qt-def-skew-antipode. -/
theorem not_isSkewAntipode_zero : ¬ Bialgebra.IsSkewAntipode ℚ (0 : ℚ →ₗ[ℚ] ℚ) := by
  intro h
  have := LinearMap.congr_fun h.1 1
  simp at this

/-- `⟨Δφ, a ⊗ b⟩ = φ(ab)`, the comultiplication of `A*` read through
`A* ⊗ A* ≅ (A ⊗ A)*`. -/
theorem dualDistribEquiv_congr_comul {A : Type u} [Ring A] [Bialgebra R A] [Module.Free R A]
    [Module.Finite R A] (φ : WithConv (Module.Dual R A)) :
    TensorProduct.dualDistribEquiv R A A (TensorProduct.congr (WithConv.linearEquiv R _)
      (WithConv.linearEquiv R _) (Coalgebra.comul (R := R) φ)) =
      φ.ofConv ∘ₗ LinearMap.mul' R A := by
  change TensorProduct.dualDistribEquiv R A A (TensorProduct.congr (WithConv.linearEquiv R _)
    (WithConv.linearEquiv R _) ((TensorProduct.congr (WithConv.linearEquiv R _)
      (WithConv.linearEquiv R _)).symm ((TensorProduct.dualDistribEquiv R A A).symm
        ((LinearMap.mul' R A).dualMap φ.ofConv)))) = _
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rfl

/-- The delta function `δ_g ∈ R[G]*`, the coefficient of `g`. -/
abbrev delta {G : Type u} [Group G] (g : G) : Module.Dual R (MonoidAlgebra R G) :=
  Finsupp.lapply g ∘ₗ (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- On the dual of the group algebra of a finite group, `Δ(δ_g) = Σ_h δ_h ⊗ δ_{h⁻¹ g}`: the
comultiplication of `A*` is the transpose of the multiplication of `A`.
Catalogue: qt-con-dual-hopf-algebra. -/
theorem dualComul_delta {G : Type u} [Group G] [Fintype G] (g : G) :
    Coalgebra.comul (R := R) (toConv (delta R g)) =
      ∑ h : G, toConv (delta R h) ⊗ₜ[R] toConv (delta R (h⁻¹ * g)) := by
  apply (TensorProduct.congr (WithConv.linearEquiv R (Module.Dual R (MonoidAlgebra R G)))
    (WithConv.linearEquiv R _) ≪≫ₗ TensorProduct.dualDistribEquiv R _ _).injective
  rw [LinearEquiv.trans_apply, dualDistribEquiv_congr_comul]
  refine TensorProduct.ext' fun x y => ?_
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [add_tmul, map_add, ha, hb]
  | single a r =>
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [tmul_add, map_add, hc, hd]
  | single b s =>
    simp [map_sum]
    rw [Finset.sum_eq_single a (fun c _ hc => by simp [Ne.symm hc]) (by simp),
      Finsupp.single_eq_same]
    by_cases h : a * b = g
    · subst h; simp
    · have h' : b ≠ a⁻¹ * g := fun e => h (by rw [e, mul_inv_cancel_left])
      rw [Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne (Ne.symm h'), mul_zero]

variable {R} {A : Type u} [Ring A] [Bialgebra R A]

/-- The counit of `A*` sends the unit `ε` of `A*` to `1`.
Catalogue: qt-con-dual-hopf-algebra. -/
theorem dualCounit_counit : dualCounit R A (toConv (Coalgebra.counit (R := R) (A := A))) = 1 := by
  simp [dualCounit]

/-- On the dual of `R[G]`, `(S*φ)(g) = φ(g⁻¹)`.
Catalogue: qt-con-dual-hopf-algebra. -/
theorem dualAntipode_single {G : Type u} [Group G] (φ : Module.Dual R (MonoidAlgebra R G))
    (g : G) : (dualAntipode R (toConv φ)) (MonoidAlgebra.single g 1) =
      φ (MonoidAlgebra.single g⁻¹ 1) := by
  simp [dualAntipode, MonoidAlgebra.antipode_single]

variable (R) in
/-- Degenerate case `A = R`: the counit of `R*` is the isomorphism `R* ≅ R`, `φ ↦ φ(1)`.
Catalogue: qt-con-dual-hopf-algebra. -/
theorem bijective_dualCounit_self : Function.Bijective (dualCounit R R) :=
  ((WithConv.linearEquiv R (Module.Dual R R)).trans
    (LinearMap.ringLmapEquivSelf R R R)).bijective

end HopfAlgebra

namespace UniversalEnvelopingAlgebra

variable (R : Type u) [CommRing R] (L : Type u) [LieRing L] [LieAlgebra R L]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `U𝔤` is cocommutative: `τ ∘ Δ = Δ`.
Catalogue: qt-con-universal-enveloping-hopf-algebra. -/
theorem comm_comp_comul :
    (TensorProduct.comm R (UniversalEnvelopingAlgebra R L)
        (UniversalEnvelopingAlgebra R L)).toLinearMap ∘ₗ
      Coalgebra.comul (R := R) (A := UniversalEnvelopingAlgebra R L) = Coalgebra.comul := by
  have h : (Algebra.TensorProduct.comm R (UniversalEnvelopingAlgebra R L)
      (UniversalEnvelopingAlgebra R L)).toAlgHom.comp (comulAlgHom R L) = comulAlgHom R L :=
    hom_ext R <| LieHom.ext fun x => by simp [comulAlgHom, primitiveLieHom, add_comm]
  exact LinearMap.ext fun a => DFunLike.congr_fun h a

/-- The Hopf antipode of `U𝔤` is `-1` on `𝔤`, derived from the antipode laws of the instance via
primitivity (`x` is primitive).
Catalogue: qt-con-universal-enveloping-hopf-algebra. -/
theorem antipode_ι (x : L) :
    HopfAlgebra.antipode R (ι R x : UniversalEnvelopingAlgebra R L) = -ι R x :=
  HopfAlgebra.antipode_of_primitive R _ <| by
    show comulAlgHom R L (ι R x) = _
    simp [comulAlgHom, primitiveLieHom]

/-- The antipode of `U𝔤` is an involution, `S ∘ S = id`.
Catalogue: qt-con-universal-enveloping-hopf-algebra. -/
theorem antipode_antipode (a : UniversalEnvelopingAlgebra R L) :
    HopfAlgebra.antipode R (HopfAlgebra.antipode R a) = a := by
  have hmul : ∀ a b : UniversalEnvelopingAlgebra R L, HopfAlgebra.antipode R (a * b) =
      HopfAlgebra.antipode R b * HopfAlgebra.antipode R a := fun a b => by
    simp [HopfAlgebra.antipode, antipode]
  obtain ⟨t, rfl⟩ : ∃ t, mkAlgHom R L t = a := by
    obtain ⟨t, rfl⟩ := Quotient.exists_rep a
    exact ⟨t, rfl⟩
  induction t using TensorAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes]
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, HopfAlgebra.antipode_one]
  | ι x => rw [← ι_apply]; simp only [antipode_ι, map_neg, neg_neg]
  | mul a b ha hb => rw [map_mul, hmul, hmul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

/-- Degenerate case, on scalars: `ε ∘ algebraMap = id` and `Δ(1) = 1 ⊗ 1` in `U𝔤`.
Catalogue: qt-con-universal-enveloping-hopf-algebra. -/
theorem counit_algebraMap_and_comul_one (r : R) :
    Coalgebra.counit (R := R) (algebraMap R (UniversalEnvelopingAlgebra R L) r) = r ∧
      Coalgebra.comul (R := R) (1 : UniversalEnvelopingAlgebra R L) = 1 ⊗ₜ[R] 1 := by
  refine ⟨?_, ?_⟩
  · show counitAlgHom R L (algebraMap R _ r) = r
    simp
  · show comulAlgHom R L 1 = 1
    simp

end UniversalEnvelopingAlgebra

variable (R : Type u) [CommRing R] (A : Type u) [Ring A]

/-- `Spec R` is the terminal quantum space: every quantum space has exactly one map to it.
Catalogue: qt-def-quantum-space. -/
theorem QuantumSpace.nonempty_unique_hom_spec_self [Algebra R A] :
    Nonempty (Unique (QuantumSpace.spec R A ⟶ QuantumSpace.spec R R)) :=
  ⟨{ default := (AlgCat.ofHom (Algebra.ofId R A)).op
     uniq := fun _ => Quiver.Hom.unop_inj (AlgCat.hom_ext _ (Subsingleton.elim _ _)) }⟩

/-- Maps of quantum spaces `Spec A ⟶ Spec B` are algebra maps `B → A`.
Catalogue: qt-def-quantum-space. -/
theorem QuantumSpace.nonempty_homEquiv [Algebra R A] (B : Type u) [Ring B] [Algebra R B] :
    Nonempty ((QuantumSpace.spec R A ⟶ QuantumSpace.spec R B) ≃ (B →ₐ[R] A)) :=
  ⟨{ toFun := fun f => f.unop.hom
     invFun := fun g => (AlgCat.ofHom g).op
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }⟩

/-- `Spec R` is the terminal quantum semigroup (the trivial semigroup).
Catalogue: qt-def-quantum-semigroup. -/
theorem QuantumSemigroup.nonempty_unique_hom_spec_self [Bialgebra R A] :
    Nonempty (Unique (QuantumSemigroup.spec R A ⟶ QuantumSemigroup.spec R R)) :=
  ⟨{ default := (BialgCat.ofHom (Bialgebra.unitBialgHom R A)).op
     uniq := fun _ => Quiver.Hom.unop_inj (BialgCat.hom_ext _ _
       (BialgHom.ext_of_ring ((map_one _).trans (map_one _).symm))) }⟩

/-- Maps of quantum semigroups `Spec A ⟶ Spec B` are bialgebra maps `B → A`.
Catalogue: qt-def-quantum-semigroup. -/
theorem QuantumSemigroup.nonempty_homEquiv [Bialgebra R A] (B : Type u) [Ring B]
    [Bialgebra R B] :
    Nonempty ((QuantumSemigroup.spec R A ⟶ QuantumSemigroup.spec R B) ≃ (B →ₐc[R] A)) :=
  ⟨{ toFun := fun f => f.unop.toBialgHom
     invFun := fun g => (BialgCat.ofHom g).op
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }⟩

/-- `Spec R` is the terminal quantum group (the trivial group).
Catalogue: qt-def-quantum-group-drinfeld. -/
theorem QuantumGroup.nonempty_unique_hom_spec_self [HopfAlgebra R A] :
    Nonempty (Unique (QuantumGroup.spec R A ⟶ QuantumGroup.spec R R)) :=
  ⟨{ default := (HopfAlgCat.ofHom (Bialgebra.unitBialgHom R A)).op
     uniq := fun _ => Quiver.Hom.unop_inj (HopfAlgCat.Hom.ext
       (BialgHom.ext_of_ring ((map_one _).trans (map_one _).symm))) }⟩

/-- Maps of quantum groups `Spec A ⟶ Spec B` are Hopf algebra (= bialgebra) maps `B → A`.
Catalogue: qt-def-quantum-group-drinfeld. -/
theorem QuantumGroup.nonempty_homEquiv [HopfAlgebra R A] (B : Type u) [Ring B]
    [HopfAlgebra R B] :
    Nonempty ((QuantumGroup.spec R A ⟶ QuantumGroup.spec R B) ≃ (B →ₐc[R] A)) :=
  ⟨{ toFun := fun f => f.unop.toBialgHom
     invFun := fun g => (HopfAlgCat.ofHom g).op
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }⟩

/-- The quantum space `Spec ℍ` of the noncommutative algebra of rational quaternions has no
`ℚ`-points: an algebra map `ℍ → ℚ` would send `i` to a rational square root of `-1`.
Catalogue: qt-def-quantum-space. -/
theorem QuantumSpace.isEmpty_hom_spec_quaternion :
    IsEmpty (QuantumSpace.spec ℚ ℚ ⟶ QuantumSpace.spec ℚ (Quaternion ℚ)) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨q, hq⟩ : ∃ q : Quaternion ℚ, q * q = -1 := by
    have h := (QuaternionAlgebra.Basis.self ℚ (c₁ := -1) (c₂ := 0) (c₃ := -1)).i_mul_i
    simp only [neg_smul, one_smul, zero_smul, add_zero] at h
    exact ⟨_, h⟩
  let g : Quaternion ℚ →ₐ[ℚ] ℚ := f.unop.hom
  have h : g q * g q = -1 := by rw [← map_mul, hq, map_neg, map_one]
  nlinarith [sq_nonneg (g q)]

/-- The quantum semigroup `Spec ℚ[S₃]` of the noncommutative group bialgebra of `S₃` has a point:
the counit `ℚ[S₃] → ℚ` is a bialgebra map, i.e. a map `Spec ℚ ⟶ Spec ℚ[S₃]`.
Catalogue: qt-def-quantum-semigroup. -/
theorem QuantumSemigroup.nonempty_hom_spec_perm :
    Nonempty (QuantumSemigroup.spec ℚ ℚ ⟶
      QuantumSemigroup.spec ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))) :=
  ⟨(BialgCat.ofHom (Bialgebra.counitBialgHom ℚ _)).op⟩

/-- The quantum group `Spec ℚ[S₃]` of the noncommutative group Hopf algebra of `S₃` has a point:
the counit `ℚ[S₃] → ℚ` is a Hopf algebra map, i.e. a map `Spec ℚ ⟶ Spec ℚ[S₃]`.
Catalogue: qt-def-quantum-group-drinfeld. -/
theorem QuantumGroup.nonempty_hom_spec_perm :
    Nonempty (QuantumGroup.spec ℚ ℚ ⟶
      QuantumGroup.spec ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))) :=
  ⟨(HopfAlgCat.ofHom (Bialgebra.counitBialgHom ℚ _)).op⟩

section QuantumGroupDrinfeld

/-- A real example with a computed value: the quantum group `Spec ℚ[S₃]` of the noncommutative
group algebra of `S₃` has more than one map to `Spec ℚ[ℤ]`. Such a map is a Hopf algebra map
`ℚ[ℤ] → ℚ[S₃]`, and `T ↦ 1`, `T ↦ (0 1)` are two of them; in the other direction there is only
the trivial map, so the test fixes the direction of the arrows.
Catalogue: qt-def-quantum-group-drinfeld. -/
theorem QuantumGroup.not_subsingleton_hom_spec_perm_spec_int :
    ¬ Subsingleton (QuantumGroup.spec ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) ⟶
      QuantumGroup.spec ℚ (MonoidAlgebra ℚ (Multiplicative ℤ))) := by
  intro h
  let φ (g : Equiv.Perm (Fin 3)) : MonoidAlgebra ℚ (Multiplicative ℤ) →ₐc[ℚ]
      MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) :=
    MonoidAlgebra.mapDomainBialgHom ℚ (zpowersHom (Equiv.Perm (Fin 3)) g)
  have key := h.elim (HopfAlgCat.ofHom (φ 1)).op (HopfAlgCat.ofHom (φ (Equiv.swap 0 1))).op
  have h2 : φ 1 = φ (Equiv.swap 0 1) := congrArg (fun f => f.unop.toBialgHom) key
  have h3 := congrArg (fun f => f (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : ℚ))) h2
  simp [φ] at h3
  have h4 := congrArg (fun x : MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) => x.coeff 1) h3
  simp [MonoidAlgebra.coeff_single] at h4

/-- Every quantum group is the spectrum of a Hopf algebra: the data of a quantum group are an
algebra together with a Hopf algebra structure on it, and nothing else. A bialgebra without
antipode, such as `ℚ[X]` with `X` group-like, gives no quantum group.
Catalogue: qt-def-quantum-group-drinfeld. -/
theorem QuantumGroup.exists_eq_spec (G : QuantumGroup.{0} ℚ) :
    ∃ (A : Type) (_ : Ring A) (_ : HopfAlgebra ℚ A), G = QuantumGroup.spec ℚ A :=
  ⟨G.unop, inferInstance, inferInstance, rfl⟩

/-- Quantum groups need not be commutative: in the algebra of `Spec ℚ[S₃]` the transpositions
`(0 1)` and `(1 2)` do not commute.
Catalogue: qt-def-quantum-group-drinfeld. -/
theorem QuantumGroup.exists_mul_ne_mul :
    ∃ (G : QuantumGroup.{0} ℚ) (a b : G.unop), a * b ≠ b * a := by
  refine ⟨QuantumGroup.spec ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))),
    MonoidAlgebra.single (Equiv.swap 0 1) 1, MonoidAlgebra.single (Equiv.swap 1 2) 1, fun h => ?_⟩
  change (MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) (1 : ℚ) *
    MonoidAlgebra.single (Equiv.swap (1 : Fin 3) 2) (1 : ℚ) : MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) =
      MonoidAlgebra.single (Equiv.swap (1 : Fin 3) 2) (1 : ℚ) *
        MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) (1 : ℚ) at h
  have h4 := congrArg (fun x : MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) =>
    x.coeff (Equiv.swap 0 1 * Equiv.swap 1 2)) h
  rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single,
    MonoidAlgebra.coeff_single, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide)] at h4
  exact one_ne_zero (α := ℚ) ((mul_one 1).symm.trans h4)

/-- Non-example: the quantum semigroup `Spec ℚ[ℕ]` (the bialgebra `ℚ[X]` with `X` group-like) is
not a quantum group. In a Hopf algebra a group-like element is invertible, with inverse its
antipode, and `X` is not invertible in `ℚ[X]`.
Catalogue: qt-def-quantum-group-drinfeld. -/
theorem QuantumGroup.isEmpty_iso_toQuantumSemigroup_spec_nat (G : QuantumGroup.{0} ℚ) :
    IsEmpty ((QuantumGroup.toQuantumSemigroup ℚ).obj G ≅
      QuantumSemigroup.spec ℚ (MonoidAlgebra ℚ (Multiplicative ℕ))) := by
  refine ⟨fun i => ?_⟩
  let f : MonoidAlgebra ℚ (Multiplicative ℕ) →ₐc[ℚ] G.unop := i.hom.unop.toBialgHom
  let g : G.unop →ₐc[ℚ] MonoidAlgebra ℚ (Multiplicative ℕ) := i.inv.unop.toBialgHom
  have hgf : ∀ x, g (f x) = x := fun x =>
    congrArg (fun m => m.unop.toBialgHom x) i.inv_hom_id
  set X : MonoidAlgebra ℚ (Multiplicative ℕ) := MonoidAlgebra.single (Multiplicative.ofAdd 1) 1
  have hX : IsGroupLikeElem ℚ X := MonoidAlgebra.isGroupLikeElem_single_one _
  have hu : IsUnit (f X) := (hX.map f).isUnit
  have hu' : IsUnit X := by simpa [hgf] using hu.map g
  let ev : MonoidAlgebra ℚ (Multiplicative ℕ) →ₐ[ℚ] ℚ :=
    MonoidAlgebra.lift ℚ ℚ (Multiplicative ℕ) (powersHom ℚ (0 : ℚ))
  have h0 : ev X = 0 := by simp [ev, X]
  exact not_isUnit_zero (h0 ▸ hu'.map ev)

/-- Non-example: the quantum space `Spec ℍ` of the rational quaternions is the quantum space of
no quantum group. The counit of a quantum group is a `ℚ`-point of its quantum space, and `Spec ℍ`
has none.
Catalogue: qt-def-quantum-group-drinfeld. -/
theorem QuantumGroup.isEmpty_iso_toQuantumSpace_spec_quaternion (G : QuantumGroup.{0} ℚ) :
    IsEmpty ((QuantumSemigroup.toQuantumSpace ℚ).obj ((QuantumGroup.toQuantumSemigroup ℚ).obj G) ≅
      QuantumSpace.spec ℚ (Quaternion ℚ)) := by
  refine ⟨fun i => ?_⟩
  let c : QuantumSpace.spec ℚ ℚ ⟶
      (QuantumSemigroup.toQuantumSpace ℚ).obj ((QuantumGroup.toQuantumSemigroup ℚ).obj G) :=
    (AlgCat.ofHom (Bialgebra.counitAlgHom ℚ G.unop)).op
  exact QuantumSpace.isEmpty_hom_spec_quaternion.false (c ≫ i.hom)

section QuantumGroupField

variable (k : Type u) [Field k]

/-- The source's notion, one way: over a field `k` the algebra `A` of a quantum group `Spec A`
carries unital algebra maps `Δ : A → A ⊗ A` and `ε : A → k` and a linear map `S : A → A` with `Δ`
coassociative, `ε` a two-sided counit and `m ∘ (S ⊗ id) ∘ Δ = i ∘ ε = m ∘ (id ⊗ S) ∘ Δ`; and `S` is
the only linear map with the last property, so it is determined by the rest of the data.
Catalogue: qt-def-quantum-group-drinfeld. -/
theorem QuantumGroup.exists_structure_maps (G : QuantumGroup.{u} k) :
    ∃ (Δ : G.unop →ₐ[k] G.unop ⊗[k] G.unop) (ε : G.unop →ₐ[k] k) (S : G.unop →ₗ[k] G.unop),
      (Algebra.TensorProduct.assoc k k k G.unop G.unop G.unop).toAlgHom.comp
          ((Algebra.TensorProduct.map Δ (AlgHom.id k G.unop)).comp Δ) =
        (Algebra.TensorProduct.map (AlgHom.id k G.unop) Δ).comp Δ ∧
      (Algebra.TensorProduct.map ε (AlgHom.id k G.unop)).comp Δ =
        (Algebra.TensorProduct.lid k G.unop).symm.toAlgHom ∧
      (Algebra.TensorProduct.map (AlgHom.id k G.unop) ε).comp Δ =
        (Algebra.TensorProduct.rid k k G.unop).symm.toAlgHom ∧
      (∀ S' : G.unop →ₗ[k] G.unop,
        (LinearMap.mul' k G.unop ∘ₗ S'.rTensor G.unop ∘ₗ Δ.toLinearMap =
            Algebra.linearMap k G.unop ∘ₗ ε.toLinearMap ∧
          LinearMap.mul' k G.unop ∘ₗ S'.lTensor G.unop ∘ₗ Δ.toLinearMap =
            Algebra.linearMap k G.unop ∘ₗ ε.toLinearMap) ↔ S' = S) := by
  refine ⟨Bialgebra.comulAlgHom k G.unop, Bialgebra.counitAlgHom k G.unop, HopfAlgebra.antipode k,
    ?_, ?_, ?_, fun S' => ?_⟩
  · ext a
    exact congr($(Coalgebra.coassoc (R := k) (A := G.unop)) a)
  · ext a
    exact congr($(Coalgebra.rTensor_counit_comp_comul (R := k) (A := G.unop)) a)
  · ext a
    exact congr($(Coalgebra.lTensor_counit_comp_comul (R := k) (A := G.unop)) a)
  · exact AliasAgreement.AlgebraC.hopfAlgebra_antipode_agreement S'

/-- The source's notion, the other way: over a field `k`, an algebra `A` with unital algebra maps
`Δ`, `ε` and a linear map `S` satisfying coassociativity, the counit axiom and the antipode axiom
is the algebra of a quantum group whose comultiplication, counit and antipode are `Δ`, `ε`, `S`.
Catalogue: qt-def-quantum-group-drinfeld. -/
theorem QuantumGroup.exists_of_structure_maps (A : Type u) [Ring A] [Algebra k A]
    (Δ : A →ₐ[k] A ⊗[k] A) (ε : A →ₐ[k] k) (S : A →ₗ[k] A)
    (coassoc : (Algebra.TensorProduct.assoc k k k A A A).toAlgHom.comp
        ((Algebra.TensorProduct.map Δ (AlgHom.id k A)).comp Δ) =
      (Algebra.TensorProduct.map (AlgHom.id k A) Δ).comp Δ)
    (counit_left : (Algebra.TensorProduct.map ε (AlgHom.id k A)).comp Δ =
      (Algebra.TensorProduct.lid k A).symm.toAlgHom)
    (counit_right : (Algebra.TensorProduct.map (AlgHom.id k A) ε).comp Δ =
      (Algebra.TensorProduct.rid k k A).symm.toAlgHom)
    (antipode_left : LinearMap.mul' k A ∘ₗ S.rTensor A ∘ₗ Δ.toLinearMap =
      Algebra.linearMap k A ∘ₗ ε.toLinearMap)
    (antipode_right : LinearMap.mul' k A ∘ₗ S.lTensor A ∘ₗ Δ.toLinearMap =
      Algebra.linearMap k A ∘ₗ ε.toLinearMap) :
    ∃ (G : QuantumGroup.{u} k) (e : G.unop ≃ₐ[k] A),
      (∀ a, Algebra.TensorProduct.map e.toAlgHom e.toAlgHom (Coalgebra.comul (R := k) a) =
        Δ (e a)) ∧
      (∀ a, Coalgebra.counit (R := k) a = ε (e a)) ∧
      ∀ a, e (HopfAlgebra.antipode k a) = S (e a) := by
  let _ : Bialgebra k A := Bialgebra.ofAlgHom Δ ε coassoc counit_left counit_right
  let _ : HopfAlgebra k A :=
    { antipode := S
      mul_antipode_rTensor_comul := antipode_left
      mul_antipode_lTensor_comul := antipode_right }
  refine ⟨QuantumGroup.spec k A, AlgEquiv.refl, fun a => ?_, fun a => rfl, fun a => rfl⟩
  change Algebra.TensorProduct.map (AlgHom.id k A) (AlgHom.id k A) (Δ a) = Δ a
  rw [Algebra.TensorProduct.map_id]
  rfl

/-- Property: the antipode of a quantum group reverses products, `S(ab) = S(b)S(a)`, and fixes
the unit.
Catalogue: qt-def-quantum-group-drinfeld. -/
theorem QuantumGroup.antipode_mul_and_one (G : QuantumGroup.{u} k) (a b : G.unop) :
    HopfAlgebra.antipode k (a * b) = HopfAlgebra.antipode k b * HopfAlgebra.antipode k a ∧
      HopfAlgebra.antipode k (1 : G.unop) = 1 :=
  ⟨HopfAlgebra.antipode_mul_antidistrib a b, HopfAlgebra.antipode_one⟩

end QuantumGroupField

end QuantumGroupDrinfeld

namespace UniversalEnvelopingAlgebra

variable (R : Type u) [CommRing R] (L : Type u) [LieRing L] [LieAlgebra R L]

/-- `U𝔤` is a Hopf algebra, not only a bialgebra: as an object of the category of `R`-Hopf
algebras its antipode is `-1` on `𝔤`.
Catalogue: qt-con-universal-enveloping-hopf-algebra. -/
theorem antipode_hopfAlgCat_ι (x : L) :
    HopfAlgebra.antipode R (A := HopfAlgCat.of R (UniversalEnvelopingAlgebra R L)) (ι R x) =
      -ι R x :=
  antipode_ι R L x

end UniversalEnvelopingAlgebra

namespace HopfAlgebra

/-- Concrete pairing on the dual of `ℚ[S₃]`: `⟨Δδ_g, a ⊗ b⟩ = δ_g(ab) = 1` for `a = (0 1)`,
`b = (1 2)`, `g = ab`. A comultiplication transposed from the opposite multiplication would give
`δ_g(ba) = 0`, since `ba ≠ ab` in `S₃`.
Catalogue: qt-con-dual-hopf-algebra. -/
theorem dualComul_pairing_perm :
    TensorProduct.dualDistribEquiv ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))
        (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))
      (TensorProduct.congr (WithConv.linearEquiv ℚ _) (WithConv.linearEquiv ℚ _)
        (dualComul ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))
          (WithConv.toConv (Finsupp.lapply (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ∘ₗ
            (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap))))
      (TensorProduct.tmul ℚ (MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) (1 : ℚ))
        (MonoidAlgebra.single (Equiv.swap (1 : Fin 3) 2) (1 : ℚ))) = 1 := by
  have h := dualDistribEquiv_congr_comul ℚ (A := MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))
    (toConv (Finsupp.lapply (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap))
  refine (LinearMap.congr_fun h _).trans ?_
  simp [MonoidAlgebra.single_mul_single, MonoidAlgebra.coeffLinearEquiv]

/-- On the Laurent-polynomial group algebra `ℚ[ℤ]` the antipode `T ↦ T⁻¹` is a skew antipode.
A law with the identity in place of `ε(a)1` would demand `T · S(T) = T`, i.e. `1 = T`.
Catalogue: qt-def-skew-antipode. -/
theorem isSkewAntipode_antipode_monoidAlgebra_int :
    Bialgebra.IsSkewAntipode ℚ (antipode ℚ (A := MonoidAlgebra ℚ (Multiplicative ℤ))) :=
  isSkewAntipode_antipode_of_comm ℚ

variable (R : Type u) [CommRing R]

/-- Agreement: the group algebra `R[G]` (Mathlib's `MonoidAlgebra`) of a finite group is the dual
of `Fun(G) = G → R` (drinfeld-icm-1986, §1, where `R[G]` is described as dual to `Fun(G)`).
Under the pairing `⟨x, f⟩ = Σ_g x(g) f(g)`, which is nondegenerate, the product of `R[G]` is the
transpose of the comultiplication `Δf(g, h) = f(gh)` of `Fun(G)` and the unit of `R[G]` is the
transpose of its counit `f ↦ f(1)`.
Catalogue: qt-def-group-algebra-3. -/
theorem monoidAlgebra_agreement {G : Type u} [Group G] [Fintype G] :
    (∀ (x y : MonoidAlgebra R G) (f : G → R),
      ∑ k, (x * y).coeff k * f k = ∑ g, ∑ h, x.coeff g * y.coeff h * f (g * h)) ∧
    (∀ f : G → R, ∑ k, (1 : MonoidAlgebra R G).coeff k * f k = f 1) ∧
    ∀ x : MonoidAlgebra R G, (∀ f : G → R, ∑ k, x.coeff k * f k = 0) → x = 0 := by
  classical
  refine ⟨fun x y f => ?_, fun f => ?_, fun x hx => ?_⟩
  · induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simp only [add_mul, MonoidAlgebra.coeff_add, Finsupp.add_apply, Finset.sum_add_distrib,
        ha, hb]
    | single a r =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add c d hc hd =>
      simp only [mul_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul,
        Finset.sum_add_distrib, hc, hd]
    | single b s =>
      simp [MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  · simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  · ext g
    simpa [Pi.single_apply] using hx (Pi.single g 1)

end HopfAlgebra

namespace HopfAlgebra

variable {R : Type u} [CommRing R] {A : Type u} [Ring A] [Bialgebra R A]

/-- The counit `f ↦ f(1)` of `A*` is multiplicative for the convolution product
`(f · g)(a) = Σ f(a₍₁₎) g(a₍₂₎)`, because `Δ(1) = 1 ⊗ 1`. -/
theorem dualCounit_mul (φ ψ : WithConv (Module.Dual R A)) :
    dualCounit R A (φ * ψ) = dualCounit R A φ * dualCounit R A ψ := by
  simp [dualCounit, LinearMap.convMul_apply, Algebra.TensorProduct.one_def]

/-- The counit of `A*` sends the convolution unit to `1`. -/
theorem dualCounit_one : dualCounit R A 1 = 1 := by
  simp [dualCounit]

/-- On the dual of a group algebra the counit is the value at the neutral element:
`ε(δ_g) = 1` for `g = 1` and `0` otherwise. -/
theorem dualCounit_delta {G : Type u} [Group G] [DecidableEq G] (g : G) :
    dualCounit R (MonoidAlgebra R G) (toConv (delta R g)) = if g = 1 then 1 else 0 := by
  simp [dualCounit, MonoidAlgebra.one_def, Finsupp.single_apply, eq_comm]

/-- The pairing of a tensor of functionals with `A ⊗ A` is `f ⊗ g ↦ (a ⊗ b ↦ f a * g b)`,
as a composite of linear maps. -/
theorem dualDistribEquiv_congr_tmul [Module.Free R A] [Module.Finite R A]
    (f g : WithConv (Module.Dual R A)) :
    TensorProduct.dualDistribEquiv R A A (TensorProduct.congr (WithConv.linearEquiv R _)
      (WithConv.linearEquiv R _) (f ⊗ₜ[R] g)) =
      LinearMap.mul' R R ∘ₗ TensorProduct.map f.ofConv g.ofConv :=
  TensorProduct.ext' fun a b => by simp

/-- The counit law of `A*` on the left, `(ε ⊗ 1) ∘ Δ = 1 ⊗ -`, for `ε(f) = f(1)` and `Δ` the
transpose of the product of `A`. -/
theorem dualCounit_rTensor_comul [Module.Free R A] [Module.Finite R A]
    (φ : WithConv (Module.Dual R A)) :
    (dualCounit R A).rTensor _ (Coalgebra.comul (R := R) φ) = 1 ⊗ₜ[R] φ := by
  have key : ∀ (t : WithConv (Module.Dual R A) ⊗[R] WithConv (Module.Dual R A)) (a : A),
      (TensorProduct.lid R _ ((dualCounit R A).rTensor _ t)).ofConv a =
        TensorProduct.dualDistribEquiv R A A (TensorProduct.congr (WithConv.linearEquiv R _)
          (WithConv.linearEquiv R _) t) (1 ⊗ₜ[R] a) := fun t a => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f g => simp [dualCounit]
    | add x y hx hy => simp only [map_add, WithConv.ofConv_add, LinearMap.add_apply, hx, hy]
  apply (TensorProduct.lid R _).injective
  rw [TensorProduct.lid_tmul, one_smul]
  apply (WithConv.linearEquiv R _).injective
  ext a
  exact (key _ a).trans (by rw [dualDistribEquiv_congr_comul]; simp)

/-- The counit law of `A*` on the right, `(1 ⊗ ε) ∘ Δ = - ⊗ 1`. -/
theorem dualCounit_lTensor_comul [Module.Free R A] [Module.Finite R A]
    (φ : WithConv (Module.Dual R A)) :
    (dualCounit R A).lTensor _ (Coalgebra.comul (R := R) φ) = φ ⊗ₜ[R] 1 := by
  have key : ∀ (t : WithConv (Module.Dual R A) ⊗[R] WithConv (Module.Dual R A)) (a : A),
      (TensorProduct.rid R _ ((dualCounit R A).lTensor _ t)).ofConv a =
        TensorProduct.dualDistribEquiv R A A (TensorProduct.congr (WithConv.linearEquiv R _)
          (WithConv.linearEquiv R _) t) (a ⊗ₜ[R] 1) := fun t a => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f g => simp [dualCounit, mul_comm]
    | add x y hx hy => simp only [map_add, WithConv.ofConv_add, LinearMap.add_apply, hx, hy]
  apply (TensorProduct.rid R _).injective
  rw [TensorProduct.rid_tmul, one_smul]
  apply (WithConv.linearEquiv R _).injective
  ext a
  exact (key _ a).trans (by rw [dualDistribEquiv_congr_comul]; simp)

/-- The comultiplication and the counit that the law tests of this file write `Coalgebra.comul`
and `Coalgebra.counit` are `dualComul` and `dualCounit`: the two maps of the coalgebra structure
on `A*`.
Catalogue: qt-con-dual-hopf-algebra. -/
theorem comul_eq_dualComul [Module.Free R A] [Module.Finite R A] :
    (Coalgebra.comul : WithConv (Module.Dual R A) →ₗ[R] _) = dualComul R A ∧
      (Coalgebra.counit : WithConv (Module.Dual R A) →ₗ[R] R) = dualCounit R A :=
  ⟨rfl, rfl⟩

/-- The defining pairing of the comultiplication of `A*`: `⟨Δ*φ, a ⊗ b⟩ = φ(ab)`, where `f ⊗ g`
is paired with `a ⊗ b` as `f(a) g(b)`.
Catalogue: qt-con-dual-hopf-algebra. -/
theorem dualComul_pairing [Module.Free R A] [Module.Finite R A]
    (φ : WithConv (Module.Dual R A)) (a b : A) :
    TensorProduct.dualDistribEquiv R A A (TensorProduct.congr (WithConv.linearEquiv R _)
      (WithConv.linearEquiv R _) (dualComul R A φ)) (a ⊗ₜ[R] b) = φ.ofConv (a * b) :=
  (LinearMap.congr_fun (dualDistribEquiv_congr_comul R φ) (a ⊗ₜ[R] b)).trans (by simp)

/-- `Δ*φ` is the only tensor with that pairing: `t = Δ*φ` exactly when `⟨t, a ⊗ b⟩ = φ(ab)` for
all `a`, `b`; for `t = Σ f' ⊗ f''` this reads `φ(ab) = Σ f'(a) f''(b)`.
Catalogue: qt-con-dual-hopf-algebra. -/
theorem eq_dualComul_iff [Module.Free R A] [Module.Finite R A]
    (φ : WithConv (Module.Dual R A))
    (t : WithConv (Module.Dual R A) ⊗[R] WithConv (Module.Dual R A)) :
    t = dualComul R A φ ↔ ∀ a b : A, TensorProduct.dualDistribEquiv R A A
      (TensorProduct.congr (WithConv.linearEquiv R _) (WithConv.linearEquiv R _) t)
        (a ⊗ₜ[R] b) = φ.ofConv (a * b) := by
  constructor
  · rintro rfl a b
    exact dualComul_pairing φ a b
  · intro h
    apply (TensorProduct.congr (WithConv.linearEquiv R (Module.Dual R A))
      (WithConv.linearEquiv R _) ≪≫ₗ TensorProduct.dualDistribEquiv R _ _).injective
    refine TensorProduct.ext' fun a b => ?_
    exact (h a b).trans (dualComul_pairing φ a b).symm

/-- The pairing of `A* ⊗ (A* ⊗ A*)` with `A ⊗ (A ⊗ A)`,
`f ⊗ (g ⊗ h) ↦ (a ⊗ (b ⊗ c) ↦ f(a) g(b) h(c))`, an isomorphism onto the dual. -/
def triplePairing (R : Type u) [CommRing R] (A : Type u) [Ring A] [Bialgebra R A]
    [Module.Free R A] [Module.Finite R A] :
    WithConv (Module.Dual R A) ⊗[R] (WithConv (Module.Dual R A) ⊗[R] WithConv (Module.Dual R A))
      ≃ₗ[R] Module.Dual R (A ⊗[R] (A ⊗[R] A)) :=
  TensorProduct.congr (WithConv.linearEquiv R (Module.Dual R A))
      (TensorProduct.congr (WithConv.linearEquiv R (Module.Dual R A))
        (WithConv.linearEquiv R _) ≪≫ₗ TensorProduct.dualDistribEquiv R A A) ≪≫ₗ
    TensorProduct.dualDistribEquiv R A (A ⊗[R] A)

/-- The triple pairing of `f ⊗ s` with `a ⊗ (b ⊗ c)` is `f(a) ⟨s, b ⊗ c⟩`. -/
theorem triplePairing_tmul [Module.Free R A] [Module.Finite R A]
    (f : WithConv (Module.Dual R A))
    (s : WithConv (Module.Dual R A) ⊗[R] WithConv (Module.Dual R A)) (a b c : A) :
    triplePairing R A (f ⊗ₜ[R] s) (a ⊗ₜ[R] (b ⊗ₜ[R] c)) =
      f.ofConv a * TensorProduct.dualDistribEquiv R A A
        (TensorProduct.congr (WithConv.linearEquiv R _) (WithConv.linearEquiv R _) s)
          (b ⊗ₜ[R] c) := by
  simp [triplePairing]

/-- The comultiplication of `A*` is coassociative, because the product of `A` is associative:
both `(Δ* ⊗ 1) Δ*φ` and `(1 ⊗ Δ*) Δ*φ` pair with `a ⊗ b ⊗ c` to `φ(abc)`.
Catalogue: qt-con-dual-hopf-algebra. -/
theorem dualComul_coassoc_of_mul_assoc [Module.Free R A] [Module.Finite R A] :
    (TensorProduct.assoc R _ _ _).toLinearMap ∘ₗ (dualComul R A).rTensor _ ∘ₗ dualComul R A =
      (dualComul R A).lTensor _ ∘ₗ dualComul R A := by
  have L1 : ∀ (t : WithConv (Module.Dual R A) ⊗[R] WithConv (Module.Dual R A)) (a b c : A),
      triplePairing R A ((dualComul R A).lTensor _ t) (a ⊗ₜ[R] (b ⊗ₜ[R] c)) =
        TensorProduct.dualDistribEquiv R A A (TensorProduct.congr (WithConv.linearEquiv R _)
          (WithConv.linearEquiv R _) t) (a ⊗ₜ[R] (b * c)) := fun t a b c => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f g =>
      rw [LinearMap.lTensor_tmul, triplePairing_tmul, dualComul_pairing]
      simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  have L0 : ∀ (s : WithConv (Module.Dual R A) ⊗[R] WithConv (Module.Dual R A))
      (g : WithConv (Module.Dual R A)) (a b c : A),
      triplePairing R A (TensorProduct.assoc R _ _ _ (s ⊗ₜ[R] g)) (a ⊗ₜ[R] (b ⊗ₜ[R] c)) =
        TensorProduct.dualDistribEquiv R A A (TensorProduct.congr (WithConv.linearEquiv R _)
          (WithConv.linearEquiv R _) s) (a ⊗ₜ[R] b) * g.ofConv c := fun s g a b c => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul f₁ f₂ =>
      rw [TensorProduct.assoc_tmul, triplePairing_tmul]
      simp [mul_assoc]
    | add x y hx hy => simp only [add_tmul, map_add, LinearMap.add_apply, hx, hy, add_mul]
  have L2 : ∀ (t : WithConv (Module.Dual R A) ⊗[R] WithConv (Module.Dual R A)) (a b c : A),
      triplePairing R A (TensorProduct.assoc R _ _ _ ((dualComul R A).rTensor _ t))
          (a ⊗ₜ[R] (b ⊗ₜ[R] c)) =
        TensorProduct.dualDistribEquiv R A A (TensorProduct.congr (WithConv.linearEquiv R _)
          (WithConv.linearEquiv R _) t) ((a * b) ⊗ₜ[R] c) := fun t a b c => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f g =>
      rw [LinearMap.rTensor_tmul, L0, dualComul_pairing]
      simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  ext φ : 1
  apply (triplePairing R A).injective
  refine TensorProduct.ext' fun a bc => ?_
  induction bc using TensorProduct.induction_on with
  | zero => simp
  | tmul b c =>
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    rw [L1, L2, dualComul_pairing, dualComul_pairing, mul_assoc]
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy]

/-- On the dual of a group algebra the antipode is `δ_g ↦ δ_{g⁻¹}`. -/
theorem dualAntipode_delta {G : Type u} [Group G] (g : G) :
    dualAntipode R (toConv (delta R g)) = toConv (delta R g⁻¹) := by
  apply (WithConv.linearEquiv R _).injective
  refine LinearMap.ext fun x => ?_
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single a r =>
    classical
    simp [dualAntipode, MonoidAlgebra.antipode_single, Finsupp.single_apply, inv_eq_iff_eq_inv]

/-- A functional on `ℚ[C₃]` that the antipode of the dual moves: for a generator `g`,
`(S δ_g)(g²) = δ_g(g) = 1`, while `δ_g(g²) = 0`. -/
theorem dualAntipode_delta_ne :
    dualAntipode ℚ (toConv (delta ℚ (Multiplicative.ofAdd (1 : ZMod 3))))
        (MonoidAlgebra.single (Multiplicative.ofAdd (2 : ZMod 3)) 1) = 1 ∧
      delta ℚ (Multiplicative.ofAdd (1 : ZMod 3))
        (MonoidAlgebra.single (Multiplicative.ofAdd (2 : ZMod 3)) 1) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [dualAntipode_single]
    have : (Multiplicative.ofAdd (2 : ZMod 3))⁻¹ = Multiplicative.ofAdd (1 : ZMod 3) := by decide
    simp [this]
  · have : Multiplicative.ofAdd (2 : ZMod 3) ≠ Multiplicative.ofAdd (1 : ZMod 3) := by decide
    simp [this]

variable {B : Type u} [Ring B] [HopfAlgebra R B] [Module.Free R B] [Module.Finite R B]

/-- The antipode law of `B*` on the left, `m ∘ (S ⊗ 1) ∘ Δ = η ∘ ε`: `m` the convolution product,
`Δ` the transposed product, `ε(f) = f(1)` and `S(f) = f ∘ S`. -/
theorem dualAntipode_rTensor_comul (φ : WithConv (Module.Dual R B)) :
    LinearMap.mul' R (WithConv (Module.Dual R B))
        ((dualAntipode R).rTensor _ (Coalgebra.comul (R := R) φ)) =
      algebraMap R _ (dualCounit R B φ) := by
  have key : ∀ (t : WithConv (Module.Dual R B) ⊗[R] WithConv (Module.Dual R B)) (b : B),
      (LinearMap.mul' R (WithConv (Module.Dual R B)) ((dualAntipode R).rTensor _ t)).ofConv b =
        TensorProduct.dualDistribEquiv R B B (TensorProduct.congr (WithConv.linearEquiv R _)
          (WithConv.linearEquiv R _) t) ((antipode R).rTensor B (Coalgebra.comul (R := R) b)) :=
    fun t b => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f g =>
      rw [dualDistribEquiv_congr_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
        LinearMap.comp_apply, LinearMap.rTensor, ← LinearMap.comp_apply (TensorProduct.map _ _),
        ← TensorProduct.map_comp]
      rfl
    | add x y hx hy => simp only [map_add, WithConv.ofConv_add, LinearMap.add_apply, hx, hy]
  apply (WithConv.linearEquiv R _).injective
  ext b
  refine (key _ b).trans ?_
  rw [dualDistribEquiv_congr_comul, LinearMap.comp_apply, mul_antipode_rTensor_comul_apply]
  simp [dualCounit, Algebra.algebraMap_eq_smul_one, mul_comm]

/-- The antipode law of `B*` on the right, `m ∘ (1 ⊗ S) ∘ Δ = η ∘ ε`. -/
theorem dualAntipode_lTensor_comul (φ : WithConv (Module.Dual R B)) :
    LinearMap.mul' R (WithConv (Module.Dual R B))
        ((dualAntipode R).lTensor _ (Coalgebra.comul (R := R) φ)) =
      algebraMap R _ (dualCounit R B φ) := by
  have key : ∀ (t : WithConv (Module.Dual R B) ⊗[R] WithConv (Module.Dual R B)) (b : B),
      (LinearMap.mul' R (WithConv (Module.Dual R B)) ((dualAntipode R).lTensor _ t)).ofConv b =
        TensorProduct.dualDistribEquiv R B B (TensorProduct.congr (WithConv.linearEquiv R _)
          (WithConv.linearEquiv R _) t) ((antipode R).lTensor B (Coalgebra.comul (R := R) b)) :=
    fun t b => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f g =>
      rw [dualDistribEquiv_congr_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
        LinearMap.comp_apply, LinearMap.lTensor, ← LinearMap.comp_apply (TensorProduct.map _ _),
        ← TensorProduct.map_comp]
      rfl
    | add x y hx hy => simp only [map_add, WithConv.ofConv_add, LinearMap.add_apply, hx, hy]
  apply (WithConv.linearEquiv R _).injective
  ext b
  refine (key _ b).trans ?_
  rw [dualDistribEquiv_congr_comul, LinearMap.comp_apply, mul_antipode_lTensor_comul_apply]
  simp [dualCounit, Algebra.algebraMap_eq_smul_one, mul_comm]

end HopfAlgebra

namespace HopfAlgebra

variable (R : Type u) [CommRing R] (A : Type u) [Ring A] [Bialgebra R A]

/-- The counit, comultiplication and antipode of `A*` agree with those of `Hopf.Dual`: the two
carriers are the linear forms on `A`, and both counits take `φ` to `φ 1`. -/
theorem dualCounit_eq_dual_counit (φ : Module.Dual R A) :
    dualCounit R A (toConv φ) = Hopf.Dual.counit R A ((Hopf.Dual.linearEquiv R A).symm φ) := by
  simp [dualCounit, Hopf.Dual.counit]

/-- The comultiplications of `A*` here and of `Hopf.Dual` take a linear form to the same form on
`A ⊗ A`. -/
theorem dualComul_eq_dual_comul [Module.Free R A] [Module.Finite R A] (φ : Module.Dual R A) :
    TensorProduct.congr (WithConv.linearEquiv R _) (WithConv.linearEquiv R _)
        (dualComul R A (toConv φ)) =
      TensorProduct.congr (Hopf.Dual.linearEquiv R A) (Hopf.Dual.linearEquiv R A)
        (Hopf.Dual.comul R A ((Hopf.Dual.linearEquiv R A).symm φ)) := by
  apply (TensorProduct.dualDistribEquiv R A A).injective
  refine (dualDistribEquiv_congr_comul R (A := A) (toConv φ)).trans ?_
  change φ ∘ₗ LinearMap.mul' R A = (Hopf.Dual.dualDistribEquiv R A)
    ((Hopf.Dual.dualDistribEquiv R A).symm ((LinearMap.mul' R A).dualMap
      (Hopf.Dual.linearEquiv R A ((Hopf.Dual.linearEquiv R A).symm φ))))
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rfl

end HopfAlgebra

namespace UniversalEnvelopingAlgebra

variable (R : Type u) [CommRing R] (L : Type u) [LieRing L] [LieAlgebra R L]

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- The comultiplication and the counit of the bialgebra `U(L)` are `comulAlgHom` and
`counitAlgHom`. -/
theorem comul_eq_comulAlgHom_and_counit_eq_counitAlgHom :
    (Coalgebra.comul : UniversalEnvelopingAlgebra R L →ₗ[R] _) = (comulAlgHom R L).toLinearMap ∧
      (Coalgebra.counit : UniversalEnvelopingAlgebra R L →ₗ[R] R) =
        (counitAlgHom R L).toLinearMap :=
  ⟨rfl, rfl⟩

end UniversalEnvelopingAlgebra
