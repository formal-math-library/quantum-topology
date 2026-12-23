/-
Tests for the functions on the quantum moduli space of a punctured surface.
-/
import Canon.Lemmas.FareySet.FlipUnique
import Canon.Lemmas.Published5.PentagonFunctions
import Canon.Lemmas.Published5.QuantumFunctions
import Canon.Lemmas.Published5.SchwartzAction.SymmetryAction
import Canon.Lemmas.Published5.SeedFlip
import Canon.Lemmas.QuantumTeichmuller.Projective.Representation
import Canon.QuantumTeichmuller.CuspElements.Sanity
import Canon.QuantumTeichmuller.MappingClassAction.Sanity
import Canon.QuantumTeichmuller.MappingClassOperator.Sanity
import Canon.QuantumTeichmuller.PolynomialCore.Sanity

/-!
# Tests for the functions on the quantum moduli space of a surface

* In the coordinates of every triangulation a function is one Laurent polynomial, and any one of
  them determines it (`existsUnique_laurent`); the coordinates after a flip are those of the mutated
  seed (`flip_eq_seedCoordinate`); mapping classes act on the functions (`exists_eq_action`).
* Conjugation is defined on the whole quantum space.  It fixes the monomials and inverts `q`
  (`conj_sum`), reverses products (`conj_mul`), fixes the coordinates of every seed
  (`conj_seedCoordinate`) and is determined by these properties (`eq_conj`); mapping classes commute
  with it (`conj_action`), and it takes functions to functions (`exists_eq_conj`).
* Examples: the central functions of the punctures (`exists_cuspFunction`); on the sphere with three
  punctures every Laurent polynomial (`sphere_exists`); on the pentagon two functions that do not
  commute (`pentagon_exists`), each fixed by the conjugation, unlike their product
  (`pentagon_conj_ne`).
* Failure: a coordinate on the torus with one puncture (`torus_exists_not_mem`).
-/

noncomputable section

open FareySet FareySet.IdealTriangulation FareySet.Modular MulOpposite Skein.QuantumTorus
open scoped LaurentPolynomial

namespace Published5.QuantumFunctionsTests

open QuantumFunctions

section General

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Property: a function is given by exactly one Laurent polynomial in the coordinates of each
triangulation, and any one of them determines it. -/
theorem existsUnique_laurent (T : NondegenerateTriangulation G p cusp ι) :
    (∀ A : QuantumFunctions G p cusp ι, ∃! a : T.1.InnerChekhovFock ℤ[T;T⁻¹] formalParameter,
      toFractionField formalParameter T.1.edgeFormInner a = A.1.1 T.1) ∧
    ∀ A B : QuantumFunctions G p cusp ι, A.1.1 T.1 = B.1.1 T.1 → A = B :=
  ⟨fun A => ⟨chart T A, toFractionField_chart T A, fun _ h => (chart_eq h).symm⟩,
    fun _ _ h => Subtype.ext (quantumTeichmullerSpace.ext_of_apply_eq T.1 h)⟩

/-- Property: if a flip at the edge `k` leads from `T` to `T'`, the coordinates of `T'` are those of
the seed to which the mutation at `k` leads from `T`. -/
theorem flip_eq_seedCoordinate {T T' : NondegenerateTriangulation G p cusp ι}
    {k i : {i // T.1.IsInnerEdge i}} (hk : T.1.IsFlip T'.1 k) (hi : T'.1.IsInnerEdge i)
    {x : quantumTeichmullerSpace G p cusp ι formalParameter}
    (hx : x.1 T'.1 = T'.1.innerFractionGen formalParameter i hi) :
    x.1 T.1 = seedCoordinate formalParameter T.1 [k] i := by
  obtain ⟨Θ, hΘ⟩ := exists_isCoordinateChange G p cusp ι ℤ[T;T⁻¹] formalParameter
  have := T.1.isFareyAction
  rw [quantumTeichmullerSpace.apply_eq hΘ x T.1 T'.1, hx]
  exact apply_seedCoordinate_of_isFlip T.2 T'.2 hk hΘ
    (τ := Equiv.subtypeEquivRight hk.isInnerEdge_iff) (fun _ => rfl) [] i

/-- Property: conjugation fixes the monomials in the coordinates of every triangulation and sends
`q` to `q⁻¹`. -/
theorem conj_sum (T : IdealTriangulation G p cusp ι)
    {A : quantumTeichmullerSpace G p cusp ι formalParameter}
    {c : ({i : ι // T.IsInnerEdge i} → ℤ) →₀ ℤ[T;T⁻¹]}
    (hA : A.1 T = toFractionField formalParameter T.edgeFormInner
      (c.sum fun k r => r • e formalParameter T.edgeFormInner k)) :
    (conj A).1 T = toFractionField formalParameter T.edgeFormInner
      (c.sum fun k r => LaurentPolynomial.invert r • e formalParameter T.edgeFormInner k) := by
  have h : (basis formalParameter T.edgeFormInner).repr.symm c =
      c.sum fun k r => r • e formalParameter T.edgeFormInner k := by
    rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply]
    simp only [basis_apply]
  refine (congrArg (fun x => unop (innerConj _ _ T x)) (hA.trans (congrArg _ h.symm))).trans
    ((unop_innerConj_toFractionField _ _ T _).trans (congrArg _ ?_))
  rw [LinearEquiv.apply_symm_apply, Module.Basis.repr_symm_apply,
    Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
  simp only [basis_apply]
  rfl

/-- Property: conjugation is an antiautomorphism and its own inverse, and sends `q` to `q⁻¹`. -/
theorem conj_mul (A B : quantumTeichmullerSpace G p cusp ι formalParameter) (r : ℤ[T;T⁻¹]) :
    conj (A + B) = conj A + conj B ∧ conj (A * B) = conj B * conj A ∧ conj (conj A) = A ∧
      conj (r • A) = LaurentPolynomial.invert r • conj A :=
  ⟨Subtype.ext (funext fun T => congrArg unop (map_add (innerConj _ _ T) (A.1 T) (B.1 T))),
    Subtype.ext (funext fun T => congrArg unop (map_mul (innerConj _ _ T) (A.1 T) (B.1 T))),
    Subtype.ext (funext fun T => innerConj_innerConj _ _ T (A.1 T)),
    Subtype.ext (funext fun T => congrArg unop (innerConj_smul _ _ T r (A.1 T)))⟩

/-- Property: conjugation fixes the coordinates of every seed of the cluster atlas. -/
theorem conj_seedCoordinate (T : IdealTriangulation G p cusp ι) (ks : List {i // T.IsInnerEdge i})
    (i : {i // T.IsInnerEdge i}) {A : quantumTeichmullerSpace G p cusp ι formalParameter}
    (hA : A.1 T = seedCoordinate formalParameter T ks i) : conj A = A := by
  obtain ⟨ω, hω, g, h₁, h₂, -⟩ :=
    exists_algEquiv_seedCoordinate (R := ℤ[T;T⁻¹]) (κ := formalParameter) T ks
  refine quantumTeichmullerSpace.ext_of_apply_eq T ?_
  have h := hA.trans (h₁ i).symm
  refine (congrArg (fun x => unop (innerConj _ _ T x)) h).trans
    ((congrArg unop (h₂ _ _ _ _)).trans (Eq.trans ?_ h.symm))
  exact congrArg (fun x => g (unop x)) (FractionField.antiHom_toFractionField_e _ _ _ hω _)

/-- Characterisation: conjugation is the only antiautomorphism that sends `q` to `q⁻¹` and fixes the
coordinates of a triangulation. -/
theorem eq_conj (T : IdealTriangulation G p cusp ι)
    {f : quantumTeichmullerSpace G p cusp ι formalParameter →+*
      (quantumTeichmullerSpace G p cusp ι formalParameter)ᵐᵒᵖ}
    (hq : ∀ r : ℤ[T;T⁻¹], f (r • 1) = op (LaurentPolynomial.invert r • 1))
    (hf : ∀ i hi A, A.1 T = T.innerFractionGen formalParameter i hi → f A = op A)
    (A : quantumTeichmullerSpace G p cusp ι formalParameter) : f A = op (conj A) := by
  obtain ⟨e, he⟩ := quantumTeichmullerSpace.exists_algEquiv_apply (G := G) (p := p) (cusp := cusp)
    (formalParameter) T
  have h1 : conj (1 : quantumTeichmullerSpace G p cusp ι formalParameter) = 1 := by
    have h := (conj_mul (1 : quantumTeichmullerSpace G p cusp ι formalParameter) (conj 1) 0).2.1
    rwa [one_mul, (conj_mul 1 0 0).2.2.1, one_mul, eq_comm] at h
  have h0 : conj (0 : quantumTeichmullerSpace G p cusp ι formalParameter) = 0 := by
    simpa using (conj_mul (0 : quantumTeichmullerSpace G p cusp ι formalParameter) 0 0).1
  let B : T.InnerFractionAlgebra ℤ[T;T⁻¹] formalParameter →ₐ[ℤ[T;T⁻¹]]
      T.InnerFractionAlgebra ℤ[T;T⁻¹] formalParameter :=
    { toFun := fun y => (conj (unop (f (e y)))).1 T
      map_one' := by rw [map_one, map_one, unop_one, h1]; rfl
      map_mul' := fun x y => by
        rw [map_mul, map_mul, unop_mul, (conj_mul _ _ 0).2.1]; rfl
      map_zero' := by rw [map_zero, map_zero, unop_zero, h0]; rfl
      map_add' := fun x y => by
        rw [map_add, map_add, unop_add, (conj_mul _ _ 0).1]; rfl
      commutes' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, hq, unop_op,
          (conj_mul _ 1 _).2.2.2, h1, LaurentPolynomial.involutive_invert]; rfl }
  have hB : B = AlgHom.id _ _ := algHom_ext_innerFractionGen fun i hi => by
    change (conj (unop (f (e _)))).1 T = _
    rw [hf i hi _ (he _), unop_op]
    exact (congrArg (fun x => unop (innerConj _ _ T x)) (he _)).trans
      (congrArg unop (innerConj_innerFractionGen _ _ T i hi))
  have hA : e (A.1 T) = A := quantumTeichmullerSpace.ext_of_apply_eq T (he _)
  have h : conj (unop (f A)) = A := quantumTeichmullerSpace.ext_of_apply_eq T
    ((congrArg (fun X => (conj (unop (f X))).1 T) hA.symm).trans (DFunLike.congr_fun hB (A.1 T)))
  exact unop_injective ((conj_mul _ 0 0).2.2.1.symm.trans (congrArg conj h))

/-- Property: mapping classes commute with the conjugation. -/
theorem conj_action {φ : orderNormalizer G C}
    {Ψ : quantumTeichmullerSpace G p cusp ι formalParameter ≃ₐ[ℤ[T;T⁻¹]]
      quantumTeichmullerSpace G p cusp ι formalParameter}
    (hΨ : IsMappingClassAction formalParameter φ Ψ)
    (A : quantumTeichmullerSpace G p cusp ι formalParameter) : conj (Ψ A) = Ψ (conj A) :=
  (map_innerConj _ _ hΨ A).symm

/-- Property: the conjugate of a function is a function. -/
theorem exists_eq_conj (A : QuantumFunctions G p cusp ι) :
    ∃ B : QuantumFunctions G p cusp ι, B.1 = conj A.1 ∧ B = star A :=
  ⟨star A, rfl, rfl⟩

/-- Property: mapping classes act on the functions, and their action commutes with the
conjugation. -/
theorem exists_eq_action {φ : orderNormalizer G C}
    {Ψ : quantumTeichmullerSpace G p cusp ι formalParameter ≃ₐ[ℤ[T;T⁻¹]]
      quantumTeichmullerSpace G p cusp ι formalParameter}
    (hΨ : IsMappingClassAction formalParameter φ Ψ) (A : QuantumFunctions G p cusp ι) :
    ∃ A' : QuantumFunctions G p cusp ι, A'.1 = Ψ A.1 ∧ (star A').1 = Ψ (conj A.1) :=
  ⟨⟨Ψ A.1, (SchwartzAction.mem_seedLaurent_iff hΨ A.1).2 A.2⟩, rfl, conj_action hΨ A.1⟩

omit [DecidableEq ι] in
/-- The conjugation fixes the elements of the punctures. -/
private theorem innerConj_cuspFraction (T : IdealTriangulation G p cusp ι) (c : C) :
    innerConj LaurentPolynomial.involutive_invert (LaurentPolynomial.invert_T 1) T
      (T.cuspFraction formalParameter c) = op (T.cuspFraction formalParameter c) :=
  FractionField.antiHom_toFractionField_e _ _ _ T.edgeFormInner_self _

omit [DecidableEq ι] in
/-- Without boundary the elements of the punctures are central. -/
private theorem commute_cuspFraction (T : IdealTriangulation G p cusp ι)
    (hall : ∀ i, T.IsInnerEdge i) (c : C) (x : T.InnerFractionAlgebra ℤ[T;T⁻¹] formalParameter) :
    Commute (T.cuspFraction formalParameter c) x := by
  obtain ⟨P, Q, hQ, rfl⟩ := FractionField.exists_eq_inv_mul x
  have h (a) : Commute (T.cuspFraction formalParameter c)
      (toFractionField formalParameter T.edgeFormInner a) :=
    (map_mul (toFractionField formalParameter T.edgeFormInner) _ a).symm.trans ((congrArg _
      (Subalgebra.mem_center_iff.1 (CuspElementsSanity.cuspElement_mem_center _ T hall c) a).symm
      ).trans (map_mul _ a _))
  exact (h Q).inv_right₀.mul_right (h P)

/-- Example: on a surface without boundary every puncture gives a function, the product of the
coordinates of the edges that end there; it is central and conjugate to itself. -/
theorem exists_cuspFunction
    (hall : ∀ (T : IdealTriangulation G p cusp ι) i, T.IsInnerEdge i) (c : C) :
    ∃ A : QuantumFunctions G p cusp ι, (∀ T, A.1.1 T = T.cuspFraction formalParameter c) ∧
      star A = A ∧ ∀ B, A * B = B * A := by
  obtain ⟨Θ, hΘ⟩ := exists_isCoordinateChange G p cusp ι ℤ[T;T⁻¹] formalParameter
  let A : QuantumFunctions G p cusp ι := ⟨⟨fun T => T.cuspFraction formalParameter c,
    (quantumTeichmullerSpace.mem_iff hΘ _).2 fun T T' =>
      (CuspElementsSanity.map_cuspFraction hΘ hall T T' c).symm⟩,
    fun T => toFractionField_e_mem_seedLaurent fun w =>
      (CuspElementsSanity.edgeFormInner_eq_zero_of_single T.1 (hall T.1)
        (fun j => (T.1.cuspEndCount c j : ℤ))
        (fun i => CuspElementsSanity.edgeForm_cuspEndCount_single T.1 c (hall T.1 i)) w).1⟩
  exact ⟨A, fun _ => rfl,
    Subtype.ext (Subtype.ext (funext fun T => congrArg unop (innerConj_cuspFraction T c))),
    fun B => Subtype.ext (Subtype.ext (funext fun T =>
      commute_cuspFraction T (hall T) c (B.1.1 T)))⟩

end General

/-- Example: the sphere with three punctures has no flips, so that there every Laurent polynomial in
the coordinates of a triangulation is a function. -/
theorem sphere_exists (T : NondegenerateTriangulation sanov (modelProj sanov Cusp (Fin 3))
      (modelCusp sanov Cusp (Fin 3)) (Fin 3))
    (a : T.1.InnerChekhovFock ℤ[T;T⁻¹] formalParameter) :
    ∃ A : QuantumFunctions sanov (modelProj sanov Cusp (Fin 3)) (modelCusp sanov Cusp (Fin 3))
      (Fin 3), A.1.1 T.1 = toFractionField formalParameter T.1.edgeFormInner a := by
  obtain ⟨x, hx, -⟩ := quantumTeichmullerSpace.existsUnique_apply_eq formalParameter T.1
    (toFractionField formalParameter T.1.edgeFormInner a)
  refine ⟨⟨x, fun U ks => ?_⟩, hx⟩
  obtain ⟨b, hb⟩ : ∃ b, toFractionField formalParameter U.1.edgeFormInner b = x.1 U.1 := by
    obtain ⟨σ, hσ⟩ := exists_reflTransGen_isFlip_nondegenerate T.1 U.1
      (MappingClassActionSanity.isInnerEdge_of_cusp T.1) (isNondegenerate_iff.1 T.2)
      (isNondegenerate_iff.1 U.2)
    obtain h | ⟨X, ⟨⟨i, hi⟩, -, hX⟩, -⟩ := hσ.cases_head
    · refine mem_polynomialCore_of_reindex σ ?_
      rw [← h]
      exact ⟨a, hx.symm⟩
    · exact (MappingClassOperatorTests.sphere_flip_not_mem T.1 X T.2 i hi
        ⟨⟨X, isNondegenerate_iff.2 hX⟩, rfl⟩).elim
  rw [← hb]
  exact toFractionField_mem_seedLaurent (sphere_adjacency_eq_zero U.1) b ks

/-- Failure: on the torus with one puncture a coordinate of one triangulation need not be a
function, as it is not a Laurent polynomial in the coordinates of another one. -/
theorem torus_exists_not_mem : ∃ (T : NondegenerateTriangulation torusGroup
      (modelProj torusGroup Cusp (Fin 3)) (modelCusp torusGroup Cusp (Fin 3)) (Fin 3))
    (x : quantumTeichmullerSpace torusGroup (modelProj torusGroup Cusp (Fin 3))
      (modelCusp torusGroup Cusp (Fin 3)) (Fin 3) formalParameter),
    x ∈ polynomialCore _ _ _ (Fin 3) formalParameter T.1 ∧
      ∀ A : QuantumFunctions torusGroup (modelProj torusGroup Cusp (Fin 3))
        (modelCusp torusGroup Cusp (Fin 3)) (Fin 3), A.1 ≠ x := by
  obtain ⟨T', hf, x, hx, hx'⟩ :=
    PolynomialCoreSanity.exists_puncturedTorus_polynomialCore_ne formalParameter
  obtain ⟨U, hU⟩ := MappingClassOperatorTests.torus_flip_isNondegenerate
  obtain rfl : T' = U.1 := hf.unique hU
  refine ⟨U, x, hx, ?_⟩
  rintro A rfl
  exact hx' (A.exists_toFractionField_eq ⟨_, MappingClassOperatorTests.torus_isNondegenerate⟩)

open FareySet.Polygon in
/-- Example: on the pentagon, the disc with five marked points, the inverse `A` of the coordinate of
the diagonal `02` and the coordinate `B` of the diagonal `03` are functions, with `q² A B = B A`. -/
theorem pentagon_exists (h5 : (pentagon 0 true).IsInnerEdge 5)
    (h6 : (pentagon 0 true).IsInnerEdge 6) :
    ∃ A B : QuantumFunctions (⊥ : Subgroup (Equiv.Perm (Fin 5)))
      (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 5))) (Fin 5) (Fin 7))
      (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 5))) (Fin 5) (Fin 7)) (Fin 7),
      A.1.1 (pentagon 0 true) = ((pentagon 0 true).innerFractionGen formalParameter 5 h5)⁻¹ ∧
      B.1.1 (pentagon 0 true) = (pentagon 0 true).innerFractionGen formalParameter 6 h6 ∧
      (LaurentPolynomial.T 2 : ℤ[T;T⁻¹]) • (A * B).1 = (B * A).1 ∧ A * B ≠ B * A := by
  obtain ⟨x, y, hx, hy, h⟩ := exists_pentagon formalParameter h5 h6
  have h2 : (formalParameter : ℤ[T;T⁻¹]) ^ 2 = LaurentPolynomial.T 2 := LaurentPolynomial.T_pow 1 2
  refine ⟨⟨x, fun U => mem_seedLaurent_of_forall_mem_polynomialCore
      (fun _ _ _ _ _ => isNondegenerate_of_subsingleton _) (fun T _ => (h T).1) U.2⟩,
    ⟨y, fun U => mem_seedLaurent_of_forall_mem_polynomialCore
      (fun _ _ _ _ _ => isNondegenerate_of_subsingleton _) (fun T _ => (h T).2) U.2⟩,
    hx, hy, (pentagon_smul_mul_eq_iff hx hy _).2 h2.symm, fun hxy => ?_⟩
  have h3 := (pentagon_smul_mul_eq_iff hx hy 1).1 ((one_smul _ _).trans (congrArg Subtype.val hxy))
  have h4 := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 2 two_ne_zero))
    (h3.trans h2)
  norm_num [LaurentPolynomial.eval₂_T] at h4

open FareySet.Polygon in
/-- Example: on the pentagon the conjugation fixes two functions, but not their product. -/
theorem pentagon_conj_ne (h5 : (pentagon 0 true).IsInnerEdge 5)
    (h6 : (pentagon 0 true).IsInnerEdge 6) :
    ∃ A B : QuantumFunctions (⊥ : Subgroup (Equiv.Perm (Fin 5)))
      (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 5))) (Fin 5) (Fin 7))
      (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 5))) (Fin 5) (Fin 7)) (Fin 7),
      conj A.1 = A.1 ∧ conj B.1 = B.1 ∧ conj (A.1 * B.1) ≠ A.1 * B.1 := by
  obtain ⟨A, B, hA, hB, -, h⟩ := pentagon_exists h5 h6
  have hA' : conj A.1 = A.1 := by
    refine quantumTeichmullerSpace.ext_of_apply_eq (pentagon 0 true) ?_
    refine (congrArg (fun x => unop (innerConj _ _ _ x)) hA).trans (Eq.trans ?_ hA.symm)
    rw [map_inv₀]
    exact congrArg (fun x => unop x⁻¹) (innerConj_innerFractionGen _ _ _ 5 h5)
  have hB' : conj B.1 = B.1 := conj_seedCoordinate (pentagon 0 true) [] ⟨6, h6⟩ hB
  refine ⟨A, B, hA', hB', fun H => h (Subtype.ext (H.symm.trans ?_))⟩
  rw [(conj_mul A.1 B.1 0).2.1, hA', hB']
  rfl

end Published5.QuantumFunctionsTests

end
