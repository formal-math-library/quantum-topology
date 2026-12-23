import Canon.RingTheory.Bialgebra.CommMon
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Coalgebra.MonoidAlgebra
import Mathlib.Data.ZMod.Basic

open CategoryTheory Coalgebra TensorProduct WithConv Polynomial

universe u v

section BiAlg

variable (R : Type u) [CommRing R]

/-- Example for `ht-def-bialgebra-2`: the monoid algebra `k[M]` of a commutative monoid `M`,
with `Δ m = m ⊗ m`, is an object of `BiAlg_k`. -/
theorem CommCocommBialgCat.exists_obj_monoidAlgebra (M : Type u) [CommMonoid M] :
    ∃ H : CommCocommBialgCat.{u} R, H.obj = CommBialgCat.of R (MonoidAlgebra R M) :=
  ⟨⟨CommBialgCat.of R (MonoidAlgebra R M), inferInstanceAs (IsCocomm R (MonoidAlgebra R M))⟩, rfl⟩

/-- For every object `H` of `BiAlg_k` the convolution monoid `Hom_{Alg}(H, A)` is commutative
(this needs `H` cocommutative): the Yoneda functor of `H` takes values in `CMon`. -/
theorem CommCocommBialgCat.algHom_convMul_comm (H : CommCocommBialgCat.{u} R) (A : Type u)
    [CommRing A] [Algebra R A] (f g : WithConv (H.obj →ₐ[R] A)) : f * g = g * f := by
  have := H.property
  exact mul_comm f g

/-- The degenerate case of `ht-def-bialgebra-2`: the trivial bialgebra `k` (with `Δ 1 = 1 ⊗ 1`,
`ε = id`), the unit of `BiAlg_k`, is an object of `BiAlg_k`. -/
theorem CommCocommBialgCat.exists_obj_self :
    ∃ H : CommCocommBialgCat.{u} R, H.obj = CommBialgCat.of R R :=
  ⟨⟨CommBialgCat.of R R, inferInstanceAs (IsCocomm R R)⟩, rfl⟩

end BiAlg

section Sym

variable (R : Type u) [CommRing R]

attribute [local instance] SymmetricAlgebra.coalgebraBialgebra

/-- In `Sym*(k)` (the polynomial bialgebra `k[x]`, `x = ι 1`), the generator is grouplike:
`Δ x = x ⊗ x`, since `Δ 1 = 1 ⊗ 1` in the coalgebra `k`. -/
theorem SymmetricAlgebra.comul_ι_one_self :
    comul (R := R) (SymmetricAlgebra.ι R R 1) =
      SymmetricAlgebra.ι R R 1 ⊗ₜ SymmetricAlgebra.ι R R 1 := by
  simp

/-- In `Sym*(k)`, the counit of the generator `x = ι 1` is `1`, not `0`. -/
theorem SymmetricAlgebra.counit_ι_one_self :
    counit (R := R) (SymmetricAlgebra.ι R R 1) = 1 := by
  simp

/-- The unit of `Sym* ⊣ forget` is a coalgebra map: `ι : C → Sym*(C)` is a morphism from `C` to
the underlying cocommutative coalgebra of the bialgebra `Sym*(C)`, with underlying map `ι`. -/
theorem SymmetricAlgebra.exists_hom_forget₂_coalgFunctor_obj (C : CocommCoalgCat.{u, u} R) :
    ∃ η : C ⟶ (CommCocommBialgCat.forget₂CocommCoalgCat R).obj
        ((SymmetricAlgebra.coalgFunctor R).obj C),
      ∀ c, η.hom.toCoalgHom c = SymmetricAlgebra.ι R C.obj c :=
  ⟨ObjectProperty.homMk (CoalgCat.ofHom
    { toLinearMap := SymmetricAlgebra.ι R C.obj
      counit_comp := by
        ext c; exact SymmetricAlgebra.counit_ι_coalgebra R C.obj c
      map_comp_comul := by
        ext c; exact (SymmetricAlgebra.comul_ι_coalgebra R C.obj c).symm }), fun _ => rfl⟩

/-- The forgetful functor `BiAlg_k → CoAlg_k` is faithful: a bialgebra map is determined by its
underlying coalgebra map. -/
theorem CommCocommBialgCat.faithful_forget₂CocommCoalgCat :
    (CommCocommBialgCat.forget₂CocommCoalgCat.{u, v} R).Faithful where
  map_injective {_ _} f g h := by
    apply ObjectProperty.hom_ext; apply CommBialgCat.hom_ext
    exact BialgHom.ext fun x => congr(($h).hom.toCoalgHom x)

end Sym

section Box

variable (R : Type u) [CommRing R] (H H' : Type u) [CommRing H] [Bialgebra R H] [CommRing H']
  [Bialgebra R H']

open Bialgebra

/-- In `H ⊠ H'`, `[1 ⊗ y] = ε(y)`. -/
theorem Bialgebra.BoxProduct.mk_one_tmul (y : H') :
    Ideal.Quotient.mk (Ideal.span (boxRelations R H H')) (SymmetricAlgebra.ι R _ (1 ⊗ₜ y)) =
      algebraMap R _ (counit y) := by
  show _ = Ideal.Quotient.mk _ (algebraMap R _ (counit y))
  rw [Ideal.Quotient.eq]
  exact Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨y, rfl⟩)))

/-- In `H ⊠ H'`, `[x ⊗ 1] = ε(x)`. -/
theorem Bialgebra.BoxProduct.mk_tmul_one (x : H) :
    Ideal.Quotient.mk (Ideal.span (boxRelations R H H')) (SymmetricAlgebra.ι R _ (x ⊗ₜ 1)) =
      algebraMap R _ (counit x) := by
  show _ = Ideal.Quotient.mk _ (algebraMap R _ (counit x))
  rw [Ideal.Quotient.eq]
  exact Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨x, rfl⟩)))

/-- In `H ⊠ H'`, for `y` grouplike (`Δ y = y ⊗ y`), `[x x' ⊗ y] = [x ⊗ y][x' ⊗ y]`. -/
theorem Bialgebra.BoxProduct.mk_mul_tmul_of_comul (x x' : H) (y : H')
    (hy : comul (R := R) y = y ⊗ₜ y) :
    Ideal.Quotient.mk (Ideal.span (boxRelations R H H'))
        (SymmetricAlgebra.ι R _ ((x * x') ⊗ₜ y)) =
      Ideal.Quotient.mk _ (SymmetricAlgebra.ι R _ (x ⊗ₜ y)) *
        Ideal.Quotient.mk _ (SymmetricAlgebra.ι R _ (x' ⊗ₜ y)) := by
  rw [← map_mul, Ideal.Quotient.eq]
  refine Ideal.subset_span (Or.inl (Or.inr ⟨(x, x', y), ?_⟩))
  simp [hy, tensorTensorTensorComm_tmul]

/-- `Σ ε(a₁) ε(a₂) = ε(a)` in any coalgebra. -/
lemma Coalgebra.mul'_map_counit_comul {A : Type u} [AddCommGroup A] [Module R A] [Coalgebra R A]
    (a : A) : LinearMap.mul' R R (map counit counit (comul (R := R) a)) = counit a := by
  have h :=
    congr(LinearMap.mul' R R (LinearMap.lTensor R counit $(rTensor_counit_comul (R := R) a)))
  rw [← LinearMap.comp_apply (LinearMap.lTensor R counit), LinearMap.lTensor_comp_rTensor] at h
  simpa using h

/-- The counit descends to `H ⊠ H'`: the algebra map `Sym*(H ⊗ H') → k` extending
`x ⊗ y ↦ ε(x) ε(y)` kills all four families of relations, so it induces an `R`-algebra map
`H ⊠ H' → k` with `[x ⊗ y] ↦ ε(x) ε(y)`. -/
theorem Bialgebra.BoxProduct.exists_counit :
    ∃ φ : (H ⊠[R] H') →ₐ[R] R, ∀ (x : H) (y : H'),
      φ (Ideal.Quotient.mk _ (SymmetricAlgebra.ι R _ (x ⊗ₜ y))) = counit x * counit y := by
  let φ := SymmetricAlgebra.lift (R := R)
    (LinearMap.mul' R R ∘ₗ map (counit (R := R) (A := H)) (counit (R := R) (A := H')))
  have hφ : ∀ (x : H) (y : H'), φ (SymmetricAlgebra.ι R _ (x ⊗ₜ y)) = counit x * counit y := by
    intro x y
    simp [φ]
  have hm : ∀ (a : H ⊗[R] H) (b : H' ⊗[R] H'),
      φ (LinearMap.mul' R _ (map (SymmetricAlgebra.ι R (H ⊗[R] H'))
        (SymmetricAlgebra.ι R (H ⊗[R] H')) (tensorTensorTensorComm R H H H' H' (a ⊗ₜ b)))) =
        LinearMap.mul' R R (map counit counit a) * LinearMap.mul' R R (map counit counit b) := by
    intro a b
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add a a' ha ha' => simp [add_tmul, ha, ha', add_mul]
    | tmul x x' =>
      induction b using TensorProduct.induction_on with
      | zero => simp
      | add b b' hb hb' => simp [tmul_add, hb, hb', mul_add]
      | tmul y y' =>
        simp only [tensorTensorTensorComm_tmul, _root_.TensorProduct.map_tmul, LinearMap.mul'_apply,
          map_mul, hφ]
        ring
  have hker : Ideal.span (boxRelations R H H') ≤ RingHom.ker φ := by
    rw [Ideal.span_le]
    rintro z (((⟨y, rfl⟩ | ⟨x, rfl⟩) | ⟨⟨x, x', y⟩, rfl⟩) | ⟨⟨x, y, y'⟩, rfl⟩)
    · simp [hφ]
    · simp [hφ]
    · simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub]
      erw [hm]
      rw [hφ, Coalgebra.mul'_map_counit_comul]
      simp
    · simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub]
      erw [hm]
      rw [hφ, Coalgebra.mul'_map_counit_comul]
      simp
  exact ⟨Ideal.Quotient.liftₐ _ φ hker, fun x y => hφ x y⟩

/-- Non-degeneracy of `H ⊠ H'`: over a nontrivial `k` the box product is not the zero ring (the
relations do not generate the unit ideal), since it maps to `k` by the induced counit. -/
theorem Bialgebra.BoxProduct.nontrivial [Nontrivial R] : Nontrivial (H ⊠[R] H') := by
  obtain ⟨φ, -⟩ := Bialgebra.BoxProduct.exists_counit R H H'
  exact φ.toRingHom.domain_nontrivial

end Box

section Hatcher

variable (R : Type) [CommRing R]

/-- The grading of `R[α]` with `α` in degree `1`, `𝒜 n = R · αⁿ`. -/
noncomputable abbrev polyGrading (n : ℕ) : Submodule R R[X] := R ∙ (X ^ n : R[X])

/-- The primitive diagonal `α ↦ α ⊗ 1 + 1 ⊗ α` extended to a ring map (no signs). -/
noncomputable abbrev polyComul : R[X] →ₐ[R] R[X] ⊗[R] R[X] := aeval (X ⊗ₜ 1 + 1 ⊗ₜ X)

/-- `αⁿ` lies in degree `n`. -/
lemma X_pow_mem_polyGrading (n : ℕ) : (X ^ n : R[X]) ∈ polyGrading R n :=
  Submodule.mem_span_singleton_self _

/-- `R[α] = ⊕ₙ R · αⁿ`. -/
lemma polyGrading_isInternal : DirectSum.IsInternal (polyGrading R) := by
  have h : polyGrading R = fun n => R ∙ (Polynomial.basisMonomials R n) := by
    funext n
    simp only [polyGrading, Polynomial.coe_basisMonomials, Polynomial.X_pow_eq_monomial]
  rw [h, DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨(Polynomial.basisMonomials R).linearIndependent.iSupIndep_span_singleton, ?_⟩
  rw [Submodule.iSup_span, ← Set.range_eq_iUnion, (Polynomial.basisMonomials R).span_eq]

/-- An example for `ht-def-hopf-algebra-2` (Hatcher, Example 3C.1): `𝔽₂[α]` with `|α| = 1` and
`α` primitive is a Hopf algebra. -/
noncomputable def GradedHopfAlgebra.polynomialZModTwo :
    GradedHopfAlgebra (ZMod 2) (polyGrading (ZMod 2)) where
  isInternal := polyGrading_isInternal _
  one_mem := by simpa using X_pow_mem_polyGrading (ZMod 2) 0
  mul_mem := by
    intro i j a b ha hb
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hb
    exact Submodule.mem_span_singleton.mpr ⟨r * s, by
      simp only [Polynomial.smul_eq_C_mul, C_mul, pow_add]; ring⟩
  connected := by
    intro a ha
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha
    refine ⟨r, by simp, fun s hs => ?_⟩
    simpa [Polynomial.smul_eq_C_mul] using hs
  comul := (polyComul (ZMod 2)).toLinearMap
  comul_one := (map_one (polyComul (ZMod 2))).trans Algebra.TensorProduct.one_def
  comul_mul := by
    refine ⟨LinearMap.mul (ZMod 2) _, fun {i j k l a b c d} _ _ _ _ => ?_, fun a b => ?_⟩
    · have h : (-1 : ZMod 2) = 1 := by decide
      simp [h]
    · simp
  comul_sub_mem := by
    intro n a hn ha
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    set S := Submodule.span (ZMod 2) {x | ∃ p q b c, 0 < p ∧ 0 < q ∧ p + q = n + 1 ∧
      b ∈ polyGrading (ZMod 2) p ∧ c ∈ polyGrading (ZMod 2) q ∧ x = b ⊗ₜ[ZMod 2] c}
    have key : polyComul (ZMod 2) (X ^ (n + 1)) - (X ^ (n + 1)) ⊗ₜ 1 - 1 ⊗ₜ (X ^ (n + 1)) ∈ S := by
      rw [map_pow, aeval_X, add_pow, Finset.sum_range_succ, Finset.sum_range_succ']
      have hterm : ∀ m ∈ Finset.range n, ((X : (ZMod 2)[X]) ⊗ₜ[ZMod 2] 1) ^ (m + 1) *
          (1 ⊗ₜ X) ^ (n + 1 - (m + 1)) *
            ((n + 1).choose (m + 1) : (ZMod 2)[X] ⊗[ZMod 2] _) ∈ S := by
        intro m hm
        rw [Finset.mem_range] at hm
        rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
          Algebra.TensorProduct.tmul_mul_tmul, one_pow, one_pow, mul_one, one_mul,
          mul_comm, ← nsmul_eq_mul]
        exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span
          ⟨m + 1, n - m, X ^ (m + 1), X ^ (n + 1 - (m + 1)), by omega,
          by omega, by omega, X_pow_mem_polyGrading _ _, by
            rw [show n + 1 - (m + 1) = n - m by omega]; exact X_pow_mem_polyGrading _ _, rfl⟩)
      have hS := Submodule.sum_mem S hterm
      convert hS using 1
      simp [Algebra.TensorProduct.tmul_pow]
      try abel
    have e : (polyComul (ZMod 2)).toLinearMap (r • X ^ (n + 1)) - (r • X ^ (n + 1)) ⊗ₜ 1 -
        1 ⊗ₜ (r • X ^ (n + 1)) =
        r • (polyComul (ZMod 2) (X ^ (n + 1)) - (X ^ (n + 1)) ⊗ₜ 1 - 1 ⊗ₜ (X ^ (n + 1))) := by
      simp [smul_sub, smul_tmul', tmul_smul]
    rw [e]
    exact S.smul_mem r key

/-- The Koszul sign is needed: over `ℤ`, with `|α| = 1`, the unsigned ring-map diagonal
`α ↦ α ⊗ 1 + 1 ⊗ α` of `ℤ[α]` is NOT the diagonal of a Hopf algebra (it gives
`Δ(α²) ∋ 2 α ⊗ α`, while the signed product of `Δ α` with itself has no `α ⊗ α` term). -/
theorem GradedHopfAlgebra.not_polynomial_int_unsigned :
    ¬ ∃ H : GradedHopfAlgebra ℤ (polyGrading ℤ), H.comul = (polyComul ℤ).toLinearMap := by
  rintro ⟨H, hH⟩
  obtain ⟨m, hm, hmul⟩ := H.comul_mul
  have hX : (X : ℤ[X]) ∈ polyGrading ℤ 1 := by simpa using X_pow_mem_polyGrading ℤ 1
  have h1 : (1 : ℤ[X]) ∈ polyGrading ℤ 0 := by simpa using X_pow_mem_polyGrading ℤ 0
  have e := hmul X X
  rw [hH] at e
  simp only [AlgHom.toLinearMap_apply, map_mul, aeval_X, map_add, LinearMap.add_apply] at e
  rw [hm hX h1 hX h1, hm hX h1 h1 hX, hm h1 hX hX h1, hm h1 hX h1 hX] at e
  have := congr(Algebra.TensorProduct.productMap (aeval (1 : ℤ)) (aeval (1 : ℤ)) $e)
  norm_num at this

/-- Connectedness is needed: `ℤ[X]` with everything in degree `0` is not a Hopf algebra
(`𝒜 0 = ℤ[X] ≠ ℤ`). -/
theorem GradedHopfAlgebra.not_polynomial_degreeZero :
    IsEmpty (GradedHopfAlgebra ℤ (fun n => if n = 0 then (⊤ : Submodule ℤ ℤ[X]) else ⊥)) := by
  refine ⟨fun H => ?_⟩
  obtain ⟨r, hr, -⟩ := H.connected X (by simp)
  have := congr(coeff $hr 1)
  rw [Polynomial.coeff_smul, Polynomial.coeff_one, Polynomial.coeff_X_one] at this
  simp at this

end Hatcher

section Hopf

open CommCocommBialgCat

/-- For an abelian group `G`, `k[G]` is a Hopf algebra in
Hopkins–Lurie's sense: `f : C → k[G]` has convolution inverse `g ↦ g⁻¹` composed with `f`. -/
theorem CommCocommBialgCat.isHopf_monoidAlgebra (R : Type u) [CommRing R] (G : Type u)
    [CommGroup G] :
    IsHopf (⟨CommBialgCat.of R (MonoidAlgebra R G),
      inferInstanceAs (IsCocomm R (MonoidAlgebra R G))⟩ : CommCocommBialgCat.{u} R) := by
  intro C f
  let S := MonoidAlgebra.mapDomainBialgHom R (invMonoidHom : G →* G)
  have hS : toConv (LinearMap.id : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G) *
      toConv S.toLinearMap = 1 := by
    apply WithConv.ext
    apply MonoidAlgebra.lhom_ext'
    intro g
    have hSg : (MonoidAlgebra.mapDomainBialgHom R (invMonoidHom : G →* G)).toCoalgHom
        (MonoidAlgebra.single g 1) = MonoidAlgebra.single g⁻¹ 1 :=
      MonoidAlgebra.mapDomainBialgHom_single _ _ _
    refine LinearMap.ext_ring ?_
    simp [S, hSg, MonoidAlgebra.single_mul_single]
  refine ⟨S.toCoalgHom.comp f, ?_⟩
  have h := LinearMap.convMul_comp_coalgHom_distrib (toConv LinearMap.id) (toConv S.toLinearMap) f
  rw [hS] at h
  apply WithConv.ext
  refine h.symm.trans ?_
  ext c
  simp

/-- The non-instance of `ht-def-hopf-algebra-3`: `ℚ[ℕ]` for the multiplicative monoid `ℕ` is not
a Hopf algebra: the identity of `ℚ[ℕ]` has no convolution inverse, since `[0]` is not a unit. -/
theorem CommCocommBialgCat.not_isHopf_monoidAlgebra_nat :
    ¬ IsHopf (⟨CommBialgCat.of ℚ (MonoidAlgebra ℚ ℕ),
      inferInstanceAs (IsCocomm ℚ (MonoidAlgebra ℚ ℕ))⟩ : CommCocommBialgCat.{0} ℚ) := by
  intro h
  obtain ⟨g, hg⟩ := h ⟨CoalgCat.of ℚ (MonoidAlgebra ℚ ℕ),
    inferInstanceAs (IsCocomm ℚ (MonoidAlgebra ℚ ℕ))⟩ (CoalgHom.id ℚ (MonoidAlgebra ℚ ℕ))
  have e := congr((ofConv $hg) (MonoidAlgebra.single 0 1))
  simp at e
  have := congr(MonoidAlgebra.lift ℚ ℚ ℕ (Nat.castRingHom ℚ).toMonoidHom $e)
  simp at this

end Hopf
