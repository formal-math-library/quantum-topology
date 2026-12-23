import Canon.RepresentationTheory.GroupAlgebra.Induction
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.InvariantBasisNumber

noncomputable section

open scoped TensorProduct

namespace InductionSanity

/-- Extending the scalars of the free module `ℤ²` from `ℤ` to `ℚ` gives a `ℚ`-space of dimension 2
(an `R`-basis of `U` becomes an `R'`-basis of `R' ⊗_R U`).
Catalogue: rt-def-extension-scalars. -/
theorem finrank_extendScalars_int_prod :
    Module.finrank ℚ (BaseChangeModule ℤ ℤ ℚ (ℤ × ℤ)) = 2 := by
  show Module.finrank ℚ (ℚ ⊗[ℤ] (ℤ × ℤ)) = 2
  rw [Module.finrank_baseChange, Module.finrank_prod, Module.finrank_self]

/-- Extending the scalars of the zero module gives the zero module.
Catalogue: rt-def-extension-scalars. -/
theorem subsingleton_extendScalars_punit :
    Subsingleton (BaseChangeModule ℤ ℤ ℚ PUnit.{1}) := by
  show Subsingleton (ℚ ⊗[ℤ] PUnit.{1})
  infer_instance

/-- `R' ⊗_R A` acts on `R' ⊗_R U` in the evident way: `(r ⊗ a) • (s ⊗ u) = r s ⊗ a • u`; in
particular `1 ⊗ a` acts on `1 ⊗ u` as `a` acts on `u`, with the same matrix in a basis `1 ⊗ bᵢ`.
Catalogue: rt-def-extension-scalars. -/
theorem extendScalars_smul_tmul {R A R' U : Type*} [CommRing R] [Ring A] [Algebra R A]
    [CommRing R'] [Algebra R R'] [AddCommGroup U] [Module R U] [Module A U] [IsScalarTower R A U]
    (r s : R') (a : A) (u : U) :
    (r ⊗ₜ[R] a) • (show BaseChangeModule R A R' U from s ⊗ₜ[R] u) =
      (show BaseChangeModule R A R' U from (r * s) ⊗ₜ[R] (a • u)) := by
  show AlgHom.liftEquiv R R' A (Module.End R' (R' ⊗[R] U))
      ((Module.End.baseChangeHom R R' U).comp (Algebra.lsmul R R U)) (r ⊗ₜ[R] a) (s ⊗ₜ[R] u) =
    (r * s) ⊗ₜ[R] (a • u)
  rw [AlgHom.liftEquiv_tmul, LinearMap.smul_apply, AlgHom.comp_apply,
    show Module.End.baseChangeHom R R' U (Algebra.lsmul R R U a) =
      (Algebra.lsmul R R U a).baseChange R' from rfl,
    LinearMap.baseChange_tmul, Algebra.lsmul_apply, TensorProduct.smul_tmul', smul_eq_mul]

/-- The `B`-linear map `B ⊗_ℤ A → B`, `b ⊗ a ↦ b f(a)`, used to detect nonzero elements of
`B ⊗_A A`. -/
def actMap {A B : Type*} [Ring A] [Ring B] (f : A →+* B) : B ⊗[ℤ] A →ₗ[B] B where
  toFun := TensorProduct.lift ((LinearMap.mul ℤ B).compl₂ f.toIntAlgHom.toLinearMap)
  map_add' := map_add _
  map_smul' c x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b a => simp [TensorProduct.smul_tmul', mul_assoc]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy, RingHom.id_apply]

/-- Along the projection `ℚ × ℚ → ℚ`, `(x, y) ↦ x`, the element `1 ⊗ (0, 1)` of
`ℚ ⊗_{ℚ×ℚ} (ℚ × ℚ) ≅ ℚ` is zero: it equals `-(f(0, 1) ⊗ (1, 1) - 1 ⊗ (0, 1) • (1, 1))`. It is not
zero in `ℚ ⊗_ℤ ℚ²`.
Catalogue: rt-con-induction-restriction-along-general-ring-homomorphism. -/
theorem inducedModule_fst_tmul_eq_zero :
    (Submodule.Quotient.mk ((1 : ℚ) ⊗ₜ[ℤ] ((0, 1) : ℚ × ℚ)) :
      (RingHom.fst ℚ ℚ).InducedModule (ℚ × ℚ)) = 0 := by
  have hmem : (RingHom.fst ℚ ℚ) ((0, 1) : ℚ × ℚ) ⊗ₜ[ℤ] ((1, 1) : ℚ × ℚ) -
      (1 : ℚ) ⊗ₜ[ℤ] (((0, 1) : ℚ × ℚ) • ((1, 1) : ℚ × ℚ)) = -((1 : ℚ) ⊗ₜ[ℤ] ((0, 1) : ℚ × ℚ)) := by
    simp
  rw [Submodule.Quotient.mk_eq_zero, ← Submodule.neg_mem_iff, ← hmem]
  exact Submodule.subset_span ⟨((0, 1), (1, 1)), rfl⟩

/-- For any ring homomorphism `f : A → B` with `B ≠ 0`, the element `1 ⊗ 1` of `B ⊗_A A` is not
zero: the balancing relations do not collapse the induced module (`B ⊗_A A ≅ B`).
Catalogue: rt-con-induction-restriction-along-general-ring-homomorphism. -/
theorem inducedModule_tmul_one_ne_zero {A B : Type*} [Ring A] [Ring B] [Nontrivial B]
    (f : A →+* B) :
    (Submodule.Quotient.mk ((1 : B) ⊗ₜ[ℤ] (1 : A)) : f.InducedModule A) ≠ 0 := by
  intro h
  rw [Submodule.Quotient.mk_eq_zero] at h
  have key : (1 : B) ⊗ₜ[ℤ] (1 : A) ∈ LinearMap.ker (actMap f) := by
    refine (Submodule.span_le.2 ?_) h
    rintro _ ⟨⟨a, v⟩, rfl⟩
    simp [actMap, smul_eq_mul]
  simp [actMap] at key

/-- Inducing the zero module along any ring homomorphism `f : A → B` gives the zero module
(`B ⊗_A 0 = 0`): the carrier is built from `V`.
Catalogue: rt-con-induction-restriction-along-general-ring-homomorphism. -/
theorem inducedModule_subsingleton {A B : Type*} [Ring A] [Ring B] (f : A →+* B)
    (V : Type*) [AddCommGroup V] [Module A V] [Subsingleton V] :
    Subsingleton (f.InducedModule V) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  congr 1
  have h : ∀ z : B ⊗[ℤ] V, z = 0 := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul b v => rw [Subsingleton.elim v 0, TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  exact (h x).trans (h y).symm

/-- Restriction of class functions evaluates a class function of `G` at the `G`-class of an element
of `H`.
Catalogue: rt-con-induction-restriction-linear-maps-class-functions. -/
theorem resClassFun_mk {G : Type*} [Group G] (H : Subgroup G) (φ : ConjClasses G → ℚ) (h : H) :
    ConjClasses.resClassFun ℚ H φ (ConjClasses.mk h) = φ (ConjClasses.mk (h : G)) :=
  rfl

/-- Inducing from `G` to `G` the restriction to `G` of a class function gives it back
(`↑G_G ∘ ↓G_G = id`), for every finite group `G`.
Catalogue: rt-con-induction-restriction-linear-maps-class-functions. -/
theorem indClassFun_top_resClassFun {G : Type*} [Group G] [Finite G] (φ : ConjClasses G → ℚ) :
    ConjClasses.indClassFun ℚ (⊤ : Subgroup G) (ConjClasses.resClassFun ℚ ⊤ φ) = φ := by
  funext c
  rw [ConjClasses.indClassFun, LinearMap.pi_apply, LinearMap.sum_apply,
    Finset.sum_eq_card_nsmul (b := φ c) fun q _ => ?_]
  · have hcard : ∀ inst : Fintype (G ⧸ (⊤ : Subgroup G)),
        (@Finset.univ _ inst).card = 1 := fun inst => by
      rw [Finset.card_univ, Fintype.card_eq_nat_card, ← Subgroup.index_eq_card, Subgroup.index_top]
    rw [hcard, one_smul]
  · rw [dif_pos (Subgroup.mem_top _)]
    show φ (ConjClasses.mk ((Quotient.out q)⁻¹ * Quotient.out c * Quotient.out q)) = φ c
    have h1 : ConjClasses.mk ((Quotient.out q)⁻¹ * Quotient.out c * Quotient.out q) =
        ConjClasses.mk (Quotient.out c) :=
      ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨Quotient.out q, by simp [mul_assoc]⟩)
    have h2 : ConjClasses.mk (Quotient.out c) = c := Quotient.out_eq c
    rw [h1, h2]

/-- Inducing the trivial class function from the trivial subgroup gives the regular character, whose
value at the identity is `|G|`.
Catalogue: rt-con-induction-restriction-linear-maps-class-functions. -/
theorem indClassFun_bot_one_mk_one {G : Type*} [Group G] [Finite G] :
    ConjClasses.indClassFun ℚ (⊥ : Subgroup G) 1 (ConjClasses.mk 1) = Nat.card G := by
  rw [ConjClasses.indClassFun, LinearMap.pi_apply, LinearMap.sum_apply,
    Finset.sum_eq_card_nsmul (b := (1 : ℚ)) fun q _ => ?_]
  · have hcard : ∀ inst : Fintype (G ⧸ (⊥ : Subgroup G)),
        (@Finset.univ _ inst).card = Nat.card G := fun inst => by
      rw [Finset.card_univ, Fintype.card_eq_nat_card, ← Subgroup.index_eq_card, Subgroup.index_bot]
    rw [hcard, nsmul_eq_mul, mul_one]
  · have h0 : ConjClasses.mk (Quotient.out (ConjClasses.mk (1 : G))) = ConjClasses.mk 1 :=
      Quotient.out_eq _
    have h1 : Quotient.out (ConjClasses.mk (1 : G)) = 1 :=
      isConj_one_left.1 (ConjClasses.mk_eq_mk_iff_isConj.1 h0)
    have hc : (Quotient.out q)⁻¹ * Quotient.out (ConjClasses.mk (1 : G)) * Quotient.out q ∈
        (⊥ : Subgroup G) := by
      rw [h1, mul_one, inv_mul_cancel]
      exact Subgroup.one_mem _
    rw [dif_pos hc]
    rfl

/-- The regular character (induced from the trivial subgroup) vanishes off the identity.
Catalogue: rt-con-induction-restriction-linear-maps-class-functions. -/
theorem indClassFun_bot_one_mk_of_ne_one {G : Type*} [Group G] [Finite G] {g : G} (hg : g ≠ 1) :
    ConjClasses.indClassFun ℚ (⊥ : Subgroup G) 1 (ConjClasses.mk g) = 0 := by
  rw [ConjClasses.indClassFun, LinearMap.pi_apply, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun q _ => ?_
  have hc : (Quotient.out q)⁻¹ * Quotient.out (ConjClasses.mk g) * Quotient.out q ∉
      (⊥ : Subgroup G) := by
    rw [Subgroup.mem_bot]
    intro h
    apply hg
    have h2 : Quotient.out (ConjClasses.mk g) = 1 := by
      have := congrArg (fun z => Quotient.out q * z * (Quotient.out q)⁻¹) h
      simpa [mul_assoc] using this
    have h0 : ConjClasses.mk (Quotient.out (ConjClasses.mk g)) = ConjClasses.mk g :=
      Quotient.out_eq _
    rw [h2, ConjClasses.mk_eq_mk_iff_isConj] at h0
    exact isConj_one_right.1 h0
  rw [dif_neg hc]
  rfl

end InductionSanity
