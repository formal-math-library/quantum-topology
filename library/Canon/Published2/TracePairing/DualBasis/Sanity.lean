import Canon.Lemmas.Links2.TracePairing.TwoObjects
import Canon.Lemmas.TensorNetwork.DualBases
import Canon.Published2.TracePairing.DualBasis
import Canon.StateSum.SphericalTrace
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# Tests for dual bases for the trace pairing

* Pairings with the dual basis are coordinates, and the Kronecker delta on the basis; this
  determines the dual basis.
* The dual basis of a basis is the only basis that is dual to it.
* Every morphism is expanded in a basis with the pairings with the dual basis as coefficients; two
  bases are dual exactly when this holds for both.
* For a trace with `tr (f ≫ g) = tr (g ≫ f)` duality is symmetric.
* In an example in which isomorphic objects have different traces, the trace on the source counts.
* The trace pairings of a non-degenerate spherical category are perfect.
* For an object `X` with only the scalars as endomorphisms, such as a simple object, the identity
  divided by the dimension is dual to the identity.
* For vector spaces, a basis of `V` and its coordinates are dual bases of the maps between the
  ground field and `V`.
* A basis that is dual to another one is not dual to it when it is doubled.
-/

namespace Published2.TracePairing.DualBasisSanity

open CategoryTheory MonoidalCategory StateSum

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  (tr : ∀ X : C, (X ⟶ X) →ₗ[k] k) {X Y : C} {ι : Type*}

section Basis

variable [(tracePairing tr X Y).IsPerfPair]

/-- The pairing with a member of the dual basis is a coordinate. -/
theorem tr_comp_dualBasis [Finite ι] (b : Module.Basis ι k (X ⟶ Y)) (f : X ⟶ Y) (j : ι) :
    tr X (f ≫ dualBasis tr b j) = b.repr f j := by
  classical
  have h : (tracePairing tr X Y).flip (dualBasis tr b j) = b.dualBasis j := by
    rw [dualBasis, Module.Basis.map_apply]
    convert (tracePairing tr X Y).flip.apply_symm_toPerfPair_self (b.dualBasis j) using 3
  exact (LinearMap.congr_fun h f).trans (by rw [Module.Basis.dualBasis_apply])

/-- The members of a basis and of its dual basis pair to one for equal indices and to zero
otherwise. -/
theorem tr_comp_dualBasis_self [Finite ι] [DecidableEq ι] (b : Module.Basis ι k (X ⟶ Y)) (i j : ι) :
    tr X (b i ≫ dualBasis tr b j) = if i = j then 1 else 0 := by
  rw [tr_comp_dualBasis, Module.Basis.repr_self, Finsupp.single_apply]

/-- A basis and its dual basis are dual. -/
theorem isDualFamily_dualBasis [Finite ι] [DecidableEq ι] (b : Module.Basis ι k (X ⟶ Y)) :
    IsDualFamily tr b (dualBasis tr b) :=
  tr_comp_dualBasis_self tr b

/-- The dual basis is the only family with the Kronecker delta. -/
theorem eq_dualBasis [Finite ι] [DecidableEq ι] (b : Module.Basis ι k (X ⟶ Y)) (e' : ι → (Y ⟶ X))
    (h : ∀ i j, tr X (b i ≫ e' j) = if i = j then 1 else 0) : e' = dualBasis tr b := by
  funext j
  refine (tracePairing tr X Y).flip.toPerfPair.injective (b.ext fun i => ?_)
  exact (h i j).trans (tr_comp_dualBasis_self tr b i j).symm

/-- The dual basis is the only basis that is dual to a basis. -/
theorem isDualFamily_iff [Finite ι] [DecidableEq ι] (b : Module.Basis ι k (X ⟶ Y))
    (b' : Module.Basis ι k (Y ⟶ X)) : IsDualFamily tr b b' ↔ b' = dualBasis tr b :=
  ⟨fun h => Module.Basis.eq_of_apply_eq (congrFun (eq_dualBasis tr b b' h)),
    fun h => h ▸ isDualFamily_dualBasis tr b⟩

/-- The dual basis of the identity, for an object whose endomorphisms are the scalars. -/
theorem dualBasis_id [(tracePairing tr X X).IsPerfPair] (b : Module.Basis Unit k (X ⟶ X))
    (hb : b () = 𝟙 X) : dualBasis tr b () = (tr X (𝟙 X))⁻¹ • 𝟙 X := by
  have h0 : tr X (𝟙 X) ≠ 0 := fun h0 => by
    have h1 := tr_comp_dualBasis_self tr b () ()
    have h2 := b.sum_repr (dualBasis tr b ())
    rw [hb, Category.id_comp, ← h2] at h1
    simp [hb, h0] at h1
  refine (congrFun (eq_dualBasis tr b (fun _ => (tr X (𝟙 X))⁻¹ • 𝟙 X) fun _ _ => ?_) ()).symm
  rw [hb, Category.id_comp, map_smul, smul_eq_mul, inv_mul_cancel₀ h0, if_pos rfl]

end Basis

/-- Value. For a morphism from an object with trace one to an isomorphic object with trace two, the
trace is taken on the first: the dual basis of the isomorphism `1` is its inverse `1`, not the
half. -/
theorem dualBasis_twoObjects (b : Module.Basis Unit ℚ (TwoObjects.one ⟶ TwoObjects.two))
    (hb : b () = (1 : ℚ)) : dualBasis TwoObjects.tr b () = (1 : ℚ) := by
  refine (congrFun (eq_dualBasis TwoObjects.tr b (fun _ => (1 : ℚ)) fun _ _ => ?_) ()).symm
  rw [hb, if_pos rfl]
  exact mul_one (1 : ℚ)

/-- In this example the isomorphism `1` and its inverse `1` are dual bases. -/
theorem isDualFamily_twoObjects (b : Module.Basis Unit ℚ (TwoObjects.one ⟶ TwoObjects.two))
    (b' : Module.Basis Unit ℚ (TwoObjects.two ⟶ TwoObjects.one)) (hb : b () = (1 : ℚ))
    (hb' : b' () = (1 : ℚ)) : IsDualFamily TwoObjects.tr b b' := fun _ _ => by
  rw [hb, hb', if_pos rfl]
  exact mul_one (1 : ℚ)

/-- A morphism is expanded in a basis with the pairings with a dual basis as coefficients. -/
theorem sum_tr_smul [Fintype ι] [DecidableEq ι] {b : Module.Basis ι k (X ⟶ Y)}
    {b' : Module.Basis ι k (Y ⟶ X)} (h : IsDualFamily tr b b') (f : X ⟶ Y) :
    ∑ i, tr X (f ≫ b' i) • b i = f := by
  have key : ∀ i, tr X (f ≫ b' i) = b.repr f i := fun i => by
    conv_lhs => rw [← b.sum_repr f]
    simp only [Preadditive.sum_comp, map_sum, Linear.smul_comp, map_smul, h _ i, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [key]
  exact b.sum_repr f

/-- Duality is symmetric for a trace with `tr (f ≫ g) = tr (g ≫ f)`. -/
theorem isDualFamily_symm [DecidableEq ι]
    (htr : ∀ (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f)) {b : Module.Basis ι k (X ⟶ Y)}
    {b' : Module.Basis ι k (Y ⟶ X)} (h : IsDualFamily tr b b') :
    IsDualFamily tr b' b := fun i j => by
  rw [← htr, h j i]
  exact if_congr eq_comm rfl rfl

/-- Two bases are dual exactly when they are a dual pair of families for the trace pairing. -/
theorem isDualPair_iff [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k (X ⟶ Y))
    (b' : Module.Basis ι k (Y ⟶ X)) :
    TensorNetwork.IsDualPair (tracePairing tr X Y) b b' ↔ IsDualFamily tr b b' := by
  constructor
  · intro h i j
    have h1 : tracePairing tr X Y (b i) (b' j) = if i = j then 1 else 0 := by
      simpa [Finsupp.single_apply] using congrArg (fun f => b.repr f j) (h.1 (b i))
    exact h1
  · refine fun h => ⟨sum_tr_smul tr h, fun g => ?_⟩
    have key : ∀ i, tracePairing tr X Y (b i) g = b'.repr g i := fun i => by
      have h1 : ∀ j, tracePairing tr X Y (b i) (b' j) = if i = j then 1 else 0 := h i
      conv_lhs => rw [← b'.sum_repr g]
      simp only [map_sum, map_smul, h1, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
    simp only [key]
    exact b'.sum_repr g

/-- A basis that is dual to another one is not dual to it when it is doubled. -/
theorem not_isDualFamily_two_smul [DecidableEq ι] [Nonempty ι] [NeZero (2 : k)]
    {b : Module.Basis ι k (X ⟶ Y)} {b' : Module.Basis ι k (Y ⟶ X)} (h : IsDualFamily tr b b') :
    ¬ IsDualFamily tr b (b'.unitsSMul fun _ => Units.mk0 2 two_ne_zero) := fun h' => by
  have i := Classical.arbitrary ι
  have h1 := h' i i
  rw [Module.Basis.unitsSMul_apply, Units.smul_def, Linear.comp_smul, map_smul, h i i] at h1
  simp only [Units.val_mk0, if_true, smul_eq_mul, mul_one] at h1
  exact one_ne_zero (α := k) (by linear_combination h1)

/-- A basis of a vector space `V`, as maps from the ground field, and its coordinates are dual bases
for the trace of linear maps. -/
theorem isDualFamily_coord {V : Type w} [AddCommGroup V] [Module k V] [Finite ι] [DecidableEq ι]
    (b : Module.Basis ι k V) :
    IsDualFamily (X := ModuleCat.of k k) (Y := ModuleCat.of k V)
      (fun Z : ModuleCat k => (LinearMap.trace k Z).comp
        (ModuleCat.homLinearEquiv (S := k) (M := Z) (N := Z)).toLinearMap)
      (b.map ((LinearMap.ringLmapEquivSelf k k V).symm ≪≫ₗ
        (ModuleCat.homLinearEquiv (S := k) (M := .of k k) (N := .of k V)).symm))
      (b.dualBasis.map (ModuleCat.homLinearEquiv (S := k) (M := .of k V) (N := .of k k)).symm) := by
  intro i j
  have htr : ∀ g : k →ₗ[k] k, LinearMap.trace k k g = g 1 := fun g => by
    rw [LinearMap.trace_eq_matrix_trace k (Module.Basis.singleton Unit k)]
    simp [Matrix.trace, LinearMap.toMatrix_apply]
  refine (htr _).trans ((congrArg (b.dualBasis j) (one_smul k (b i))).trans ?_)
  rw [Module.Basis.dualBasis_apply, Module.Basis.repr_self, Finsupp.single_apply]

section Spherical

variable [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C]

/-- The trace pairings of a non-degenerate spherical category are perfect. -/
theorem isPerfPair_tracePairing (hC : IsNonDegenerate C) (X Y : C) :
    (tracePairing (sphericalTrace k) X Y).IsPerfPair := by
  have := IsAdditiveSpherical.finite_hom (k := k) X Y
  have h0 : ∀ {Z : C} (f : Z ⟶ Z), sphericalTrace k Z f = 0 → PivotalCategoryB.leftTrace f = 0 :=
    fun _ hf => (LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ C)))
      (IsAdditiveSpherical.algebraMap_bijective (k := k) (C := C))).symm.map_eq_zero_iff.1 hf
  refine LinearMap.IsPerfPair.of_injective ?_ ?_
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun f hf => (hC X Y).1 f fun g => h0 _ (LinearMap.congr_fun hf g)
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun g hg => (hC X Y).2 g fun f => h0 _ (LinearMap.congr_fun hg f)

end Spherical

end Published2.TracePairing.DualBasisSanity
