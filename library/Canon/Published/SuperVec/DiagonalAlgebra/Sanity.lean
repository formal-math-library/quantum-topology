/-
The canonical algebra in the square of the category of super vector spaces: first properties.
-/
import Canon.Lemmas.CategoryTheory.MatMonoidal.Embedding
import Canon.Lemmas.DeligneProduct.LinearProductMap
import Canon.Lemmas.Links.TensorCat.BosonSum
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.Published.DeligneProduct.Bifunctor
import Canon.Published.SuperVec.DiagonalAlgebra
import Canon.TensorCat.Condensable

/-!
# Properties of the canonical algebra in the square of the category of super vector spaces

Let `f` be the odd line of the category of super vector spaces over a field `k`.

* `isBosonSum_diagonalAlgebra`: the algebra is the direct sum of the unit object, included by its
  unit, and of `f ⊠ f`, and the product of the summand `f ⊠ f` with itself is an isomorphism onto
  the unit object.
* `diagonalAlgebra_mul_apply_ne_zero`: this product is a non-zero entry of the matrix of the
  multiplication.
* `isCondensable_diagonalAlgebra`: when `2 ≠ 0` in `k`, the algebra is condensable, that is, a
  connected étale algebra.
* `exists_iso_diagonalAlgebra`: over an algebraically closed field every algebra on a direct sum
  of the unit object and `f ⊠ f`, with an isomorphism `(f ⊠ f) ⊗ (f ⊠ f) ≅ 𝟙` as multiplication, is
  isomorphic to it.
-/

namespace Published.SuperVec

open CategoryTheory MonoidalCategory MonObj TensorCat TensorCat.VecG TensorProduct groupCohomology

universe u

variable (k : Type u) [Field k]

/-- The object `k_a ⊠ k_a` of the square of the category of super vector spaces. -/
noncomputable abbrev boxLine (a : ZMod 2) : DeligneProduct k (SuperVec k).1 (SuperVec k).1 :=
  (DeligneProduct.bifunctor k (SuperVec k).1 (SuperVec k).1).obj (line k a, line k a)

/-- The inclusion of the summand `k_a ⊠ k_a` of the canonical algebra. -/
noncomputable abbrev inclusion (a : ZMod 2) : boxLine k a ⟶ (diagonalAlgebra k).X :=
  Mat_.memberIncl (⟨ZMod 2, diagonalLine k⟩ : DeligneProduct k (SuperVec k).1 (SuperVec k).1) a

/-- The projection to the summand `k_a ⊠ k_a` of the canonical algebra. -/
noncomputable abbrev projection (a : ZMod 2) : (diagonalAlgebra k).X ⟶ boxLine k a :=
  Mat_.memberProj (⟨ZMod 2, diagonalLine k⟩ : DeligneProduct k (SuperVec k).1 (SuperVec k).1) a

/-- The isomorphism `(k_a ⊠ k_a) ⊗ (k_b ⊠ k_b) ≅ k_(a + b) ⊠ k_(a + b)`, from the isomorphism
`k_a ⊗ k_b ≅ k_(a + b)` in both factors. -/
noncomputable def boxLineMul (a b : ZMod 2) : boxLine k a ⊗ boxLine k b ≅ boxLine k (a + b) :=
  let e : line k a ⊗ line k b ≅ line k (a + b) :=
    VecG.singleTensorIso (ω := mulAbelianCocycles₃.toCocycle (sVecCocycle k)) (ofAdd_add a b).symm
  let e₂ : diagonalLine k a ⊗ diagonalLine k b ≅ diagonalLine k (a + b) := LinearProduct.isoMk e e
  Mat_.monoIso (M := boxLine k a ⊗ boxLine k b) (N := boxLine k (a + b))
    (fun _ => PUnit.unit) (fun _ => (PUnit.unit, PUnit.unit)) (fun _ => e₂.hom) (fun _ => e₂.inv)
    (fun _ => ⟨rfl, (Category.comp_id _).trans e₂.hom_inv_id⟩)
    (fun _ => ⟨rfl, (Category.comp_id _).trans e₂.inv_hom_id⟩)

/-- The isomorphism `(f ⊠ f) ⊗ (f ⊠ f) ≅ 𝟙`. -/
noncomputable def fermionPairIso :
    boxLine k 1 ⊗ boxLine k 1 ≅ 𝟙_ (DeligneProduct k (SuperVec k).1 (SuperVec k).1) :=
  boxLineMul k 1 1

/-- The canonical algebra is the direct sum of the unit object, which is included by the unit of the
algebra, and of `f ⊠ f`, and the product of two elements of the second summand is their image under
an isomorphism `(f ⊠ f) ⊗ (f ⊠ f) ≅ 𝟙`. -/
theorem isBosonSum_diagonalAlgebra :
    IsBosonSum (diagonalAlgebra k).X (inclusion k 1) (projection k 0) (projection k 1)
      (fermionPairIso k) where
  one_comp_p := Mat_.memberIncl_memberProj _ _
  r_comp_q := Mat_.memberIncl_memberProj _ _
  one_comp_q := Mat_.memberIncl_memberProj_of_ne _ (by decide : (0 : ZMod 2) ≠ 1)
  r_comp_p := Mat_.memberIncl_memberProj_of_ne _ (by decide : (1 : ZMod 2) ≠ 0)
  total := (Fin.sum_univ_two fun a : ZMod 2 => projection k a ≫ inclusion k a).symm.trans
    (Mat_.sum_memberProj_memberIncl _)
  mul := by
    refine (congrArg (· ≫ _) (Mat_.tensorHom_mono _ _ _ _)).trans
      ((Mat_.mono_comp_mono _ _ _ _).trans (Eq.trans ?_ (Mat_.mono_comp_mono _ _ _ _).symm))
    refine Mat_.mono_congr fun p => ⟨rfl, (Category.comp_id _).trans
      (Eq.trans ?_ (Category.comp_id _).symm)⟩
    exact (congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _)

/-- The product of the summand `f ⊠ f` of the canonical algebra with itself has a non-zero component
in the summand `𝟙 ⊠ 𝟙`. -/
theorem diagonalAlgebra_mul_apply_ne_zero :
    μ[(diagonalAlgebra ℚ).X] ((1 : ZMod 2), (1 : ZMod 2)) (0 : ZMod 2) ≠ 0 := by
  have h : μ[(diagonalAlgebra ℚ).X] ((1 : ZMod 2), (1 : ZMod 2)) (0 : ZMod 2) =
      lineMul ℚ 1 1 ⊗ₜ[ℚ] lineMul ℚ 1 1 :=
    Mat_.mono_apply_self (M := (diagonalAlgebra ℚ).X ⊗ (diagonalAlgebra ℚ).X)
      (N := (diagonalAlgebra ℚ).X) _ _ ((1 : ZMod 2), (1 : ZMod 2))
  let φ : (line ℚ 1 ⊗ line ℚ 1 ⟶ line ℚ (1 + 1)) →ₗ[ℚ] ℚ :=
    LinearMap.proj PUnit.unit ∘ₗ LinearMap.proj (PUnit.unit, PUnit.unit) ∘ₗ matLinear _ _
  intro h0
  have h1 : φ (lineMul ℚ 1 1) * φ (lineMul ℚ 1 1) = 0 :=
    (congrArg (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map φ φ) (h.symm.trans h0)).trans (map_zero _)
  exact one_ne_zero (mul_self_eq_zero.1 h1)

section Linear

attribute [local instance] matCompletionLinear

/-- The dimensions of the spaces of morphisms from the unit object to the lines `k_a`. -/
theorem finrank_unit_hom_line (a : ZMod 2) :
    Module.finrank k (𝟙_ (SuperVec k).1 ⟶ line k a) = if 0 = a then 1 else 0 :=
  finrank_single_hom_single (1 : Multiplicative (ZMod 2)) (Multiplicative.ofAdd a)

/-- The spaces of morphisms from the unit object to the lines `k_a` have finite dimension. -/
theorem finite_unit_hom_line (a : ZMod 2) : Module.Finite k (𝟙_ (SuperVec k).1 ⟶ line k a) :=
  Module.Finite.of_injective _ (matLinear_injective (k := k)
    (X := single k (mulAbelianCocycles₃.toCocycle (sVecCocycle k)) 1)
    (Y := single k _ (Multiplicative.ofAdd a)))

/-- The canonical algebra is connected. -/
theorem finrank_unit_hom_diagonalAlgebra :
    Module.finrank k (𝟙_ (DeligneProduct k (SuperVec k).1 (SuperVec k).1) ⟶
      (diagonalAlgebra k).X) = 1 := by
  have := finite_unit_hom_line k
  change Module.finrank k (∀ (_ : PUnit) (a : ZMod 2),
    (𝟙_ (SuperVec k).1 ⟶ line k a) ⊗[k] (𝟙_ (SuperVec k).1 ⟶ line k a)) = 1
  rw [Module.finrank_pi_fintype, Fintype.sum_unique, Module.finrank_pi_fintype]
  simp only [Module.finrank_tensorProduct, finrank_unit_hom_line]
  decide

/-- When `2` is invertible in the field, the canonical algebra is a connected étale algebra. -/
theorem isCondensable_diagonalAlgebra (h2 : (2 : k) ≠ 0) :
    IsCondensable k (diagonalAlgebra k).X := by
  have : MonoidalLinear k (DeligneProduct k (SuperVec k).1 (SuperVec k).1) :=
    Mat_.monoidalLinear_envelope k
  exact ⟨inferInstance, (isBosonSum_diagonalAlgebra k).isSeparableAlgebra h2,
    finrank_unit_hom_diagonalAlgebra k⟩

/-- The endomorphisms of the unit object of the square of the category of super vector spaces are
the scalars. -/
theorem finrank_unit_hom_unit :
    Module.finrank k (𝟙_ (DeligneProduct k (SuperVec k).1 (SuperVec k).1) ⟶ 𝟙_ _) = 1 := by
  have := finite_unit_hom_line k 0
  change Module.finrank k (∀ (_ _ : PUnit),
    (𝟙_ (SuperVec k).1 ⟶ line k 0) ⊗[k] (𝟙_ (SuperVec k).1 ⟶ line k 0)) = 1
  rw [Module.finrank_pi_fintype, Fintype.sum_unique, Module.finrank_pi_fintype, Fintype.sum_unique,
    Module.finrank_tensorProduct, finrank_unit_hom_line]
  decide

/-- Over an algebraically closed field the canonical algebra is the only algebra, up to isomorphism,
on a direct sum of the unit object and `f ⊠ f` whose multiplication on the second summand is an
isomorphism `(f ⊠ f) ⊗ (f ⊠ f) ≅ 𝟙`. -/
theorem exists_iso_diagonalAlgebra [IsAlgClosed k]
    {B : DeligneProduct k (SuperVec k).1 (SuperVec k).1} [MonObj B] {r : boxLine k 1 ⟶ B}
    {p : B ⟶ 𝟙_ _} {q : B ⟶ boxLine k 1} {ε : boxLine k 1 ⊗ boxLine k 1 ≅ 𝟙_ _}
    (h : IsBosonSum B r p q ε) : ∃ e : B ≅ (diagonalAlgebra k).X, IsMonHom e.hom := by
  have : MonoidalLinear k (DeligneProduct k (SuperVec k).1 (SuperVec k).1) :=
    Mat_.monoidalLinear_envelope k
  have h1 : 𝟙 (𝟙_ (DeligneProduct k (SuperVec k).1 (SuperVec k).1)) ≠ 0 := by
    intro h0
    have hs : Subsingleton (𝟙_ (DeligneProduct k (SuperVec k).1 (SuperVec k).1) ⟶ 𝟙_ _) :=
      ⟨fun f g => by
        rw [← Category.comp_id f, ← Category.comp_id g, h0, Limits.comp_zero, Limits.comp_zero]⟩
    have h1 := finrank_unit_hom_unit k
    rw [Module.finrank_zero_of_subsingleton] at h1
    exact zero_ne_one h1
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h1).1 (finrank_unit_hom_unit k)
    ((fermionPairIso k).inv ≫ ε.hom)
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_eq_mul_self c
  have hε : ε.hom = (d * d) • (fermionPairIso k).hom := by
    rw [← hd, ← Iso.hom_inv_id_assoc (fermionPairIso k) ε.hom, ← hc, Linear.comp_smul]
    rw [Category.comp_id]
  refine (isBosonSum_diagonalAlgebra k).exists_iso h (d := d) (fun h0 => h1 ?_) hε
  rw [← ε.inv_hom_id, hε, h0, mul_zero, zero_smul, Limits.comp_zero]

end Linear

end Published.SuperVec
