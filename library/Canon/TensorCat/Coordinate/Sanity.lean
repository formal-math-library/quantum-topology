import Canon.TensorCat.Coordinate
import Canon.Lemmas.TensorCat.Coordinate
import Canon.Lemmas.Bordism.CircleMorphisms
import Canon.Lemmas.Bordism.Colouring
import Mathlib.Algebra.Category.ModuleCat.Adjunctions

/-!
# Tests for `TensorCat.coordinate`

* values at the identity labeling of `X^{⊗k}` for `k = 0, 1, 2, 3`, on the images of the
  structure maps of the functor;
* the labeling of `X` by one copy of itself and the two labelings of `X ⊗ X` by two copies: the
  coordinates of `μ (a ⊗ b)` are `a ⊗ b` and `b ⊗ a`;
* the rule `(F d a)(d ∘ φ) = a(φ)`, and the fact that this rule and the value at the identity
  labeling determine the coordinates;
* the coordinates at two labelings that differ by the braiding of two adjacent factors differ by
  the transposition of these factors;
* the coordinate of a tensor product `μ (a ⊗ b)` at the labeling made of a labeling of each
  factor is the concatenation of the coordinates of `a` and of `b`;
* naturality in monoidal natural transformations;
* two examples: the identity functor of the category of modules, and the free module functor from
  sets with cartesian products, where a labeling is a bijection `S × (S × 1) ≃ M`;
* the order of the factors, on a pair of basis vectors of `ℚ²`;
* topological quantum field theories: a morphism of theories acts on coordinates by the tensor
  power of its component, every closed oriented one-manifold has a labeling by circles, and in
  the colouring theory the function `c ↦ f (c|₁) g (c|₂)` on the colourings of two circles has
  the coordinate `f ⊗ g`.
* at the identity labeling of a power, the case of the cited passage, the coordinate is the
  comparison isomorphism of the functor on the power, with no choice.
-/

namespace TensorCat.CoordinateSanity

open CategoryTheory MonoidalCategory
open scoped TensorProduct
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

section Separation

/-- The linear form on `(ℚ × ℚ)^{⊗2}` with `v ⊗ w ↦ v.1 * w.2`. -/
noncomputable def firstSecond : (⨂[ℚ]^2 (ℚ × ℚ)) →ₗ[ℚ] ℚ :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℚ (Fin 2) ℚ).compLinearMap
    ![LinearMap.fst ℚ ℚ ℚ, LinearMap.snd ℚ ℚ ℚ])

/-- The form `firstSecond` on a pure tensor. -/
theorem firstSecond_tprod (v w : ℚ × ℚ) :
    firstSecond (PiTensorProduct.tprod ℚ ![v, w]) = v.1 * w.2 := by
  simp [firstSecond, Fin.prod_univ_two]

/-- In `(ℚ²)^{⊗2}` the pure tensors `e₁ ⊗ e₂` and `e₂ ⊗ e₁` differ. -/
theorem tprod_pair_ne_swap :
    PiTensorProduct.tprod ℚ ![((1 : ℚ), (0 : ℚ)), (0, 1)] ≠
      PiTensorProduct.tprod ℚ ![((0 : ℚ), (1 : ℚ)), (1, 0)] := by
  intro h
  have := congrArg firstSecond h
  rw [firstSecond_tprod, firstSecond_tprod] at this
  norm_num at this

end Separation

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {R : Type w} [CommRing R]
  (F : C ⥤ ModuleCat.{w} R) [F.Monoidal] (X : C)

/-- No copies: at the identity labeling of the unit object, the unit `ε 1` of `F 𝟙` has the
empty tensor as its coordinate. -/
theorem coordinate_refl_zero :
    coordinate F (Iso.refl (BraidRep.tensorPow X 0)) ((ε F).hom 1) =
      PiTensorProduct.tprod R isEmptyElim := by
  refine (coordinate_refl F (X := X) (k := 0) _).trans ?_
  rw [tensorPowEquiv_zero_ε, one_smul]

/-- One copy: at the identity labeling of `X ⊗ 𝟙`, the coordinate of `μ (a ⊗ ε 1)` is the
one-factor tensor `a`. -/
theorem coordinate_refl_one (a : F.obj X) :
    coordinate F (Iso.refl (BraidRep.tensorPow X 1))
        ((μ F X (𝟙_ C)).hom (a ⊗ₜ[R] (ε F).hom 1)) =
      PiTensorProduct.tprod R ![a] := by
  refine (coordinate_refl F (X := X) (k := 1) _).trans ?_
  refine (tensorPowEquiv_succ_μ F X 0 a ((ε F).hom 1)).trans ?_
  rw [tensorPowEquiv_zero_ε, one_smul, consEquiv_tmul_tprod]
  congr 1

/-- Two copies: at the identity labeling of `X ⊗ (X ⊗ 𝟙)`, the coordinate of
`μ (a ⊗ μ (b ⊗ ε 1))` is `a ⊗ b`, with `a` at the index `0`. -/
theorem coordinate_refl_two (a b : F.obj X) :
    coordinate F (Iso.refl (BraidRep.tensorPow X 2)) ((μ F X (X ⊗ 𝟙_ C)).hom
        (a ⊗ₜ[R] (μ F X (𝟙_ C)).hom (b ⊗ₜ[R] (ε F).hom 1))) =
      PiTensorProduct.tprod R ![a, b] := by
  refine (coordinate_refl F (X := X) (k := 2) _).trans ?_
  refine (tensorPowEquiv_succ_succ_μ F X 0 a b ((ε F).hom 1)).trans ?_
  rw [tensorPowEquiv_zero_ε, one_smul, consEquiv_tmul_tprod, consEquiv_tmul_tprod]
  congr 1

/-- Three copies: at the identity labeling of `X ⊗ (X ⊗ (X ⊗ 𝟙))`, the coordinate of
`μ (a ⊗ μ (b ⊗ μ (c ⊗ ε 1)))` is `a ⊗ b ⊗ c`: the factors keep their order, `a` at the index
`0`, `b` at `1` and `c` at `2`. -/
theorem coordinate_refl_three (a b c : F.obj X) :
    coordinate F (Iso.refl (BraidRep.tensorPow X 3)) ((μ F X (X ⊗ (X ⊗ 𝟙_ C))).hom
        (a ⊗ₜ[R] (μ F X (X ⊗ 𝟙_ C)).hom (b ⊗ₜ[R] (μ F X (𝟙_ C)).hom (c ⊗ₜ[R] (ε F).hom 1)))) =
      PiTensorProduct.tprod R ![a, b, c] := by
  refine (coordinate_refl F (X := X) (k := 3) _).trans ?_
  refine (tensorPowEquiv_succ_μ F X 2 a _).trans ?_
  refine (congrArg (fun z => consEquiv R (F.obj X) 2 (a ⊗ₜ[R] z))
    (tensorPowEquiv_succ_succ_μ F X 0 b c ((ε F).hom 1))).trans ?_
  rw [tensorPowEquiv_zero_ε, one_smul, consEquiv_tmul_tprod, consEquiv_tmul_tprod,
    consEquiv_tmul_tprod]
  congr 1

/-- The element with a given pure tensor of two factors as its coordinate. -/
theorem coordinate_symm_two (a b : F.obj X) :
    (coordinate F (Iso.refl (BraidRep.tensorPow X 2))).symm (PiTensorProduct.tprod R ![a, b]) =
      (μ F X (X ⊗ 𝟙_ C)).hom (a ⊗ₜ[R] (μ F X (𝟙_ C)).hom (b ⊗ₜ[R] (ε F).hom 1)) :=
  (LinearEquiv.symm_apply_eq _).mpr (coordinate_refl_two F X a b).symm

/-- The object `X` labeled by one copy of itself, through the unit isomorphism `X ⊗ 𝟙 ≅ X`: the
coordinate of `a ∈ F X` is the one-factor tensor `a`. -/
theorem coordinate_rightUnitor (a : F.obj X) :
    coordinate F (X := X) (k := 1) (ρ_ X) a = PiTensorProduct.tprod R ![a] := by
  have h : (F.map (ρ_ X).inv).hom a = (μ F X (𝟙_ C)).hom (a ⊗ₜ[R] (ε F).hom 1) := by
    have := congrArg (fun f => f.hom a) (right_unitality_inv F X)
    exact this.symm
  change tensorPowEquiv F X 1 ((F.map (ρ_ X).inv).hom a) = _
  rw [h]
  exact (coordinate_refl F (X := X) (k := 1) _).symm.trans (coordinate_refl_one F X a)

/-- The object `X ⊗ X` labeled by two copies of `X`, through `X ⊗ (X ⊗ 𝟙) ≅ X ⊗ X`: the
coordinate of `μ (a ⊗ b)` is `a ⊗ b`. -/
theorem coordinate_tensor (a b : F.obj X) :
    coordinate F (X := X) (k := 2) (whiskerLeftIso X (ρ_ X)) ((μ F X X).hom (a ⊗ₜ[R] b)) =
      PiTensorProduct.tprod R ![a, b] := by
  change tensorPowEquiv F X 2 ((F.map (X ◁ (ρ_ X).inv)).hom ((μ F X X).hom (a ⊗ₜ[R] b))) = _
  rw [map_whiskerLeft_μ_apply]
  have h : (F.map (ρ_ X).inv).hom b = (μ F X (𝟙_ C)).hom (b ⊗ₜ[R] (ε F).hom 1) := by
    have := congrArg (fun f => f.hom b) (right_unitality_inv F X)
    exact this.symm
  rw [h]
  exact (coordinate_refl F (X := X) (k := 2) _).symm.trans (coordinate_refl_two F X a b)

/-- The functor moves the coordinate at a labeling `φ` to the coordinate at `d ∘ φ`:
`(F d a)(d ∘ φ) = a(φ)`. -/
theorem coordinate_functor {M N : C} {k : ℕ} (φ : BraidRep.tensorPow X k ≅ M) (d : M ≅ N)
    (a : F.obj M) : coordinate F (φ ≪≫ d) ((F.map d.hom).hom a) = coordinate F φ a :=
  coordinate_trans F φ d a

/-- An element is determined by its coordinate at one labeling. -/
theorem coordinate_injective {M : C} {k : ℕ} (φ : BraidRep.tensorPow X k ≅ M) (a b : F.obj M)
    (h : coordinate F φ a = coordinate F φ b) : a = b :=
  (coordinate F φ).injective h

/-- The coordinates are the only maps with the rule `(F d a)(d ∘ φ) = a(φ)` that have the
values of `coordinate_refl_two` at the identity labeling: two copies. -/
theorem coordinate_unique {k : ℕ}
    (c : ∀ {M : C}, (BraidRep.tensorPow X k ≅ M) → F.obj M → ⨂[R]^k (F.obj X))
    (hc : ∀ {M N : C} (φ : BraidRep.tensorPow X k ≅ M) (d : M ≅ N) (a : F.obj M),
      c (φ ≪≫ d) ((F.map d.hom).hom a) = c φ a)
    (h1 : ∀ a, c (Iso.refl (BraidRep.tensorPow X k)) a =
      coordinate F (Iso.refl (BraidRep.tensorPow X k)) a)
    {M : C} (φ : BraidRep.tensorPow X k ≅ M) (a : F.obj M) : c φ a = coordinate F φ a :=
  eq_coordinate_of_map F c hc (fun a => (h1 a).trans (coordinate_refl F a)) φ a

/-- Naturality: a monoidal natural transformation `τ : F ⟶ G` acts on coordinates by the tensor
power `(τ_X)^{⊗k}`. -/
theorem coordinate_natural {G : C ⥤ ModuleCat.{w} R} [G.Monoidal] (τ : F ⟶ G)
    [NatTrans.IsMonoidal τ] {M : C} {k : ℕ} (φ : BraidRep.tensorPow X k ≅ M) (a : F.obj M) :
    coordinate G φ ((τ.app M).hom a) =
      PiTensorProduct.map (fun _ => (τ.app X).hom) (coordinate F φ a) :=
  coordinate_naturality τ φ a

/-- Tensor powers add: the isomorphism `X^{⊗(l+k)} ≅ X^{⊗k} ⊗ X^{⊗l}` made of the unit and
associativity constraints. The first `k` factors of `X^{⊗(l+k)}` go to `X^{⊗k}` and the last `l`
factors to `X^{⊗l}`, in their order. -/
def powAdd (X : C) : (k l : ℕ) →
    (BraidRep.tensorPow X (l + k) ≅ BraidRep.tensorPow X k ⊗ BraidRep.tensorPow X l)
  | 0, l => (λ_ (BraidRep.tensorPow X l)).symm
  | k + 1, l => whiskerLeftIso X (powAdd X k l) ≪≫
      (α_ X (BraidRep.tensorPow X k) (BraidRep.tensorPow X l)).symm

/-- The isomorphism `powAdd` is the one used in the lemmas. -/
theorem powAdd_eq (X : C) (k l : ℕ) : powAdd X k l = tensorPowAdd X k l := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change whiskerLeftIso X (powAdd X k l) ≪≫ _ = whiskerLeftIso X (tensorPowAdd X k l) ≪≫ _
    rw [ih]

/-- Coordinates of a tensor product. For labelings `φ` of `M` by `k` copies and `ψ` of `N` by
`l` copies of `X`, the object `M ⊗ N` is labeled by `l + k` copies of `X`, the first `k` copies
labeling `M` and the last `l` copies labeling `N`; the coordinate of `μ (a ⊗ b)` is the product,
in the tensor algebra of `F X`, of the coordinates of `a` and of `b`. -/
theorem coordinate_tensorProduct {M N : C} {k l : ℕ} (φ : BraidRep.tensorPow X k ≅ M)
    (ψ : BraidRep.tensorPow X l ≅ N) (a : F.obj M) (b : F.obj N) :
    coordinate F (powAdd X k l ≪≫ (φ ⊗ᵢ ψ)) ((μ F M N).hom (a ⊗ₜ[R] b)) =
      TensorPower.cast R (F.obj X) (Nat.add_comm k l)
        (TensorPower.mulEquiv (coordinate F φ a ⊗ₜ[R] coordinate F ψ b)) := by
  rw [powAdd_eq]
  exact coordinate_tensorIso φ ψ a b

/-- Coordinates of a tensor product, on pure tensors: if the coordinates of `a` and of `b` are
`f₀ ⊗ ⋯ ⊗ f_{k-1}` and `g₀ ⊗ ⋯ ⊗ g_{l-1}`, then the coordinate of `μ (a ⊗ b)` is
`f₀ ⊗ ⋯ ⊗ f_{k-1} ⊗ g₀ ⊗ ⋯ ⊗ g_{l-1}`. -/
theorem coordinate_tensorProduct_tprod {M N : C} {k l : ℕ} (φ : BraidRep.tensorPow X k ≅ M)
    (ψ : BraidRep.tensorPow X l ≅ N) (a : F.obj M) (b : F.obj N) (f : Fin k → F.obj X)
    (g : Fin l → F.obj X) (hf : coordinate F φ a = PiTensorProduct.tprod R f)
    (hg : coordinate F ψ b = PiTensorProduct.tprod R g) :
    coordinate F (powAdd X k l ≪≫ (φ ⊗ᵢ ψ)) ((μ F M N).hom (a ⊗ₜ[R] b)) =
      PiTensorProduct.tprod R (fun i => Fin.append f g (Fin.cast (Nat.add_comm l k) i)) := by
  rw [powAdd_eq, coordinate_tensorIso, hf, hg, appendEquiv_tprod]

/-- One copy and one copy: `X ⊗ X` labeled by `1 + 1` copies of `X`, each factor by one copy
through `X ⊗ 𝟙 ≅ X`; the coordinate of `μ (a ⊗ b)` is `a ⊗ b`. -/
theorem coordinate_one_add_one (a b : F.obj X) :
    coordinate F (powAdd X 1 1 ≪≫ (ρ_ X ⊗ᵢ ρ_ X)) ((μ F X X).hom (a ⊗ₜ[R] b)) =
      PiTensorProduct.tprod R ![a, b] := by
  have h := coordinate_tensorProduct_tprod F X (k := 1) (l := 1) (ρ_ X) (ρ_ X) a b ![a] ![b]
    (coordinate_rightUnitor F X a) (coordinate_rightUnitor F X b)
  refine h.trans ?_
  congr 1
  funext i
  fin_cases i <;> rfl

end General

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {R : Type w} [CommRing R] (F : C ⥤ ModuleCat.{w} R) [F.Braided] (X : C)

/-- Two labelings that differ by the braiding of the factors `i`, `i + 1` of `X^{⊗(n+1)}`: the
coordinates differ by the transposition of the tensor factors `i`, `i + 1`. -/
theorem coordinate_braiding {M : C} (n : ℕ) (i : Fin n) (φ : BraidRep.tensorPow X (n + 1) ≅ M)
    (a : F.obj M) :
    coordinate F (BraidRep.gen X n i ≪≫ φ) a =
      PiTensorProduct.reindex R (fun _ : Fin (n + 1) => F.obj X) (Equiv.swap i.castSucc i.succ)
        (coordinate F φ a) :=
  coordinate_gen F n i φ a

/-- The other labeling of `X ⊗ X` by two copies of `X`, which exchanges the two factors: the
coordinate of `μ (a ⊗ b)` is `b ⊗ a`. -/
theorem coordinate_tensor_braiding (a b : F.obj X) :
    coordinate F (X := X) (k := 2) (whiskerLeftIso X (ρ_ X) ≪≫ β_ X X)
        ((μ F X X).hom (a ⊗ₜ[R] b)) =
      PiTensorProduct.tprod R ![b, a] := by
  refine (coordinate_trans_apply F (X := X) (k := 2) (whiskerLeftIso X (ρ_ X)) (β_ X X)
    _).trans ?_
  have h : (F.map (β_ X X).inv).hom ((μ F X X).hom (a ⊗ₜ[R] b)) = (μ F X X).hom (b ⊗ₜ[R] a) := by
    have h1 := congrArg (fun f => f.hom (b ⊗ₜ[R] a)) (Functor.LaxBraided.braided (F := F) X X)
    have h2 : (F.map (β_ X X).hom).hom ((μ F X X).hom (b ⊗ₜ[R] a)) =
        (μ F X X).hom (a ⊗ₜ[R] b) := h1
    rw [← h2]
    have h3 : F.map (β_ X X).hom ≫ F.map (β_ X X).inv = 𝟙 _ := by
      rw [← F.map_comp, Iso.hom_inv_id, F.map_id]
    exact congrArg (fun f => f.hom ((μ F X X).hom (b ⊗ₜ[R] a))) h3
  rw [h]
  exact coordinate_tensor F X b a

end Braided

section Identity

variable {R : Type u} [CommRing R] (A : ModuleCat.{u} R)

/-- The identity functor of the category of modules, at the identity labeling of
`A ⊗ (A ⊗ R)`: the coordinate of `a ⊗ (b ⊗ 1)` is `a ⊗ b`. -/
theorem coordinate_id_two (a b : A) :
    coordinate (𝟭 (ModuleCat.{u} R)) (Iso.refl (BraidRep.tensorPow A 2))
        (a ⊗ₜ[R] (b ⊗ₜ[R] (1 : R))) =
      PiTensorProduct.tprod R ![a, b] :=
  coordinate_refl_two (𝟭 (ModuleCat.{u} R)) A a b

/-- The identity functor of the category of modules, at the identity labeling of
`A ⊗ (A ⊗ (A ⊗ R))`: the coordinate of `a ⊗ (b ⊗ (c ⊗ 1))` is `a ⊗ b ⊗ c`. -/
theorem coordinate_id_three (a b c : A) :
    coordinate (𝟭 (ModuleCat.{u} R)) (Iso.refl (BraidRep.tensorPow A 3))
        (a ⊗ₜ[R] (b ⊗ₜ[R] (c ⊗ₜ[R] (1 : R)))) =
      PiTensorProduct.tprod R ![a, b, c] :=
  coordinate_refl_three (𝟭 (ModuleCat.{u} R)) A a b c

/-- The identity functor: `A ⊗ A` labeled by two copies of `A`; the coordinate of `a ⊗ b` is
`a ⊗ b`. -/
theorem coordinate_id_tensor (a b : A) :
    coordinate (𝟭 (ModuleCat.{u} R)) (X := A) (k := 2) (whiskerLeftIso A (ρ_ A)) (a ⊗ₜ[R] b) =
      PiTensorProduct.tprod R ![a, b] :=
  coordinate_tensor (𝟭 (ModuleCat.{u} R)) A a b

/-- The identity functor: `A ⊗ A` with the labeling that exchanges the two factors; the
coordinate of `a ⊗ b` is `b ⊗ a`. -/
theorem coordinate_id_tensor_braiding (a b : A) :
    coordinate (𝟭 (ModuleCat.{u} R)) (X := A) (k := 2) (whiskerLeftIso A (ρ_ A) ≪≫ β_ A A)
        (a ⊗ₜ[R] b) =
      PiTensorProduct.tprod R ![b, a] :=
  coordinate_tensor_braiding (𝟭 (ModuleCat.{u} R)) A a b

/-- The identity functor on `ℚ²`: the coordinate of `e₁ ⊗ (e₂ ⊗ 1)` is `e₁ ⊗ e₂`. -/
theorem coordinate_id_rat :
    coordinate (𝟭 (ModuleCat.{0} ℚ)) (Iso.refl (BraidRep.tensorPow (ModuleCat.of ℚ (ℚ × ℚ)) 2))
        (((1 : ℚ), (0 : ℚ)) ⊗ₜ[ℚ] (((0 : ℚ), (1 : ℚ)) ⊗ₜ[ℚ] (1 : ℚ))) =
      PiTensorProduct.tprod ℚ ![((1 : ℚ), (0 : ℚ)), (0, 1)] :=
  coordinate_id_two (ModuleCat.of ℚ (ℚ × ℚ)) _ _

/-- The identity functor on `ℚ²`: the coordinate of `e₁ ⊗ (e₂ ⊗ 1)` is not `e₂ ⊗ e₁`, so the
factor of index `0` is the leftmost one. -/
theorem coordinate_id_rat_ne :
    coordinate (𝟭 (ModuleCat.{0} ℚ)) (Iso.refl (BraidRep.tensorPow (ModuleCat.of ℚ (ℚ × ℚ)) 2))
        (((1 : ℚ), (0 : ℚ)) ⊗ₜ[ℚ] (((0 : ℚ), (1 : ℚ)) ⊗ₜ[ℚ] (1 : ℚ))) ≠
      PiTensorProduct.tprod ℚ ![((0 : ℚ), (1 : ℚ)), (1, 0)] := by
  rw [coordinate_id_rat]
  exact tprod_pair_ne_swap

/-- The coordinate depends on the labeling: on `ℚ² ⊗ ℚ²`, the element `e₁ ⊗ e₂` has different
coordinates at the two labelings by two copies of `ℚ²`. -/
theorem coordinate_id_rat_labelings_ne :
    coordinate (𝟭 (ModuleCat.{0} ℚ)) (X := ModuleCat.of ℚ (ℚ × ℚ)) (k := 2)
        (whiskerLeftIso (ModuleCat.of ℚ (ℚ × ℚ)) (ρ_ (ModuleCat.of ℚ (ℚ × ℚ))))
        (((1 : ℚ), (0 : ℚ)) ⊗ₜ[ℚ] ((0 : ℚ), (1 : ℚ))) ≠
      coordinate (𝟭 (ModuleCat.{0} ℚ)) (X := ModuleCat.of ℚ (ℚ × ℚ)) (k := 2)
        (whiskerLeftIso (ModuleCat.of ℚ (ℚ × ℚ)) (ρ_ (ModuleCat.of ℚ (ℚ × ℚ))) ≪≫
          β_ (ModuleCat.of ℚ (ℚ × ℚ)) (ModuleCat.of ℚ (ℚ × ℚ)))
        (((1 : ℚ), (0 : ℚ)) ⊗ₜ[ℚ] ((0 : ℚ), (1 : ℚ))) := by
  rw [coordinate_id_tensor (ModuleCat.of ℚ (ℚ × ℚ)),
    coordinate_id_tensor_braiding (ModuleCat.of ℚ (ℚ × ℚ))]
  exact tprod_pair_ne_swap

end Identity

section Free

variable (R : Type u) [CommRing R] (S : Type u)

/-- The free module functor from sets (with cartesian products) to modules, at the identity
labeling of `S × (S × 1)`: the coordinate of the basis vector of `(x, (y, ⋆))` is the tensor
product of the basis vectors of `x` and of `y`. -/
theorem coordinate_free_two (x y : S) :
    coordinate (ModuleCat.free R) (Iso.refl (BraidRep.tensorPow S 2))
        (ModuleCat.freeMk (x, (y, PUnit.unit))) =
      PiTensorProduct.tprod R ![ModuleCat.freeMk x, ModuleCat.freeMk y] := by
  have h := coordinate_refl_two (ModuleCat.free R) S (ModuleCat.freeMk x) (ModuleCat.freeMk y)
  have h1 : (μ (ModuleCat.free R) S (𝟙_ (Type u))).hom
      (ModuleCat.freeMk y ⊗ₜ[R] (ε (ModuleCat.free R)).hom 1) =
      ModuleCat.freeMk (y, PUnit.unit) := by
    rw [show (ε (ModuleCat.free R)).hom 1 = ModuleCat.freeMk PUnit.unit from
      ModuleCat.free_ε_one R]
    exact ModuleCat.free_μ_freeMk_tmul_freeMk R y PUnit.unit
  have h2 : (μ (ModuleCat.free R) S (S ⊗ 𝟙_ (Type u))).hom
      (ModuleCat.freeMk x ⊗ₜ[R] ModuleCat.freeMk (y, PUnit.unit)) =
      ModuleCat.freeMk (x, (y, PUnit.unit)) :=
    ModuleCat.free_μ_freeMk_tmul_freeMk R x (y, PUnit.unit)
  rw [h1, h2] at h
  exact h

/-- The free module functor: a set `M` labeled by a bijection `e : S × (S × 1) ≃ M`. The
coordinate of the basis vector of `m` is the tensor product of the basis vectors of the two
components of `e⁻¹ m`. -/
theorem coordinate_free_equiv {M : Type u} (e : S × S × PUnit.{u + 1} ≃ M) (m : M) :
    coordinate (ModuleCat.free R) (X := S) (k := 2) e.toIso (ModuleCat.freeMk m) =
      PiTensorProduct.tprod R
        ![ModuleCat.freeMk (e.symm m).1, ModuleCat.freeMk (e.symm m).2.1] := by
  have h : ((ModuleCat.free R).map (Equiv.toIso e).inv).hom (ModuleCat.freeMk m) =
      ModuleCat.freeMk (e.symm m) := ModuleCat.free_map_apply (R := R) _ m
  refine (coordinate_apply (ModuleCat.free R) (X := S) (k := 2) e.toIso _).trans ?_
  refine (congrArg (tensorPowEquiv (ModuleCat.free R) S 2) h).trans ?_
  exact (coordinate_refl (ModuleCat.free R) (X := S) (k := 2) _).symm.trans
    (coordinate_free_two R S (e.symm m).1 (e.symm m).2.1)

end Free

section FieldTheory

open BordismB

/-- Field theories: a morphism `η : Z ⟶ Z'` of topological quantum field theories acts on the
coordinates at every labeling `φ` of `M` by `n` copies of `X` as the tensor power of its
component at `X`. -/
theorem coordinate_tqft_hom {m : ℕ} {k : Type u} [CommRing k]
    {Z Z' : TQFT m (ModuleCat.{u} k)} (η : Z ⟶ Z') {X M : ClosedOrientedManifold m} {n : ℕ}
    (φ : BraidRep.tensorPow X n ≅ M) (a : Z.obj M) :
    coordinate Z'.toFunctor φ ((η.hom.hom.app M).hom a) =
      PiTensorProduct.map (fun _ => (η.hom.hom.app X).hom) (coordinate Z.toFunctor φ a) := by
  let τ : Z.toFunctor ⟶ Z'.toFunctor := η.hom.hom
  have _ : NatTrans.IsMonoidal τ := η.hom.isMonoidal
  exact coordinate_naturality τ φ a

/-- Every closed oriented one-manifold `M` has a labeling `φ` by some number `n` of circles, and
the coordinates at `φ` identify the value `Z(M)` of every two-dimensional theory `Z` with the
`n`-th tensor power of `Z(S¹)`. -/
theorem exists_labeling_coordinate_bijective (M : ClosedOrientedManifold 1) :
    ∃ (n : ℕ) (φ : BraidRep.tensorPow circle n ≅ M), ∀ (k : Type u) [CommRing k]
      (Z : TQFT 1 (ModuleCat.{u} k)), Function.Bijective (coordinate Z.toFunctor φ) := by
  obtain ⟨n, φ, -⟩ := exists_isGeometric_labeling M
  exact ⟨n, φ, fun k _ Z => (coordinate Z.toFunctor φ).bijective⟩

/-- The colouring theory on two circles.  The value of the colouring theory with colours `κ` on a
one-manifold is the module of functions on its colourings; the function on the colourings of
two circles that is `f` of the colouring of the first circle times `g` of the colouring of the
second has the coordinate `f ⊗ g` at the identity labeling. -/
theorem coordinate_colouring_two (k : Type u) [CommRing k] (κ : Type) [Finite κ]
    (f g : LocallyConstant circle.carrier κ → k) :
    coordinate (colouringTQFT k κ 1).toFunctor (X := circle) (k := 2) (Iso.refl _)
        (fun c : LocallyConstant
            (circle.sum (circle.sum (ClosedOrientedManifold.empty 1))).carrier κ =>
          f (Colouring.sumEquiv κ circle (circle.sum (ClosedOrientedManifold.empty 1)) c).1 *
            g (Colouring.sumEquiv κ circle (ClosedOrientedManifold.empty 1)
              (Colouring.sumEquiv κ circle (circle.sum (ClosedOrientedManifold.empty 1)) c).2).1) =
      PiTensorProduct.tprod k ![f, g] := by
  have hx : (fun c : LocallyConstant
        (circle.sum (circle.sum (ClosedOrientedManifold.empty 1))).carrier κ =>
      f (Colouring.sumEquiv κ circle (circle.sum (ClosedOrientedManifold.empty 1)) c).1 *
        g (Colouring.sumEquiv κ circle (ClosedOrientedManifold.empty 1)
          (Colouring.sumEquiv κ circle (circle.sum (ClosedOrientedManifold.empty 1)) c).2).1) =
      (μ (colouringTQFT k κ 1).toFunctor circle (circle ⊗ 𝟙_ (ClosedOrientedManifold 1))).hom
        (f ⊗ₜ[k] (μ (colouringTQFT k κ 1).toFunctor circle (𝟙_ (ClosedOrientedManifold 1))).hom
          (g ⊗ₜ[k] (ε (colouringTQFT k κ 1).toFunctor).hom 1)) := by
    funext c
    change _ = f _ * (g _ * 1)
    rw [mul_one]
    rfl
  exact (congrArg _ hx).trans
    (coordinate_refl_two (colouringTQFT k κ 1).toFunctor circle f g)

end FieldTheory

section Link

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {R : Type w} [CommRing R]
  (F : C ⥤ ModuleCat.{w} R) [F.Monoidal] (X : C)

/-- The coordinate at a labeling `φ` is the comparison isomorphism on the power after the
inverse of `F φ`. -/
theorem coordinate_eq_tensorPowEquiv {M : C} {k : ℕ} (φ : BraidRep.tensorPow X k ≅ M)
    (a : F.obj M) : coordinate F φ a = tensorPowEquiv F X k ((F.map φ.inv).hom a) :=
  rfl

/-- **At the identity labeling** of the power `X^{⊗k}` itself, the case of the cited passage,
the coordinate is the identification of `F (X^{⊗k})` with `(F X)^{⊗k}` which the monoidal
structure gives, with no choice. -/
theorem coordinate_refl_eq_tensorPowEquiv (k : ℕ) (a : F.obj (BraidRep.tensorPow X k)) :
    coordinate F (Iso.refl (BraidRep.tensorPow X k)) a = tensorPowEquiv F X k a := by
  rw [coordinate_eq_tensorPowEquiv]
  simp

end Link

end TensorCat.CoordinateSanity
