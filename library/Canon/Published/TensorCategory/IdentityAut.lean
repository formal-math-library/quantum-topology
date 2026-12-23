/-
Tensor automorphisms of the identity functor, gradings and characters.
-/
import Canon.Lemmas.TensorCat.Grading
import Canon.TensorCat.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Tensor automorphisms of the identity functor and gradings

The tensor automorphisms of the identity functor of a monoidal category `C` are the automorphisms
of the object `LaxMonoidalFunctor.of (𝟭 C)`. In a semisimple linear category such an automorphism is
known from the scalars by which it acts on the simple objects, and these scalars are the degrees of
a grading. In the other direction a grading by a group and a character of the group give a tensor
automorphism.

## Main definitions

* `Published.TensorCategory.identityAutGrading ψ hψ`: the grading by the units of the ground field
  whose objects of degree `a` are those on which the tensor automorphism `ψ` is the scalar `a`.
* `Published.TensorCategory.characterAut γ χ`: the tensor automorphism of the identity functor that
  acts on the objects of degree `a` of the grading `γ` as the scalar `χ a`.
-/

noncomputable section

namespace Published.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w' w v u

/-! ### Components of a tensor automorphism -/

section Components

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The component at `X` of a tensor automorphism of the identity functor, an automorphism of
`X`. -/
def identityAutApp (ψ : Aut (LaxMonoidalFunctor.of (𝟭 C))) (X : C) : X ≅ X where
  hom := ψ.hom.hom.app X
  inv := ψ.inv.hom.app X
  hom_inv_id := congrArg (fun α => α.hom.app X) ψ.hom_inv_id
  inv_hom_id := congrArg (fun α => α.hom.app X) ψ.inv_hom_id

/-- Two tensor automorphisms of the identity functor with the same components are equal. -/
theorem identityAut_ext {ψ φ : Aut (LaxMonoidalFunctor.of (𝟭 C))}
    (h : ∀ X, (identityAutApp ψ X).hom = (identityAutApp φ X).hom) : ψ = φ :=
  Iso.ext (LaxMonoidalFunctor.hom_ext (NatTrans.ext (funext h)))

/-- The components of a tensor automorphism of the identity functor commute with every
morphism. -/
theorem identityAutApp_naturality (ψ : Aut (LaxMonoidalFunctor.of (𝟭 C))) {X Y : C} (f : X ⟶ Y) :
    f ≫ (identityAutApp ψ Y).hom = (identityAutApp ψ X).hom ≫ f :=
  ψ.hom.hom.naturality f

/-- The component of a tensor automorphism at a tensor product is the tensor product of the
components. -/
theorem identityAutApp_tensor (ψ : Aut (LaxMonoidalFunctor.of (𝟭 C))) (X Y : C) :
    (identityAutApp ψ (X ⊗ Y)).hom = (identityAutApp ψ X).hom ⊗ₘ (identityAutApp ψ Y).hom :=
  (Category.id_comp _).symm.trans
    ((NatTrans.IsMonoidal.tensor (τ := ψ.hom.hom) X Y).trans (Category.comp_id _))

/-- The tensor automorphism of the identity functor with the components `t X`, a family of
automorphisms that commutes with every morphism and is compatible with the tensor product. -/
def identityAutMk (t : ∀ X : C, X ≅ X)
    (naturality : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (t Y).hom = (t X).hom ≫ f)
    (unit : (t (𝟙_ C)).hom = 𝟙 (𝟙_ C))
    (tensor : ∀ X Y : C, (t (X ⊗ Y)).hom = (t X).hom ⊗ₘ (t Y).hom) :
    Aut (LaxMonoidalFunctor.of (𝟭 C)) :=
  LaxMonoidalFunctor.isoOfComponents t naturality ((Category.id_comp _).trans unit)
    fun X Y => (Category.id_comp _).trans ((tensor X Y).trans (Category.comp_id _).symm)

end Components

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-! ### The grading of a tensor automorphism -/

/-- On a simple object of a fusion category over an algebraically closed field every tensor
automorphism of the identity functor is a non-zero scalar, by Schur's lemma. -/
theorem exists_identityAutApp_eq_smul [IsAlgClosed k] [h : IsFusion k C]
    (ψ : Aut (LaxMonoidalFunctor.of (𝟭 C))) (X : C) (hX : Simple X) :
    ∃ a : kˣ, (identityAutApp ψ X).hom = (a : k) • 𝟙 X := by
  have : HasKernels C := by
    obtain ⟨A, hA⟩ := h.abelian
    exact hA ▸ A.has_kernels
  have := h.finite_hom X X
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k (identityAutApp ψ X).hom
  refine ⟨Units.mk0 c fun h0 => id_nonzero X ?_, hc.symm⟩
  rw [← (identityAutApp ψ X).hom_inv_id, ← hc, h0, zero_smul, zero_comp]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The grading of a semisimple linear monoidal category `C` by the group `kˣ` that belongs to a
tensor automorphism `ψ` of the identity functor: the objects of degree `a` are those on which `ψ` is
the scalar `a`. It is assumed that `ψ` is a scalar on every simple object. In a fusion category over
an algebraically closed field this holds for every tensor automorphism, by
`exists_identityAutApp_eq_smul`.

See more: dgno-braided-fusion-i p.7
See more: gelaki-nikshych-nilpotent-fusion-categories p.10
Convention: `C` is any semisimple category with a bilinear tensor product on whose simple objects `ψ` is a scalar, not only a fusion category over an algebraically closed field. -/
def identityAutGrading [IsSemisimple C] (ψ : Aut (LaxMonoidalFunctor.of (𝟭 C)))
    (hψ : ∀ X : C, Simple X → ∃ a : kˣ, (identityAutApp ψ X).hom = (a : k) • 𝟙 X) :
    Grading kˣ C :=
  Grading.ofTensorAdditive (fun a X => (identityAutApp ψ X).hom = (a : k) • 𝟙 X)
    (fun {a b X Y} hX hY => by
      rw [identityAutApp_tensor, hX, hY, tensorHom_def, MonoidalLinear.smul_whiskerRight,
        MonoidalLinear.whiskerLeft_smul, id_whiskerRight, whiskerLeft_id, Linear.smul_comp,
        Category.id_comp, smul_smul, Units.val_mul])
    (fun {a b} hab {X Y} hX hY f => by
      have h := identityAutApp_naturality ψ f
      rw [hX, hY, Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp] at h
      by_contra hf
      exact hab (Units.ext (smul_left_injective k hf h).symm))
    (fun X => by
      obtain ⟨n, S, b, hS, hb, e⟩ := IsSemisimple.isSemisimpleObject X
      choose a ha using fun i => hψ (S i) (hS i)
      exact ⟨n, a, S, b, ha, hb, e⟩)
    (fun a n Y b hb hY => by
      have h : ∀ i, b.π i ≫ b.ι i ≫ (identityAutApp ψ b.pt).hom = (a : k) • (b.π i ≫ b.ι i) :=
        fun i => by
          rw [identityAutApp_naturality, hY i, Linear.smul_comp, Category.id_comp, Linear.comp_smul]
      rw [← Category.id_comp (identityAutApp ψ b.pt).hom, ← IsBilimit.total hb, Preadditive.sum_comp,
        Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => (Category.assoc _ _ _).trans (h i))

/-! ### The tensor automorphism of a grading and a character -/

section Character

variable {G : Type w'} [Group G] (γ : Grading G C) (χ : G →* kˣ)

omit [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Two morphisms out of an object are equal when they agree on all morphisms into it from
homogeneous objects. -/
theorem hom_ext_of_component {X Y : C} {f g : X ⟶ Y}
    (h : ∀ (a : G) (P : C) (p : P ⟶ X), γ.component a P → p ≫ f = p ≫ g) : f = g := by
  obtain ⟨n, d, P, b, hP, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  rw [← cancel_epi e.inv, ← Category.id_comp (e.inv ≫ f), ← Category.id_comp (e.inv ≫ g),
    ← IsBilimit.total hb, Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h' := h (d i) (P i) (b.ι i ≫ e.inv) (hP i)
  simp only [Category.assoc] at h' ⊢
  rw [h']

omit [Linear k C] [MonoidalLinear k C] in
/-- Two morphisms out of a tensor product are equal when they agree on all tensor products of
morphisms from homogeneous objects into the factors. -/
theorem tensor_hom_ext_of_component {X Y Z : C} {f g : X ⊗ Y ⟶ Z}
    (h : ∀ (a b : G) (P Q : C) (p : P ⟶ X) (q : Q ⟶ Y), γ.component a P → γ.component b Q →
      (p ⊗ₘ q) ≫ f = (p ⊗ₘ q) ≫ g) : f = g := by
  obtain ⟨n, d, P, b, hP, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  obtain ⟨n', d', P', b', hP', ⟨hb'⟩, ⟨e'⟩⟩ := γ.exists_decomposition Y
  have h1 : ∑ i, (e.hom ≫ b.π i) ≫ b.ι i ≫ e.inv = 𝟙 X := by
    simp only [Category.assoc, ← Preadditive.comp_sum]
    simp only [← Category.assoc, ← Preadditive.sum_comp, IsBilimit.total hb, Category.comp_id,
      Iso.hom_inv_id]
  have h2 : ∑ j, (e'.hom ≫ b'.π j) ≫ b'.ι j ≫ e'.inv = 𝟙 Y := by
    simp only [Category.assoc, ← Preadditive.comp_sum]
    simp only [← Category.assoc, ← Preadditive.sum_comp, IsBilimit.total hb', Category.comp_id,
      Iso.hom_inv_id]
  have key : ∀ u : X ⊗ Y ⟶ Z, u = ∑ i, ∑ j, ((e.hom ≫ b.π i) ⊗ₘ (e'.hom ≫ b'.π j)) ≫
      ((b.ι i ≫ e.inv) ⊗ₘ (b'.ι j ≫ e'.inv)) ≫ u := by
    intro u
    conv_lhs => rw [← Category.id_comp u, ← id_tensorHom_id, ← h1, ← h2, sum_tensor,
      Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tensor_sum, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun j _ => by rw [← tensorHom_comp_tensorHom, Category.assoc]
  rw [key f, key g]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h _ _ _ _ _ _ (hP i) (hP' j)]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- There is exactly one endomorphism of an object that multiplies every morphism into the object
from a homogeneous object by the value of the character at the degree. -/
theorem existsUnique_characterEnd (X : C) :
    ∃! t : X ⟶ X, ∀ (a : G) (P : C) (p : P ⟶ X), γ.component a P → p ≫ t = (χ a : k) • p := by
  obtain ⟨n, d, P, b, hP, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  have h : ∀ (a : G) (Q : C) (q : Q ⟶ X), γ.component a Q →
      q ≫ e.hom ≫ (∑ i, (χ (d i) : k) • (b.π i ≫ b.ι i)) ≫ e.inv = (χ a : k) • q := by
    intro a Q q hQ
    have h1 : ∀ i, (χ (d i) : k) • (q ≫ e.hom ≫ b.π i) = (χ a : k) • (q ≫ e.hom ≫ b.π i) := by
      intro i
      by_cases hi : a = d i
      · rw [hi]
      · rw [γ.eq_zero_of_ne hi hQ (hP i) (q ≫ e.hom ≫ b.π i), smul_zero, smul_zero]
    calc
      _ = ∑ i, ((χ (d i) : k) • (q ≫ e.hom ≫ b.π i)) ≫ b.ι i ≫ e.inv := by
        simp only [Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul,
          Category.assoc]
      _ = (χ a : k) • (q ≫ e.hom ≫ (∑ i, b.π i ≫ b.ι i) ≫ e.inv) := by
        simp only [h1, Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp,
          Category.assoc, Finset.smul_sum]
      _ = _ := by rw [IsBilimit.total hb, Category.id_comp, Iso.hom_inv_id, Category.comp_id]
  exact ⟨_, h, fun t ht => hom_ext_of_component γ fun a Q q hQ =>
    (ht a Q q hQ).trans (h a Q q hQ).symm⟩

/-- The endomorphism of `X` that multiplies its homogeneous summands of degree `a` by `χ a`. -/
def characterEnd (X : C) : X ⟶ X :=
  (existsUnique_characterEnd γ χ X).choose

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The endomorphism of a character multiplies every morphism from an object of degree `a` by
`χ a`. -/
theorem comp_characterEnd {a : G} {P X : C} (p : P ⟶ X) (hP : γ.component a P) :
    p ≫ characterEnd γ χ X = (χ a : k) • p :=
  (existsUnique_characterEnd γ χ X).choose_spec.1 a P p hP

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The endomorphism of a character is a scalar on every homogeneous object. -/
theorem characterEnd_of_component {a : G} {X : C} (hX : γ.component a X) :
    characterEnd γ χ X = (χ a : k) • 𝟙 X := by
  rw [← comp_characterEnd γ χ (𝟙 X) hX, Category.id_comp]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The endomorphisms of a character commute with every morphism. -/
theorem characterEnd_naturality {X Y : C} (f : X ⟶ Y) :
    f ≫ characterEnd γ χ Y = characterEnd γ χ X ≫ f :=
  hom_ext_of_component γ fun a P p hP => by
    rw [← Category.assoc, ← Category.assoc, comp_characterEnd γ χ _ hP, comp_characterEnd γ χ _ hP,
      Linear.smul_comp]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The endomorphisms of two characters whose product is trivial are inverse to each other. -/
theorem characterEnd_comp_of_mul_eq_one {χ χ' : G →* kˣ} (h : χ * χ' = 1) (X : C) :
    characterEnd γ χ X ≫ characterEnd γ χ' X = 𝟙 X :=
  hom_ext_of_component γ fun a P p hP => by
    rw [← Category.assoc, comp_characterEnd γ χ _ hP, Linear.smul_comp, comp_characterEnd γ χ' _ hP,
      smul_smul, ← Units.val_mul, ← MonoidHom.mul_apply, h, MonoidHom.one_apply, Units.val_one,
      one_smul, Category.comp_id]

/-- The endomorphism of a character at a tensor product is the tensor product of the
endomorphisms. -/
theorem characterEnd_tensor (X Y : C) :
    characterEnd γ χ (X ⊗ Y) = characterEnd γ χ X ⊗ₘ characterEnd γ χ Y :=
  tensor_hom_ext_of_component γ fun a b P Q p q hP hQ => by
    rw [comp_characterEnd γ χ _ (γ.tensor_mem hP hQ), tensorHom_comp_tensorHom,
      comp_characterEnd γ χ _ hP, comp_characterEnd γ χ _ hQ, map_mul, Units.val_mul, tensorHom_def,
      tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul, smul_smul]

/-- The tensor automorphism of the identity functor of a linear monoidal category `C` that belongs to
a grading `γ` of `C` by a group `G` and a character `χ : G →* kˣ`: on the objects of degree `a` it is
the scalar `χ a`. On a direct sum of homogeneous objects it multiplies every summand by the value of
`χ` at its degree.

See more: gelaki-nikshych-nilpotent-fusion-categories p.10
See more: egno-tensor-categories p.101
Convention: `γ` is any grading by any group, where the sources take the universal grading of a fusion category or the one by its largest commutative quotient. -/
def characterAut : Aut (LaxMonoidalFunctor.of (𝟭 C)) :=
  identityAutMk
    (fun X => ⟨characterEnd γ χ X, characterEnd γ χ⁻¹ X,
      characterEnd_comp_of_mul_eq_one γ (mul_inv_cancel χ) X,
      characterEnd_comp_of_mul_eq_one γ (inv_mul_cancel χ) X⟩)
    (characterEnd_naturality γ χ)
    (by simp only [characterEnd_of_component γ χ γ.unit_mem, map_one, Units.val_one, one_smul])
    (characterEnd_tensor γ χ)

end Character

end Published.TensorCategory
