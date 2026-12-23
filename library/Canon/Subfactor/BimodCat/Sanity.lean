import Canon.Subfactor.BimodCat
import Canon.Lemmas.Subfactor.BimoduleTensorPower
import Canon.Lemmas.Subfactor.BimodCatTwist
import Canon.Subfactor.Witnesses.IndexTwoSubgroup
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Tests for the tensor category of bimodules

The monoidal structure on the bimodules over an algebra `A` has `A` as its unit object and the
tensor product over `A` as its tensor product: elements of `A` move across the tensor sign, the
structure isomorphisms have the expected formulas, and the product takes the expected values.
Bimodules twisted by endomorphisms multiply like the endomorphisms, so the product depends on
the order of its factors; over the ground ring it is the tensor product of modules; for a
commutative algebra the bimodules on which both actions agree are closed under it; and finitely
generated bimodules are closed under it. For a factor `N` of type II₁ inside a crossed product
`M` of `N` by the group with two elements, also a factor of type II₁, the bimodule `M` over `N`
is the sum of the unit object and of an object `X` that is not isomorphic to the unit object,
with `X ⊗ X` isomorphic to the unit object.
-/

namespace Subfactor

namespace BimodCatSanity

open CategoryTheory TensorProduct MulOpposite ModuleCat.Algebra MonoidalCategory

universe w u

section General

variable {k : Type w} [CommRing k] {A : Type u} [Ring A] [Algebra k A]

/-! ### The unit object and the tensor product over `A` -/

/-- In the tensor category of bimodules the unit object is the algebra itself. -/
theorem tensorUnit_eq : 𝟙_ (BimodCatB k A) = regularBimod k A :=
  rfl

/-- The unit object carries the two multiplication actions: `a c b = a * c * b`. -/
theorem tensorUnit_smul (a b c : A) :
    (a ⊗ₜ[k] op b) • (regularBimod.equiv k A c : 𝟙_ (BimodCatB k A)) =
      regularBimod.equiv k A (a * c * b) :=
  regularBimod.smul_equiv a (op b) c

/-- The tensor product of the category is taken over `A`: an element of `A` moves across the
tensor sign. -/
theorem tmul_smul_middle (X Y : BimodCatB k A) (x : X) (a : A) (y : Y) :
    (bimodTensor.tmul (((1 : A) ⊗ₜ[k] op a) • x) y : (X ⊗ Y : BimodCatB k A)) =
      bimodTensor.tmul x ((a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • y) :=
  bimodTensor.tmul_balanced x a y

/-- The two actions of `A` on a tensor product: `a [x ⊗ y] c = [(a x) ⊗ (y c)]`. -/
theorem smul_tmul_outer (X Y : BimodCatB k A) (a c : A) (x : X) (y : Y) :
    (a ⊗ₜ[k] op c) • (bimodTensor.tmul x y : (X ⊗ Y : BimodCatB k A)) =
      bimodTensor.tmul ((a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x) (((1 : A) ⊗ₜ[k] op c) • y) :=
  bimodTensor.smul_tmul a (op c) x y

/-- The universal property of the tensor product of the category: a `k`-bilinear map `f` from
`X × Y` to a bimodule `Z` with `f (x a) y = f x (a y)` and `f (a x) (y c) = a (f x y) c` factors
through `X ⊗ Y` by exactly one morphism of bimodules. -/
theorem existsUnique_desc (X Y Z : BimodCatB k A) (f : X →ₗ[k] Y →ₗ[k] Z)
    (hbal : ∀ (x : X) (a : A) (y : Y),
      f (((1 : A) ⊗ₜ[k] op a) • x) y = f x ((a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • y))
    (hact : ∀ (a c : A) (x : X) (y : Y),
      f ((a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x) (((1 : A) ⊗ₜ[k] op c) • y) = (a ⊗ₜ[k] op c) • f x y) :
    ∃! g : X ⊗ Y ⟶ Z, ∀ (x : X) (y : Y), g.hom (bimodTensor.tmul x y) = f x y := by
  refine ⟨bimodTensor.homMk (bimodTensor.liftK (X := X.toModuleCat) (Y := Y.toModuleCat)
      (P := Z.toModuleCat) f hbal) (fun a c x y => ?_),
    fun x y => bimodTensor.liftK_tmul (X := X.toModuleCat) (Y := Y.toModuleCat)
      (P := Z.toModuleCat) f hbal x y, fun g hg => ?_⟩
  · rw [bimodTensor.liftK_tmul, bimodTensor.liftK_tmul, ← MulOpposite.op_unop c, hact]
  · exact bimodTensor.hom_ext (X := X.toModuleCat) (Y := Y.toModuleCat) (Z := Z.toModuleCat)
      fun x y => (hg x y).trans (bimodTensor.liftK_tmul (X := X.toModuleCat)
        (Y := Y.toModuleCat) (P := Z.toModuleCat) f hbal x y).symm

/-! ### The structure maps -/

/-- The tensor product of two morphisms: `(f ⊗ g) [x ⊗ y] = [f x ⊗ g y]`. -/
theorem tensorHom_tmul {X X' Y Y' : BimodCatB k A} (f : X ⟶ X') (g : Y ⟶ Y') (x : X) (y : Y) :
    (f ⊗ₘ g).hom (bimodTensor.tmul x y) = bimodTensor.tmul (f.hom x) (g.hom y) :=
  BimodCatB.tensorHom_tmul f g x y

/-- The associativity isomorphism: `[[x ⊗ y] ⊗ z] ↦ [x ⊗ [y ⊗ z]]`. -/
theorem associator_hom_tmul (X Y Z : BimodCatB k A) (x : X) (y : Y) (z : Z) :
    (α_ X Y Z).hom.hom (bimodTensor.tmul (bimodTensor.tmul x y) z) =
      bimodTensor.tmul x (bimodTensor.tmul y z) :=
  BimodCatB.associator_hom_tmul X Y Z x y z

/-- The left unit isomorphism: `[a ⊗ x] ↦ a x`. -/
theorem leftUnitor_hom_tmul (X : BimodCatB k A) (a : A) (x : X) :
    (λ_ X).hom.hom (bimodTensor.tmul (regularBimod.equiv k A a) x) = (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x :=
  BimodCatB.leftUnitor_hom_tmul X a x

/-- The right unit isomorphism: `[x ⊗ a] ↦ x a`. -/
theorem rightUnitor_hom_tmul (X : BimodCatB k A) (x : X) (a : A) :
    (ρ_ X).hom.hom (bimodTensor.tmul x (regularBimod.equiv k A a)) = ((1 : A) ⊗ₜ[k] op a) • x :=
  BimodCatB.rightUnitor_hom_tmul X x a

/-- The tensor product of morphisms is `k`-bilinear. -/
theorem tensorHom_bilinear {X X' Y Y' : BimodCatB k A} (c : k) (f f' : X ⟶ X') (g g' : Y ⟶ Y') :
    (c • f + f') ⊗ₘ g = c • (f ⊗ₘ g) + f' ⊗ₘ g ∧ f ⊗ₘ (c • g + g') = c • (f ⊗ₘ g) + f ⊗ₘ g' := by
  constructor
  · exact (bimodTensor.map_add_left (A := A) (B := A) (C := A) (c • f) f' g).trans
      (congrArg (· + bimodTensor.map (A := A) (B := A) (C := A) f' g)
        (bimodTensor.map_smul_left (A := A) (B := A) (C := A) c f g))
  · exact (bimodTensor.map_add_right (A := A) (B := A) (C := A) f (c • g) g').trans
      (congrArg (· + bimodTensor.map (A := A) (B := A) (C := A) f g')
        (bimodTensor.map_smul_right (A := A) (B := A) (C := A) c f g))

/-! ### Values -/

/-- Bimodules twisted by endomorphisms multiply like the endomorphisms. With `A_σ` the algebra
`A` whose right action is twisted by `σ`, `A_σ ⊗ A_τ ≅ A_{σ ∘ τ}`. -/
theorem twisted_tensor_iso (σ τ : A →ₐ[k] A) :
    Nonempty (((algBimod (AlgHom.id k A) σ : BimodCatB k A) ⊗
        (algBimod (AlgHom.id k A) τ : BimodCatB k A) : BimodCatB k A) ≅
      (algBimod (AlgHom.id k A) (σ.comp τ) : BimodCatB k A)) :=
  ⟨algBimod.twistIso σ τ⟩

/-- The isomorphism `A_σ ⊗ A_τ ≅ A_{σ ∘ τ}` can be taken to be `[x ⊗ y] ↦ x * σ y`. -/
theorem twisted_tensor (σ τ : A →ₐ[k] A) :
    ∃ e : ((algBimod (AlgHom.id k A) σ : BimodCatB k A) ⊗
        (algBimod (AlgHom.id k A) τ : BimodCatB k A) : BimodCatB k A) ≅
      (algBimod (AlgHom.id k A) (σ.comp τ) : BimodCatB k A),
      ∀ x y : A, e.hom.hom (bimodTensor.tmul (algBimod.equiv (AlgHom.id k A) σ x)
          (algBimod.equiv (AlgHom.id k A) τ y)) =
        algBimod.equiv (AlgHom.id k A) (σ.comp τ) (x * σ y) :=
  ⟨algBimod.twistIso σ τ, fun x y => by
    show (algBimod.twistHom σ τ).hom _ = _
    rw [algBimod.twistHom_tmul, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]⟩

/-- Finitely generated modules over the ground ring are closed under the tensor product of
bimodules. -/
theorem finite_tensor (X Y : BimodCatB k A) [Module.Finite k X] [Module.Finite k Y] :
    Module.Finite k (X ⊗ Y : BimodCatB k A) :=
  Module.Finite.of_surjective (bimodTensor.mk X.toModuleCat Y.toModuleCat)
    bimodTensor.mk_surjective

/-- The unit object is finitely generated over the ground ring when the algebra is. -/
theorem finite_tensorUnit [Module.Finite k A] : Module.Finite k (𝟙_ (BimodCatB k A)) :=
  Module.Finite.of_surjective
    ({ toFun := regularBimod.equiv k A
       map_add' := map_add _
       map_smul' := fun c a => by
         apply (regularBimod.equiv k A).symm.injective
         rw [RingHom.id_apply, regularBimod.equiv_symm_base_smul, AddEquiv.symm_apply_apply,
           AddEquiv.symm_apply_apply] } : A →ₗ[k] regularBimod k A)
    (regularBimod.equiv k A).surjective

end General

section Commutative

variable {k : Type w} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]

/-- For a commutative algebra the bimodules on which the left and the right action agree are
closed under the tensor product. -/
theorem symmetric_tensor (X Y : BimodCatB k A)
    (hX : ∀ (a : A) (x : X), (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x = ((1 : A) ⊗ₜ[k] op a) • x)
    (hY : ∀ (a : A) (y : Y), (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • y = ((1 : A) ⊗ₜ[k] op a) • y) (a : A)
    (t : (X ⊗ Y : BimodCatB k A)) : (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • t = ((1 : A) ⊗ₜ[k] op a) • t := by
  have key : ∀ t : bimodTensor (A := A) (B := A) (C := A) X.toModuleCat Y.toModuleCat,
      (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • t = ((1 : A) ⊗ₜ[k] op a) • t := by
    intro t
    induction t using bimodTensor.induction with
    | h x y =>
      rw [bimodTensor.smul_tmul, bimodTensor.smul_tmul, ← Algebra.TensorProduct.one_def,
        one_smul, one_smul, hX, bimodTensor.tmul_balanced, hY]
    | hadd s t hs ht => rw [smul_add, smul_add, hs, ht]
  exact key t

/-- For a commutative algebra the two actions agree on the unit object. -/
theorem symmetric_tensorUnit (a : A) (t : 𝟙_ (BimodCatB k A)) :
    (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • t = ((1 : A) ⊗ₜ[k] op a) • t := by
  obtain ⟨t, rfl⟩ := (regularBimod.equiv k A).surjective t
  rw [regularBimod.smul_equiv, regularBimod.smul_equiv, MulOpposite.unop_one, mul_one, one_mul,
    MulOpposite.unop_op, mul_comm]

end Commutative

section BaseRing

/-- Over the ground ring itself the tensor category of bimodules is that of modules: the
tensor product is the tensor product of modules over the commutative ring, Mathlib's
`X ⊗[k] Y`. -/
theorem tensor_baseRing (k : Type u) [CommRing k] (X Y : BimodCatB k k) :
    ∃ e : (X ⊗ Y : BimodCatB k k) ≃ₗ[k] X ⊗[k] Y,
      ∀ (x : X) (y : Y), e (bimodTensor.tmul x y) = x ⊗ₜ[k] y :=
  ⟨bimodTensor.baseEquiv X.toModuleCat Y.toModuleCat,
    bimodTensor.baseEquiv_tmul X.toModuleCat Y.toModuleCat⟩

/-- The endomorphism `(a, b) ↦ (a, a)` of `k × k`. -/
noncomputable def dupFst (k : Type u) [CommRing k] : k × k →ₐ[k] k × k :=
  (AlgHom.fst k k k).prod (AlgHom.fst k k k)

/-- The endomorphism `(a, b) ↦ (b, b)` of `k × k`. -/
noncomputable def dupSnd (k : Type u) [CommRing k] : k × k →ₐ[k] k × k :=
  (AlgHom.snd k k k).prod (AlgHom.snd k k k)

/-- The tensor product of bimodules depends on the order of its factors: over `k × k` there
are bimodules `X` and `Y` with `X ⊗ Y` not isomorphic to `Y ⊗ X`. -/
theorem exists_tensor_not_comm (k : Type u) [CommRing k] [Nontrivial k] :
    ∃ X Y : BimodCatB k (k × k), IsEmpty (X ⊗ Y ≅ Y ⊗ X) := by
  refine ⟨algBimod (AlgHom.id k (k × k)) (dupFst k), algBimod (AlgHom.id k (k × k)) (dupSnd k),
    ⟨fun e => ?_⟩⟩
  have h1 : (dupFst k).comp (dupSnd k) = dupSnd k := by
    ext x <;> rfl
  have h2 : (dupSnd k).comp (dupFst k) = dupFst k := by
    ext x <;> rfl
  let e' : algBimod (AlgHom.id k (k × k)) ((dupFst k).comp (dupSnd k)) ≅
      algBimod (AlgHom.id k (k × k)) ((dupSnd k).comp (dupFst k)) :=
    (algBimod.twistIso (dupFst k) (dupSnd k)).symm ≪≫ e ≪≫ algBimod.twistIso (dupSnd k) (dupFst k)
  rw [h1, h2] at e'
  have h3 : e'.hom = 0 := algBimod.hom_eq_zero ((0, 1) : k × k) rfl rfl e'.hom
  have h4 := congrArg (fun f => (algBimod.equiv (AlgHom.id k (k × k)) (dupSnd k)).symm
    (f.hom (algBimod.equiv (AlgHom.id k (k × k)) (dupSnd k) 1))) e'.hom_inv_id
  rw [h3] at h4
  simp at h4

/-- The tensor product is not taken over the ground ring: over `k × k` there are two nonzero
bimodules whose tensor product is zero. -/
theorem exists_tensor_subsingleton (k : Type u) [CommRing k] [Nontrivial k] :
    ∃ X Y : BimodCatB k (k × k), Nontrivial X ∧ Nontrivial Y ∧
      Subsingleton (X ⊗ Y : BimodCatB k (k × k)) := by
  refine ⟨algBimod (AlgHom.fst k k k) (AlgHom.fst k k k),
    algBimod (AlgHom.snd k k k) (AlgHom.snd k k k),
    (algBimod.equiv (AlgHom.fst k k k) (AlgHom.fst k k k)).symm.toEquiv.nontrivial,
    (algBimod.equiv (AlgHom.snd k k k) (AlgHom.snd k k k)).symm.toEquiv.nontrivial, ⟨fun s t => ?_⟩⟩
  have key : ∀ t : bimodTensor (algBimod (AlgHom.fst k k k) (AlgHom.fst k k k))
      (algBimod (AlgHom.snd k k k) (AlgHom.snd k k k)), t = 0 := by
    intro t
    induction t using bimodTensor.induction with
    | h x y =>
      obtain ⟨x, rfl⟩ := (algBimod.equiv (AlgHom.fst k k k) (AlgHom.fst k k k)).surjective x
      obtain ⟨y, rfl⟩ := (algBimod.equiv (AlgHom.snd k k k) (AlgHom.snd k k k)).surjective y
      have hx : algBimod.equiv (AlgHom.fst k k k) (AlgHom.fst k k k) x =
          ((1 : k × k) ⊗ₜ[k] op ((1, 0) : k × k)) •
            algBimod.equiv (AlgHom.fst k k k) (AlgHom.fst k k k) x := by
        rw [algBimod.smul_equiv]
        simp
      rw [hx, bimodTensor.tmul_balanced, algBimod.smul_equiv]
      simp [bimodTensor.tmul_zero]
    | hadd s t hs ht => rw [hs, ht, add_zero]
  exact (key s).trans (key t).symm

end BaseRing

/-! ### Bimodules over a ring -/

section Integers

variable {A : Type u} [Ring A]

/-- Over the integers this is the tensor category of bimodules over a ring: a biadditive map
`f` on `X × Y` with `f (x a) y = f x (a y)` factors through `X ⊗ Y` by exactly one additive
map. -/
theorem existsUnique_lift_int (X Y : BimodCatB ℤ A) (P : Type u) [AddCommGroup P]
    (f : X →+ Y →+ P)
    (hf : ∀ (x : X) (a : A) (y : Y),
      f (((1 : A) ⊗ₜ[ℤ] op a) • x) y = f x ((a ⊗ₜ[ℤ] (1 : Aᵐᵒᵖ)) • y)) :
    ∃! g : (X ⊗ Y : BimodCatB ℤ A) →+ P, ∀ (x : X) (y : Y), g (bimodTensor.tmul x y) = f x y :=
  bimodTensor.existsUnique_addHom_int X.toModuleCat Y.toModuleCat P f hf

/-- Bimodules over a ring in the usual sense are objects of the category over the integers,
and their tensor product in the category is their usual tensor product over the ring. Let `M`
and `N` be abelian groups with commuting actions of `A` and of `Aᵐᵒᵖ`. They are objects `X`
and `Y`, on which `a ⊗ₜ b` acts as `m ↦ a • b • m`, and `X ⊗ Y` is the universal target of
the biadditive maps `f` on `M × N` with `f (m a) n = f m (a n)`. -/
theorem tensor_of_actions (M N : Type u) [AddCommGroup M] [AddCommGroup N] [Module A M]
    [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] [Module A N] [Module Aᵐᵒᵖ N]
    [SMulCommClass A Aᵐᵒᵖ N] :
    ∃ (X Y : BimodCatB ℤ A) (eX : M ≃+ X) (eY : N ≃+ Y),
      (∀ (a : A) (b : Aᵐᵒᵖ) (m : M), (a ⊗ₜ[ℤ] b) • eX m = eX (a • b • m)) ∧
      (∀ (a : A) (b : Aᵐᵒᵖ) (n : N), (a ⊗ₜ[ℤ] b) • eY n = eY (a • b • n)) ∧
      ∀ (P : Type u) [AddCommGroup P] (f : M →+ N →+ P),
        (∀ (m : M) (a : A) (n : N), f (op a • m) n = f m (a • n)) →
        ∃! g : (X ⊗ Y : BimodCatB ℤ A) →+ P,
          ∀ m n, g (bimodTensor.tmul (eX m) (eY n)) = f m n :=
  bimodTensor.exists_of_actions_int M N

end Integers

/-! ### The tensor powers of an algebra over a subalgebra -/

section Link

variable {M : Type u} [Ring M] [Algebra ℂ M] (N : Subalgebra ℂ M)

/-- The tensor powers of an algebra over a subalgebra: for a subalgebra `N` of a complex
algebra `M`, the tensor square of the `N`-`N`-bimodule `M` in the tensor category of bimodules
over `N` is `Subfactor.TensorPower N 2`, the bimodule `M ⊗_N M`, with the same classes of pure
tensors and the same actions of `N`. -/
theorem tensor_inclusion :
    ∃ e : ((algBimod N.val N.val : BimodCatB ℂ N) ⊗ (algBimod N.val N.val : BimodCatB ℂ N) :
        BimodCatB ℂ N) ≃ₗ[ℂ] TensorPower N 2,
      (∀ x y : M, e (bimodTensor.tmul (algBimod.equiv N.val N.val x)
          (algBimod.equiv N.val N.val y)) = TensorPower.tprod N 2 ![x, y]) ∧
      ∀ (a b : N) (t : ((algBimod N.val N.val : BimodCatB ℂ N) ⊗
          (algBimod N.val N.val : BimodCatB ℂ N) : BimodCatB ℂ N)),
        e ((a ⊗ₜ[ℂ] op b) • t) = (a ⊗ₜ[ℂ] op b) • e t :=
  ⟨bimodTensor.powerEquiv N N.val N.val, bimodTensor.powerEquiv_tmul N N.val N.val,
    fun a b t => bimodTensor.powerEquiv_smul N N.val N.val a b t⟩

end Link

/-! ### A crossed product of a factor of type II₁ by the group with two elements -/

section TypeIIOne

open Limits

/-- A crossed product of a factor of type II₁ by the group with two elements. There are factors
`N ≤ M` of type II₁ on one Hilbert space such that, in the tensor category of bimodules over
`N`, the bimodule `M` is the direct sum of the unit object and of an object `X` that is not
isomorphic to the unit object and whose tensor square `X ⊗ X` is isomorphic to the unit object.
So the two summands multiply like the elements of the group. Here `M` is the von Neumann algebra
of the affine group of the rational line and `N` consists of the fixed points of its
automorphism of order two that changes the sign of the translations by the maps `x ↦ a x + b`
with `a < 0`; the object `X` is `N` with the right action twisted by the conjugation by a unit
of `M` that normalises `N`. -/
theorem exists_isIIOneFactor_tensor_twisted :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (h : N.toSubalgebra ≤ M.toSubalgebra),
        N.IsIIOneFactor ∧ M.IsIIOneFactor ∧
        ∃ X : BimodCatB ℂ ↥N.toSubalgebra,
          Nonempty (𝟙_ (BimodCatB ℂ ↥N.toSubalgebra) ⊞ X ≅
            algBimod (Subalgebra.inclusion h) (Subalgebra.inclusion h)) ∧
          IsEmpty (X ≅ 𝟙_ (BimodCatB ℂ ↥N.toSubalgebra)) ∧
          Nonempty ((X ⊗ X : BimodCatB ℂ ↥N.toSubalgebra) ≅ 𝟙_ (BimodCatB ℂ ↥N.toSubalgebra)) := by
  obtain ⟨u, h1, h2, h3, h4, h5⟩ := GroupVonNeumann.exists_unit_comap_fixedVN_posAffine
  exact ⟨GroupVonNeumann.GroupL2 (ℚ ≃ᵃ[ℚ] ℚ), inferInstance, inferInstance, inferInstance,
    GroupVonNeumann.fixedVN GroupVonNeumann.posAffine, GroupVonNeumann.groupVN ⊤,
    GroupVonNeumann.fixedVN_le _,
    GroupVonNeumann.isIIOneFactor_fixedVN_posAffine, GroupVonNeumann.isIIOneFactor_groupVN_affine,
    BimodCatB.exists_of_normalizing_unit (GroupVonNeumann.fixedVN_le GroupVonNeumann.posAffine)
      GroupVonNeumann.isSimpleRing_comap_fixedVN_posAffine u h1 h2 h3 h4 h5⟩

end TypeIIOne

end BimodCatSanity

end Subfactor
