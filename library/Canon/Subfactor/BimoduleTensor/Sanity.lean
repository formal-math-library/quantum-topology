import Canon.Subfactor.BimoduleTensor
import Canon.Lemmas.Subfactor.BimoduleTensor
import Canon.Lemmas.Subfactor.BimoduleConjugate
import Canon.Lemmas.Subfactor.BimoduleInduction
import Canon.Lemmas.Subfactor.BimoduleTensorPower
import Canon.Lemmas.Subfactor.BimoduleTwist
import Canon.Morita.RelativeTensor
import Canon.Subfactor.Witnesses.IndexTwoSubgroup
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Monoidal.Internal.Module

/-!
# Tests for the tensor product of bimodules

The tensor product `X ⊗_B Y` satisfies its defining relation and its universal property, carries
the expected action on both sides, is associative and unital, and takes the expected values: over
the ground ring it is Mathlib's tensor product, over any algebra it is Mathlib's tensor product of
bimodule objects and `Morita.Bimodule.tensor`, it vanishes for bimodules supported on
complementary idempotents, twisted bimodules multiply like the endomorphisms that twist them, and
`M ⊗_N M` is the tensor power of the algebra `M` over its subalgebra `N`, which is not finitely
generated when `M` is not; each tensor power tensored over `N` with `M` is the tensor power with
one more factor. Tensoring with the algebra restricts the action to a subalgebra, Frobenius
reciprocity `Hom (V ⊗_B B, W) ≃ Hom (V, W ⊗_C B)` holds for a Frobenius extension `C → B` but
fails for the polynomials over the ground ring, and conjugation reverses tensor products. For a
factor `N` of type II₁ inside a crossed product `M` of `N` by the group with two elements, also a
factor of type II₁, the bimodule `M` over `N` is the sum of `N` and of a twisted bimodule `N_θ`
that is not isomorphic to `N`, the bimodule `N_θ ⊗_N N_θ` is isomorphic to `N`, and Frobenius
reciprocity holds for `N ≤ M`.
-/

namespace Subfactor

namespace BimoduleTensorSanity

open CategoryTheory TensorProduct MulOpposite ModuleCat.Algebra

universe w u

section General

variable {k : Type w} [CommRing k] {A B C D : Type u} [Ring A] [Ring B] [Ring C] [Ring D]
  [Algebra k A] [Algebra k B] [Algebra k C] [Algebra k D]

/-! ### The defining relation, the two actions and the universal property -/

/-- The defining relation: an element of the middle algebra moves across the tensor sign. -/
theorem tmul_smul_middle (X : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)) (Y : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ))
    (x : X) (b : B) (y : Y) :
    bimodTensor.tmul (((1 : A) ⊗ₜ[k] op b) • x) y =
      bimodTensor.tmul x ((b ⊗ₜ[k] (1 : Cᵐᵒᵖ)) • y) :=
  bimodTensor.tmul_balanced x b y

/-- The outer actions: `a [x ⊗ y] c = [(a x) ⊗ (y c)]`. -/
theorem smul_tmul_outer (X : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)) (Y : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ))
    (a : A) (c : C) (x : X) (y : Y) :
    (a ⊗ₜ[k] op c) • bimodTensor.tmul x y =
      bimodTensor.tmul ((a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • x) (((1 : B) ⊗ₜ[k] op c) • y) :=
  bimodTensor.smul_tmul a (op c) x y

/-- The classes of pure tensors generate the tensor product as an additive group. -/
theorem closure_range_tmul (X : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)) (Y : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ)) :
    AddSubgroup.closure (Set.range fun p : X × Y => bimodTensor.tmul p.1 p.2) = ⊤ := by
  have key : ∀ t : bimodTensor X Y,
      t ∈ AddSubgroup.closure (Set.range fun p : X × Y => bimodTensor.tmul p.1 p.2) := by
    intro t
    induction t using bimodTensor.induction with
    | h x y => exact AddSubgroup.subset_closure ⟨(x, y), rfl⟩
    | hadd s t hs ht => exact add_mem hs ht
  exact eq_top_iff.mpr fun t _ => key t

/-- The universal property: a bilinear map `f` on `X × Y` with `f (x b) y = f x (b y)` factors
through `X ⊗_B Y` in exactly one way. -/
theorem existsUnique_lift (X : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)) (Y : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ))
    (P : Type u) [AddCommGroup P] [Module k P] (f : X →ₗ[k] Y →ₗ[k] P)
    (hf : ∀ (x : X) (b : B) (y : Y),
      f (((1 : A) ⊗ₜ[k] op b) • x) y = f x ((b ⊗ₜ[k] (1 : Cᵐᵒᵖ)) • y)) :
    ∃! g : bimodTensor X Y →ₗ[k] P, ∀ x y, g (bimodTensor.tmul x y) = f x y :=
  ⟨bimodTensor.liftK f hf, bimodTensor.liftK_tmul f hf, fun _ hg =>
    bimodTensor.ext_k fun x y => (hg x y).trans (bimodTensor.liftK_tmul f hf x y).symm⟩

/-- A tensor product vanishes when an element `e` of the middle algebra fixes `X` and kills
`Y`. -/
theorem eq_zero_of_orthogonal (X : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)) (Y : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ))
    (e : B) (hX : ∀ x : X, ((1 : A) ⊗ₜ[k] op e) • x = x)
    (hY : ∀ y : Y, (e ⊗ₜ[k] (1 : Cᵐᵒᵖ)) • y = 0) (t : bimodTensor X Y) : t = 0 := by
  induction t using bimodTensor.induction with
  | h x y => rw [← hX x, bimodTensor.tmul_balanced, hY, bimodTensor.tmul_zero]
  | hadd s t hs ht => rw [hs, ht, add_zero]

/-! ### Associativity, units and functoriality -/

/-- The left unit law with its formula: `A ⊗_A X ≅ X`, `[a ⊗ x] ↦ a x`. -/
theorem regular_tensor (X : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)) :
    ∃ e : bimodTensor (regularBimod k A) X ≅ X, ∀ (a : A) (x : X),
      e.hom.hom (bimodTensor.tmul (regularBimod.equiv k A a) x) = (a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • x :=
  ⟨bimodTensor.leftUnitorIso X, fun a x => by
    show (bimodTensor.leftUnitorHom X).hom _ = _
    rw [bimodTensor.leftUnitorHom_tmul, AddEquiv.symm_apply_apply]⟩

/-- The right unit law with its formula: `X ⊗_B B ≅ X`, `[x ⊗ b] ↦ x b`. -/
theorem tensor_regular (X : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)) :
    ∃ e : bimodTensor X (regularBimod k B) ≅ X, ∀ (x : X) (b : B),
      e.hom.hom (bimodTensor.tmul x (regularBimod.equiv k B b)) = ((1 : A) ⊗ₜ[k] op b) • x :=
  ⟨bimodTensor.rightUnitorIso X, fun x b => by
    show (bimodTensor.rightUnitorHom X).hom _ = _
    rw [bimodTensor.rightUnitorHom_tmul, AddEquiv.symm_apply_apply]⟩

/-- Associativity with its formula: `(X ⊗_B Y) ⊗_C Z ≅ X ⊗_B (Y ⊗_C Z)`. -/
theorem tensor_assoc (X : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)) (Y : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ))
    (Z : ModuleCat.{u} (C ⊗[k] Dᵐᵒᵖ)) :
    ∃ e : bimodTensor (bimodTensor X Y) Z ≅ bimodTensor X (bimodTensor Y Z),
      ∀ (x : X) (y : Y) (z : Z),
        e.hom.hom (bimodTensor.tmul (bimodTensor.tmul x y) z) =
          bimodTensor.tmul x (bimodTensor.tmul y z) :=
  ⟨bimodTensor.assocIso X Y Z, bimodTensor.assocHom_tmul X Y Z⟩

/-- Functoriality: bimodule maps `f` and `g` induce `[x ⊗ y] ↦ [f x ⊗ g y]`. -/
theorem exists_map {X X' : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)} {Y Y' : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ)}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    ∃! h : bimodTensor X Y ⟶ bimodTensor X' Y',
      ∀ (x : X) (y : Y), h.hom (bimodTensor.tmul x y) = bimodTensor.tmul (f.hom x) (g.hom y) :=
  ⟨bimodTensor.map f g, bimodTensor.map_tmul f g, fun _ hh =>
    bimodTensor.hom_ext fun x y => (hh x y).trans (bimodTensor.map_tmul f g x y).symm⟩

/-- The regular bimodule tensored with itself is not zero: the class of `1 ⊗ 1` does not
vanish. -/
theorem tmul_one_one_ne_zero [Nontrivial A] :
    bimodTensor.tmul (regularBimod.equiv k A 1) (regularBimod.equiv k A 1) ≠
      (0 : bimodTensor (regularBimod k A) (regularBimod k A)) := by
  intro h
  have h1 := congrArg (fun t => (regularBimod.equiv k A).symm
    ((bimodTensor.leftUnitorHom (regularBimod k A)).hom t)) h
  simp only [bimodTensor.leftUnitorHom_tmul, AddEquiv.symm_apply_apply, map_zero,
    regularBimod.equiv_symm_smul, MulOpposite.unop_one, mul_one] at h1
  exact one_ne_zero h1

/-- Bimodules twisted by endomorphisms multiply like the endomorphisms. With `A_σ` the algebra
`A` whose right action is twisted by `σ`, `A_σ ⊗_A A_τ ≅ A_{σ ∘ τ}` by `[x ⊗ y] ↦ x * σ y`. -/
theorem twisted_tensor (σ τ : A →ₐ[k] A) :
    ∃ e : bimodTensor (algBimod (AlgHom.id k A) σ) (algBimod (AlgHom.id k A) τ) ≅
        algBimod (AlgHom.id k A) (σ.comp τ),
      ∀ x y : A, e.hom.hom (bimodTensor.tmul (algBimod.equiv (AlgHom.id k A) σ x)
          (algBimod.equiv (AlgHom.id k A) τ y)) =
        algBimod.equiv (AlgHom.id k A) (σ.comp τ) (x * σ y) :=
  ⟨algBimod.twistIso σ τ, fun x y => by
    show (algBimod.twistHom σ τ).hom _ = _
    rw [algBimod.twistHom_tmul, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]⟩

/-! ### Restriction of the right action and Frobenius reciprocity -/

/-- Tensoring with the algebra restricts the action. For a map of algebras `g : C → B` and an
`A`-`B`-bimodule `X`, the tensor product over `B` of `X` with `B`, as a `B`-`C`-bimodule, is `X`
with the right action restricted along `g`: the class of `x ⊗ b` corresponds to `x b`. -/
theorem tensor_algBimod (X : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)) (g : C →ₐ[k] B) :
    ∃ e : bimodTensor X (algBimod (AlgHom.id k B) g) ≃+ X,
      (∀ (x : X) (b : B), e (bimodTensor.tmul x (algBimod.equiv (AlgHom.id k B) g b)) =
        ((1 : A) ⊗ₜ[k] op b) • x) ∧
      ∀ (a : A) (c : C) (t : bimodTensor X (algBimod (AlgHom.id k B) g)),
        e ((a ⊗ₜ[k] op c) • t) = (a ⊗ₜ[k] op (g c)) • e t := by
  refine ⟨(bimodTensor.restrictRightIso X g).toLinearEquiv.toAddEquiv.trans
    (restrictBimod.equiv (AlgHom.id k A) g X).symm, fun x b => ?_, fun a c t => ?_⟩
  · rw [AddEquiv.trans_apply]
    change (restrictBimod.equiv (AlgHom.id k A) g X).symm
      ((bimodTensor.restrictRightHom X g).hom
        (bimodTensor.tmul x (algBimod.equiv (AlgHom.id k B) g b))) = _
    rw [bimodTensor.restrictRightHom_tmul, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  · rw [AddEquiv.trans_apply, AddEquiv.trans_apply]
    change (restrictBimod.equiv (AlgHom.id k A) g X).symm
      ((bimodTensor.restrictRightHom X g).hom ((a ⊗ₜ[k] op c) • t)) =
      (a ⊗ₜ[k] op (g c)) • (restrictBimod.equiv (AlgHom.id k A) g X).symm
        ((bimodTensor.restrictRightHom X g).hom t)
    rw [map_smul, restrictBimod.equiv_symm_smul]
    rfl

/-- Frobenius reciprocity. Let `g : C → B` be a map of algebras, `E : B → C` a map of
bimodules over `C` and `x`, `y` finite families in `B` with
`∑ i, x i * E (y i * b) = b = ∑ i, E (b * x i) * y i` for all `b`. For an `A`-`B`-bimodule `V`
and an `A`-`C`-bimodule `W`, the morphisms `V ⊗_B B ⟶ W` of `A`-`C`-bimodules correspond
linearly to the morphisms `V ⟶ W ⊗_C B` of `A`-`B`-bimodules: `φ` corresponds to
`v ↦ ∑ i, [φ [v (x i) ⊗ 1] ⊗ y i]`. -/
theorem frobenius_reciprocity (g : C →ₐ[k] B) (E : B →ₗ[k] C)
    (hE : ∀ c b c', E (g c * b * g c') = c * E b * c') {ι : Type*} [Fintype ι] (x y : ι → B)
    (hx : ∀ b, ∑ i, x i * g (E (y i * b)) = b) (hy : ∀ b, ∑ i, g (E (b * x i)) * y i = b)
    (V : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)) (W : ModuleCat.{u} (A ⊗[k] Cᵐᵒᵖ)) :
    ∃ e : (bimodTensor V (algBimod (AlgHom.id k B) g) ⟶ W) ≃ₗ[k]
        (V ⟶ bimodTensor W (algBimod g (AlgHom.id k B))),
      ∀ (φ : bimodTensor V (algBimod (AlgHom.id k B) g) ⟶ W) (v : V),
        (e φ).hom v = ∑ i, bimodTensor.tmul
          (φ.hom (bimodTensor.tmul (((1 : A) ⊗ₜ[k] op (x i)) • v)
            (algBimod.equiv (AlgHom.id k B) g 1)))
          (algBimod.equiv g (AlgHom.id k B) (y i)) := by
  have hE₁ : ∀ c b, E (g c * b) = c * E b := fun c b => by
    simpa using hE c b 1
  have hE₂ : ∀ b c, E (b * g c) = E b * c := fun b c => by
    simpa using hE 1 b c
  exact ⟨bimodTensor.frobeniusEquiv g E x y V W hE₁ hE₂ hx hy,
    bimodTensor.frobeniusEquiv_apply g E x y V W hE₁ hE₂ hx hy⟩

/-- Frobenius reciprocity fails for an extension of infinite rank. Let `B` be the algebra of
polynomials over a nontrivial commutative ring `k`, let `V` be `k` as a `k`-`B`-bimodule on
which the variable acts by zero, and let `W` be `k` as a bimodule over itself. Then there is a
morphism `V ⊗_B B ⟶ W` of `k`-`k`-bimodules that is not zero, while every morphism
`V ⟶ W ⊗_k B` of `k`-`B`-bimodules is zero. -/
theorem exists_hom_ne_zero_polynomial (k : Type u) [CommRing k] [Nontrivial k] :
    ∃ (V : ModuleCat.{u} (k ⊗[k] (Polynomial k)ᵐᵒᵖ)) (W : ModuleCat.{u} (k ⊗[k] kᵐᵒᵖ)),
      (∃ φ : bimodTensor V
          (algBimod (AlgHom.id k (Polynomial k)) (Algebra.ofId k (Polynomial k))) ⟶ W, φ ≠ 0) ∧
      ∀ ψ : V ⟶ bimodTensor W
          (algBimod (Algebra.ofId k (Polynomial k)) (AlgHom.id k (Polynomial k))), ψ = 0 := by
  let ev : Polynomial k →ₐ[k] k := Polynomial.aeval (0 : k)
  let g : k →ₐ[k] Polynomial k := Algebra.ofId k (Polynomial k)
  have hev : ∀ c : k, ev (g c) = c := fun c => by
    show Polynomial.aeval (0 : k) (algebraMap k (Polynomial k) c) = c
    rw [Polynomial.algebraMap_apply, Polynomial.aeval_C]
    rfl
  refine ⟨algBimod (AlgHom.id k k) ev, regularBimod k k, ?_, fun ψ => ?_⟩
  · -- the identity of `k`, from `V` restricted to `k` to `W`
    let φ₀ : (restrictBimod (AlgHom.id k k) g).obj (algBimod (AlgHom.id k k) ev) ⟶
        regularBimod k k :=
      bimodTensor.homOfPure
        (((regularBimod.equiv k k).toAddMonoidHom.comp
          (algBimod.equiv (AlgHom.id k k) ev).symm.toAddMonoidHom).comp
          (restrictBimod.equiv (AlgHom.id k k) g _).symm.toAddMonoidHom)
        (fun a c x => by
          simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
          rw [restrictBimod.equiv_symm_smul, algBimod.equiv_symm_smul, regularBimod.smul_equiv,
            MulOpposite.unop_op, hev, AlgHom.id_apply]
          rfl)
    refine ⟨(bimodTensor.restrictRightIso (algBimod (AlgHom.id k k) ev) g).hom ≫ φ₀, fun h => ?_⟩
    have h0 : φ₀ = 0 := by
      rw [← cancel_epi (bimodTensor.restrictRightIso (algBimod (AlgHom.id k k) ev) g).hom, h,
        Limits.comp_zero]
    have h1 := congrArg (fun f => (regularBimod.equiv k k).symm (f.hom
      (restrictBimod.equiv (AlgHom.id k k) g _ (algBimod.equiv (AlgHom.id k k) ev 1)))) h0
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero] at h1
    exact one_ne_zero (α := k) (by
      rw [← h1]
      show (1 : k) = (regularBimod.equiv k k).symm (regularBimod.equiv k k
        ((algBimod.equiv (AlgHom.id k k) ev).symm ((restrictBimod.equiv (AlgHom.id k k) g _).symm
          (restrictBimod.equiv (AlgHom.id k k) g _ (algBimod.equiv (AlgHom.id k k) ev 1)))))
      rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply])
  · -- a morphism `V ⟶ B` of right modules over `B` takes values killed by the variable
    have key : ∀ χ : algBimod (AlgHom.id k k) ev ⟶ algBimod g (AlgHom.id k (Polynomial k)),
        χ = 0 := by
      intro χ
      ext v
      obtain ⟨c, rfl⟩ := (algBimod.equiv (AlgHom.id k k) ev).surjective v
      obtain ⟨p, hp⟩ := (algBimod.equiv g (AlgHom.id k (Polynomial k))).surjective
        (χ.hom (algBimod.equiv (AlgHom.id k k) ev c))
      have h1 : ((1 : k) ⊗ₜ[k] op (Polynomial.X : Polynomial k)) •
          algBimod.equiv (AlgHom.id k k) ev c = 0 := by
        rw [algBimod.smul_equiv, MulOpposite.unop_op]
        show algBimod.equiv (AlgHom.id k k) ev (_ * Polynomial.aeval (0 : k) Polynomial.X) = 0
        rw [Polynomial.aeval_X, mul_zero, map_zero]
      have h2 := congrArg χ.hom h1
      rw [map_smul, map_zero, ← hp, algBimod.smul_equiv, MulOpposite.unop_op, map_one,
        one_mul, AlgHom.id_apply] at h2
      have h3 : p * Polynomial.X = 0 := by
        have := (algBimod.equiv g (AlgHom.id k (Polynomial k))).injective
          (h2.trans (map_zero _).symm)
        exact this
      have h4 : p = 0 := Polynomial.isRegular_X.right (by
        show p * Polynomial.X = 0 * Polynomial.X
        rw [h3, zero_mul])
      rw [ModuleCat.hom_zero, LinearMap.zero_apply, ← hp, h4, map_zero]
    have h := key (ψ ≫ (bimodTensor.leftUnitorIso (algBimod g (AlgHom.id k (Polynomial k)))).hom)
    rw [← cancel_mono (bimodTensor.leftUnitorIso (algBimod g (AlgHom.id k (Polynomial k)))).hom,
      h, Limits.zero_comp]

/-- The tensor powers are infinite dimensional. For a map of algebras `f : A → R`, the
multiplication `[x ⊗ y] ↦ x y` maps `R ⊗_A R` onto `R`; so if `R` is not finitely generated as
a module over the ground ring, neither is `R ⊗_A R`. -/
theorem not_finite_tensor_algBimod {R : Type u} [Ring R] [Algebra k R] (f : A →ₐ[k] R)
    (h : ¬ Module.Finite k R) :
    ¬ Module.Finite k
      (bimodTensor (algBimod (AlgHom.id k R) f) (algBimod f (AlgHom.id k R))) := by
  intro hfin
  let m : algBimod (AlgHom.id k R) f →ₗ[k] algBimod f (AlgHom.id k R) →ₗ[k] R :=
    LinearMap.mk₂ k
      (fun x y => (algBimod.equiv (AlgHom.id k R) f).symm x *
        (algBimod.equiv f (AlgHom.id k R)).symm y)
      (fun x x' y => by rw [map_add, add_mul])
      (fun c x y => by rw [algBimod.equiv_symm_base_smul, smul_mul_assoc])
      (fun x y y' => by rw [map_add, mul_add])
      (fun c x y => by rw [algBimod.equiv_symm_base_smul, mul_smul_comm])
  let μ : bimodTensor (algBimod (AlgHom.id k R) f) (algBimod f (AlgHom.id k R)) →ₗ[k] R :=
    bimodTensor.liftK m (fun x a y => by
      show (algBimod.equiv (AlgHom.id k R) f).symm _ * (algBimod.equiv f (AlgHom.id k R)).symm y =
        (algBimod.equiv (AlgHom.id k R) f).symm x * (algBimod.equiv f (AlgHom.id k R)).symm _
      rw [algBimod.equiv_symm_smul, algBimod.equiv_symm_smul]
      simp [mul_assoc])
  have hμ : Function.Surjective μ := fun r =>
    ⟨bimodTensor.tmul (algBimod.equiv (AlgHom.id k R) f r) (algBimod.equiv f (AlgHom.id k R) 1),
      by
        show bimodTensor.liftK m _ _ = r
        rw [bimodTensor.liftK_tmul]
        show (algBimod.equiv (AlgHom.id k R) f).symm _ *
          (algBimod.equiv f (AlgHom.id k R)).symm _ = r
        rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, mul_one]⟩
  exact h (Module.Finite.of_surjective μ hμ)

/-! ### Values -/

/-- Over the ground ring the right action of a scalar is its action as a scalar. -/
theorem tmul_op_smul (k : Type u) [CommRing k] {A : Type u} [Ring A] [Algebra k A]
    (X : ModuleCat.{u} (A ⊗[k] kᵐᵒᵖ)) (c : k) (x : X) :
    ((1 : A) ⊗ₜ[k] op c) • x = c • x :=
  bimodTensor.op_base_smul X c x

/-- Over the ground ring the left action of a scalar is its action as a scalar. -/
theorem smul_tmul_one (k : Type u) [CommRing k] {C : Type u} [Ring C] [Algebra k C]
    (Y : ModuleCat.{u} (k ⊗[k] Cᵐᵒᵖ)) (c : k) (y : Y) :
    (c ⊗ₜ[k] (1 : Cᵐᵒᵖ)) • y = c • y :=
  bimodTensor.base_tmul_one_smul Y c y

/-- When the middle algebra is the ground ring, the tensor product of bimodules is the tensor
product of modules over that commutative ring, Mathlib's `X ⊗[k] Y`. -/
theorem baseRing_value (k : Type u) [CommRing k] {A C : Type u} [Ring A] [Ring C] [Algebra k A]
    [Algebra k C] (X : ModuleCat.{u} (A ⊗[k] kᵐᵒᵖ)) (Y : ModuleCat.{u} (k ⊗[k] Cᵐᵒᵖ)) :
    ∃ e : bimodTensor X Y ≃ₗ[k] X ⊗[k] Y, ∀ x y, e (bimodTensor.tmul x y) = x ⊗ₜ[k] y :=
  ⟨bimodTensor.baseEquiv X Y, bimodTensor.baseEquiv_tmul X Y⟩

/-- The construction is the tensor product `Morita.Bimodule.tensor` of bimodules given by their
two actions, with the same classes of pure tensors. -/
theorem moritaTensor_value (X : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)) (Y : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ))
    (s : Morita.Bimodule k A B X) (t : Morita.Bimodule k B C Y)
    (hs : ∀ (a : A) (b : B) (x : X), s.lsmul a (s.rsmul (op b) x) = (a ⊗ₜ[k] op b) • x)
    (ht : ∀ (b : B) (c : C) (y : Y), t.lsmul b (t.rsmul (op c) y) = (b ⊗ₜ[k] op c) • y) :
    ∃ e : bimodTensor X Y ≃ₗ[k] Morita.Bimodule.Tensor s t,
      (∀ x y, e (bimodTensor.tmul x y) = Morita.Bimodule.tmul s t x y) ∧
      ∀ (a : A) (c : C) (z : bimodTensor X Y),
        e ((a ⊗ₜ[k] op c) • z) = (s.tensor t).lsmul a ((s.tensor t).rsmul (op c) (e z)) := by
  have hsr (b : B) (x : X) : s.rsmul (op b) x = ((1 : A) ⊗ₜ[k] op b) • x := by
    simpa using hs 1 b x
  have hsl (a : A) (x : X) : s.lsmul a x = (a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • x := by
    simpa using hs a 1 x
  have htr (c : C) (y : Y) : t.rsmul (op c) y = ((1 : B) ⊗ₜ[k] op c) • y := by
    simpa using ht 1 c y
  have htl (b : B) (y : Y) : t.lsmul b y = (b ⊗ₜ[k] (1 : Cᵐᵒᵖ)) • y := by
    simpa using ht b 1 y
  let f : bimodTensor X Y →ₗ[k] Morita.Bimodule.Tensor s t :=
    bimodTensor.liftK (Morita.Bimodule.tmul s t) fun x b y => by
      rw [← hsr, ← htl, Morita.Bimodule.tmul_rsmul]
  have hf (x : X) (y : Y) : f (bimodTensor.tmul x y) = Morita.Bimodule.tmul s t x y :=
    bimodTensor.liftK_tmul _ _ x y
  let g : Morita.Bimodule.Tensor s t →ₗ[k] bimodTensor X Y :=
    Morita.Bimodule.Tensor.lift (bimodTensor.tmulₗ X Y) fun b x y => by
      rw [hsr, htl]
      exact bimodTensor.tmul_balanced x b y
  refine ⟨LinearEquiv.ofLinearMap f g (Morita.Bimodule.Tensor.ext (LinearMap.ext₂ hf))
    (bimodTensor.ext_k fun x y => congrArg g (hf x y)), hf, fun a c z => ?_⟩
  change f _ = (s.tensor t).lsmul a ((s.tensor t).rsmul (op c) (f z))
  induction z using bimodTensor.induction with
  | h x y =>
    rw [bimodTensor.smul_tmul, hf, hf, Morita.Bimodule.tensor_rsmul_tmul,
      Morita.Bimodule.tensor_lsmul_tmul, hsl, htr]
  | hadd z w hz hw => rw [smul_add, map_add, map_add, hz, hw, map_add, map_add]

/-- A computed value: over `B = k × k`, the bimodule `k` on which `B` acts on the right through
its first factor, tensored with the bimodule `k` on which `B` acts on the left through its
second factor, is zero. -/
theorem fst_tensor_snd (k : Type u) [CommRing k] :
    Subsingleton (bimodTensor (algBimod (AlgHom.id k k) (AlgHom.fst k k k))
      (algBimod (AlgHom.snd k k k) (AlgHom.id k k))) := by
  refine ⟨fun s t => ?_⟩
  have key : ∀ t : bimodTensor (algBimod (AlgHom.id k k) (AlgHom.fst k k k))
      (algBimod (AlgHom.snd k k k) (AlgHom.id k k)), t = 0 := by
    intro t
    induction t using bimodTensor.induction with
    | h x y =>
      obtain ⟨x, rfl⟩ := (algBimod.equiv (AlgHom.id k k) (AlgHom.fst k k k)).surjective x
      obtain ⟨y, rfl⟩ := (algBimod.equiv (AlgHom.snd k k k) (AlgHom.id k k)).surjective y
      have hx : algBimod.equiv (AlgHom.id k k) (AlgHom.fst k k k) x =
          ((1 : k) ⊗ₜ[k] op ((1, 0) : k × k)) •
            algBimod.equiv (AlgHom.id k k) (AlgHom.fst k k k) x := by
        rw [algBimod.smul_equiv]
        simp
      rw [hx, bimodTensor.tmul_balanced, algBimod.smul_equiv]
      simp [bimodTensor.tmul_zero]
    | hadd s t hs ht => rw [hs, ht, add_zero]
  rw [key s, key t]

/-- The tensor product over `B` is not the tensor product over the ground ring: in the example
above the class map from `X ⊗[k] Y` is not injective. -/
theorem mk_not_injective (k : Type u) [CommRing k] [Nontrivial k] :
    ¬ Function.Injective (bimodTensor.mk (algBimod (AlgHom.id k k) (AlgHom.fst k k k))
      (algBimod (AlgHom.snd k k k) (AlgHom.id k k))) := by
  intro hinj
  have := fst_tensor_snd k
  have h0 : (algBimod.equiv (AlgHom.id k k) (AlgHom.fst k k k) 1) ⊗ₜ[k]
      (algBimod.equiv (AlgHom.snd k k k) (AlgHom.id k k) 1) = 0 :=
    hinj (Subsingleton.elim _ _)
  let φ : algBimod (AlgHom.id k k) (AlgHom.fst k k k) →ₗ[k]
      algBimod (AlgHom.snd k k k) (AlgHom.id k k) →ₗ[k] k :=
    LinearMap.mk₂ k (fun x y => (algBimod.equiv (AlgHom.id k k) (AlgHom.fst k k k)).symm x *
        (algBimod.equiv (AlgHom.snd k k k) (AlgHom.id k k)).symm y)
      (fun x x' y => by rw [map_add, add_mul])
      (fun c x y => by rw [algBimod.equiv_symm_base_smul, smul_mul_assoc])
      (fun x y y' => by rw [map_add, mul_add])
      (fun c x y => by rw [algBimod.equiv_symm_base_smul, mul_smul_comm])
  have h1 := congrArg (TensorProduct.lift φ) h0
  simp [φ] at h1

end General

/-! ### Mathlib's bimodule objects -/

section Bimod

open Limits ModuleCat.MonModuleEquivalenceAlgebra

variable {k : Type u} [CommRing k] {A B C : Type u} [Ring A] [Ring B] [Ring C]
  [Algebra k A] [Algebra k B] [Algebra k C]

/-- The unit of the left algebra acts as the identity on a bimodule object. -/
theorem actLeft_one (P : Bimod (inverse.obj (AlgCat.of k A)) (inverse.obj (AlgCat.of k B)))
    (x : P.X) : P.actLeft ((1 : A) ⊗ₜ[k] x) = x := by
  have h : P.actLeft (algebraMap k A 1 ⊗ₜ[k] x) = (1 : k) • x :=
    congrArg (fun f => f.hom ((1 : k) ⊗ₜ[k] x)) P.one_actLeft
  rwa [map_one, one_smul] at h

/-- The unit of the right algebra acts as the identity on a bimodule object. -/
theorem actRight_one (P : Bimod (inverse.obj (AlgCat.of k A)) (inverse.obj (AlgCat.of k B)))
    (x : P.X) : P.actRight (x ⊗ₜ[k] (1 : B)) = x := by
  have h : P.actRight (x ⊗ₜ[k] algebraMap k B 1) = (1 : k) • x :=
    congrArg (fun f => f.hom (x ⊗ₜ[k] (1 : k))) P.actRight_one
  rwa [map_one, one_smul] at h

/-- The construction is Mathlib's tensor product of bimodule objects, `Bimod.tensorBimod`, in the
category of modules over the ground ring: if the bimodules `X` and `Y` correspond to the bimodule
objects `P` and `Q`, then `X ⊗_B Y` corresponds to the tensor product of `P` and `Q`. -/
theorem tensorBimod_value
    (P : Bimod (inverse.obj (AlgCat.of k A)) (inverse.obj (AlgCat.of k B)))
    (Q : Bimod (inverse.obj (AlgCat.of k B)) (inverse.obj (AlgCat.of k C)))
    (X : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)) (Y : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ))
    (eX : X ≃ₗ[k] P.X) (eY : Y ≃ₗ[k] Q.X)
    (hX : ∀ (a : A) (b : B) (x : X),
      eX ((a ⊗ₜ[k] op b) • x) = P.actLeft (a ⊗ₜ[k] P.actRight (eX x ⊗ₜ[k] b)))
    (hY : ∀ (b : B) (c : C) (y : Y),
      eY ((b ⊗ₜ[k] op c) • y) = Q.actLeft (b ⊗ₜ[k] Q.actRight (eY y ⊗ₜ[k] c))) :
    ∃ e : bimodTensor X Y ≃ₗ[k] (P.tensorBimod Q).X,
      ∀ (a : A) (c : C) (t : bimodTensor X Y), e ((a ⊗ₜ[k] op c) • t) =
        (P.tensorBimod Q).actLeft (a ⊗ₜ[k] (P.tensorBimod Q).actRight (e t ⊗ₜ[k] c)) := by
  have hXr (b : B) (x : X) : eX (((1 : A) ⊗ₜ[k] op b) • x) = P.actRight (eX x ⊗ₜ[k] b) :=
    (hX 1 b x).trans (actLeft_one P _)
  have hYl (b : B) (y : Y) : eY ((b ⊗ₜ[k] (1 : Cᵐᵒᵖ)) • y) = Q.actLeft (b ⊗ₜ[k] eY y) :=
    (hY b 1 y).trans (congrArg (fun z => Q.actLeft (b ⊗ₜ[k] z)) (actRight_one Q _))
  -- the class map onto the tensor product of `P` and `Q`
  let r := MonoidalCategory.whiskerRight P.actRight Q.X
  let l := (MonoidalCategory.associator _ _ _).hom ≫ MonoidalCategory.whiskerLeft P.X Q.actLeft
  let p : MonoidalCategory.tensorObj P.X Q.X ⟶ (P.tensorBimod Q).X := coequalizer.π r l
  have hp (x : P.X) (b : B) (y : Q.X) :
      p (P.actRight (x ⊗ₜ[k] b) ⊗ₜ[k] y) = p (x ⊗ₜ[k] Q.actLeft (b ⊗ₜ[k] y)) :=
    congrArg (fun f => f.hom ((x ⊗ₜ[k] b) ⊗ₜ[k] y)) (coequalizer.condition r l)
  let f : bimodTensor X Y →ₗ[k] (P.tensorBimod Q).X := bimodTensor.liftK
    (((TensorProduct.mk k P.X Q.X).compl₁₂ eX.toLinearMap eY.toLinearMap).compr₂ p.hom)
    (fun x b y => (congrArg (fun z => p (z ⊗ₜ[k] eY y)) (hXr b x)).trans
      ((hp _ _ _).trans (congrArg (fun z => p (eX x ⊗ₜ[k] z)) (hYl b y)).symm))
  have hf (x : X) (y : Y) : f (bimodTensor.tmul x y) = p (eX x ⊗ₜ[k] eY y) :=
    bimodTensor.liftK_tmul _ _ x y
  -- its inverse
  let g₀ : P.X ⊗[k] Q.X →ₗ[k] bimodTensor X Y :=
    TensorProduct.lift ((bimodTensor.tmulₗ X Y).compl₁₂ eX.symm.toLinearMap eY.symm.toLinearMap)
  have hg₀ (x : X) (y : Y) : g₀ (eX x ⊗ₜ[k] eY y) = bimodTensor.tmul x y :=
    congrArg₂ bimodTensor.tmul (eX.symm_apply_apply x) (eY.symm_apply_apply y)
  let g : (P.tensorBimod Q).X ⟶ ModuleCat.of k (bimodTensor X Y) :=
    coequalizer.desc (ModuleCat.ofHom g₀) (ModuleCat.hom_ext (TensorProduct.ext_threefold
      fun x b y => by
        obtain ⟨x, rfl⟩ := eX.surjective x
        obtain ⟨y, rfl⟩ := eY.surjective y
        exact (congrArg (fun z => g₀ (z ⊗ₜ[k] eY y)) (hXr b x).symm).trans ((hg₀ _ _).trans
          ((bimodTensor.tmul_balanced _ _ _).trans ((hg₀ _ _).symm.trans
            (congrArg (fun z => g₀ (eX x ⊗ₜ[k] z)) (hYl b y)))))))
  have hg (x : X) (y : Y) : g.hom (p.hom (eX x ⊗ₜ[k] eY y)) = bimodTensor.tmul x y :=
    (congrArg (fun f => f.hom (eX x ⊗ₜ[k] eY y))
      (coequalizer.π_desc (ModuleCat.ofHom g₀) _)).trans (hg₀ x y)
  have hfg : g ≫ ModuleCat.ofHom f = 𝟙 _ := by
    refine coequalizer.hom_ext (ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_))
    obtain ⟨x, rfl⟩ := eX.surjective x
    obtain ⟨y, rfl⟩ := eY.surjective y
    exact (congrArg f (hg x y)).trans (hf x y)
  refine ⟨LinearEquiv.ofLinearMap f g.hom (congrArg ModuleCat.Hom.hom hfg)
    (bimodTensor.ext_k fun x y => (congrArg g.hom (hf x y)).trans (hg x y)), fun a c t => ?_⟩
  change f _ = (P.tensorBimod Q).actLeft (a ⊗ₜ[k] (P.tensorBimod Q).actRight (f t ⊗ₜ[k] c))
  induction t using bimodTensor.induction with
  | h x y =>
    have hXl : eX ((a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • x) = P.actLeft (a ⊗ₜ[k] eX x) :=
      (hX a 1 x).trans (congrArg (fun z => P.actLeft (a ⊗ₜ[k] z)) (actRight_one P _))
    have hYr : eY (((1 : B) ⊗ₜ[k] op c) • y) = Q.actRight (eY y ⊗ₜ[k] c) :=
      (hY 1 c y).trans (actLeft_one Q _)
    have hl : (P.tensorBimod Q).actLeft (a ⊗ₜ[k] p (eX x ⊗ₜ[k] Q.actRight (eY y ⊗ₜ[k] c))) =
        p (P.actLeft (a ⊗ₜ[k] eX x) ⊗ₜ[k] Q.actRight (eY y ⊗ₜ[k] c)) :=
      congrArg (fun f => f.hom (a ⊗ₜ[k] (eX x ⊗ₜ[k] Q.actRight (eY y ⊗ₜ[k] c))))
        (Bimod.TensorBimod.whiskerLeft_π_actLeft P Q)
    have hr : (P.tensorBimod Q).actRight (p (eX x ⊗ₜ[k] eY y) ⊗ₜ[k] c) =
        p (eX x ⊗ₜ[k] Q.actRight (eY y ⊗ₜ[k] c)) :=
      congrArg (fun f => f.hom ((eX x ⊗ₜ[k] eY y) ⊗ₜ[k] c))
        (Bimod.TensorBimod.π_tensor_id_actRight P Q)
    rw [bimodTensor.smul_tmul, hf, hf]
    exact (congrArg₂ (fun u v => p (u ⊗ₜ[k] v)) hXl hYr).trans
      (hl.symm.trans (congrArg (fun z => (P.tensorBimod Q).actLeft (a ⊗ₜ[k] z)) hr.symm))
  | hadd s t hs ht =>
    rw [smul_add, map_add, map_add, hs, ht]
    exact ((congrArg (fun z => (P.tensorBimod Q).actLeft (a ⊗ₜ[k] z))
      ((congrArg _ (TensorProduct.add_tmul _ _ _)).trans (map_add _ _ _))).trans
        ((congrArg _ (TensorProduct.tmul_add _ _ _)).trans (map_add _ _ _))).symm

end Bimod

/-! ### Conjugate bimodules -/

section Conjugate

variable {k : Type w} [CommRing k] {A B C : Type u} [Ring A] [Ring B] [Ring C]
  [Algebra k A] [Algebra k B] [Algebra k C] [StarRing A] [StarRing B] [StarRing C]

/-- Conjugation reverses tensor products, `(V ⊗ X)^* ≅ X^* ⊗ V^*`. Let `A`, `B`, `C` be
algebras with a star operation. A conjugate of an `A`-`B`-bimodule `V` is a `B`-`A`-bimodule
`V'` with an additive bijection `j : V ≃ V'` such that `j (a v b) = (star b) (j v) (star a)`.
If `V'` is a conjugate of `V` and `X'` a conjugate of a `B`-`C`-bimodule `X`, then `X' ⊗_B V'`
is a conjugate of `V ⊗_B X`, by `[v ⊗ x] ↦ [j x ⊗ j v]`. -/
theorem conj_tensor {V : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)} {V' : ModuleCat.{u} (B ⊗[k] Aᵐᵒᵖ)}
    {X : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ)} {X' : ModuleCat.{u} (C ⊗[k] Bᵐᵒᵖ)}
    (jV : V ≃+ V') (jX : X ≃+ X')
    (hV : ∀ (a : A) (b : B) (v : V),
      jV ((a ⊗ₜ[k] op b) • v) = (star b ⊗ₜ[k] op (star a)) • jV v)
    (hX : ∀ (b : B) (c : C) (x : X),
      jX ((b ⊗ₜ[k] op c) • x) = (star c ⊗ₜ[k] op (star b)) • jX x) :
    ∃ e : bimodTensor V X ≃+ bimodTensor X' V',
      (∀ (v : V) (x : X), e (bimodTensor.tmul v x) = bimodTensor.tmul (jX x) (jV v)) ∧
      ∀ (a : A) (c : C) (t : bimodTensor V X),
        e ((a ⊗ₜ[k] op c) • t) = (star c ⊗ₜ[k] op (star a)) • e t :=
  ⟨bimodTensor.conjEquiv jV jX hV hX, bimodTensor.conjEquiv_tmul jV jX hV hX,
    bimodTensor.conjEquiv_smul jV jX hV hX⟩

/-- The bimodule `M ⊗_N M` is its own conjugate. Let `f : A → R` be a map of algebras that
preserves the star operation. Then `[x ⊗ y] ↦ [star y ⊗ star x]` is an additive bijection of
`R ⊗_A R` with `j (a t b) = (star b) (j t) (star a)` for `a`, `b` in `R`. -/
theorem conj_tensor_algBimod {R : Type u} [Ring R] [Algebra k R] [StarRing R] (f : A →ₐ[k] R)
    (hf : ∀ a, f (star a) = star (f a)) :
    ∃ e : bimodTensor (algBimod (AlgHom.id k R) f) (algBimod f (AlgHom.id k R)) ≃+
        bimodTensor (algBimod (AlgHom.id k R) f) (algBimod f (AlgHom.id k R)),
      (∀ x y : R, e (bimodTensor.tmul (algBimod.equiv (AlgHom.id k R) f x)
          (algBimod.equiv f (AlgHom.id k R) y)) =
        bimodTensor.tmul (algBimod.equiv (AlgHom.id k R) f (star y))
          (algBimod.equiv f (AlgHom.id k R) (star x))) ∧
      ∀ (a b : R) (t : bimodTensor (algBimod (AlgHom.id k R) f) (algBimod f (AlgHom.id k R))),
        e ((a ⊗ₜ[k] op b) • t) = (star b ⊗ₜ[k] op (star a)) • e t := by
  have hid : ∀ a : R, AlgHom.id k R (star a) = star (AlgHom.id k R a) := fun _ => rfl
  refine ⟨bimodTensor.conjEquiv (algBimod.starEquiv (AlgHom.id k R) f)
      (algBimod.starEquiv f (AlgHom.id k R)) (algBimod.starEquiv_smul _ _ hid hf)
      (algBimod.starEquiv_smul _ _ hf hid), fun x y => ?_,
    bimodTensor.conjEquiv_smul _ _ _ _⟩
  rw [bimodTensor.conjEquiv_tmul, algBimod.starEquiv_equiv, algBimod.starEquiv_equiv]

end Conjugate

/-! ### Bimodules over rings -/

section Integers

variable {A B C : Type u} [Ring A] [Ring B] [Ring C]

/-- Over the integers the construction is the tensor product of bimodules over rings: a
biadditive map `f` on `X × Y` with `f (x b) y = f x (b y)` factors through `X ⊗_B Y` by exactly
one additive map. -/
theorem existsUnique_lift_int (X : ModuleCat.{u} (A ⊗[ℤ] Bᵐᵒᵖ)) (Y : ModuleCat.{u} (B ⊗[ℤ] Cᵐᵒᵖ))
    (P : Type u) [AddCommGroup P] (f : X →+ Y →+ P)
    (hf : ∀ (x : X) (b : B) (y : Y),
      f (((1 : A) ⊗ₜ[ℤ] op b) • x) y = f x ((b ⊗ₜ[ℤ] (1 : Cᵐᵒᵖ)) • y)) :
    ∃! g : bimodTensor X Y →+ P, ∀ x y, g (bimodTensor.tmul x y) = f x y :=
  bimodTensor.existsUnique_addHom_int X Y P f hf

/-- Bimodules over rings in the usual sense are objects, and on them the construction is the
usual tensor product. Let `M` be an abelian group with commuting actions of `A` and of `Bᵐᵒᵖ`
and `N` one with commuting actions of `B` and of `Cᵐᵒᵖ`. They are bimodules `X` and `Y` of this
file over the integers, with `a ⊗ₜ b` acting as `m ↦ a • b • m`, and `X ⊗_B Y` is the universal
target of the biadditive maps `f` on `M × N` with `f (m b) n = f m (b n)`. -/
theorem tensor_of_actions (M N : Type u) [AddCommGroup M] [AddCommGroup N] [Module A M]
    [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] [Module B N] [Module Cᵐᵒᵖ N]
    [SMulCommClass B Cᵐᵒᵖ N] :
    ∃ (X : ModuleCat.{u} (A ⊗[ℤ] Bᵐᵒᵖ)) (Y : ModuleCat.{u} (B ⊗[ℤ] Cᵐᵒᵖ)) (eX : M ≃+ X)
      (eY : N ≃+ Y),
      (∀ (a : A) (b : Bᵐᵒᵖ) (m : M), (a ⊗ₜ[ℤ] b) • eX m = eX (a • b • m)) ∧
      (∀ (b : B) (c : Cᵐᵒᵖ) (n : N), (b ⊗ₜ[ℤ] c) • eY n = eY (b • c • n)) ∧
      ∀ (P : Type u) [AddCommGroup P] (f : M →+ N →+ P),
        (∀ (m : M) (b : B) (n : N), f (op b • m) n = f m (b • n)) →
        ∃! g : bimodTensor X Y →+ P, ∀ m n, g (bimodTensor.tmul (eX m) (eY n)) = f m n :=
  bimodTensor.exists_of_actions_int M N

end Integers

/-! ### The tensor power of an algebra over a subalgebra -/

section Link

variable {M : Type u} [Ring M] [Algebra ℂ M] (N : Subalgebra ℂ M)

/-- The tensor powers of an algebra over a subalgebra: for a subalgebra `N` of a complex
algebra `M`, the tensor product over `N` of `M`, as an `M`-`N`-bimodule, with `M`, as an
`N`-`M`-bimodule, is `Subfactor.TensorPower N 2`, the bimodule `M ⊗_N M`, with the same classes
of pure tensors and the same action of `M` on both sides. -/
theorem tensorPower_two :
    ∃ e : bimodTensor (algBimod (AlgHom.id ℂ M) N.val) (algBimod N.val (AlgHom.id ℂ M)) ≃ₗ[ℂ]
        TensorPower N 2,
      (∀ x y : M, e (bimodTensor.tmul (algBimod.equiv (AlgHom.id ℂ M) N.val x)
          (algBimod.equiv N.val (AlgHom.id ℂ M) y)) =
        TensorPower.tprod N 2 ![x, y]) ∧
      ∀ (a b : M) (t : bimodTensor (algBimod (AlgHom.id ℂ M) N.val)
          (algBimod N.val (AlgHom.id ℂ M))),
        e ((a ⊗ₜ[ℂ] op b) • t) = (a ⊗ₜ[ℂ] op b) • e t :=
  ⟨bimodTensor.powerEquiv N (AlgHom.id ℂ M) (AlgHom.id ℂ M),
    bimodTensor.powerEquiv_tmul N (AlgHom.id ℂ M) (AlgHom.id ℂ M),
    bimodTensor.powerEquiv_smul N (AlgHom.id ℂ M) (AlgHom.id ℂ M)⟩

/-- The tensor powers are iterated tensor products of bimodules: for subalgebras `N`, `P`, `Q` of
a complex algebra `M` and a positive integer `k`, the tensor product over `N` of
`Subfactor.TensorPower N k`, the bimodule `M ⊗_N ⋯ ⊗_N M` with `k` factors, as a
`P`-`N`-bimodule, with `M`, as an `N`-`Q`-bimodule, is the tensor power with `k + 1` factors:
`[m 0 ⊗ ⋯ ⊗ m (k - 1)] ⊗ y` goes to `m 0 ⊗ ⋯ ⊗ m (k - 1) ⊗ y`, and the actions of `P` on the
left and of `Q` on the right correspond. -/
theorem tensorPower_succ (P Q : Subalgebra ℂ M) (k : ℕ+) :
    ∃ e : bimodTensor (ModuleCat.of (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPower N k))
        (algBimod N.val Q.val) ≃ₗ[ℂ] TensorPower N (k + 1),
      (∀ (m : Fin k → M) (y : M), e (bimodTensor.tmul (TensorPower.tprod N k m)
          (algBimod.equiv N.val Q.val y)) = TensorPower.tprod N (k + 1) (Fin.snoc m y)) ∧
      ∀ (p : P) (q : Q) (t : bimodTensor (ModuleCat.of (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPower N k))
          (algBimod N.val Q.val)),
        e ((p ⊗ₜ[ℂ] op q) • t) = (p ⊗ₜ[ℂ] op q) • e t := by
  obtain ⟨j, rfl⟩ := TensorPower.exists_eq_succPNat k
  exact ⟨bimodTensor.powerSuccEquiv N Q
      (X := ModuleCat.of (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N j)) (AddEquiv.refl _)
      fun _ _ _ => rfl,
    bimodTensor.powerSuccEquiv_tmul N Q
      (X := ModuleCat.of (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N j)) (AddEquiv.refl _)
      fun _ _ _ => rfl,
    bimodTensor.powerSuccEquiv_smul N Q
      (X := ModuleCat.of (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N j)) (AddEquiv.refl _)
      fun _ _ _ => rfl⟩

end Link

/-! ### A crossed product of a factor of type II₁ by the group with two elements -/

section TypeIIOne

/-- A crossed product of a factor of type II₁ by the group with two elements. There are factors
`N ≤ M` of type II₁ on one Hilbert space, a unit `u` of `M` and an endomorphism `θ` of `N`, the
conjugation by `u`, with the following properties, where `N_θ` is the regular bimodule of `N`
with the right action twisted by `θ`. The bimodule `M` over `N` is the direct sum of `N` and
`N_θ`; the twisted bimodule `N_θ` is not isomorphic to `N`; and `N_θ ⊗_N N_θ` is isomorphic to
`N`. So the two summands multiply like the elements of the group. Here `M` is the von Neumann
algebra of the affine group of the rational line and `N` consists of the fixed points of its
automorphism of order two that changes the sign of the translations by the maps `x ↦ a x + b`
with `a < 0`. -/
theorem exists_isIIOneFactor_twisted_tensor :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (h : N.toSubalgebra ≤ M.toSubalgebra),
        N.IsIIOneFactor ∧ M.IsIIOneFactor ∧
        ∃ (u : (↥M.toSubalgebra)ˣ) (θ : ↥N.toSubalgebra →ₐ[ℂ] ↥N.toSubalgebra),
          let N₁ := regularBimod ℂ ↥N.toSubalgebra
          let Nθ := algBimod (AlgHom.id ℂ ↥N.toSubalgebra) θ
          (∀ n : ↥N.toSubalgebra,
            (θ n : H →L[ℂ] H) = (u : ↥M.toSubalgebra) * n * (↑u⁻¹ : ↥M.toSubalgebra)) ∧
          Nonempty (algBimod (Subalgebra.inclusion h) (Subalgebra.inclusion h) ≅
            ModuleCat.of _ (N₁ × Nθ)) ∧
          IsEmpty (Nθ ≅ N₁) ∧ Nonempty (bimodTensor Nθ Nθ ≅ N₁) := by
  obtain ⟨u, h1, h2, h3, h4, h5⟩ := GroupVonNeumann.exists_unit_comap_fixedVN_posAffine
  obtain ⟨θ, hθ, e1, e2, e3⟩ := exists_twisted_of_normalizing_unit
    (GroupVonNeumann.fixedVN_le GroupVonNeumann.posAffine)
    GroupVonNeumann.isSimpleRing_comap_fixedVN_posAffine u h1 h2 h3 h4 h5
  exact ⟨GroupVonNeumann.GroupL2 (ℚ ≃ᵃ[ℚ] ℚ), inferInstance, inferInstance, inferInstance,
    GroupVonNeumann.fixedVN GroupVonNeumann.posAffine, GroupVonNeumann.groupVN ⊤,
    GroupVonNeumann.fixedVN_le _,
    GroupVonNeumann.isIIOneFactor_fixedVN_posAffine, GroupVonNeumann.isIIOneFactor_groupVN_affine,
    u, θ, hθ, e1, e2, e3⟩

/-- Frobenius reciprocity for a subfactor of index two. There are factors `N ≤ M` of type II₁
on one Hilbert space, with `N ≠ M`, such that for every `N`-`M`-bimodule `V` and every
`N`-`N`-bimodule `W` the space of morphisms `V ⊗_M M ⟶ W` of `N`-`N`-bimodules is linearly
isomorphic to the space of morphisms `V ⟶ W ⊗_N M` of `N`-`M`-bimodules; in particular they
have the same dimension. Here `M` is the von Neumann algebra of the affine group of the rational
line and `N` consists of the fixed points of its automorphism of order two that changes the sign
of the translations by the maps `x ↦ a x + b` with `a < 0`. -/
theorem exists_isIIOneFactor_frobenius :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (h : N.toSubalgebra ≤ M.toSubalgebra),
        N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≠ M ∧
        ∀ (V : ModuleCat.{0} (↥N.toSubalgebra ⊗[ℂ] (↥M.toSubalgebra)ᵐᵒᵖ))
          (W : ModuleCat.{0} (↥N.toSubalgebra ⊗[ℂ] (↥N.toSubalgebra)ᵐᵒᵖ)),
          Nonempty
            ((bimodTensor V (algBimod (AlgHom.id ℂ ↥M.toSubalgebra) (Subalgebra.inclusion h)) ⟶
                W) ≃ₗ[ℂ]
              (V ⟶ bimodTensor W
                (algBimod (Subalgebra.inclusion h) (AlgHom.id ℂ ↥M.toSubalgebra)))) := by
  obtain ⟨u, h1, h2, h3, h4, h5⟩ := GroupVonNeumann.exists_unit_comap_fixedVN_posAffine
  refine ⟨GroupVonNeumann.GroupL2 (ℚ ≃ᵃ[ℚ] ℚ), inferInstance, inferInstance, inferInstance,
    GroupVonNeumann.fixedVN GroupVonNeumann.posAffine, GroupVonNeumann.groupVN ⊤,
    GroupVonNeumann.fixedVN_le _,
    GroupVonNeumann.isIIOneFactor_fixedVN_posAffine, GroupVonNeumann.isIIOneFactor_groupVN_affine,
    fun hNM => ?_, fun V W => ?_⟩
  · refine h4 ?_
    show ((u : ↥(GroupVonNeumann.groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))).toSubalgebra) :
      GroupVonNeumann.GroupL2 (ℚ ≃ᵃ[ℚ] ℚ) →L[ℂ] GroupVonNeumann.GroupL2 (ℚ ≃ᵃ[ℚ] ℚ)) ∈
      GroupVonNeumann.fixedVN GroupVonNeumann.posAffine
    rw [hNM]
    exact (u : ↥(GroupVonNeumann.groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))).toSubalgebra).2
  · exact nonempty_frobeniusEquiv_of_normalizing_unit
      (GroupVonNeumann.fixedVN_le GroupVonNeumann.posAffine)
      GroupVonNeumann.isSimpleRing_comap_fixedVN_posAffine u h1 h2 h3 h4 h5 V W

end TypeIIOne

end BimoduleTensorSanity

end Subfactor
