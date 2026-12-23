import Canon.RingTheory.Coalgebra.Yoneda
import Mathlib.Algebra.Category.CommBialgCat
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

open CategoryTheory Coalgebra TensorProduct WithConv

universe u v

variable (R : Type u) [CommRing R]

/-- The category `BiAlg_k = CMon(CoAlg_k)` of commutative, cocommutative `k`-bialgebras: the full
subcategory of Mathlib's `CommBialgCat k` on the cocommutative bialgebras.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Example 1.1.12.
Catalogue: ht-def-bialgebra-2. -/
abbrev CommCocommBialgCat : Type _ :=
  ObjectProperty.FullSubcategory fun H : CommBialgCat.{v} R => IsCocomm R H

/-- The forgetful functor `BiAlg_k → CoAlg_k`: a commutative, cocommutative bialgebra goes to its
underlying cocommutative coalgebra, and a bialgebra map to its underlying coalgebra map.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.1.19.
Catalogue: ht-con-free-commutative-algebra-symmetric-algebra-functor. -/
def CommCocommBialgCat.forget₂CocommCoalgCat :
    CommCocommBialgCat.{u, v} R ⥤ CocommCoalgCat.{u, v} R where
  obj H := ⟨CoalgCat.of R H.obj, H.property⟩
  map f := ObjectProperty.homMk (CoalgCat.ofHom f.hom.hom.toCoalgHom)

namespace SymmetricAlgebra

variable (C : Type v) [AddCommGroup C] [Module R C] [Coalgebra R C]

/-- Extensionality for algebra maps out of `Sym*(C)`: reduce to the generators `ι c`. -/
local macro "sym_ext" : tactic => `(tactic|
  refine AlgHom.ext fun x => SymmetricAlgebra.induction _ _
    (fun r => by simp only [AlgHom.commutes])
    ?_ (fun a b ha hb => by simp only [map_mul, ha, hb])
    (fun a b ha hb => by simp only [map_add, ha, hb]) x)

/-- The comultiplication of `Sym*(C)`, the algebra map extending `ι ⊗ ι ∘ Δ_C : C → Sym ⊗ Sym`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.1.19.
Catalogue: ht-con-free-commutative-algebra-symmetric-algebra-functor. -/
noncomputable abbrev coalgComul :
    SymmetricAlgebra R C →ₐ[R] SymmetricAlgebra R C ⊗[R] SymmetricAlgebra R C :=
  lift (map (ι R C) (ι R C) ∘ₗ comul)

/-- The bialgebra `Sym*(C)` of a coalgebra `C`: `Δ (ι c) = Σ ι c₁ ⊗ ι c₂` and `ε (ι c) = ε c`,
extended multiplicatively (the generators are not primitive).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.1.19.
Catalogue: ht-con-free-commutative-algebra-symmetric-algebra-functor. -/
noncomputable abbrev coalgebraBialgebra : Bialgebra R (SymmetricAlgebra R C) :=
  .ofAlgHom (coalgComul R C) (lift counit)
    (by
      have N : ∀ x : (C ⊗[R] C) ⊗[R] C, Algebra.TensorProduct.assoc R R R _ _ _
          (map (map (ι R C) (ι R C)) (ι R C) x) =
          map (ι R C) (map (ι R C) (ι R C)) (TensorProduct.assoc R C C C x) := by
        intro x
        induction x using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul y b =>
          induction y using TensorProduct.induction_on with
          | zero => simp only [zero_tmul, map_zero]
          | add y z hy hz => simp only [add_tmul, map_add, hy, hz]
          | tmul p q => simp only [TensorProduct.map_tmul, Algebra.TensorProduct.assoc_tmul,
              TensorProduct.assoc_tmul]
      have L : ∀ x : C ⊗[R] C, Algebra.TensorProduct.map (coalgComul R C) (AlgHom.id R _)
          (map (ι R C) (ι R C) x) = map (map (ι R C) (ι R C)) (ι R C) (comul.rTensor C x) := by
        intro x
        induction x using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul a b =>
          simp only [TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, lift_ι_apply,
            LinearMap.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq, LinearMap.rTensor_tmul]
      have Q : ∀ x : C ⊗[R] C, Algebra.TensorProduct.map (AlgHom.id R _) (coalgComul R C)
          (map (ι R C) (ι R C) x) = map (ι R C) (map (ι R C) (ι R C)) (comul.lTensor C x) := by
        intro x
        induction x using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul a b =>
          simp only [TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, AlgHom.coe_id,
            id_eq, lift_ι_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.lTensor_tmul]
      sym_ext; intro c
      have hF : coalgComul R C (ι R C c) = map (ι R C) (ι R C) (comul c) := lift_ι_apply _ c
      show Algebra.TensorProduct.assoc R R R _ _ _ (Algebra.TensorProduct.map (coalgComul R C)
        (AlgHom.id R _) (coalgComul R C (ι R C c))) = Algebra.TensorProduct.map (AlgHom.id R _)
        (coalgComul R C) (coalgComul R C (ι R C c))
      rw [hF, L, N, coassoc_apply, Q])
    (by
      have h : ∀ x : C ⊗[R] C, Algebra.TensorProduct.map (lift counit) (AlgHom.id R _)
          (map (ι R C) (ι R C) x) = map LinearMap.id (ι R C) (counit.rTensor C x) := by
        intro x
        induction x using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul a b =>
          simp only [TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, lift_ι_apply,
            AlgHom.coe_id, id_eq, LinearMap.rTensor_tmul, LinearMap.id_coe]
      sym_ext; intro c
      show Algebra.TensorProduct.map (lift counit) (AlgHom.id R _) (coalgComul R C (ι R C c)) =
        1 ⊗ₜ ι R C c
      rw [show coalgComul R C (ι R C c) = _ from lift_ι_apply _ c, LinearMap.comp_apply, h,
        rTensor_counit_comul]
      rfl)
    (by
      have h : ∀ x : C ⊗[R] C, Algebra.TensorProduct.map (AlgHom.id R _) (lift counit)
          (map (ι R C) (ι R C) x) = map (ι R C) LinearMap.id (counit.lTensor C x) := by
        intro x
        induction x using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul a b =>
          simp only [TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, AlgHom.coe_id,
            id_eq, lift_ι_apply, LinearMap.lTensor_tmul, LinearMap.id_coe]
      sym_ext; intro c
      show Algebra.TensorProduct.map (AlgHom.id R _) (lift counit) (coalgComul R C (ι R C c)) =
        ι R C c ⊗ₜ 1
      rw [show coalgComul R C (ι R C c) = _ from lift_ι_apply _ c, LinearMap.comp_apply, h,
        lTensor_counit_comul]
      rfl)

attribute [local instance] coalgebraBialgebra

/-- The comultiplication of `Sym*(C)` on a generator: `Δ (ι c) = Σ ι c₁ ⊗ ι c₂`. -/
@[simp] lemma comul_ι_coalgebra (c : C) :
    comul (R := R) (ι R C c) = map (ι R C) (ι R C) (comul c) := lift_ι_apply _ c

/-- The counit of `Sym*(C)` on a generator: `ε (ι c) = ε c`. -/
@[simp] lemma counit_ι_coalgebra (c : C) : counit (R := R) (ι R C c) = counit c :=
  lift_ι_apply _ c

/-- The functor `Sym* : CoAlg_k → BiAlg_k`, `C ↦ Sym*(C)`, a coalgebra map `f` going to the
algebra map `ι c ↦ ι (f c)`; the bialgebra structure on `Sym*(C)` is induced from the coalgebra
structure on `C`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.1.19.
Catalogue: ht-con-free-commutative-algebra-symmetric-algebra-functor. -/
noncomputable def coalgFunctor : CocommCoalgCat.{u, u} R ⥤ CommCocommBialgCat.{u} R where
  obj C :=
    ⟨CommBialgCat.of R (SymmetricAlgebra R C.obj), by
      have := C.property
      have e : (Algebra.TensorProduct.comm R _ _).toAlgHom.comp (coalgComul R C.obj) =
          coalgComul R C.obj := by
        have h : ∀ x : C.obj ⊗[R] C.obj, Algebra.TensorProduct.comm R _ _
            (map (ι R C.obj) (ι R C.obj) x) =
              map (ι R C.obj) (ι R C.obj) (TensorProduct.comm R _ _ x) := by
          intro x
          induction x using TensorProduct.induction_on with
          | zero => simp only [map_zero]
          | add x y hx hy => simp only [map_add, hx, hy]
          | tmul a b =>
            simp only [TensorProduct.map_tmul, Algebra.TensorProduct.comm_tmul, comm_tmul]
        sym_ext; intro c
        show Algebra.TensorProduct.comm R _ _ (coalgComul R C.obj (ι R C.obj c)) =
          coalgComul R C.obj (ι R C.obj c)
        rw [show coalgComul R C.obj (ι R C.obj c) = _ from lift_ι_apply _ c, LinearMap.comp_apply,
          h, comm_comul]
      exact ⟨congr(($e).toLinearMap)⟩⟩
  map {C D} f := ObjectProperty.homMk <| CommBialgCat.ofHom <|
    BialgHom.ofAlgHom (lift (ι R D.obj ∘ₗ f.hom.toCoalgHom.toLinearMap))
      (by
        sym_ext; intro c
        show counit (R := R) (lift (ι R D.obj ∘ₗ f.hom.toCoalgHom.toLinearMap) (ι R C.obj c)) =
          counit (R := R) (ι R C.obj c)
        simp only [CoalgHom.toLinearMap_eq_coe, lift_ι_apply, LinearMap.coe_comp, LinearMap.coe_coe,
          Function.comp_apply, counit_ι_coalgebra, CoalgHomClass.counit_comp_apply])
      (by
        sym_ext; intro c
        show Algebra.TensorProduct.map (lift (ι R D.obj ∘ₗ f.hom.toCoalgHom.toLinearMap))
            (lift (ι R D.obj ∘ₗ f.hom.toCoalgHom.toLinearMap)) (comul (R := R) (ι R C.obj c)) =
          comul (R := R) (lift (ι R D.obj ∘ₗ f.hom.toCoalgHom.toLinearMap) (ι R C.obj c))
        simp only [comul_ι_coalgebra, lift_ι_apply, LinearMap.comp_apply]
        rw [show f.hom.toCoalgHom.toLinearMap c = f.hom.toCoalgHom c from rfl,
          ← CoalgHomClass.map_comp_comul_apply f.hom.toCoalgHom c]
        induction comul (R := R) c using TensorProduct.induction_on with
        | zero => simp only [CoalgHom.toLinearMap_eq_coe, map_zero]
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul a b => simp only [CoalgHom.toLinearMap_eq_coe, TensorProduct.map_tmul,
            Algebra.TensorProduct.map_tmul, lift_ι_apply, LinearMap.coe_comp, LinearMap.coe_coe,
            Function.comp_apply])
  map_id C := by
    apply ObjectProperty.hom_ext; apply CommBialgCat.hom_ext; apply BialgHom.coe_toAlgHom_injective
    exact lift_ι
  map_comp {C D E} f g := by
    apply ObjectProperty.hom_ext; apply CommBialgCat.hom_ext; apply BialgHom.coe_toAlgHom_injective
    show lift (ι R E.obj ∘ₗ (f ≫ g).hom.toCoalgHom.toLinearMap) =
      (lift (ι R E.obj ∘ₗ g.hom.toCoalgHom.toLinearMap)).comp
        (lift (ι R D.obj ∘ₗ f.hom.toCoalgHom.toLinearMap))
    apply algHom_ext; ext c
    simp only [ObjectProperty.FullSubcategory.comp_hom, CoalgCat.toCoalgHom_comp,
      CoalgHom.toLinearMap_eq_coe, CoalgHom.comp_toLinearMap, lift_comp_ι, LinearMap.coe_comp,
      LinearMap.coe_coe, Function.comp_apply, AlgHom.coe_comp, lift_ι_apply]

end SymmetricAlgebra

namespace Bialgebra

variable (H H' : Type v) [CommRing H] [Bialgebra R H] [CommRing H'] [Bialgebra R H']

/-- The relations of `H ⊠ H'` in `Sym*(H ⊗ H')`: `[1 ⊗ y] = ε y`, `[x ⊗ 1] = ε x`,
`[x x' ⊗ y] = Σ [x ⊗ y₁][x' ⊗ y₂]` and `[x ⊗ y y'] = Σ [x₁ ⊗ y][x₂ ⊗ y']`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.1.18.
Catalogue: ht-not-the-symmetric-monoidal-tensor-product-of-k-bialgebras-and-it. -/
def boxRelations : Set (SymmetricAlgebra R (H ⊗[R] H')) :=
  let j := SymmetricAlgebra.ι R (H ⊗[R] H')
  let m := LinearMap.mul' R (SymmetricAlgebra R (H ⊗[R] H')) ∘ₗ map j j ∘ₗ
    (tensorTensorTensorComm R H H H' H').toLinearMap
  (Set.range fun y : H' => j (1 ⊗ₜ y) - algebraMap R _ (counit y)) ∪
  (Set.range fun x : H => j (x ⊗ₜ 1) - algebraMap R _ (counit x)) ∪
  (Set.range fun p : H × H × H' => j ((p.1 * p.2.1) ⊗ₜ p.2.2) - m ((p.1 ⊗ₜ p.2.1) ⊗ₜ comul p.2.2)) ∪
  (Set.range fun p : H × H' × H' => j (p.1 ⊗ₜ (p.2.1 * p.2.2)) - m (comul p.1 ⊗ₜ (p.2.1 ⊗ₜ p.2.2)))

/-- The box product `H ⊠ H'` of two `k`-bialgebras (the tensor product of `BiAlg_k`), as the
commutative algebra `Sym*(H ⊗_k H')` modulo the ideal generated by `boxRelations`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.1.18.
Catalogue: ht-not-the-symmetric-monoidal-tensor-product-of-k-bialgebras-and-it. -/
abbrev BoxProduct : Type _ :=
  SymmetricAlgebra R (H ⊗[R] H') ⧸ Ideal.span (boxRelations R H H')

@[inherit_doc] scoped notation:35 H " ⊠[" R "] " H' => BoxProduct R H H'

end Bialgebra

/-- A Hopf algebra in Hatcher's sense over `R`, on the `ℕ`-graded algebra `A = ⊕ₙ 𝒜 n`, with
a multiplication that need not be associative: `R ≅ 𝒜 0` by `r ↦ r • 1` (connected), together
with a diagonal `Δ : A → A ⊗ A`. `Δ 1 = 1 ⊗ 1`, and `Δ` is multiplicative for the product
`(a ⊗ b)(c ⊗ d) = (-1)^{|b||c|} ac ⊗ bd`. For `α ∈ 𝒜 n` with `n > 0`,
`Δ α = α ⊗ 1 + 1 ⊗ α + Σ α'ᵢ ⊗ α''ᵢ` with `|α'ᵢ|, |α''ᵢ| > 0`.
See more: Miller, Lectures on Algebraic Topology; May, Hopf algebra notes.
Catalogue: ht-def-hopf-algebra-2. -/
structure GradedHopfAlgebra {A : Type v} [NonAssocRing A] [Module R A] [IsScalarTower R A A]
    [SMulCommClass R A A] (𝒜 : ℕ → Submodule R A) where
  isInternal : DirectSum.IsInternal 𝒜
  one_mem : (1 : A) ∈ 𝒜 0
  mul_mem : ∀ {i j : ℕ} {a b : A}, a ∈ 𝒜 i → b ∈ 𝒜 j → a * b ∈ 𝒜 (i + j)
  connected : ∀ a ∈ 𝒜 0, ∃! r : R, r • (1 : A) = a
  comul : A →ₗ[R] A ⊗[R] A
  comul_one : comul 1 = 1 ⊗ₜ 1
  comul_mul : ∃ m : A ⊗[R] A →ₗ[R] A ⊗[R] A →ₗ[R] A ⊗[R] A,
    (∀ {i j k l : ℕ} {a b c d : A}, a ∈ 𝒜 i → b ∈ 𝒜 j → c ∈ 𝒜 k → d ∈ 𝒜 l →
      m (a ⊗ₜ b) (c ⊗ₜ d) = (-1 : R) ^ (j * k) • (a * c) ⊗ₜ (b * d)) ∧
    ∀ a b, comul (a * b) = m (comul a) (comul b)
  comul_sub_mem : ∀ {n : ℕ} {a : A}, 0 < n → a ∈ 𝒜 n →
    comul a - a ⊗ₜ 1 - 1 ⊗ₜ a ∈ Submodule.span R
      {x | ∃ p q b c, 0 < p ∧ 0 < q ∧ p + q = n ∧ b ∈ 𝒜 p ∧ c ∈ 𝒜 q ∧ x = b ⊗ₜ[R] c}

namespace CommCocommBialgCat

variable {R}

/-- A bialgebra `H` in `BiAlg_k` is a Hopf algebra if `h_H : CoAlg_kᵒᵖ → CMon` factors through
`Ab`: for every cocommutative coalgebra `C` (in the universe of `H`, so `C = H` is allowed),
every coalgebra map `f : C → H` has an inverse in the convolution monoid `Hom_{CoAlg}(C, H)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.1.21.
Catalogue: ht-def-hopf-algebra-3. -/
def IsHopf (H : CommCocommBialgCat.{u, v} R) : Prop :=
  ∀ (C : CocommCoalgCat.{u, v} R) (f : C.obj →ₗc[R] H.obj),
    ∃ g : C.obj →ₗc[R] H.obj, toConv (f : C.obj →ₗ[R] H.obj) * toConv (g : C.obj →ₗ[R] H.obj) = 1

variable (R) in
/-- The category `Hopf_k`: the full subcategory of `BiAlg_k` on the Hopf algebras.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.1.21.
Catalogue: ht-def-hopf-algebra-3. -/
abbrev HopfCat : Type _ := ObjectProperty.FullSubcategory (IsHopf (R := R))

end CommCocommBialgCat
