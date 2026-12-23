import Canon.Lemmas.ComplementaryLemmas.Dieudonne.RingModule
import Canon.RingTheory.HopfAlgebra.Connected
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.WittVector.Frobenius

open CategoryTheory Limits Coalgebra TensorProduct

universe u

/-- A commutative formal group over a field `κ`: a functor `G : CAlg^fd_κ → Ab` from
finite-dimensional commutative `κ`-algebras to abelian groups which preserves finite limits.
Homomorphisms are natural transformations.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, §1, unnumbered, p. 5.
Catalogue: ht-def-formal-group-3. -/
abbrev CommFormalGroup (κ : Type u) [Field κ] : Type _ :=
  ObjectProperty.FullSubcategory fun G : FDCommAlgCat.{u} κ ⥤ AddCommGrpCat.{u} =>
    PreservesFiniteLimits G

namespace CommFormalGroup

variable {κ : Type u} [Field κ]

/-- A bilinear map `G × G' → G''` of commutative formal groups over `κ`: for every
`R ∈ CAlg^fd_κ` a bilinear map of abelian groups `G(R) × G'(R) → G''(R)`, natural in `R`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, §1, unnumbered, p. 5.
Catalogue: ht-def-bilinear-map-of-formal-groups. -/
structure BilinearMap (G G' G'' : CommFormalGroup κ) where
  app : ∀ R : FDCommAlgCat κ, G.obj.obj R →+ G'.obj.obj R →+ G''.obj.obj R
  naturality : ∀ {R S : FDCommAlgCat κ} (f : R ⟶ S) (x : G.obj.obj R) (y : G'.obj.obj R),
    (G''.obj.map f).hom (app R x y) = app S ((G.obj.map f).hom x) ((G'.obj.map f).hom y)

/-- The composite `φ ∘ b : G × G' → G'''` of a bilinear `b` and a homomorphism `φ : G'' → G'''`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, §1, unnumbered, p. 5.
Catalogue: ht-def-bilinear-map-of-formal-groups. -/
def BilinearMap.comp {G G' G'' G''' : CommFormalGroup κ} (b : BilinearMap G G' G'')
    (φ : G'' ⟶ G''') : BilinearMap G G' G''' where
  app R := (b.app R).compr₂ (φ.hom.app R).hom
  naturality f x y := by
    have h := ConcreteCategory.congr_hom (φ.hom.naturality f) (b.app _ x y)
    simp only [ConcreteCategory.comp_apply] at h
    simp only [AddMonoidHom.compr₂_apply, ← b.naturality]
    exact h.symm

/-- A tensor product `G ⊗ G'` of commutative formal groups over `κ`: a commutative formal group
`G ⊗ G'` with a bilinear map `λ_u` from `G × G'` to it that is universal: for every commutative
formal group `G''`, composition with `λ_u` is a bijection from homomorphisms `G ⊗ G' → G''` to
bilinear maps `G × G' → G''`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, §1, unnumbered, p. 5.
Catalogue: ht-con-tensor-product-of-formal-groups. -/
structure TensorProduct (G G' : CommFormalGroup κ) where
  obj : CommFormalGroup κ
  bilin : BilinearMap G G' obj
  universal : ∀ G'' : CommFormalGroup κ, Function.Bijective fun φ : obj ⟶ G'' => bilin.comp φ

end CommFormalGroup

namespace HopfAlgebra

variable (κ : Type u) [Field κ] (H : Type u) [CommRing H] [HopfAlgebra κ H]

/-- The homomorphism `GLike(R ⊗_κ H) → GLike(S ⊗_κ H)` of base change along `f : R → S`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, §1, unnumbered, p. 5.
Catalogue: ht-con-formal-group-associated-to-a-hopf-algebra. -/
noncomputable def groupLikeBaseChange {R S : Type u} [CommRing R] [Algebra κ R] [CommRing S]
    [Algebra κ S] (f : R →ₐ[κ] S) : GroupLike R (R ⊗[κ] H) →* GroupLike S (S ⊗[κ] H) where
  toFun x := ⟨Algebra.TensorProduct.map f (AlgHom.id κ H) x, by
    have hc : ∀ (T : Type u) [CommRing T] [Algebra κ T] (z : T ⊗[κ] H),
        (AlgebraTensorModule.distribBaseChange κ T H H).symm (comul (R := T) z) =
          LinearMap.lTensor T (comul (R := κ) (A := H)) z := by
      intro T _ _ z
      refine z.induction_on (by simp only [map_zero]) (fun r h => ?_)
        (fun a b ha hb => by simp only [map_add, ha, hb])
      simp only [TensorProduct.comul_tmul, LinearMap.lTensor_tmul]
      refine (comul (R := κ) h).induction_on
        (by simp only [CommSemiring.comul_apply, tmul_zero, map_zero]) (fun a b => ?_)
        (fun a b ha hb => by simp only [tmul_add, map_add, ha, hb])
      simp only [comul, mk_apply, AlgebraTensorModule.tensorTensorTensorComm_tmul,
        AlgebraTensorModule.distribBaseChange_symm_tmul, one_mul]
    have hd : ∀ y z : R ⊗[κ] H, (AlgebraTensorModule.distribBaseChange κ S H H).symm
        (Algebra.TensorProduct.map f (AlgHom.id κ H) y ⊗ₜ[S]
          Algebra.TensorProduct.map f (AlgHom.id κ H) z) = LinearMap.rTensor (H ⊗[κ] H)
            f.toLinearMap ((AlgebraTensorModule.distribBaseChange κ R H H).symm (y ⊗ₜ[R] z)) := by
      intro y z
      refine y.induction_on (by simp only [map_zero, zero_tmul]) (fun r h => ?_)
        (fun a b ha hb => by simp only [map_add, add_tmul, ha, hb])
      exact z.induction_on
        (by simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, map_zero, tmul_zero])
        (fun _ _ => by
          simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
            AlgebraTensorModule.distribBaseChange_symm_tmul, LinearMap.rTensor_tmul,
            AlgHom.toLinearMap_apply, map_mul])
        (fun a b ha hb => by simp only [map_add, tmul_add, ha, hb])
    constructor
    · have key : ∀ z : R ⊗[κ] H, counit (R := S) (Algebra.TensorProduct.map f (AlgHom.id κ H) z) =
          f (counit (R := R) z) := fun z => z.induction_on (by simp only [map_zero])
        (fun r h => by
          simp only [counit, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
            LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
            AlgebraTensorModule.map_tmul, LinearMap.id_coe, AlgebraTensorModule.rid_tmul,
            map_smul])
        (fun a b ha hb => by simp only [map_add, ha, hb])
      rw [key, x.2.counit_eq_one, map_one]
    · apply (AlgebraTensorModule.distribBaseChange κ S H H).symm.injective
      have nat : ∀ z : R ⊗[κ] H, LinearMap.lTensor S (comul (R := κ) (A := H))
          (Algebra.TensorProduct.map f (AlgHom.id κ H) z) =
            LinearMap.rTensor (H ⊗[κ] H) f.toLinearMap (LinearMap.lTensor R comul z) :=
        fun z => z.induction_on (by simp only [map_zero])
          (fun _ _ => by
            simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
              LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply])
          (fun a b ha hb => by simp only [map_add, ha, hb])
      rw [hc, nat, ← hc, x.2.comul_eq_tmul_self, hd]⟩
  map_one' := GroupLike.val_injective (by simp only [GroupLike.val_one, map_one])
  map_mul' x y := GroupLike.val_injective (by simp only [GroupLike.val_mul, map_mul])

/-- The formal group `Spf H^∨` of a commutative Hopf algebra `H` over a field `κ`: the functor
`CAlg^fd_κ → Ab`, `R ↦ GLike(H_R)`, the grouplike elements of the `R`-Hopf algebra
`H_R = R ⊗_κ H` (written additively), a map `R → S` acting by base change.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, §1, unnumbered, p. 5.
Catalogue: ht-con-formal-group-associated-to-a-hopf-algebra. -/
noncomputable def formalGroup : FDCommAlgCat.{u} κ ⥤ AddCommGrpCat.{u} where
  obj R := AddCommGrpCat.of (Additive (GroupLike R.obj (R.obj ⊗[κ] H)))
  map f := AddCommGrpCat.ofHom (groupLikeBaseChange κ H f.hom.hom).toAdditive
  map_id R := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => GroupLike.val_injective ?_)
    change Algebra.TensorProduct.map (AlgHom.id κ R.obj) (AlgHom.id κ H) x.toMul.1 = x.toMul.1
    exact x.toMul.1.induction_on
      (by simp only [Algebra.TensorProduct.map_id, AlgHom.coe_id, id_eq])
      (fun _ _ => by simp only [Algebra.TensorProduct.map_id, AlgHom.coe_id, id_eq])
      (fun a b ha hb => by simp only [map_add, ha, hb])
  map_comp f g := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => GroupLike.val_injective ?_)
    change Algebra.TensorProduct.map (g.hom.hom.comp f.hom.hom) (AlgHom.id κ H) x.toMul.1 =
      Algebra.TensorProduct.map g.hom.hom (AlgHom.id κ H)
        (Algebra.TensorProduct.map f.hom.hom (AlgHom.id κ H) x.toMul.1)
    exact x.toMul.1.induction_on (by simp only [map_zero])
      (fun _ _ => by
        simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_comp, Function.comp_apply,
          AlgHom.coe_id, id_eq])
      (fun a b ha hb => by simp only [map_add, ha, hb])

end HopfAlgebra

namespace AlgebraicGeometry

variable {A : Type u} [CommRing A]

/-- The localization `B[1/a]` of an `A`-algebra `B` at the image of `a ∈ A`, as an `A`-algebra:
the value at `B` of the Zariski open `Spec A[1/a] ⊆ Spec A`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 2.2.
Catalogue: ht-def-formal-group-2. -/
noncomputable def awayAlg (B : CommAlgCat.{u} A) (a : A) : CommAlgCat.{u} A :=
  CommAlgCat.of A (Localization.Away (algebraMap A B a))

/-- The localization map `B → B[1/a]` of `A`-algebras.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 2.2.
Catalogue: ht-def-formal-group-2. -/
noncomputable def toAwayAlg (B : CommAlgCat.{u} A) (a : A) : B ⟶ awayAlg B a :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom A B (Localization.Away (algebraMap A B a)))

/-- The Zariski sheaf condition for the cover `Spec A = ⋃_{a ∈ s} Spec A[1/a]`: for every
`A`-algebra `B`, `F(B)` is the equaliser of `∏_a F(B[1/a]) ⇉ ∏_{a,a'} F(B[1/aa'])`. The overlaps
are tested on every `A`-algebra `C` receiving `B[1/a]` and `B[1/a']` compatibly over `B`; each such
pair factors uniquely through `B[1/aa']`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 2.2.
Catalogue: ht-def-formal-group-2. -/
def IsSheafForAway (F : CommAlgCat.{u} A ⥤ AddCommGrpCat.{u}) (s : Finset A) : Prop :=
  ∀ B : CommAlgCat.{u} A,
    (∀ x y : F.obj B, (∀ a ∈ s, (F.map (toAwayAlg B a)).hom x = (F.map (toAwayAlg B a)).hom y) →
      x = y) ∧
    ∀ z : ∀ a ∈ s, F.obj (awayAlg B a),
      (∀ a (ha : a ∈ s) a' (ha' : a' ∈ s) (C : CommAlgCat.{u} A) (g : awayAlg B a ⟶ C)
          (g' : awayAlg B a' ⟶ C), toAwayAlg B a ≫ g = toAwayAlg B a' ≫ g' →
          (F.map g).hom (z a ha) = (F.map g').hom (z a' ha')) →
      ∃ x : F.obj B, ∀ a (ha : a ∈ s), (F.map (toAwayAlg B a)).hom x = z a ha

variable (A) in
/-- A formal group over `S = Spec A`: an abelian group object `G` of functors on commutative
`A`-algebras which is a formal Lie variety with `ω_G` locally free of rank one. Concretely, for a
finite set `s ⊆ A` generating the unit ideal, `G` is a Zariski sheaf for the cover
`Spec A = ⋃_{a ∈ s} Spec A[1/a]`, and on `A`-algebras inverting each `a ∈ s` it is naturally
isomorphic as a pointed functor to `Spf A[[x]] : B ↦ Nil(B)`; and `G(0) = 0`. With the local form,
an fpqc sheaf, the Zariski gluing gives Goerss's fpqc sheaf condition. Affine base only.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 2.2.
Catalogue: ht-def-formal-group-2. -/
structure FormalGroupOverSpec where
  toFunctor : CommAlgCat.{u} A ⥤ AddCommGrpCat.{u}
  subsingleton : ∀ B : CommAlgCat.{u} A, Subsingleton B → Subsingleton (toFunctor.obj B)
  locally_formal_line : ∃ s : Finset A, Ideal.span (s : Set A) = ⊤ ∧ IsSheafForAway toFunctor s ∧
    ∀ a ∈ s,
    ∃ e : ∀ B : CommAlgCat.{u} A, IsUnit (algebraMap A B a) → (toFunctor.obj B ≃ nilradical B),
      (∀ B hB, e B hB 0 = 0) ∧ ∀ (B C : CommAlgCat.{u} A) (hB hC) (f : B ⟶ C) (x),
        (e C hC ((toFunctor.map f).hom x) : C) = f.hom (e B hB x)

/-- A homomorphism of formal groups over `Spec A`: a natural transformation of the functors.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 2.2.
Catalogue: ht-def-formal-group-2. -/
abbrev FormalGroupOverSpec.Hom (G G' : FormalGroupOverSpec A) :=
  G.toFunctor ⟶ G'.toFunctor

/-- Restriction of scalars `CAlg_{A'} → CAlg_A` along a ring map `f : A → A'`: an `A'`-algebra
`B` is an `A`-algebra through `A → A' → B`. On functors of points it is `Spec A' → Spec A`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 2.2.
Catalogue: ht-def-formal-group-2. -/
def restrictScalarsCommAlg {A' : Type u} [CommRing A'] (f : A →+* A') :
    CommAlgCat.{u} A' ⥤ CommAlgCat.{u} A where
  obj B := letI := ((algebraMap A' B).comp f).toAlgebra; CommAlgCat.of A B
  map {B C} g := letI := ((algebraMap A' B).comp f).toAlgebra
    letI := ((algebraMap A' C).comp f).toAlgebra
    CommAlgCat.ofHom { g.hom.toRingHom with commutes' := fun a => g.hom.commutes (f a) }

/-- The base change `f*G = Spec A' ×_{Spec A} G` of a formal group `G` over `Spec A` along a ring
map `f : A → A'`, as a functor on `A'`-algebras: `B ↦ G(B)` with `B` an `A`-algebra through `f`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 2.2.
Catalogue: ht-def-formal-group-2. -/
def FormalGroupOverSpec.baseChange (G : FormalGroupOverSpec A) {A' : Type u} [CommRing A']
    (f : A →+* A') : CommAlgCat.{u} A' ⥤ AddCommGrpCat.{u} :=
  restrictScalarsCommAlg f ⋙ G.toFunctor

/-- The restriction `G|U = i*G` of a formal group `G` over `Spec A` to the basic Zariski open
`i : U = Spec A[1/a] → Spec A`, as a functor on `A[1/a]`-algebras.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 2.2.
Catalogue: ht-def-formal-group-2. -/
noncomputable def FormalGroupOverSpec.restrictAway (G : FormalGroupOverSpec A) (a : A) :
    CommAlgCat.{u} (Localization.Away a) ⥤ AddCommGrpCat.{u} :=
  G.baseChange (algebraMap A (Localization.Away a))

end AlgebraicGeometry

/-- The Dieudonné functor `DM : Hopf^c_κ → LMod_{D_κ}` over a perfect field `κ` of characteristic
`p`: a connected Hopf algebra `H` goes to its Dieudonné module `HopfAlgebra.DieudonneModule`, on
which the Dieudonné ring `D_κ = W(κ)[F, V]` acts through the scalars, the Frobenius and the
Verschiebung. That `DM` is fully faithful, with the modules on which `V` is locally nilpotent as its
essential image, is Theorem 1.0.8 and no part of this definition.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, §1, unnumbered, p. 5.
Catalogue: ht-def-dieudonn-module-2. -/
noncomputable def DieudonneFunctor (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    [PerfectRing κ p] :
    CommCocommBialgCat.ConnectedHopfCat.{u, u} κ ⥤ ModuleCat.{u} (DieudonneRing p κ) where
  obj H := ModuleCat.of _ (HopfAlgebra.DieudonneModule p κ H.obj.obj.obj)
  map f := ModuleCat.ofHom (ComplementaryLemmas.Dieudonne.mapLinear p f.hom.hom.hom.hom)
  map_id _ := ModuleCat.hom_ext ComplementaryLemmas.Dieudonne.mapLinear_id
  map_comp _ _ := ModuleCat.hom_ext (ComplementaryLemmas.Dieudonne.mapLinear_comp _ _)

/-- The Dieudonné module `DM(H)` of a connected Hopf algebra `H` over a perfect field `κ`: the
value at `H` of the Dieudonné functor, a left module over the Dieudonné ring.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, §1, unnumbered, p. 5.
Catalogue: ht-def-dieudonn-module-2. -/
noncomputable abbrev DieudonneFunctor.module (p : ℕ) [Fact p.Prime] {κ : Type u} [Field κ]
    [CharP κ p] [PerfectRing κ p] (H : CommCocommBialgCat.ConnectedHopfCat.{u, u} κ) :
    ModuleCat.{u} (DieudonneRing p κ) :=
  (DieudonneFunctor p κ).obj H
