import Canon.CategoryTheory.Monoidal.Braided.ReverseCategory
import Canon.FurtherTheorems.LocalModules.Maps
import Canon.Published5.LocalModules.RibbonCategory
import Canon.TensorCat.Centralizer
import Canon.TensorCat.Condensable
import Canon.TensorCat.Condensation
import Canon.TensorCat.Deligne
import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.GaussSum
import Canon.TensorCat.LocalModule.Braided
import Canon.TensorCat.ModularRep
import Canon.TensorCat.ModularTensorCategory
import Canon.TensorCat.ProdBraided
import Canon.TensorCat.RightModule.Monoidal
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Retract
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Condensation of anyons: local modules over a connected étale algebra

For a condensable algebra `A` (a connected étale algebra) in a modular category `C` over an
algebraically closed field of characteristic zero, with `C_A = TensorCat.RightMod A` the
category of right `A`-modules under the tensor product over `A`:

* the local modules form a braided fusion category, with the braiding induced by that of `C`;
* it is non-degenerate;
* its global dimension is `dim C / d(A)²`, its Gauss sums are those of `C` divided by `d(A)`, and
  the maps between the Grothendieck rings commute with the normalised S- and T-matrices;
* the Drinfeld centre of `C_A` is the Deligne product of `C` and the reverse of the category of
  local modules.
-/

universe w v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]

/-- **Local modules form a braided fusion category.**  Let `C` be a braided fusion category
over an algebraically closed field of characteristic zero, in particular a modular tensor
category, and `A` a connected étale algebra in it.  In the category `C_A` of right `A`-modules,
with the tensor product over `A`, the local modules

* contain the unit `A` and are closed under the tensor product, so form a monoidal full
  subcategory, which is a fusion category;
* are closed under right and left duals and under retracts;
* carry, for every two of them, exactly one isomorphism `M ⊗_A N ≅ N ⊗_A M` induced by the
  braiding `c_{M,N}` of `C`, and these isomorphisms are a braiding on the subcategory.

Neither a ribbon structure nor the triviality of the Müger centre of `C` is assumed.

Catalogue: qt-thm-w-local-modules-over-a-connected-etale-algebra-for
First proved or stated (we believe): Pareigis (1995), On braiding and dyslexia (braiding); Kirillov, Ostrik (2002), On a q-analogue of the McKay correspondence (semisimple setting); Davydov, Müger, Nikshych, Ostrik (2013), The Witt group of non-degenerate braided fusion categories (étale algebras). -/
theorem isFusion_braided_isLocal_of_isCondensable [IsFusion k C] (A : C) [MonObj A]
    [IsCommMonObj A] (hA : IsCondensable k A) :
    haveI := IsMultitensor.hasCoequalizers k C
    haveI : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
      IsMultitensor.preservesColimits_tensorLeft k
    haveI : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
      IsMultitensor.preservesColimits_tensorRight k
    ∃ _ : (RightMod.isLocal A).IsMonoidal,
      IsFusion k (RightMod.isLocal A).FullSubcategory ∧
      (∀ (M N : RightMod A), Nonempty (ExactPairing M N) ∨ Nonempty (ExactPairing N M) →
        RightMod.isLocal A M → RightMod.isLocal A N) ∧
      (∀ (M N : RightMod A), Nonempty (Retract N M) →
        RightMod.isLocal A M → RightMod.isLocal A N) ∧
      (∀ (M N : RightMod A), RightMod.isLocal A M → RightMod.isLocal A N →
        ∃! e : M ⊗ N ≅ N ⊗ M,
          coequalizer.π (M.act ▷ N.X)
            ((α_ M.X A N.X).hom ≫ M.X ◁ ((β_ A N.X).hom ≫ N.act)) ≫ e.hom.1 =
            (β_ M.X N.X).hom ≫ coequalizer.π (N.act ▷ M.X)
            ((α_ N.X A M.X).hom ≫ N.X ◁ ((β_ A M.X).hom ≫ M.act))) ∧
      ∃ b : BraidedCategory (RightMod.isLocal A).FullSubcategory,
        ∀ M N : (RightMod.isLocal A).FullSubcategory,
          coequalizer.π (M.obj.act ▷ N.obj.X)
            ((α_ M.obj.X A N.obj.X).hom ≫ M.obj.X ◁ ((β_ A N.obj.X).hom ≫ N.obj.act)) ≫ (b.braiding M N).hom.hom.1 =
            (β_ M.obj.X N.obj.X).hom ≫ coequalizer.π (N.obj.act ▷ M.obj.X)
            ((α_ N.obj.X A M.obj.X).hom ≫ N.obj.X ◁ ((β_ A M.obj.X).hom ≫ M.obj.act)) :=
  sorry

/-- **Local modules over a connected étale algebra in a non-degenerate category form a
non-degenerate category.**  Let `C` be a non-degenerate braided fusion category (trivial Müger
centre) over an algebraically closed field of characteristic zero and `A` a connected étale
algebra in it.  Then the category `C_A` of right modules is a fusion category, and so is the
braided category of local modules, in which every module with trivial double braiding with all
local modules is a finite direct sum of copies of `A`.

Catalogue: qt-thm-w-local-modules-over-a-connected-etale-algebra-in
First proved or stated (we believe): Böckenhauer, Evans, Kawahigashi (2000), Chiral structure of modular invariants for subfactors (subfactor setting); Kirillov, Ostrik (2002), On a q-analogue of the McKay correspondence (modular case); Davydov, Müger, Nikshych, Ostrik (2013), The Witt group of non-degenerate braided fusion categories (general case). -/
theorem hasTrivialMugerCenter_localMod_of_isCondensable [IsFusion k C]
    (hC : HasTrivialMugerCenter C) (A : C) [MonObj A] [IsCommMonObj A]
    (hA : IsCondensable k A) :
    haveI := IsMultitensor.hasCoequalizers k C
    haveI : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
      IsMultitensor.preservesColimits_tensorLeft k
    haveI : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
      IsMultitensor.preservesColimits_tensorRight k
    IsFusion k (RightMod A) ∧ IsFusion k (LocalMod A) ∧ HasTrivialMugerCenter (LocalMod A) :=
  sorry

/-- **Global dimension of the category of local modules.**  Let `C` be a modular tensor category
over an algebraically closed field of characteristic zero, with ribbon structure `θ`, and `A` a
connected étale algebra in it with `θ_A = id`.  Then `d(A) ≠ 0`; the ribbon category `L` of local
modules, with the tensor product over `A` and the braiding, the duals and the twist that `C` gives
it, is modular; its twist on a local module `M` is the twist of `C` on the underlying object; the
dimension of a local module `M` is then `d(M) / d(A)`, the global dimension is `dim C / d(A)²`, and
both Gauss sums `τ^± = ∑ θ_X^{±1} d(X)²` are those of `C` divided by `d(A)`.

In the source's terms these are the equations `D(C_A^loc) = D(C) / d(A)` and `ζ(C_A^loc) = ζ(C)`,
and the last part states them so.  Numbers `D` and `ζ` belong to a modular category if its matrices
`s = S / D` and `t = T / ζ`, where the first index of `S` carries a dual, satisfy `(s t)³ = s²` and
`s⁴ = 1`.  If `D` and `ζ` belong to `C`, then `D / d(A)` and `ζ` belong to the category of local
modules.  With these numbers, `s` and `t` commute with two maps between the Grothendieck rings, both
written as matrices: the map `G` forgets the action of `A` on a local module, and `F` takes an object
`V` to the local part of the free module `V ⊗ A`.

First proved or stated (we believe): Böckenhauer, Evans, Kawahigashi (2000), Chiral structure of modular invariants for subfactors (subfactor version); Kirillov, Ostrik (2002), On a q-analogue of the McKay correspondence (algebras in modular categories).
See more: kirillov-ostrik-ade p.23
Convention: `θ_A = id` is assumed, as on the cited page: without it the result differs from the text as we read it (`1 ⊕ e` in the toric code with `d(e) = -1` has dimension `0`) and `θ` induces no twist on local modules. The Gauss sums (`ζ` there) and the part on `s`, `t`, `G`, `F` are not in the text but in Theorem 4.5 on this page.

Catalogue: qt-thm-w-global-dimension-of-the-category-of-local-module -/
theorem premodularDim_localMod_of_isCondensable [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)
    (hC : IsModularTensorCategory k θ) (A : C) [MonObj A] [IsCommMonObj A]
    (hA : IsCondensable k A) (hθA : θ.hom.app A = 𝟙 A) :
    haveI : IsFusion k C := hC.1.1
    haveI := IsMultitensor.hasCoequalizers k C
    haveI : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
      IsMultitensor.preservesColimits_tensorLeft k
    haveI : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
      IsMultitensor.preservesColimits_tensorRight k
    ribbonScalarDim k θ A ≠ 0 ∧
      let L := Published5.LocalModules.ribbonCategory (hA.isRigidAlgebra hC.1.2 hθA) hθA
      let _ : RightRigidCategory (LocalMod A) := L.rightRigid
      let θA : 𝟭 (LocalMod A) ≅ 𝟭 (LocalMod A) := L.twist
      (∀ M : LocalMod A, (θA.hom.app M).1 = θ.hom.app M.X) ∧
        IsModularTensorCategory k θA ∧
        (∀ M : LocalMod A,
          ribbonScalarDim k θA M = ribbonScalarDim k θ M.X / ribbonScalarDim k θ A) ∧
        premodularDim k θA = premodularDim k θ / ribbonScalarDim k θ A ^ 2 ∧
        (∀ ε : ℤˣ, gaussSum k θA ε = gaussSum k θ ε / ribbonScalarDim k θ A) ∧
        ∀ [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]
          [Fintype (SimpleClass (LocalMod A))] [DecidableEq (SimpleClass (LocalMod A))] (D ζ : k),
          let s := D⁻¹ • dualSMatrix k θ
          let t := ζ⁻¹ • twistMatrix k θ
          let sA := (D / ribbonScalarDim k θ A)⁻¹ • dualSMatrix k θA
          let tA := ζ⁻¹ • twistMatrix k θA
          let G := LocalMod.forgetMatrix k A
          let F := LocalMod.freeMatrix k A
          (s * t) ^ 3 = s ^ 2 → s ^ 4 = 1 →
            ((sA * tA) ^ 3 = sA ^ 2 ∧ sA ^ 4 = 1) ∧
              s * G = G * sA ∧ t * G = G * tA ∧ F * s = sA * F ∧ F * t = tA * F :=
  sorry

/-- **The Drinfeld centre of the category of modules of a connected étale algebra.**  Let `C`
be a non-degenerate braided fusion category (trivial Müger centre), in particular a modular
tensor category, over an algebraically closed field of characteristic zero and `A` a connected
étale algebra in it.  Then `C_A` and its subcategory of local modules are fusion categories,
and the Drinfeld centre of `C_A` is, as a braided category, the Deligne product of `C` and the
category of local modules with the reversed braiding `c_{N,M}⁻¹`: a braided functor of two
variables exhibits it so.  No ribbon structure on `C` is assumed, as none is in the source.

Convention: the source's central objects carry `V ⊗ X ≅ X ⊗ V` and braid by the second's isomorphism; `TensorCat.DrinfeldCenter` (Mathlib's `Center`) carries the inverses and braids by the first, so the source's centre is this category with reversed braiding, the one used.

Catalogue: qt-thm-w-drinfeld-centre-of-the-module-category-of-a-conn
First proved or stated (we believe): Böckenhauer, Evans, Kawahigashi (2001), Longo–Rehren subfactors arising from α-induction (subfactor setting); Davydov, Müger, Nikshych, Ostrik (2013), The Witt group of non-degenerate braided fusion categories (general case). -/
theorem isDeligneProduct_drinfeldCenter_rightMod [IsFusion k C]
    (hC : HasTrivialMugerCenter C) (A : C) [MonObj A] [IsCommMonObj A]
    (hA : IsCondensable k A) :
    haveI := IsMultitensor.hasCoequalizers k C
    haveI : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
      IsMultitensor.preservesColimits_tensorLeft k
    haveI : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
      IsMultitensor.preservesColimits_tensorRight k
    IsFusion k (RightMod A) ∧ IsFusion k (LocalMod A) ∧
      (∃ (_ : Preadditive (DrinfeldCenter (RightMod A)))
        (_ : Linear k (DrinfeldCenter (RightMod A))), DrinfeldCenter.IsInherited k (RightMod A)) ∧
      ∀ [Preadditive (DrinfeldCenter (RightMod A))] [Linear k (DrinfeldCenter (RightMod A))],
        DrinfeldCenter.IsInherited k (RightMod A) →
      ∃ (T : C × LocalMod A ⥤ DrinfeldCenter (RightMod A)) (_ : T.Monoidal),
        IsDeligneProduct k T ∧
          @IsProdBraided C _ _ _ (LocalMod A) _ _ (reverseBraidedCategory (LocalMod A))
            (DrinfeldCenter (RightMod A)) _ _
            (reverseBraidedCategory (DrinfeldCenter (RightMod A))) T _ :=
  sorry

end TensorCat
