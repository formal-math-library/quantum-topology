import Canon.RepresentationTheory.GeometricLanglands.Satake
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RingTheory.AdicCompletion.Algebra

universe w v u u₁

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory

variable {𝒱 : Type u} [Category.{v} 𝒱] [Abelian 𝒱] [MonoidalCategory 𝒱] [SymmetricCategory 𝒱]
  [MonoidalPreadditive 𝒱] (𝔤 : 𝒱)

/-- See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §3.5, prose (p. 13).
Catalogue: rt-def-derived-satake-category. -/
structure ShiftedSymModule where
  /-- The complex `M` in `𝒱`. -/
  complex : CochainComplex 𝒱 ℤ
  /-- The coaction `M^j → 𝔤 ⊗ M^i`. -/
  coact (j i : ℤ) : complex.X j ⟶ 𝔤 ⊗ complex.X i
  shape (j i : ℤ) : j ≠ i + 1 → coact j i = 0
  coact_d (a c : ℤ) : complex.d a (a + 1) ≫ coact (a + 1) c =
    -(coact a (a - 1) ≫ 𝔤 ◁ complex.d (a - 1) c)
  coact_coact (a b c : ℤ) : coact a b ≫ 𝔤 ◁ coact b c ≫ (α_ 𝔤 𝔤 _).inv ≫
    cokernel.π (𝟙 (𝔤 ⊗ 𝔤) - (β_ 𝔤 𝔤).hom) ▷ complex.X c = 0

variable {𝔤}

/-- Morphisms of `Sym(𝔤^*[1])`-modules: chain maps commuting with the coactions.
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §3.5, prose (p. 13).
Catalogue: rt-def-derived-satake-category. -/
@[ext]
structure ShiftedSymModule.Hom (M N : ShiftedSymModule 𝔤) where
  /-- The chain map. -/
  hom : M.complex ⟶ N.complex
  comm (j i : ℤ) : M.coact j i ≫ 𝔤 ◁ hom.f i = hom.f j ≫ N.coact j i

/-- `Sym(𝔤^*[1])`-modules form a category.
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §3.5, prose (p. 13).
Catalogue: rt-def-derived-satake-category. -/
instance : Category (ShiftedSymModule 𝔤) where
  Hom := ShiftedSymModule.Hom
  id M := ⟨𝟙 _, fun _ _ => by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, fun j i => by
    simp only [HomologicalComplex.comp_f, whiskerLeft_comp, reassoc_of% f.comm, g.comm,
      Category.assoc]⟩
  id_comp f := ShiftedSymModule.Hom.ext (Category.id_comp f.hom)
  comp_id f := ShiftedSymModule.Hom.ext (Category.comp_id f.hom)
  assoc f g h := ShiftedSymModule.Hom.ext (Category.assoc f.hom g.hom h.hom)

/-- Coherence: bounded cohomology, each cohomology object dualizable in `𝒱` (finite-dimensional
for `𝒱` a category of representations; `Sym(𝔤^*[1])` is finite).
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §3.5, prose (p. 13).
Catalogue: rt-def-derived-satake-category. -/
def ShiftedSymModule.IsCoherent : ObjectProperty (ShiftedSymModule 𝔤) := fun M =>
  (∀ n, Nonempty (HasRightDual (M.complex.homology n))) ∧
    ∃ N : ℕ, ∀ n : ℤ, N < |n| → IsZero (M.complex.homology n)

variable (𝔤) in
/-- The quasi-isomorphisms of coherent `Sym(𝔤^*[1])`-modules: morphisms whose underlying chain
map is a quasi-isomorphism.
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §3.5, prose (p. 13).
Catalogue: rt-def-derived-satake-category. -/
def ShiftedSymModule.quasiIso :
    MorphismProperty (ShiftedSymModule.IsCoherent (𝔤 := 𝔤)).FullSubcategory :=
  fun _ _ f => QuasiIso ((ShiftedSymModule.IsCoherent (𝔤 := 𝔤)).ι.map f).hom

variable (𝔤) in
/-- The derived Satake category `Coh(Loc_Ǧ(S²)) = Coh(ǧ[-1]/Ǧ)` (`𝒱 = Rep(Ǧ)`, `𝔤 = ǧ` adjoint):
coherent `Sym(ǧ^*[1])`-modules localised at quasi-isomorphisms.
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §3.5, prose (p. 13).
Catalogue: rt-def-derived-satake-category. -/
def DerivedSatakeCategory : Type _ :=
  (ShiftedSymModule.quasiIso 𝔤).Localization

/-- The derived Satake category is a category (the localisation's).
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §3.5, prose (p. 13).
Catalogue: rt-def-derived-satake-category. -/
instance : Category (DerivedSatakeCategory 𝔤) :=
  MorphismProperty.instCategoryLocalization _

variable (𝔤) in
/-- The localisation functor from coherent `Sym(𝔤^*[1])`-modules to the derived Satake category.
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §3.5, prose (p. 13).
Catalogue: rt-def-derived-satake-category. -/
def DerivedSatakeCategory.Q :
    (ShiftedSymModule.IsCoherent (𝔤 := 𝔤)).FullSubcategory ⥤ DerivedSatakeCategory 𝔤 :=
  (ShiftedSymModule.quasiIso 𝔤).Q

end CategoryTheory

namespace Rep

variable {k : Type u} [Field k] {Γ : Type v} [Group Γ] (χ : Γ →* kˣ)

/-- `ofAdd n ↦ χ(γ)ⁿ tⁿ`, the action of `γ` on the basis of `O(𝔾_m) = k[t, t⁻¹]`.
See more: Zhu, *An introduction to affine Grassmannians and geometric Satake*, §5.5, p. 78.
Catalogue: rt-def-algebra-object-module-category. -/
def gmWeight (γ : Γ) : Multiplicative ℤ →* LaurentPolynomial k where
  toFun n := ((χ γ ^ n.toAdd : kˣ) : k) • LaurentPolynomial.T n.toAdd
  map_one' := by
    simp only [toAdd_one, zpow_ofNat, pow_zero, Units.val_one, LaurentPolynomial.T_zero, one_smul]
  map_mul' m n := by
    simp only [toAdd_mul, zpow_add, Units.val_mul, LaurentPolynomial.T_add, smul_mul_smul_comm]

/-- The regular representation `(g·f)(x) = f(xg)` of `𝔾_m` on `k[t, t⁻¹]` pulled back along `χ`:
`γ · tⁿ = χ(γ)ⁿ tⁿ`, by algebra automorphisms.
See more: Zhu, *An introduction to affine Grassmannians and geometric Satake*, §5.5, p. 78.
Catalogue: rt-def-algebra-object-module-category. -/
def gmRegularRep : Representation k Γ (LaurentPolynomial k) :=
  have hT (γ : Γ) (n : ℤ) : AddMonoidAlgebra.lift k (LaurentPolynomial k) ℤ (gmWeight χ γ)
      (LaurentPolynomial.T n) = ((χ γ ^ n : kˣ) : k) • LaurentPolynomial.T n :=
    (AddMonoidAlgebra.lift_single (gmWeight χ γ) n 1).trans (one_smul _ _)
  { toFun γ := (AddMonoidAlgebra.lift k (LaurentPolynomial k) ℤ (gmWeight χ γ)).toLinearMap
    map_one' := congrArg AlgHom.toLinearMap (AddMonoidAlgebra.algHom_ext
      (φ₂ := AlgHom.id k _) (fun n => (hT 1 n).trans (by
        simp only [map_one, one_zpow, Units.val_one, one_smul,
          LaurentPolynomial.single_eq_C_mul_T, one_mul, AlgHom.coe_id, id_eq]))
      (Subsingleton.elim _ _))
    map_mul' γ δ := congrArg AlgHom.toLinearMap (AddMonoidAlgebra.algHom_ext
      (φ₂ := (AddMonoidAlgebra.lift k (LaurentPolynomial k) ℤ (gmWeight χ γ)).comp
        (AddMonoidAlgebra.lift k _ ℤ (gmWeight χ δ))) (fun n => (hT (γ * δ) n).trans (by
          change _ = AddMonoidAlgebra.lift k _ ℤ (gmWeight χ γ) (AddMonoidAlgebra.lift k _ ℤ
            (gmWeight χ δ) (LaurentPolynomial.T n))
          rw [hT, map_smul, hT, smul_smul, map_mul, mul_zpow, Units.val_mul, mul_comm]))
      (Subsingleton.elim _ _)) }

/-- Zhu's `B = O(𝔾_m)`, the regular representation of `𝔾_m`, in `Rep k Γ` through
`χ : Γ →* kˣ` (`Γ = ᴸG^T`, `χ = d × cycl⁻¹`).
See more: Zhu, *An introduction to affine Grassmannians and geometric Satake*, §5.5, p. 78.
Catalogue: rt-def-algebra-object-module-category. -/
abbrev gmRegular : Rep.{u} k Γ := Rep.of (gmRegularRep χ)

/-- `B` is an algebra object of `Rep k Γ` (unit and multiplication of `k[t, t⁻¹]`);
`B-mod(Rep k Γ)` is `Mod (Rep k Γ) (gmRegular χ)`.
See more: Zhu, *An introduction to affine Grassmannians and geometric Satake*, §5.5, p. 78.
Catalogue: rt-def-algebra-object-module-category. -/
instance : MonObj (gmRegular χ) where
  one := Rep.ofHom ⟨Algebra.linearMap k _, fun γ => LinearMap.ext_ring (by
    change algebraMap k _ (Representation.trivial k Γ k γ 1) =
      AddMonoidAlgebra.lift k (LaurentPolynomial k) ℤ (gmWeight χ γ) (algebraMap k _ 1)
    simp only [Representation.isTrivial_def, LinearMap.id_coe, id_eq, map_one])⟩
  mul := Rep.ofHom ⟨LinearMap.mul' k _, fun γ => TensorProduct.ext' fun a b => by
    change LinearMap.mul' k _ (TensorProduct.map (gmRegularRep χ γ) (gmRegularRep χ γ)
      (a ⊗ₜ b)) = gmRegularRep χ γ (LinearMap.mul' k _ (a ⊗ₜ b))
    rw [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.mul'_apply]
    exact (map_mul (AddMonoidAlgebra.lift k (LaurentPolynomial k) ℤ (gmWeight χ γ)) a b).symm⟩
  one_mul := by
    ext : 2; exact TensorProduct.ext' fun r x => by
      simp only [tensorUnit_V, tensor_V, tensor_ρ, tensorUnit_ρ, hom_comp,
        ConcreteCategory.hom_ofHom, hom_whiskerRight,
        Representation.IntertwiningMap.comp_toLinearMap,
        Representation.IntertwiningMap.toLinearMap_rTensor, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.rTensor_tmul, Algebra.linearMap_apply, AddMonoidAlgebra.coe_algebraMap,
        Algebra.algebraMap_self, RingHom.coe_id, id_eq, LaurentPolynomial.single_eq_C_mul_T,
        LaurentPolynomial.T_zero, mul_one, LinearMap.mul'_apply, hom_hom_leftUnitor,
        Representation.TensorProduct.toLinearMap_lid, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
        Algebra.smul_def]
  mul_one := by
    ext : 2; exact TensorProduct.ext' fun x r => by
      simp only [tensorUnit_V, tensor_V, tensor_ρ, tensorUnit_ρ, hom_comp,
        ConcreteCategory.hom_ofHom, hom_whiskerLeft,
        Representation.IntertwiningMap.comp_toLinearMap,
        Representation.IntertwiningMap.toLinearMap_lTensor, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.lTensor_tmul, Algebra.linearMap_apply, AddMonoidAlgebra.coe_algebraMap,
        Algebra.algebraMap_self, RingHom.coe_id, id_eq, LaurentPolynomial.single_eq_C_mul_T,
        LaurentPolynomial.T_zero, mul_comm, one_mul, LinearMap.mul'_apply, hom_hom_rightUnitor,
        Representation.TensorProduct.toLinearMap_rid, LinearEquiv.coe_coe, TensorProduct.rid_tmul,
        Algebra.smul_def]
  mul_assoc := by
    ext : 2; exact TensorProduct.ext_threefold fun x y z => by
      simp only [tensor_V, tensor_ρ, hom_comp, ConcreteCategory.hom_ofHom, hom_whiskerRight,
        Representation.IntertwiningMap.comp_toLinearMap,
        Representation.IntertwiningMap.toLinearMap_rTensor, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.rTensor_tmul, LinearMap.mul'_apply, _root_.mul_assoc, hom_whiskerLeft,
        hom_hom_associator, Representation.IntertwiningMap.toLinearMap_lTensor,
        Representation.TensorProduct.toLinearMap_assoc, LinearEquiv.coe_coe,
        TensorProduct.assoc_tmul, LinearMap.lTensor_tmul]

end Rep

namespace CategoryTheory.ShriekSheafFormalism

variable {C : Type u₁} [Category.{v} C] [CartesianMonoidalCategory C]
  (F : ShriekSheafFormalism.{w} C) (A : C) [AddMonObj A]

/-- The unit `δ₀ = 0_! ℚ_ℓ` of the convolution `⋆` on `Shv(A)`.
See more: AGKRRV, *The stack of local systems with restricted variation*, §23.3.4 (p. 247).
Catalogue: rt-con-convolution-2. -/
def convolutionUnit : F.D A := (F.pushShriek (AddMonObj.zero : 𝟙_ C ⟶ A)).obj (𝟙_ _)

variable (hA : F.compactifiable (AddMonObj.add : A ⊗ A ⟶ A))

/-- `P ⊆ Shv(A)` is a `⋆`-monoidal ideal (as `QLisse(A)`): `K ⋆ L ∈ P` once `K ∈ P` or `L ∈ P`.
The addition of `A` is compactifiable, as for the group schemes of the source.
See more: AGKRRV, *The stack of local systems with restricted variation*, §23.3.4 (p. 247).
Catalogue: rt-con-convolution-2. -/
def IsConvolutionIdeal (P : ObjectProperty (F.D A)) : Prop :=
  ∀ K L, P K ∨ P L → P ((F.convolution A hA).obj (K, L))

variable {F A hA} {P : ObjectProperty (F.D A)}

/-- The (non-unital) convolution `⋆` on a `⋆`-ideal `P`.
See more: AGKRRV, *The stack of local systems with restricted variation*, §23.3.4 (p. 247).
Catalogue: rt-con-convolution-2. -/
def IsConvolutionIdeal.convolution (hP : F.IsConvolutionIdeal A hA P) :
    P.FullSubcategory × P.FullSubcategory ⥤ P.FullSubcategory :=
  P.lift (P.ι.prod P.ι ⋙ F.convolution A hA) fun X => hP _ _ (Or.inl X.1.property)

/-- The right-lax structure `ι^R K ⋆ ι^R L → ι^R(K ⋆ L)` of the right adjoint of
`ι : P ↪ Shv(A)`, the transpose of `ε_K ⋆ ε_L`.
See more: AGKRRV, *The stack of local systems with restricted variation*, §23.3.4 (p. 247).
Catalogue: rt-con-convolution-2. -/
def IsConvolutionIdeal.rightLaxMu (hP : F.IsConvolutionIdeal A hA P)
    {R : F.D A ⥤ P.FullSubcategory} (adj : P.ι ⊣ R) (K L : F.D A) :
    hP.convolution.obj (R.obj K, R.obj L) ⟶ R.obj ((F.convolution A hA).obj (K, L)) :=
  adj.homEquiv _ _ ((F.convolution A hA).map (Prod.mkHom (adj.counit.app K) (adj.counit.app L)))

end CategoryTheory.ShriekSheafFormalism

namespace CategoryTheory.Functor

variable {R : Type u₁} [CommRing R] (I : Ideal R) {𝒞 𝒞' 𝒟 : Type*} [Category 𝒞] [Category 𝒞']
  [Category 𝒟] [Preadditive 𝒞'] [Preadditive 𝒟]

/-- `Φ_diag : 𝒞' → 𝒟`, `𝒞' = D^b(Coh^Ǧ(ĝ̃))^∧` (completion at `Ñ`, `I ⊆ R = O(ť)` the ideal of `0`),
`res : D^b(Coh^Ǧ(g̃)) → 𝒞'`, `a` the `Ô(ť)`-action, `m` the log monodromy of `𝒟 = D̂`: `m̂`
extending `m` to `Ô = AdicCompletion I R`, and `Φ_diag ∘ res ≅ Φ` intertwining `a` with `m̂`.
See more: Bezrukavnikov, *On two geometric realizations of an affine Hecke algebra*, §4.3 (p. 26).
Catalogue: rt-con-construction-functor-diag-d-b-d. -/
structure AdicLift (res : 𝒞 ⥤ 𝒞') (Φ : 𝒞 ⥤ 𝒟) (a : AdicCompletion I R →+* End (𝟭 𝒞'))
    (m : R →+* End (𝟭 𝒟)) where
  /-- The extension `m̂` of the log monodromy to the completion. -/
  monodromy : AdicCompletion I R →+* End (𝟭 𝒟)
  monodromy_comp : monodromy.comp (algebraMap R (AdicCompletion I R)) = m
  /-- The functor `Φ_diag`. -/
  lift : 𝒞' ⥤ 𝒟
  /-- `Φ_diag ∘ res ≅ Φ`. -/
  iso : res ⋙ lift ≅ Φ
  map_app (r : AdicCompletion I R) (X : 𝒞') :
    lift.map ((a r).app X) = (monodromy r).app (lift.obj X)

end CategoryTheory.Functor
