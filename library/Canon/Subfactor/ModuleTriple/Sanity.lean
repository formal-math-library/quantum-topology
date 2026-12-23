import Canon.Subfactor.ModuleTriple
import Canon.Subfactor.Extremal
import Canon.Subfactor.RelativeCommutant
import Canon.Subfactor.EvenPart.Sanity
import Canon.Lemmas.Subfactor.FiniteIndexExpectation
import Canon.Lemmas.Subfactor.EvenBimodSimplePower
import Canon.Subfactor.FiniteDepthSubfactor.Sanity
import Canon.Subfactor.Extremal.Sanity
import Canon.Subfactor.PimsnerPopa.Sanity
import Canon.Subfactor.Index.Sanity
import Canon.Subfactor.Factor.Sanity

/-!
# Tests for the module category of a subfactor

The triple `(C, 𝓜, X)` of a subfactor `N ≤ M` of finite index consists of its even part `C`, of
the category `𝓜 = Subfactor.OddBimod` of the odd bimodules of `N` seen as a subalgebra of the
algebra `M`, on which `C` acts, and of the object `X`, the algebra `M` with `N` acting on the left
and `M` on the right. The first tests are about the category of odd bimodules of any subalgebra
`N` of an algebra `M`; the last sections are about subfactors.

The morphisms of the category are all the bimodule maps. The even bimodules act by the tensor
product over `N` on the left, on objects and on morphisms, additively and linearly in each
variable, and the associativity and unit isomorphisms of the action are
`[[r ⊗ s] ⊗ y] ↦ [r ⊗ [s ⊗ y]]` and `[a ⊗ y] ↦ a y`. The object
`X` is `M` itself with the two multiplications. The odd bimodules are closed under the action,
finite direct sums and direct summands, and they form the smallest class with these properties
that contains `X`. When `M` is finitely generated as a left module over `N`, so is every odd
bimodule; then the direct sum of infinitely many copies of `X` is not odd, and neither is the
tensor product of `X` with the direct sum of infinitely many copies of `N`, so that bimodules
outside the even part do not act.

The endomorphisms of `X` are the left multiplications by the elements of `M` that commute with
`N`, with composition as the product in the opposite order; they are all scalar exactly when
these elements are scalars. When a unit of `M` normalises `N`, the even bimodule `N` twisted by
the conjugation fixes `X`. For the inclusion of the scalars in `ℚ × ℚ` the object `X` has an
endomorphism that is not scalar, and its direct summand `ℚ × 0` is an object of the category.

The triple of a subfactor `N ≤ M` of finite index is the pair of the action of the even part on
`𝓜` and of the object `X`. The factors may be of any type, and finite index means that some
conditional expectation of `M` onto `N` has finite index; when `M` has a trace this is the
finiteness of the index of Jones, so that factors `N ≤ M` of type II₁ with `[M : N] < ∞` have a
triple, and for them the category that acts is `Subfactor.EvenPart`. A simple bimodule of the
category that acts is contained in a tensor power `M ⊗_N ⋯ ⊗_N M`, and when these powers are
semisimple bimodules, every bimodule contained in one of them acts. The action is the one
above, on objects, on morphisms and in its associativity and unit isomorphisms, it is additive
and `ℂ`-linear in each variable, and `X` is `M` with the two multiplications. The objects of `𝓜`
are the direct summands of the bimodules `R ⊗_N M` with `R` in the even part, and `𝓜` is the
smallest class of `N`-`M`-bimodules that contains `X` and is closed under the action, finite
direct sums and direct summands. The endomorphism algebra of `X` is the relative commutant
`N' ∩ M`, and `X` has only scalar endomorphisms exactly when the subfactor is irreducible.
Because the index is finite, every object of `𝓜` is finitely generated as a left module over
`N`, and the two bimodules above are not objects. The trivial subfactor `M ≤ M` of a factor of
any type is irreducible; the algebra of all bounded operators of `ℓ²`, which is not a factor
of type II₁, is an instance, for which the index of Jones is infinite. For the fixed points
of an automorphism of order two of the von Neumann algebra of a group, a subfactor of index two,
the subfactor is irreducible, the even part has the fusion rules of the group with two elements,
and its object of order two fixes `X`; a hyperfinite subfactor of index two is an instance, and
it has finite depth: the category `C` of its triple is a fusion category. A subfactor of index
four on the diagonal of `2 × 2` matrices is not irreducible, and `X` has an endomorphism that is
not scalar; another subfactor of index four does not have finite depth, and the category `C` of
its triple is not a fusion category. The last three tests say of an irreducible subfactor of
index two that `X` has only scalar endomorphisms, that the second bimodule above is not an
object of `𝓜`, and where the unit isomorphism of the action sends the class of `a ⊗ y`.
-/

namespace Subfactor

namespace ModuleTripleSanity

universe w u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction TensorProduct
  MulOpposite ModuleCat.Algebra

section

variable {k : Type w} [CommRing k] {M : Type u} [Ring M] [Algebra k M] (N : Subalgebra k M)

/-! ### The category and the action -/

/-- The morphisms of the category of odd bimodules are all the bimodule maps. -/
theorem oddBimod_hom_bijective (X Y : OddBimod N) :
    Function.Bijective (fun f : X ⟶ Y => f.hom) :=
  ⟨fun _ _ h => ObjectProperty.hom_ext _ h, fun g => ⟨ObjectProperty.homMk g, rfl⟩⟩

/-- Identities and composition of odd bimodules are those of maps of bimodules. -/
theorem oddBimod_comp_hom {X Y Z : OddBimod N} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (𝟙 X : X ⟶ X).hom = 𝟙 X.obj ∧ (f ≫ g).hom = f.hom ≫ g.hom :=
  ⟨rfl, rfl⟩

/-- Sums and scalar multiples of morphisms of odd bimodules are those of maps of bimodules. -/
theorem oddBimod_add_smul_hom {X Y : OddBimod N} (f g : X ⟶ Y) (c : k) :
    (f + g).hom = f.hom + g.hom ∧ (c • f).hom = c • f.hom :=
  ⟨rfl, rfl⟩

/-- An even bimodule acts on an odd bimodule by the tensor product over `N` on the left. -/
theorem actionObj_obj (R : EvenBimod N) (Y : OddBimod N) :
    (R ⊙ₗ Y).obj = bimodTensor (A := N) (B := N) (C := M) R.obj Y.obj := rfl

/-- The action on morphisms: a map `f` of even bimodules and a map `g` of odd bimodules send the
class of `r ⊗ y` to the class of `f r ⊗ g y`. -/
theorem actionHom_tmul {R R' : EvenBimod N} {Y Y' : OddBimod N} (f : R ⟶ R') (g : Y ⟶ Y')
    (r : R.obj.toModuleCat) (y : Y.obj) :
    (f ⊙ₗₘ g).hom.hom (bimodTensor.tmul r y) = bimodTensor.tmul (f.hom.hom r) (g.hom.hom y) ∧
      (f ⊵ₗ Y).hom.hom (bimodTensor.tmul r y) = bimodTensor.tmul (f.hom.hom r) y ∧
      (R ⊴ₗ g).hom.hom (bimodTensor.tmul r y) = bimodTensor.tmul r (g.hom.hom y) :=
  ⟨bimodTensor.map_tmul (A := N) (B := N) (C := M) f.hom g.hom r y,
    bimodTensor.map_tmul (A := N) (B := N) (C := M) f.hom (𝟙 Y.obj) r y,
    bimodTensor.map_tmul (A := N) (B := N) (C := M) (𝟙 R.obj.toModuleCat) g.hom r y⟩

/-- The action is additive and `k`-linear in each variable on morphisms. -/
theorem actionHom_add_smul {R R' : EvenBimod N} {Y Y' : OddBimod N} (f f' : R ⟶ R')
    (g g' : Y ⟶ Y') (c : k) :
    (f + f') ⊵ₗ Y = f ⊵ₗ Y + f' ⊵ₗ Y ∧ R ⊴ₗ (g + g') = R ⊴ₗ g + R ⊴ₗ g' ∧
      (c • f) ⊵ₗ Y = c • f ⊵ₗ Y ∧ R ⊴ₗ (c • g) = c • R ⊴ₗ g :=
  ⟨ObjectProperty.hom_ext _
      (bimodTensor.map_add_left (A := N) (B := N) (C := M) f.hom f'.hom (𝟙 Y.obj)),
    ObjectProperty.hom_ext _
      (bimodTensor.map_add_right (A := N) (B := N) (C := M) (𝟙 R.obj) g.hom g'.hom),
    ObjectProperty.hom_ext _
      (bimodTensor.map_smul_left (A := N) (B := N) (C := M) c f.hom (𝟙 Y.obj)),
    ObjectProperty.hom_ext _
      (bimodTensor.map_smul_right (A := N) (B := N) (C := M) c (𝟙 R.obj) g.hom)⟩

/-- The associativity isomorphism of the action sends the class of `(r ⊗ s) ⊗ y` to the class of
`r ⊗ (s ⊗ y)`. -/
theorem actionAssocIso_hom_tmul (R S : EvenBimod N) (Y : OddBimod N) (r : R.obj.toModuleCat)
    (s : S.obj.toModuleCat) (y : Y.obj) :
    (αₗ R S Y).hom.hom.hom (bimodTensor.tmul (bimodTensor.tmul r s) y) =
      bimodTensor.tmul r (bimodTensor.tmul s y) :=
  bimodTensor.assocHom_tmul (A := N) (B := N) (C := N) (D := M) R.obj.toModuleCat
    S.obj.toModuleCat Y.obj r s y

/-- The unit isomorphism of the action sends the class of `a ⊗ y`, with `a` in the unit bimodule
`N`, to `a y`. -/
theorem actionUnitIso_hom_tmul (Y : OddBimod N) (a : N) (y : Y.obj) :
    (λₗ[EvenBimod N] Y).hom.hom.hom (bimodTensor.tmul (regularBimod.equiv k N a) y) =
      (a ⊗ₜ[k] (1 : Mᵐᵒᵖ)) • y :=
  (bimodTensor.leftUnitorHom_tmul (A := N) (B := M) Y.obj (regularBimod.equiv k N a) y).trans
    (by rw [AddEquiv.symm_apply_apply])

/-! ### The object `X` -/

/-- The identification of `M` with the underlying additive group of the `N`-`M`-bimodule `M`. -/
def generatorEquiv : M ≃+ generatorBimodule N :=
  regularBimod.equiv k M

/-- On the `N`-`M`-bimodule `M` the element `a ⊗ₜ op b`, with `a` in `N` and `b` in `M`, acts as
`m ↦ a * m * b`. -/
theorem smul_generatorEquiv (a : N) (b : Mᵐᵒᵖ) (m : M) :
    (a ⊗ₜ[k] b) • generatorEquiv N m = generatorEquiv N ((a : M) * m * b.unop) :=
  regularBimod.smul_equiv (a : M) b m

/-- The object `X` of the category of odd bimodules is the algebra `M` itself, with `N` acting by
multiplication on the left and `M` by multiplication on the right. -/
theorem exists_generator_addEquiv :
    ∃ e : M ≃+ (OddBimod.generator N).obj,
      ∀ (a : N) (b m : M), (a ⊗ₜ[k] op b) • e m = e ((a : M) * m * b) :=
  ⟨generatorEquiv N, fun a b m => smul_generatorEquiv N a (op b) m⟩

/-- Scalars act on the `N`-`M`-bimodule `M` as on the algebra `M`. -/
theorem base_smul_generatorEquiv (c : k) (m : M) :
    c • generatorEquiv N m = generatorEquiv N (c • m) := by
  rw [bimodTensor.base_smul_def, Algebra.TensorProduct.algebraMap_apply, smul_generatorEquiv,
    MulOpposite.unop_one, mul_one, Subalgebra.coe_algebraMap, ← Algebra.smul_def]

/-! ### The bimodules generated by `X` -/

/-- The odd bimodules are closed under direct summands. -/
theorem isOddBimodule_isStableUnderRetracts : (IsOddBimodule N).IsStableUnderRetracts where
  of_retract r := fun ⟨R, hR, ⟨ρ⟩⟩ => ⟨R, hR, ⟨r.trans ρ⟩⟩

/-- A bimodule isomorphic to an odd bimodule is odd. -/
theorem isOddBimodule_of_iso {Y Z : ModuleCat.{u} (N ⊗[k] Mᵐᵒᵖ)} (e : Y ≅ Z)
    (hZ : IsOddBimodule N Z) : IsOddBimodule N Y :=
  (isOddBimodule_isStableUnderRetracts N).of_retract (Retract.ofIso e) hZ

attribute [local instance] Abelian.hasFiniteBiproducts in
/-- The odd bimodules are closed under finite direct sums: if `Y j` is a direct summand of
`R j ⊗_N M`, then the product of the `Y j` is a direct summand of `(⨁ R j) ⊗_N M`. -/
theorem isOddBimodule_isClosedUnderFiniteProducts :
    (IsOddBimodule N).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ :=
    { limitsOfShape_le := by
        rintro Y ⟨p⟩
        have hj : ∀ j : J, IsOddBimodule N (p.diag.obj ⟨j⟩) := fun j => p.prop_diag_obj ⟨j⟩
        choose R hR ρ using hj
        cases nonempty_fintype J
        let ρ' : ∀ j, Retract (p.diag.obj ⟨j⟩)
            (bimodTensor (A := N) (B := N) (C := M) (R j).toModuleCat (generatorBimodule N)) :=
          fun j => (ρ j).some
        let S : BimodCatB k N := ⨁ R
        have hS : IsEvenBimodule N S := fun P h₁ h₂ h₃ h =>
          P.prop_of_isLimit_fan (biproduct.isLimit R) (fun j => hR j P h₁ h₂ h₃ h)
        let ι : ∀ j, (R j).toModuleCat ⟶ S.toModuleCat := fun j => biproduct.ι R j
        let π : ∀ j, S.toModuleCat ⟶ (R j).toModuleCat := fun j => biproduct.π R j
        have hιπ : ∀ j, ι j ≫ π j = 𝟙 _ := fun j => biproduct.ι_π_self R j
        have hιπ' : ∀ j l, j ≠ l → ι j ≫ π l = 0 := fun j l h => biproduct.ι_π_ne R h
        let c : Cone p.diag :=
          { pt := bimodTensor (A := N) (B := N) (C := M) S.toModuleCat (generatorBimodule N)
            π := Discrete.natTrans fun j =>
              bimodTensor.map (A := N) (B := N) (C := M) (π j.as) (𝟙 (generatorBimodule N)) ≫
                (ρ' j.as).r }
        refine ⟨S, hS, ⟨⟨∑ j, p.π.app ⟨j⟩ ≫ (ρ' j).i ≫
          bimodTensor.map (A := N) (B := N) (C := M) (ι j) (𝟙 (generatorBimodule N)),
          p.isLimit.lift c, ?_⟩⟩⟩
        refine p.isLimit.hom_ext ?_
        rintro ⟨j⟩
        rw [Category.assoc, p.isLimit.fac, Category.id_comp, Preadditive.sum_comp]
        show ∑ l, (p.π.app ⟨l⟩ ≫ (ρ' l).i ≫ bimodTensor.map (ι l) (𝟙 (generatorBimodule N))) ≫
          bimodTensor.map (π j) (𝟙 (generatorBimodule N)) ≫ (ρ' j).r = _
        rw [Finset.sum_eq_single j]
        · rw [Category.assoc, Category.assoc, ← Category.assoc (bimodTensor.map (ι j) _),
            bimodTensor.map_comp, hιπ, Category.comp_id, bimodTensor.map_id, Category.id_comp,
            (ρ' j).retract, Category.comp_id]
        · intro l _ hl
          rw [Category.assoc, Category.assoc, ← Category.assoc (bimodTensor.map (ι l) _),
            bimodTensor.map_comp, hιπ' l j hl, bimodTensor.map_zero_left, Limits.zero_comp,
            Limits.comp_zero, Limits.comp_zero]
        · intro h
          exact absurd (Finset.mem_univ j) h }

/-- The bimodule `M` is odd, and the tensor product over `N` of an even bimodule with an odd
bimodule is odd. -/
theorem isOddBimodule_action (R : EvenBimod N) (Y : OddBimod N) :
    IsOddBimodule N (generatorBimodule N) ∧
      IsOddBimodule N (bimodTensor (A := N) (B := N) (C := M) R.obj Y.obj) :=
  ⟨(OddBimod.generator N).property, (R ⊙ₗ Y).property⟩

/-- The odd bimodules are the bimodules generated by `X`: an `N`-`M`-bimodule is odd exactly when
it lies in every class of `N`-`M`-bimodules that contains the bimodule `M` and is closed under
the tensor product with the even bimodules, under finite products, which are the finite direct
sums, and under retracts, which are the direct summands. -/
theorem isOddBimodule_iff_forall (Y : ModuleCat.{u} (N ⊗[k] Mᵐᵒᵖ)) :
    IsOddBimodule N Y ↔ ∀ P : ObjectProperty (ModuleCat.{u} (N ⊗[k] Mᵐᵒᵖ)),
      (∀ R : BimodCatB k N, IsEvenBimodule N R → ∀ Z : ModuleCat.{u} (N ⊗[k] Mᵐᵒᵖ), P Z →
        P (bimodTensor (A := N) (B := N) (C := M) R.toModuleCat Z)) →
      P.IsClosedUnderFiniteProducts → P.IsStableUnderRetracts → P (generatorBimodule N) → P Y :=
  ⟨fun ⟨R, hR, ⟨ρ⟩⟩ _ h₁ _ h₃ h => h₃.of_retract ρ (h₁ R hR _ h),
    fun h => h (IsOddBimodule N) (fun _ hR _ hZ => isOddBimodule_bimodTensor N hR hZ)
      (isOddBimodule_isClosedUnderFiniteProducts N) (isOddBimodule_isStableUnderRetracts N)
      (isOddBimodule_generatorBimodule N)⟩

/-! ### Finite generation on the left -/

attribute [local instance] Abelian.hasFiniteBiproducts in
/-- If finitely many elements generate `M` as a left module over `N`, then every odd bimodule is
finitely generated under the left action of `N`: the even bimodules are, and so is `M`. -/
theorem isLeftFinite_of_isOddBimodule {n : ℕ} (b : Fin n → M)
    (hb : ∀ m : M, ∃ a : Fin n → N, m = ∑ i, (a i : M) * b i)
    {Y : ModuleCat.{u} (N ⊗[k] Mᵐᵒᵖ)} (hY : IsOddBimodule N Y) : IsLeftFinite Y := by
  have hG : IsLeftFinite (inclusionBimodule N).toModuleCat := by
    let e : M ≃+ (inclusionBimodule N).toModuleCat := regularBimod.equiv k M
    refine ⟨Fin n, inferInstance, fun i => e (b i), fun y => ?_⟩
    obtain ⟨m, rfl⟩ := e.surjective y
    obtain ⟨a, ha⟩ := hb m
    refine ⟨a, ?_⟩
    have h : ∀ i, (a i ⊗ₜ[k] (1 : Nᵐᵒᵖ)) • e (b i) = e ((a i : M) * b i) := fun i => by
      have h' : (a i ⊗ₜ[k] op (1 : N)) • e (b i) = e ((a i : M) * b i * ((1 : N) : M)) :=
        regularBimod.smul_equiv (a i : M) (op ((1 : N) : M)) (b i)
      rwa [MulOpposite.op_one, OneMemClass.coe_one, mul_one] at h'
    rw [Finset.sum_congr rfl fun i _ => h i, ← map_sum, ← ha]
  have hX : IsLeftFinite (generatorBimodule N) := by
    refine ⟨Fin n, inferInstance, fun i => generatorEquiv N (b i), fun y => ?_⟩
    obtain ⟨m, rfl⟩ := (generatorEquiv N).surjective y
    obtain ⟨a, ha⟩ := hb m
    refine ⟨a, ?_⟩
    have h : ∀ i, (a i ⊗ₜ[k] (1 : Mᵐᵒᵖ)) • generatorEquiv N (b i) =
        generatorEquiv N ((a i : M) * b i) := fun i => by
      rw [smul_generatorEquiv, MulOpposite.unop_one, mul_one]
    rw [Finset.sum_congr rfl fun i _ => h i, ← map_sum, ← ha]
  obtain ⟨R, hR, ⟨ρ⟩⟩ := hY
  have := BimodCatB.monoidalPreadditiveB k N
  have hR' : IsLeftFinite R.toModuleCat := isLeftFinite_of_summandOfPowers hG
    (hR (SummandOfPowers (inclusionBimodule N)) (summandOfPowers_isMonoidal _)
      (summandOfPowers_isClosedUnderFiniteProducts _) (summandOfPowers_isStableUnderRetracts _)
      (summandOfPowers_self _))
  refine IsLeftFinite.of_surjective ρ.r (fun y => ⟨ρ.i.hom y, ?_⟩)
    (isLeftFinite_bimodTensor hR' hX)
  exact congrArg (fun g : Y ⟶ Y => g.hom y) ρ.retract

/-- If finitely many elements generate `M` as a left module over `N`, then every object of the
category of odd bimodules is finitely generated as a left module over `N`. -/
theorem exists_left_generators_of_oddBimod {n : ℕ} (b : Fin n → M)
    (hb : ∀ m : M, ∃ a : Fin n → N, m = ∑ i, (a i : M) * b i) (Y : OddBimod N) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → Y.obj), ∀ y : Y.obj,
      ∃ a : ι → N, y = ∑ i, (a i ⊗ₜ[k] (1 : Mᵐᵒᵖ)) • x i :=
  isLeftFinite_of_isOddBimodule N b hb Y.property

/-- A bimodule outside the category: if finitely many elements generate `M` as a left module over
`N` and `M` is not zero, the direct sum of countably many copies of the bimodule `M` is not
odd. -/
theorem not_isOddBimodule_finsupp [Nontrivial M] {n : ℕ} (b : Fin n → M)
    (hb : ∀ m : M, ∃ a : Fin n → N, m = ∑ i, (a i : M) * b i) :
    ¬ IsOddBimodule N (ModuleCat.of (N ⊗[k] Mᵐᵒᵖ) (ℕ →₀ generatorBimodule N)) := fun h =>
  not_isLeftFinite_finsupp_of_ne_zero (y₀ := generatorEquiv N 1)
    (fun h0 => one_ne_zero ((generatorEquiv N).injective (h0.trans (map_zero _).symm)))
    (isLeftFinite_of_isOddBimodule N b hb h)

/-- Only the even bimodules act. If finitely many elements generate `M` as a left module over `N`
and `M` is not zero, the tensor product over `N` of the direct sum of countably many copies of
the unit bimodule `N`, which is not an even bimodule, with the bimodule `M` is not odd. -/
theorem not_isOddBimodule_bimodTensor_finsupp [Nontrivial M] {n : ℕ} (b : Fin n → M)
    (hb : ∀ m : M, ∃ a : Fin n → N, m = ∑ i, (a i : M) * b i) :
    ¬ IsOddBimodule N (bimodTensor (A := N) (B := N) (C := M)
      (ModuleCat.of (N ⊗[k] Nᵐᵒᵖ) (ℕ →₀ regularBimod k N)) (generatorBimodule N)) := fun h =>
  not_isLeftFinite_bimodTensor_finsupp (y₀ := generatorEquiv N 1)
    (fun h0 => one_ne_zero ((generatorEquiv N).injective (h0.trans (map_zero _).symm)))
    (isLeftFinite_of_isOddBimodule N b hb h)

/-! ### The endomorphisms of `X` -/

/-- Every endomorphism of the bimodule `M` is the left multiplication by the image of `1`. -/
theorem generator_hom_apply (f : generatorBimodule N ⟶ generatorBimodule N) (m : M) :
    f.hom (generatorEquiv N m) =
      generatorEquiv N ((generatorEquiv N).symm (f.hom (generatorEquiv N 1)) * m) := by
  have h := smul_generatorEquiv N 1 (op m) 1
  rw [OneMemClass.coe_one, one_mul, one_mul, MulOpposite.unop_op] at h
  obtain ⟨c, hc⟩ := (generatorEquiv N).surjective (f.hom (generatorEquiv N 1))
  rw [← h, map_smul, ← hc, smul_generatorEquiv, AddEquiv.symm_apply_apply, OneMemClass.coe_one,
    one_mul, MulOpposite.unop_op]

/-- The image of `1` under an endomorphism of the bimodule `M` commutes with `N`. -/
theorem generator_hom_one_mem (f : generatorBimodule N ⟶ generatorBimodule N) :
    (generatorEquiv N).symm (f.hom (generatorEquiv N 1)) ∈
      Subalgebra.centralizer k (N : Set M) := by
  intro a ha
  have h := smul_generatorEquiv N ⟨a, ha⟩ 1 1
  rw [MulOpposite.unop_one, mul_one, mul_one] at h
  obtain ⟨c, hc⟩ := (generatorEquiv N).surjective (f.hom (generatorEquiv N 1))
  have h1 := generator_hom_apply N f a
  rw [← h, map_smul, ← hc, smul_generatorEquiv, AddEquiv.symm_apply_apply, MulOpposite.unop_one,
    mul_one] at h1
  rw [← hc, AddEquiv.symm_apply_apply]
  exact (generatorEquiv N).injective h1

/-- The image of `1` under a composite of endomorphisms of the bimodule `M` is the product of the
images, in the opposite order. -/
theorem generator_hom_comp_one (f g : generatorBimodule N ⟶ generatorBimodule N) :
    (generatorEquiv N).symm ((f ≫ g).hom (generatorEquiv N 1)) =
      (generatorEquiv N).symm (g.hom (generatorEquiv N 1)) *
        (generatorEquiv N).symm (f.hom (generatorEquiv N 1)) := by
  have h := generator_hom_apply N g ((generatorEquiv N).symm (f.hom (generatorEquiv N 1)))
  rw [AddEquiv.apply_symm_apply] at h
  exact (congrArg (generatorEquiv N).symm h).trans ((generatorEquiv N).symm_apply_apply _)

/-- The image of `1` under a scalar multiple of an endomorphism of the bimodule `M`. -/
theorem generator_hom_smul_one (c : k) (f : generatorBimodule N ⟶ generatorBimodule N) :
    (generatorEquiv N).symm ((c • f).hom (generatorEquiv N 1)) =
      c • (generatorEquiv N).symm (f.hom (generatorEquiv N 1)) := by
  obtain ⟨m, hm⟩ := (generatorEquiv N).surjective (f.hom (generatorEquiv N 1))
  have h : (c • f).hom (generatorEquiv N 1) = c • f.hom (generatorEquiv N 1) := rfl
  rw [h, ← hm, base_smul_generatorEquiv, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]

/-- The left multiplication by an element of `M` that commutes with `N`, as an endomorphism of
the object `X`. -/
noncomputable def generatorMul (c : Subalgebra.centralizer k (N : Set M)) :
    OddBimod.generator N ⟶ OddBimod.generator N :=
  ObjectProperty.homMk (bimodTensor.homOfPure (A := N) (B := M) (X := generatorBimodule N)
    (Z := generatorBimodule N)
    (((generatorEquiv N).toAddMonoidHom.comp (AddMonoidHom.mulLeft (c : M))).comp
      (generatorEquiv N).symm.toAddMonoidHom)
    (fun a b x => by
      obtain ⟨m, rfl⟩ := (generatorEquiv N).surjective x
      simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply,
        AddMonoidHom.coe_mulLeft]
      rw [smul_generatorEquiv, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply,
        smul_generatorEquiv, ← mul_assoc, ← mul_assoc, ← c.2 a a.2, mul_assoc (a : M) c m]))

theorem generatorMul_apply (c : Subalgebra.centralizer k (N : Set M)) (m : M) :
    (generatorMul N c).hom.hom (generatorEquiv N m) = generatorEquiv N (c * m) := by
  show generatorEquiv N ((c : M) * (generatorEquiv N).symm (generatorEquiv N m)) = _
  rw [AddEquiv.symm_apply_apply]

/-- The endomorphism algebra of `X`. The endomorphisms of the object `X` of the category of odd
bimodules are the left multiplications by the elements of `M` that commute with `N`: sending an
endomorphism to the image of `1` is an additive bijection onto the centraliser of `N` in `M`,
which carries the identity to `1`, composition to the product and scalar multiples to scalar
multiples. -/
theorem exists_end_generator_addEquiv :
    ∃ e : (OddBimod.generator N ⟶ OddBimod.generator N) ≃+
        Subalgebra.centralizer k (N : Set M),
      (∀ (f : OddBimod.generator N ⟶ OddBimod.generator N) (m : M),
        f.hom.hom (generatorEquiv N m) = generatorEquiv N ((e f : M) * m)) ∧
      e (𝟙 (OddBimod.generator N)) = 1 ∧
      (∀ f g : OddBimod.generator N ⟶ OddBimod.generator N, e (f ≫ g) = e g * e f) ∧
      ∀ (c : k) (f : OddBimod.generator N ⟶ OddBimod.generator N), e (c • f) = c • e f :=
  ⟨{ toFun := fun f => ⟨(generatorEquiv N).symm (f.hom.hom (generatorEquiv N 1)),
        generator_hom_one_mem N f.hom⟩
     invFun := generatorMul N
     left_inv := fun f => ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun x => by
        obtain ⟨m, rfl⟩ := (generatorEquiv N).surjective x
        exact (generatorMul_apply N _ m).trans (generator_hom_apply N f.hom m).symm))
     right_inv := fun c => Subtype.ext (((congrArg (generatorEquiv N).symm
        (generatorMul_apply N c 1)).trans ((generatorEquiv N).symm_apply_apply _)).trans
        (mul_one (c : M)))
     map_add' := fun f g => Subtype.ext (map_add (generatorEquiv N).symm _ _) },
    fun f m => generator_hom_apply N f.hom m, Subtype.ext ((generatorEquiv N).symm_apply_apply 1),
    fun f g => Subtype.ext (generator_hom_comp_one N f.hom g.hom),
    fun c f => Subtype.ext (generator_hom_smul_one N c f.hom)⟩

/-- The object `X` has only scalar endomorphisms exactly when the elements of `M` that commute
with `N` are the scalars. -/
theorem end_generator_scalar_iff :
    (∀ f : OddBimod.generator N ⟶ OddBimod.generator N,
        ∃ c : k, f = c • 𝟙 (OddBimod.generator N)) ↔
      ∀ m : M, (∀ a ∈ N, a * m = m * a) → ∃ c : k, m = c • (1 : M) := by
  obtain ⟨e, -, h1, -, hsmul⟩ := exists_end_generator_addEquiv N
  have h2 : ∀ c : k, ((e (c • 𝟙 (OddBimod.generator N)) :
      Subalgebra.centralizer k (N : Set M)) : M) = c • (1 : M) := fun c =>
    congrArg Subtype.val ((hsmul c _).trans (congrArg (c • ·) h1))
  constructor
  · intro h m hm
    obtain ⟨c, hc⟩ := h (e.symm ⟨m, hm⟩)
    exact ⟨c, (congrArg Subtype.val ((e.apply_symm_apply ⟨m, hm⟩).symm.trans
      (congrArg e hc))).trans (h2 c)⟩
  · intro h f
    obtain ⟨c, hc⟩ := h (e f) (e f).2
    exact ⟨c, e.injective (Subtype.ext (hc.trans (h2 c).symm))⟩

/-! ### Twists that `M` absorbs -/

/-- A twist that a unit of `M` implements is absorbed by `X`. Let `u` be a unit of `M` that
normalises `N`, and `G` an even bimodule which is `N` with the right action twisted by the
conjugation with `u`. Then `G ⊙ X` is isomorphic to `X`, by `[a ⊗ m] ↦ a * u * m`. -/
theorem nonempty_action_generator_iso (u : Mˣ) (hu : ∀ n ∈ N, (↑u : M) * n * ↑u⁻¹ ∈ N)
    (hu' : ∀ n ∈ N, (↑u⁻¹ : M) * n * ↑u ∈ N) (G : EvenBimod N)
    (hG : G.obj = algBimod (AlgHom.id k N) (conjAlgEquiv N u hu hu' : N →ₐ[k] N)) :
    Nonempty (G ⊙ₗ OddBimod.generator N ≅ OddBimod.generator N) := by
  obtain ⟨G, hG'⟩ := G
  change G = _ at hG
  subst hG
  exact ⟨ObjectProperty.isoMk _ (algBimod.absorbIso N.val (conjAlgEquiv N u hu hu') u
    (fun a => by
      show (↑u : M) * a = ↑u * a * ↑u⁻¹ * ↑u
      rw [mul_assoc, Units.inv_mul, mul_one]))⟩

end

/-! ### The triple of a subfactor of finite index -/

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (N M : VonNeumannAlgebra H) (hNM : IsSubfactor N M)
  (hfin : ∃ E : (H →L[ℂ] H) → H →L[ℂ] H, IsExpectation N M E ∧ kosakiIndex N M E ≠ ⊤)

-- The ring structure of `N` seen as a subalgebra of `M` is found two instance problems deep.
set_option maxSynthPendingDepth 3

/-- **The source's subfactors of type II₁.** Factors `N ≤ M` of type II₁ whose index `[M : N]`
of Jones is finite are a subfactor of finite index in the sense of the triple: some conditional
expectation of `M` onto `N` has finite index. -/
theorem isSubfactor_of_isIIOneFactor {N M : VonNeumannAlgebra H} (hN : N.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (hNM : N ≤ M) (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) :
    IsSubfactor N M ∧
      ∃ E : (H →L[ℂ] H) → H →L[ℂ] H, IsExpectation N M E ∧ kosakiIndex N M E ≠ ⊤ := by
  obtain ⟨τ, hτ⟩ := hM.2.2
  exact ⟨⟨hNM, hN.1, hM.1⟩, exists_isExpectation_kosakiIndex_ne_top hN.1 hM.1 hNM hτ hfin⟩

/-- **Finite index with a trace.** For a subfactor `N ≤ M` such that `M` has a trace, the
hypothesis of finite index of the triple, that some conditional expectation of `M` onto `N` has
finite index, is the finiteness of the index `[M : N]` of Jones. -/
theorem exists_kosakiIndex_ne_top_iff_jonesIndex_ne_top {N M : VonNeumannAlgebra H}
    (hNM : IsSubfactor N M) {τ : (H →L[ℂ] H) → ℂ} (hτ : M.IsTrace τ) :
    (∃ E : (H →L[ℂ] H) → H →L[ℂ] H, IsExpectation N M E ∧ kosakiIndex N M E ≠ ⊤) ↔
      VonNeumannAlgebra.jonesIndex N M ≠ ⊤ :=
  exists_isExpectation_kosakiIndex_ne_top_iff hNM.2.1 hNM.2.2 hNM.1 hτ

/-- **The even part.** For factors `N ≤ M` of type II₁ of finite index, the category `C` of the
triple is the even part `Subfactor.EvenPart` of the subfactor, and the first component of the
triple is an action of the even part on `𝓜`. -/
theorem moduleTriple_evenPart (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hfin' : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) :
    EvenPart N M hN hM hNM.1 hfin' =
        EvenBimod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) ∧
      ∃ A : MonoidalLeftAction (EvenPart N M hN hM hNM.1 hfin')
          (OddBimod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)),
        A = (moduleTriple N M hNM hfin).1 :=
  ⟨rfl, _, rfl⟩

/-- **The simple objects of `C`.** A simple bimodule that is an object of the category `C` of the
triple is contained in one of the tensor powers `M ⊗_N ⋯ ⊗_N M`. Conversely, when these tensor
powers are semisimple bimodules, a bimodule `Y` contained in one of them is an object of `C`, and
`Y ⊗_N X` is the bimodule of an object of `𝓜`. -/
theorem moduleTriple_simple_mono_powerBimod :
    (∀ R : EvenBimod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra), Simple R.obj →
        ∃ (j : ℕ) (f : R.obj ⟶ powerBimod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) j),
          Mono f) ∧
      ((∀ j : ℕ, IsSemisimpleModule
          (↥(Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) ⊗[ℂ]
            (↥(Subalgebra.comap M.toSubalgebra.val N.toSubalgebra))ᵐᵒᵖ)
          (TensorPowerSucc (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) j)) →
        ∀ (Y : BimodCatB ℂ (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)) (j : ℕ)
          (f : Y ⟶ powerBimod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) j), Mono f →
          (∃ R : EvenBimod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra), R.obj = Y) ∧
            ∃ Z : OddBimod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra),
              Z.obj = bimodTensor (A := Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
                (B := Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) (C := M.toSubalgebra)
                Y (moduleTriple N M hNM hfin).2.obj) := by
  refine ⟨fun R hR => exists_mono_powerBimod_of_simple R.property hR, fun hss Y j f hf => ?_⟩
  have hY : IsEvenBimodule (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) Y :=
    IsEvenBimodule.of_mono f (hss j) (isEvenBimodule_powerBimod _ j)
  let R : EvenBimod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) := ⟨Y, hY⟩
  exact ⟨⟨R, rfl⟩, (moduleTriple N M hNM hfin).1.actionObj R (moduleTriple N M hNM hfin).2, rfl⟩

/-- The even part `C` of a subfactor `N ≤ M` acts on `𝓜` by the tensor product over `N` on the
left. -/
theorem moduleTriple_actionObj (R : EvenBimod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra))
    (Y : OddBimod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)) :
    letI := (moduleTriple N M hNM hfin).1
    (R ⊙ₗ Y).obj = bimodTensor (A := Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
      (B := Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) (C := M.toSubalgebra)
      R.obj Y.obj := rfl

/-- The action of `C` on the morphisms of `𝓜`: a map `f` of `C` and a map `g` of `𝓜` send the
class of `r ⊗ y` to the class of `f r ⊗ g y`. -/
theorem moduleTriple_actionHom_tmul
    {R R' : EvenBimod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)}
    {Y Y' : OddBimod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)} (f : R ⟶ R')
    (g : Y ⟶ Y') (r : R.obj.toModuleCat) (y : Y.obj) :
    letI := (moduleTriple N M hNM hfin).1
    (f ⊙ₗₘ g).hom.hom (bimodTensor.tmul r y) = bimodTensor.tmul (f.hom.hom r) (g.hom.hom y) :=
  (actionHom_tmul _ f g r y).1

/-- The associativity isomorphism of the action of `C` on `𝓜` sends the class of `(r ⊗ s) ⊗ y`
to the class of `r ⊗ (s ⊗ y)`. -/
theorem moduleTriple_actionAssocIso_hom_tmul
    (R S : EvenBimod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra))
    (Y : OddBimod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)) (r : R.obj.toModuleCat)
    (s : S.obj.toModuleCat) (y : Y.obj) :
    letI := (moduleTriple N M hNM hfin).1
    (αₗ R S Y).hom.hom.hom (bimodTensor.tmul (bimodTensor.tmul r s) y) =
      bimodTensor.tmul r (bimodTensor.tmul s y) :=
  actionAssocIso_hom_tmul _ R S Y r s y

/-- The unit isomorphism of the action of `C` on `𝓜` sends the class of `a ⊗ y`, with `a` in the
unit bimodule `N`, to `a y`. -/
theorem moduleTriple_actionUnitIso_hom_tmul
    (Y : OddBimod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra))
    (a : Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) (y : Y.obj) :
    letI := (moduleTriple N M hNM hfin).1
    (λₗ[EvenBimod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)] Y).hom.hom.hom
        (bimodTensor.tmul (regularBimod.equiv ℂ _ a) y) =
      (a ⊗ₜ[ℂ] (1 : (↥M.toSubalgebra)ᵐᵒᵖ)) • y :=
  actionUnitIso_hom_tmul _ Y a y

/-- The action of `C` on `𝓜` is additive and `ℂ`-linear in each variable on morphisms. -/
theorem moduleTriple_actionHom_add_smul
    {R R' : EvenBimod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)}
    {Y Y' : OddBimod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)} (f f' : R ⟶ R')
    (g g' : Y ⟶ Y') (c : ℂ) :
    letI := (moduleTriple N M hNM hfin).1
    (f + f') ⊵ₗ Y = f ⊵ₗ Y + f' ⊵ₗ Y ∧ R ⊴ₗ (g + g') = R ⊴ₗ g + R ⊴ₗ g' ∧
      (c • f) ⊵ₗ Y = c • f ⊵ₗ Y ∧ R ⊴ₗ (c • g) = c • R ⊴ₗ g :=
  actionHom_add_smul _ f f' g g' c

/-- The object `X` of the triple of a subfactor `N ≤ M` is `M` itself, on which `a ⊗ₜ op b` acts
as `m ↦ a * m * b` for `a` in `N` and `b` in `M`. -/
theorem exists_moduleTriple_obj_addEquiv :
    ∃ e : M.toSubalgebra ≃+ (moduleTriple N M hNM hfin).2.obj,
      ∀ (a : Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) (b m : M.toSubalgebra),
        (a ⊗ₜ[ℂ] op b) • e m = e (a * m * b) :=
  exists_generator_addEquiv _

/-- The bimodules `R ⊗_N M`, with `R` in the even part, and their direct summands are the
bimodules of the objects of `𝓜`. -/
theorem moduleTriple_obj_iff_retract
    (Y : ModuleCat.{u} (↥(Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) ⊗[ℂ]
      (↥M.toSubalgebra)ᵐᵒᵖ)) :
    (∃ Z : OddBimod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra), Z.obj = Y) ↔
      ∃ R : EvenBimod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra),
        letI := (moduleTriple N M hNM hfin).1
        Nonempty (Retract Y (R ⊙ₗ (moduleTriple N M hNM hfin).2).obj) :=
  ⟨fun ⟨Z, hZ⟩ => by
    obtain ⟨R, hR, ρ⟩ := Z.property
    exact ⟨⟨R, hR⟩, hZ ▸ ρ⟩, fun ⟨R, ρ⟩ => ⟨⟨Y, R.obj, R.property, ρ⟩, rfl⟩⟩

/-- The category `𝓜` is generated by `X`: an `N`-`M`-bimodule is the bimodule of an object of
`𝓜` exactly when it lies in every class of `N`-`M`-bimodules that contains the bimodule of `X`
and is closed under the tensor product over `N` with the objects of `C`, under finite products,
which are the finite direct sums, and under retracts, which are the direct summands. -/
theorem moduleTriple_obj_iff_forall
    (Y : ModuleCat.{u} (↥(Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) ⊗[ℂ]
      (↥M.toSubalgebra)ᵐᵒᵖ)) :
    (∃ Z : OddBimod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra), Z.obj = Y) ↔
      ∀ P : ObjectProperty (ModuleCat.{u}
          (↥(Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) ⊗[ℂ] (↥M.toSubalgebra)ᵐᵒᵖ)),
        (∀ (R : EvenBimod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)) (Z : ModuleCat.{u}
            (↥(Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) ⊗[ℂ] (↥M.toSubalgebra)ᵐᵒᵖ)),
          P Z → P (bimodTensor (A := Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
            (B := Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) (C := M.toSubalgebra)
            R.obj.toModuleCat Z)) →
        P.IsClosedUnderFiniteProducts → P.IsStableUnderRetracts →
        P (moduleTriple N M hNM hfin).2.obj → P Y :=
  ⟨fun ⟨Z, hZ⟩ P h₁ h₂ h₃ h => hZ ▸ (isOddBimodule_iff_forall _ Z.obj).1 Z.property P
      (fun R hR Z hPZ => h₁ ⟨R, hR⟩ Z hPZ) h₂ h₃ h,
    fun h => ⟨⟨Y, (isOddBimodule_iff_forall _ Y).2 fun P h₁ h₂ h₃ hX =>
      h P (fun R Z hPZ => h₁ R.obj R.property Z hPZ) h₂ h₃ hX⟩, rfl⟩⟩

/-- The endomorphisms of `X` are scalar exactly when the subfactor is irreducible: every
endomorphism of the object `X` of the triple of a subfactor `N ≤ M` is a scalar multiple of the
identity if and only if every element of `M` that commutes with `N` is a scalar. -/
theorem moduleTriple_end_scalar_iff_isIrreducible :
    (∀ f : (moduleTriple N M hNM hfin).2 ⟶ (moduleTriple N M hNM hfin).2,
        ∃ c : ℂ, f = c • 𝟙 (moduleTriple N M hNM hfin).2) ↔ IsIrreducible N M := by
  refine (end_generator_scalar_iff _).trans ⟨fun h => ⟨hNM.1, fun x hx hx' => ?_⟩, fun h m hm => ?_⟩
  · obtain ⟨c, hc⟩ := h ⟨x, hx⟩ fun a ha => Subtype.ext
      (VonNeumannAlgebra.mem_commutant_iff.1 hx' a ha)
    exact ⟨c, congrArg Subtype.val hc⟩
  · obtain ⟨c, hc⟩ := h.2 m m.2 (VonNeumannAlgebra.mem_commutant_iff.2 fun g hg =>
      congrArg Subtype.val (hm ⟨g, hNM.1 hg⟩ hg))
    exact ⟨c, Subtype.ext hc⟩

/-- The endomorphism algebra of `X` is the relative commutant `N' ∩ M`: there is an additive
bijection from the endomorphisms of the object `X` of the triple of a subfactor `N ≤ M` onto the
relative commutant, which carries the identity to `1`, composition to the product and scalar
multiples to scalar multiples. -/
theorem exists_moduleTriple_end_addEquiv :
    ∃ e : ((moduleTriple N M hNM hfin).2 ⟶ (moduleTriple N M hNM hfin).2) ≃+
        relativeCommutant N.toStarSubalgebra M.toStarSubalgebra,
      e (𝟙 (moduleTriple N M hNM hfin).2) = 1 ∧
      (∀ f g : (moduleTriple N M hNM hfin).2 ⟶ (moduleTriple N M hNM hfin).2,
        e (f ≫ g) = e g * e f) ∧
      ∀ (c : ℂ) (f : (moduleTriple N M hNM hfin).2 ⟶
        (moduleTriple N M hNM hfin).2), e (c • f) = c • e f := by
  have key := exists_end_generator_addEquiv (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
  obtain ⟨e, he⟩ := key
  have h1 := he.2.1
  have hmul := he.2.2.1
  have hsmul := he.2.2.2
  let e' : Subalgebra.centralizer ℂ
      ((Subalgebra.comap M.toSubalgebra.val N.toSubalgebra : Subalgebra ℂ M.toSubalgebra) :
        Set M.toSubalgebra) ≃+ relativeCommutant N.toStarSubalgebra M.toStarSubalgebra :=
    { toFun := fun c => ⟨((c : M.toSubalgebra) : H →L[ℂ] H),
        ⟨fun g hg => by
          have hg' : g ∈ N := hg.elim id fun h => by
            have h' : star (star g) ∈ N := star_mem (show star g ∈ N from h)
            rwa [star_star] at h'
          exact congrArg Subtype.val (c.2 ⟨g, hNM.1 hg'⟩ hg'),
          (c : M.toSubalgebra).2⟩⟩
      invFun := fun x => ⟨⟨x, x.2.2⟩, fun a ha => Subtype.ext (x.2.1 a (Or.inl ha))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  exact ⟨e.trans e', congrArg e' h1, fun f g => congrArg e' (hmul f g),
    fun c f => congrArg e' (hsmul c f)⟩

include hNM hfin in
/-- A subfactor of finite index has a finite family that generates `M` as a left module over
`N`. -/
theorem exists_left_basis :
    ∃ (n : ℕ) (b : Fin n → M.toSubalgebra), ∀ m : M.toSubalgebra,
      ∃ a : Fin n → Subalgebra.comap M.toSubalgebra.val N.toSubalgebra,
        m = ∑ i, (a i : M.toSubalgebra) * b i := by
  obtain ⟨E, hE, hEfin⟩ := hfin
  obtain ⟨n, b, f, hb, hf, -, -, hsum⟩ :=
    exists_isDualBasis_of_kosakiIndex_ne_top hNM.2.1 hNM.2.2 hE hEfin
  exact ⟨n, fun i => ⟨b i, hb i⟩, fun m => ⟨fun i => ⟨⟨f i m, hNM.1 (hf i m m.2)⟩, hf i m m.2⟩,
    Subtype.ext (by
      rw [AddSubmonoidClass.coe_finsetSum]
      exact (hsum m m.2).symm)⟩⟩

include hNM hfin in
/-- Finite index: every object of `𝓜` is finitely generated as a left module over `N`, as `M`
itself is. -/
theorem exists_left_generators_of_moduleTriple
    (Y : OddBimod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → Y.obj), ∀ y : Y.obj,
      ∃ a : ι → Subalgebra.comap M.toSubalgebra.val N.toSubalgebra,
        y = ∑ i, (a i ⊗ₜ[ℂ] (1 : (↥M.toSubalgebra)ᵐᵒᵖ)) • x i := by
  obtain ⟨n, b, hb⟩ := exists_left_basis N M hNM hfin
  exact exists_left_generators_of_oddBimod _ b hb Y

/-- A bimodule outside `𝓜`: on a Hilbert space that is not zero, the direct sum of countably many
copies of the bimodule of `X` is not the bimodule of an object of `𝓜`. -/
theorem not_moduleTriple_finsupp [Nontrivial H] :
    ¬ ∃ Y : OddBimod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra), Y.obj =
      ModuleCat.of (↥(Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) ⊗[ℂ]
          (↥M.toSubalgebra)ᵐᵒᵖ)
        (ℕ →₀ (moduleTriple N M hNM hfin).2.obj) := by
  rintro ⟨Y, hY⟩
  obtain ⟨n, b, hb⟩ := exists_left_basis N M hNM hfin
  have : Nontrivial M.toSubalgebra :=
    ⟨⟨0, 1, fun h => zero_ne_one (α := H →L[ℂ] H) (congrArg Subtype.val h)⟩⟩
  exact not_isOddBimodule_finsupp _ b hb (hY ▸ Y.property)

/-- Only the even part acts: on a Hilbert space that is not zero, the tensor product over `N` of
the direct sum of countably many copies of the unit bimodule `N` with the bimodule of `X` is not
the bimodule of an object of `𝓜`. -/
theorem not_moduleTriple_bimodTensor_finsupp [Nontrivial H] :
    ¬ ∃ Y : OddBimod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra), Y.obj =
      bimodTensor (A := Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
        (B := Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) (C := M.toSubalgebra)
        (ModuleCat.of (↥(Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) ⊗[ℂ]
            (↥(Subalgebra.comap M.toSubalgebra.val N.toSubalgebra))ᵐᵒᵖ)
          (ℕ →₀ regularBimod ℂ (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)))
        (moduleTriple N M hNM hfin).2.obj := by
  rintro ⟨Y, hY⟩
  obtain ⟨n, b, hb⟩ := exists_left_basis N M hNM hfin
  have : Nontrivial M.toSubalgebra :=
    ⟨⟨0, 1, fun h => zero_ne_one (α := H →L[ℂ] H) (congrArg Subtype.val h)⟩⟩
  exact not_isOddBimodule_bimodTensor_finsupp _ b hb (hY ▸ Y.property)

end

/-! ### Examples -/

/-- A reducible inclusion. For the inclusion of the scalars in `ℚ × ℚ`, where every element of
`ℚ × ℚ` commutes with the subalgebra, the object `X` has an endomorphism that is not a scalar
multiple of the identity. -/
theorem exists_end_generator_not_scalar :
    ∃ f : OddBimod.generator (⊥ : Subalgebra ℚ (ℚ × ℚ)) ⟶
        OddBimod.generator (⊥ : Subalgebra ℚ (ℚ × ℚ)),
      ¬ ∃ c : ℚ, f = c • 𝟙 (OddBimod.generator (⊥ : Subalgebra ℚ (ℚ × ℚ))) := by
  by_contra h
  obtain ⟨c, hc⟩ := (end_generator_scalar_iff (⊥ : Subalgebra ℚ (ℚ × ℚ))).1
    (fun f => not_not.1 fun hf => h ⟨f, hf⟩) ((1, 0) : ℚ × ℚ) (fun a _ => mul_comm _ _)
  have h1 := congrArg Prod.fst hc
  have h2 := congrArg Prod.snd hc
  simp at h1 h2
  rw [← h1] at h2
  exact one_ne_zero h2.symm

/-- Direct summands are part of the category. For the inclusion of the scalars in `ℚ × ℚ`, the
direct summand `ℚ × 0` of the object `X` is an odd bimodule: a non-zero object on which the
element `(0, 1)` of `ℚ × ℚ` acts as zero on the right. It is not of the form `R ⊗ X`, on which
`(0, 1)` acts as zero only when it is zero. -/
theorem exists_oddBimod_smul_eq_zero :
    ∃ Y : OddBimod (⊥ : Subalgebra ℚ (ℚ × ℚ)), Nontrivial Y.obj ∧
      ∀ y : Y.obj, ((1 : (⊥ : Subalgebra ℚ (ℚ × ℚ))) ⊗ₜ[ℚ] op ((0, 1) : ℚ × ℚ)) • y = 0 := by
  let N : Subalgebra ℚ (ℚ × ℚ) := ⊥
  let c : Subalgebra.centralizer ℚ (N : Set (ℚ × ℚ)) := ⟨(1, 0), fun a _ => mul_comm _ _⟩
  -- the idempotent endomorphism `m ↦ (1, 0) * m` of the bimodule `ℚ × ℚ`
  let p : generatorBimodule N ⟶ generatorBimodule N := (generatorMul N c).hom
  have hpm : ∀ m : ℚ × ℚ, p.hom (generatorEquiv N m) = generatorEquiv N ((1, 0) * m) :=
    fun m => generatorMul_apply N c m
  have hpp : p ≫ p = p := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨m, rfl⟩ := (generatorEquiv N).surjective x
    show p.hom (p.hom (generatorEquiv N m)) = p.hom (generatorEquiv N m)
    rw [hpm, hpm, ← mul_assoc]
    simp
  -- its image `Y` is a direct summand of the bimodule `ℚ × ℚ`
  obtain ⟨Y, i, e, hie, hei⟩ := IsIdempotentComplete.idempotents_split (generatorBimodule N) p hpp
  have hY : IsOddBimodule N Y :=
    (isOddBimodule_isStableUnderRetracts N).of_retract ⟨i, e, hie⟩
      (isOddBimodule_generatorBimodule N)
  refine ⟨⟨Y, hY⟩, ?_, fun y => ?_⟩
  · have hne : generatorEquiv N ((1, 0) : ℚ × ℚ) ≠ 0 := fun h0 => by
      have := (generatorEquiv N).injective (h0.trans (map_zero _).symm)
      simpa using congrArg Prod.fst this
    have h1 : i.hom (e.hom (generatorEquiv N 1)) = generatorEquiv N ((1, 0) : ℚ × ℚ) := by
      have := hpm 1
      rw [mul_one, ← hei] at this
      exact this
    refine ⟨⟨e.hom (generatorEquiv N 1), 0, fun h0 => hne ?_⟩⟩
    rw [← h1, h0, map_zero]
  · have h1 : e.hom (i.hom y) = y := congrArg (fun f => f.hom y) hie
    obtain ⟨m, hm⟩ := (generatorEquiv N).surjective (i.hom y)
    have h2 : i.hom y = p.hom (i.hom y) := by
      rw [← hei]
      show i.hom y = i.hom (e.hom (i.hom y))
      rw [h1]
    have h3 : i.hom y = generatorEquiv N ((1, 0) * m) := by rw [h2, ← hm, hpm]
    have h0 : (((1 : N) : ℚ × ℚ)) * ((1, 0) * m) * (op ((0, 1) : ℚ × ℚ)).unop = 0 :=
      Prod.ext (by simp) (by simp)
    have h4 : i.hom (((1 : N) ⊗ₜ[ℚ] op ((0, 1) : ℚ × ℚ)) • y) = 0 := by
      rw [map_smul, h3, smul_generatorEquiv, h0, map_zero]
    have h5 : e.hom (i.hom (((1 : N) ⊗ₜ[ℚ] op ((0, 1) : ℚ × ℚ)) • y)) =
        ((1 : N) ⊗ₜ[ℚ] op ((0, 1) : ℚ × ℚ)) • y :=
      congrArg (fun f => f.hom (((1 : N) ⊗ₜ[ℚ] op ((0, 1) : ℚ × ℚ)) • y)) hie
    rw [← h5, h4, map_zero]

set_option maxSynthPendingDepth 3 in
/-- The trivial subfactor `M ≤ M` of a factor `M`, of any type, on a Hilbert space that is not
zero: the identity is a conditional expectation of `M` onto itself of index one, so that `M ≤ M`
is a subfactor of finite index, and it is irreducible: the object `X` of its triple has only
scalar endomorphisms. -/
theorem moduleTriple_self {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] (M : VonNeumannAlgebra H) (hM : M.IsFactorB) :
    IsSubfactor M M ∧ IsExpectation M M id ∧ kosakiIndex M M id = 1 ∧
      ∀ (hNM : IsSubfactor M M)
        (hfin : ∃ E : (H →L[ℂ] H) → H →L[ℂ] H, IsExpectation M M E ∧ kosakiIndex M M E ≠ ⊤)
        (f : (moduleTriple M M hNM hfin).2 ⟶ (moduleTriple M M hNM hfin).2),
        ∃ c : ℂ, f = c • 𝟙 (moduleTriple M M hNM hfin).2 :=
  ⟨⟨le_rfl, hM, hM⟩, ConditionalExpectationSanity.isExpectation_id M,
    PimsnerPopaSanity.kosakiIndex_id M hM, fun hNM hfin =>
      (moduleTriple_end_scalar_iff_isIrreducible M M hNM hfin).2 ⟨le_rfl, hM⟩⟩

/-- **A subfactor of finite index that is not of type II₁.** Let `A` be the algebra of all
bounded operators of `ℓ²`. The space `ℓ²` is not zero, `A ≤ A` is a subfactor, the identity is a
conditional expectation of `A` onto itself of finite index, and `A` is not a factor of type II₁:
the index of Jones of `A` in itself, which is taken with a trace, is `⊤`. By the test above
`A ≤ A` has a triple, in which `X` has only scalar endomorphisms: the triple is not confined to
factors of type II₁. -/
theorem allOperators_l2 :
    Nontrivial (lp (fun _ : ℕ => ℂ) 2) ∧
      IsSubfactor (VonNeumannAlgebra.allOperators (lp (fun _ : ℕ => ℂ) 2))
        (VonNeumannAlgebra.allOperators (lp (fun _ : ℕ => ℂ) 2)) ∧
      (∃ E : (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) →
          lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2,
        IsExpectation (VonNeumannAlgebra.allOperators (lp (fun _ : ℕ => ℂ) 2))
            (VonNeumannAlgebra.allOperators (lp (fun _ : ℕ => ℂ) 2)) E ∧
          kosakiIndex (VonNeumannAlgebra.allOperators (lp (fun _ : ℕ => ℂ) 2))
            (VonNeumannAlgebra.allOperators (lp (fun _ : ℕ => ℂ) 2)) E ≠ ⊤) ∧
      ¬ (VonNeumannAlgebra.allOperators (lp (fun _ : ℕ => ℂ) 2)).IsIIOneFactor ∧
      VonNeumannAlgebra.jonesIndex (VonNeumannAlgebra.allOperators (lp (fun _ : ℕ => ℂ) 2))
        (VonNeumannAlgebra.allOperators (lp (fun _ : ℕ => ℂ) 2)) = ⊤ := by
  have hnt : Nontrivial (lp (fun _ : ℕ => ℂ) 2) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact VonNeumannAlgebra.FactorSanity.not_finiteDimensional_l2 inferInstance
  have hA := VonNeumannAlgebra.FactorSanity.isFactor_allOperators (H := lp (fun _ : ℕ => ℂ) 2)
  have hidx := VonNeumannAlgebra.IndexSanity.jonesIndex_allOperators_l2_self
  refine ⟨hnt, ⟨le_rfl, hA, hA⟩, ⟨id, ConditionalExpectationSanity.isExpectation_id _, ?_⟩,
    fun h => ?_, hidx⟩
  · rw [PimsnerPopaSanity.kosakiIndex_id _ hA]
    exact ENNReal.one_ne_top
  · rw [VonNeumannAlgebra.IndexSanity.jonesIndex_self h.2.2] at hidx
    exact ENNReal.one_ne_top hidx

set_option maxSynthPendingDepth 3 in
/-- The triple of the fixed points of an automorphism of order two. Let `Λ` be a subgroup of
index two of a group `G` such that every nontrivial element of `G` has infinitely many conjugates
under `Λ`, and let `N` be the fixed points of the automorphism of the von Neumann algebra `M` of
`G` that changes the sign of the translations by the elements outside `Λ`. Then `N` and `M` are
factors of type II₁, `N ≤ M` is an irreducible subfactor of finite index, its even part has the
fusion rules of the group with two elements, and the object `S` of order two fixes `X`: `S ⊙ X`
is isomorphic to `X`. -/
theorem moduleTriple_fixedVN {G : Type*} [Group G] (Λ : Subgroup G)
    (h2 : ∀ a b : G, a ∉ Λ → b ∉ Λ → a * b ∈ Λ) {g : G} (hg : g ∉ Λ) (hne : ∃ g ∈ Λ, g ≠ 1)
    (hICC : ∀ g : G, g ≠ 1 → {k : G | ∃ h ∈ Λ, k = h * g * h⁻¹}.Infinite) :
    (GroupVonNeumann.fixedVN Λ).IsIIOneFactor ∧
      (GroupVonNeumann.groupVN (⊤ : Subgroup G)).IsIIOneFactor ∧
      ∃ (hNM : IsSubfactor (GroupVonNeumann.fixedVN Λ) (GroupVonNeumann.groupVN (⊤ : Subgroup G)))
        (hfin : ∃ E : (GroupVonNeumann.GroupL2 G →L[ℂ] GroupVonNeumann.GroupL2 G) →
            GroupVonNeumann.GroupL2 G →L[ℂ] GroupVonNeumann.GroupL2 G,
          IsExpectation (GroupVonNeumann.fixedVN Λ) (GroupVonNeumann.groupVN (⊤ : Subgroup G)) E ∧
            kosakiIndex (GroupVonNeumann.fixedVN Λ) (GroupVonNeumann.groupVN (⊤ : Subgroup G)) E ≠
              ⊤),
        IsIrreducible (GroupVonNeumann.fixedVN Λ) (GroupVonNeumann.groupVN (⊤ : Subgroup G)) ∧
          ∃ S : EvenBimod (Subalgebra.comap
              (GroupVonNeumann.groupVN (⊤ : Subgroup G)).toSubalgebra.val
              (GroupVonNeumann.fixedVN Λ).toSubalgebra),
            EvenPartSanity.IsOrderTwo _ S ∧
              letI := (moduleTriple (GroupVonNeumann.fixedVN Λ)
                (GroupVonNeumann.groupVN (⊤ : Subgroup G)) hNM hfin).1
              Nonempty (S ⊙ₗ (moduleTriple (GroupVonNeumann.fixedVN Λ)
                  (GroupVonNeumann.groupVN (⊤ : Subgroup G)) hNM hfin).2 ≅
                (moduleTriple (GroupVonNeumann.fixedVN Λ)
                  (GroupVonNeumann.groupVN (⊤ : Subgroup G)) hNM hfin).2) := by
  obtain ⟨u, h3, h4, h5, h6, h7⟩ := GroupVonNeumann.exists_unit_comap_fixedVN Λ h2 hg hICC
  have hN := GroupVonNeumann.isIIOneFactor_fixedVN Λ hne hICC
  have := GroupVonNeumann.isSimpleRing_comap_fixedVN Λ hN
  obtain ⟨S, hSobj, hS⟩ := EvenPartSanity.evenBimod_of_normalizing_unit _ u h3 h4 h5 h6 h7
  obtain ⟨g₀, hg₀, hg₀1⟩ := hne
  have hM := GroupVonNeumann.isIIOneFactor_groupVN ⊤ ⟨g₀, Subgroup.mem_top _, hg₀1⟩
    (fun g _ hg1 => (hICC g hg1).mono (by
      rintro k ⟨h, -, e⟩
      exact ⟨h, Subgroup.mem_top _, e⟩))
  have hfin : VonNeumannAlgebra.jonesIndex (GroupVonNeumann.fixedVN Λ)
      (GroupVonNeumann.groupVN (⊤ : Subgroup G)) ≠ ⊤ := by
    rw [VonNeumannAlgebra.IndexSanity.jonesIndex_fixedVN Λ h2 hg]
    exact ENNReal.ofNat_ne_top
  obtain ⟨hsub, hfin'⟩ := isSubfactor_of_isIIOneFactor hN hM (GroupVonNeumann.fixedVN_le Λ) hfin
  exact ⟨hN, hM, hsub, hfin', (moduleTriple_end_scalar_iff_isIrreducible _ _ hsub hfin').1
      ((end_generator_scalar_iff _).2 fun m hm => h7 m fun n hn => (hm n hn).symm),
    S, hS, nonempty_action_generator_iso _ u h3 h4 S hSobj⟩

/-- A hyperfinite subfactor of index two and its triple. In the von Neumann algebra `M` of the
group of finitary permutations of `ℕ`, which is a hyperfinite factor of type II₁, let `N` be the
fixed points of the automorphism of order two that changes the sign of the translations by the
odd permutations. Then `N ≤ M` is an irreducible subfactor of factors of type II₁ of index
`[M : N] = 2`: in its triple `(C, 𝓜, X)` the category `C` has the fusion rules of the group with
two elements, the object `X` has only scalar endomorphisms, and the object `S` of order two of
`C` fixes `X`. -/
theorem exists_isHyperfinite_moduleTriple :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (hNM : IsSubfactor N M)
      (hfin : ∃ E : (H →L[ℂ] H) → H →L[ℂ] H, IsExpectation N M E ∧ kosakiIndex N M E ≠ ⊤),
        N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ M.IsHyperfiniteB ∧
        VonNeumannAlgebra.jonesIndex N M = 2 ∧ IsIrreducible N M ∧
        (∀ f : (moduleTriple N M hNM hfin).2 ⟶ (moduleTriple N M hNM hfin).2,
          ∃ c : ℂ, f = c • 𝟙 (moduleTriple N M hNM hfin).2) ∧
        ∃ S : EvenBimod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra),
          EvenPartSanity.IsOrderTwo _ S ∧
            letI := (moduleTriple N M hNM hfin).1
            Nonempty (S ⊙ₗ (moduleTriple N M hNM hfin).2 ≅ (moduleTriple N M hNM hfin).2) := by
  have h2 : ∀ a b : ↥GroupVonNeumann.finitaryPerm, a ∉ GroupVonNeumann.evenFinitaryPerm →
      b ∉ GroupVonNeumann.evenFinitaryPerm → a * b ∈ GroupVonNeumann.evenFinitaryPerm :=
    fun _ _ ha hb => GroupVonNeumann.mul_mem_evenFinitaryPerm_of_notMem ha hb
  have hg := GroupVonNeumann.swap_notMem_evenFinitaryPerm (a := 0) (b := 1) (by decide)
  obtain ⟨hN, hM, hNM, hfin, hirr, S, hS, hSX⟩ := moduleTriple_fixedVN
    GroupVonNeumann.evenFinitaryPerm h2 hg GroupVonNeumann.exists_mem_evenFinitaryPerm_ne_one
    GroupVonNeumann.infinite_conj_evenFinitaryPerm
  exact ⟨GroupVonNeumann.GroupL2 ↥GroupVonNeumann.finitaryPerm, inferInstance, inferInstance,
    inferInstance, GroupVonNeumann.fixedVN GroupVonNeumann.evenFinitaryPerm,
    GroupVonNeumann.groupVN ⊤, hNM, hfin, hN, hM,
    ⟨fun n => GroupVonNeumann.groupSpan
        ((GroupVonNeumann.permBelow n).subgroupOf GroupVonNeumann.finitaryPerm),
      GroupVonNeumann.groupSpan_subgroupOf_permBelow_mono,
      GroupVonNeumann.finiteDimensional_groupSpan_subgroupOf_permBelow,
      GroupVonNeumann.image_ofCLM_groupVN_top_finitaryPerm⟩,
    VonNeumannAlgebra.IndexSanity.jonesIndex_fixedVN _ h2 hg, hirr,
    (moduleTriple_end_scalar_iff_isIrreducible _ _ hNM hfin).2 hirr, S, hS, hSX⟩

/-- **The finite-depth case.** The hyperfinite subfactor of index two above has finite depth
(`Subfactor.IsFiniteDepthSubfactor`): in its triple `(C, 𝓜, X)` the category `C` is a fusion
category and the object `X` has only scalar endomorphisms. -/
theorem exists_isFiniteDepthSubfactor_moduleTriple :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (hNM : IsSubfactor N M)
      (hfin : ∃ E : (H →L[ℂ] H) → H →L[ℂ] H, IsExpectation N M E ∧ kosakiIndex N M E ≠ ⊤),
        M.IsHyperfiniteB ∧ VonNeumannAlgebra.jonesIndex N M = 2 ∧ IsFiniteDepthSubfactor N M ∧
        TensorCat.IsFusion ℂ (EvenBimod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)) ∧
        ∀ f : (moduleTriple N M hNM hfin).2 ⟶ (moduleTriple N M hNM hfin).2,
          ∃ c : ℂ, f = c • 𝟙 (moduleTriple N M hNM hfin).2 := by
  have h2 : ∀ a b : ↥GroupVonNeumann.finitaryPerm, a ∉ GroupVonNeumann.evenFinitaryPerm →
      b ∉ GroupVonNeumann.evenFinitaryPerm → a * b ∈ GroupVonNeumann.evenFinitaryPerm :=
    fun _ _ ha hb => GroupVonNeumann.mul_mem_evenFinitaryPerm_of_notMem ha hb
  have hg := GroupVonNeumann.swap_notMem_evenFinitaryPerm (a := 0) (b := 1) (by decide)
  obtain ⟨hN, hM, hNM, hfin, hirr, -⟩ := moduleTriple_fixedVN
    GroupVonNeumann.evenFinitaryPerm h2 hg GroupVonNeumann.exists_mem_evenFinitaryPerm_ne_one
    GroupVonNeumann.infinite_conj_evenFinitaryPerm
  obtain ⟨h3, -⟩ := isPrincipalGraph_fixedVN GroupVonNeumann.evenFinitaryPerm h2 hg
    GroupVonNeumann.exists_mem_evenFinitaryPerm_ne_one
    GroupVonNeumann.infinite_conj_evenFinitaryPerm
  have hidx := VonNeumannAlgebra.IndexSanity.jonesIndex_fixedVN
    GroupVonNeumann.evenFinitaryPerm h2 hg
  have hfd : IsFiniteDepthSubfactor (GroupVonNeumann.fixedVN GroupVonNeumann.evenFinitaryPerm)
      (GroupVonNeumann.groupVN ⊤) :=
    (FiniteDepthSubfactorSanity.isFiniteDepthSubfactor_iff_isFiniteDepth hN hM hNM.1 (by
      rw [hidx]
      exact ENNReal.ofNat_ne_top)).2 ⟨Fin 3, inferInstance, _, h3⟩
  exact ⟨GroupVonNeumann.GroupL2 ↥GroupVonNeumann.finitaryPerm, inferInstance, inferInstance,
    inferInstance, GroupVonNeumann.fixedVN GroupVonNeumann.evenFinitaryPerm,
    GroupVonNeumann.groupVN ⊤, hNM, hfin,
    ⟨fun n => GroupVonNeumann.groupSpan
        ((GroupVonNeumann.permBelow n).subgroupOf GroupVonNeumann.finitaryPerm),
      GroupVonNeumann.groupSpan_subgroupOf_permBelow_mono,
      GroupVonNeumann.finiteDimensional_groupSpan_subgroupOf_permBelow,
      GroupVonNeumann.image_ofCLM_groupVN_top_finitaryPerm⟩,
    hidx, hfd, hfd.2.2, (moduleTriple_end_scalar_iff_isIrreducible _ _ hNM hfin).2 hirr⟩

/-- **A reducible subfactor.** The von Neumann algebra `N` of the group of permutations of `ℕ`,
on the diagonal of the `2 × 2` matrices `M` over it, is a subfactor of factors of type II₁ of
index four that is not irreducible: the object `X` of its triple has an endomorphism that is not
a scalar multiple of the identity. -/
theorem exists_moduleTriple_end_not_scalar :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (hNM : IsSubfactor N M)
      (hfin : ∃ E : (H →L[ℂ] H) → H →L[ℂ] H, IsExpectation N M E ∧ kosakiIndex N M E ≠ ⊤),
        N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ VonNeumannAlgebra.jonesIndex N M = 4 ∧
        ¬ IsIrreducible N M ∧
        ∃ f : (moduleTriple N M hNM hfin).2 ⟶ (moduleTriple N M hNM hfin).2,
          ∀ c : ℂ, f ≠ c • 𝟙 (moduleTriple N M hNM hfin).2 := by
  obtain ⟨N, M, hN, hM, hidx, hext, hirr⟩ := exists_isIIOneFactor_isExtremal_not_isIrreducible
  obtain ⟨hNM, hfin⟩ := isSubfactor_of_isIIOneFactor hN hM hext.2.2.1 hext.2.2.2.1
  refine ⟨_, inferInstance, inferInstance, inferInstance, N, M, hNM, hfin, hN, hM, hidx, hirr, ?_⟩
  by_contra h
  exact hirr ((moduleTriple_end_scalar_iff_isIrreducible N M hNM hfin).1 fun f => by
    by_contra hf
    exact h ⟨f, fun c hc => hf ⟨c, hc⟩⟩)

/-- **Infinite depth.** The triple does not ask for finite depth. There is a subfactor of factors
of type II₁ of index four that does not have finite depth: the category `C` of its triple is not
a fusion category, and its object `X` has only scalar endomorphisms exactly when the subfactor
is irreducible, as in every triple. -/
theorem exists_moduleTriple_not_isFusion :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (hNM : IsSubfactor N M)
      (hfin : ∃ E : (H →L[ℂ] H) → H →L[ℂ] H, IsExpectation N M E ∧ kosakiIndex N M E ≠ ⊤),
        VonNeumannAlgebra.jonesIndex N M = 4 ∧ ¬ IsFiniteDepthSubfactor N M ∧
        ¬ TensorCat.IsFusion ℂ
          (EvenBimod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)) ∧
        ((∀ f : (moduleTriple N M hNM hfin).2 ⟶ (moduleTriple N M hNM hfin).2,
          ∃ c : ℂ, f = c • 𝟙 (moduleTriple N M hNM hfin).2) ↔ IsIrreducible N M) := by
  obtain ⟨H, i1, i2, i3, N, M, hN, hM, hle, hidx, hnot⟩ :=
    FiniteDepthSubfactorSanity.exists_isIIOneFactor_not_isFiniteDepthSubfactor
  have hfin' : VonNeumannAlgebra.jonesIndex N M ≠ ⊤ := by
    rw [hidx]
    exact ENNReal.ofNat_ne_top
  obtain ⟨hNM, hfin⟩ := isSubfactor_of_isIIOneFactor hN hM hle hfin'
  exact ⟨H, i1, i2, i3, N, M, hNM, hfin, hidx, hnot, fun h => hnot ⟨hNM, hfin, h⟩,
    moduleTriple_end_scalar_iff_isIrreducible N M hNM hfin⟩

/-- An irreducible subfactor of index two exists, in the form used below: a statement holds as
soon as it follows from the data of an irreducible subfactor of index two of factors of type
II₁. -/
theorem of_isIrreducible_jonesIndex_two {p : Prop}
    (h : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (N M : VonNeumannAlgebra H), IsSubfactor N M →
        (∃ E : (H →L[ℂ] H) → H →L[ℂ] H, IsExpectation N M E ∧ kosakiIndex N M E ≠ ⊤) →
        N.IsIIOneFactor → M.IsIIOneFactor → VonNeumannAlgebra.jonesIndex N M = 2 →
        IsIrreducible N M → p) : p := by
  obtain ⟨H, i₁, i₂, i₃, N, M, hNM, hfin, hN, hM, -, hindex, hirr, -⟩ :=
    exists_isHyperfinite_moduleTriple
  exact h H N M hNM hfin hN hM hindex hirr

set_option maxSynthPendingDepth 3 in
/-- An irreducible subfactor of index two, the one above: the object `X` of its triple has only
scalar endomorphisms. -/
theorem exists_moduleTriple_end_scalar :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (hNM : IsSubfactor N M)
      (hfin : ∃ E : (H →L[ℂ] H) → H →L[ℂ] H, IsExpectation N M E ∧ kosakiIndex N M E ≠ ⊤),
      N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ VonNeumannAlgebra.jonesIndex N M = 2 ∧
        ∀ f : (moduleTriple N M hNM hfin).2 ⟶ (moduleTriple N M hNM hfin).2,
          ∃ c : ℂ, f = c • 𝟙 (moduleTriple N M hNM hfin).2 :=
  of_isIrreducible_jonesIndex_two fun H _ _ _ N M hNM hfin hN hM hindex hirr =>
    ⟨H, inferInstance, inferInstance, inferInstance, N, M, hNM, hfin, hN, hM, hindex,
      (moduleTriple_end_scalar_iff_isIrreducible N M hNM hfin).2 hirr⟩

set_option maxSynthPendingDepth 3 in
/-- A subfactor of index two, the one above: the tensor product over `N` of the direct sum of
countably many copies of the unit bimodule `N` with the bimodule of `X` is not the bimodule of an
object of `𝓜`. -/
theorem exists_moduleTriple_not_obj :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (hNM : IsSubfactor N M)
      (hfin : ∃ E : (H →L[ℂ] H) → H →L[ℂ] H, IsExpectation N M E ∧ kosakiIndex N M E ≠ ⊤),
      N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ VonNeumannAlgebra.jonesIndex N M = 2 ∧
        ¬ ∃ Y : OddBimod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra), Y.obj =
          bimodTensor (A := Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
            (B := Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) (C := M.toSubalgebra)
            (ModuleCat.of (↥(Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) ⊗[ℂ]
                (↥(Subalgebra.comap M.toSubalgebra.val N.toSubalgebra))ᵐᵒᵖ)
              (ℕ →₀ regularBimod ℂ (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)))
            (moduleTriple N M hNM hfin).2.obj :=
  of_isIrreducible_jonesIndex_two fun H _ _ _ N M hNM hfin hN hM hindex _ => by
    obtain ⟨τ, hτ⟩ := hM.2.2
    have := nontrivial_of_isTrace hτ
    exact ⟨H, inferInstance, inferInstance, inferInstance, N, M, hNM, hfin, hN, hM, hindex,
      not_moduleTriple_bimodTensor_finsupp N M hNM hfin⟩

set_option maxSynthPendingDepth 3 in
/-- A subfactor of index two, the one above: the unit isomorphism of the action of `C` on `𝓜`
sends the class of `a ⊗ y` to `a y`. -/
theorem exists_moduleTriple_actionUnitIso_hom_tmul :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (hNM : IsSubfactor N M)
      (hfin : ∃ E : (H →L[ℂ] H) → H →L[ℂ] H, IsExpectation N M E ∧ kosakiIndex N M E ≠ ⊤),
      N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ VonNeumannAlgebra.jonesIndex N M = 2 ∧
        letI := (moduleTriple N M hNM hfin).1
        ∀ (Y : OddBimod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra))
          (a : Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) (y : Y.obj),
          (λₗ[EvenBimod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)] Y).hom.hom.hom
              (bimodTensor.tmul (regularBimod.equiv ℂ _ a) y) =
            (a ⊗ₜ[ℂ] (1 : (↥M.toSubalgebra)ᵐᵒᵖ)) • y :=
  of_isIrreducible_jonesIndex_two fun H _ _ _ N M hNM hfin hN hM hindex _ =>
    ⟨H, inferInstance, inferInstance, inferInstance, N, M, hNM, hfin, hN, hM, hindex,
      moduleTriple_actionUnitIso_hom_tmul N M hNM hfin⟩

end ModuleTripleSanity

end Subfactor
