/-
The category of a quantum group at a value of the parameter: the tilting modules modulo the
negligible morphisms.
-/
import Canon.Tilting.Category
import Canon.Hopf.QuantumTrace
import Canon.TensorCat.QuotientMonoidal
import Canon.Lemmas.TensorCat.TensorIdealSup

/-!
# The category of a quantum group

Let `U` be the restricted quantum group of the root lattice datum of a Cartan datum `C`, at a
unit `ζ` of a field `k` of characteristic zero.  A homomorphism `f : X ⟶ Y` of tilting modules
of `U` is negligible when the quantum trace of `f ≫ g` vanishes for every `g : Y ⟶ X`.  The
category attached to the quantum group at `ζ` is the quotient of the category of tilting modules
by the tensor ideal of negligible morphisms.

* `Tilting.quantumGroupCategory C ζ`: this quotient, a linear monoidal category over `k`.
* `Tilting.quantumGroupCategory.tilting C ζ`: its objects, the tensor products of tilting
  modules.
* `Tilting.quantumGroupCategory.trace C ζ X`: the quantum trace on the endomorphisms of `X`, the
  trace of the action of `K_{2ρ}` composed with the endomorphism.
* `Tilting.quantumGroupCategory.negligible C ζ`: the tensor ideal of negligible morphisms, the
  sum of all tensor ideals whose members are negligible.
* `Tilting.quantumGroupCategory.functor C ζ`: the functor from the tensor products of tilting
  modules to the quotient, which sends a homomorphism to its class.

The sum of all tensor ideals whose members are negligible is the largest such tensor ideal.  It
consists of all negligible morphisms as soon as these form a tensor ideal, and it is defined
for every Cartan datum and every parameter, without the duals and the pivotal structure of the
category of tilting modules on which the proof of that fact rests.
-/

universe w v u

namespace CategoryTheory.TensorIdeal

/-- The sum of a set `S` of tensor ideals of a linear monoidal category: the tensor ideal whose
morphisms from `X` to `Y` are the sums of morphisms from `X` to `Y` that belong to ideals in
`S`.  It is the smallest tensor ideal that contains every ideal in `S`. -/
def sum {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (S : Set (TensorIdeal k C)) : TensorIdeal k C where
  hom X Y := ⨆ J : S, J.1.hom X Y
  comp_mem hα β γ := iSup_comp_mem (fun J : S => J.1) hα β γ
  tensor_mem hα β := iSup_tensor_mem (fun J : S => J.1) hα β

end CategoryTheory.TensorIdeal

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type v} (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k] (ζ : kˣ)

/-- The tensor products of tilting modules of the restricted quantum group at `ζ`: the smallest
class of finite-dimensional representations that contains the tilting modules and the trivial
representation and is closed under tensor products.  A representation belongs to it when it has
every property of representations that holds of the tilting modules and of the trivial
representation and is preserved by tensor products. -/
def quantumGroupCategory.tilting :
    ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)) :=
  fun M => ∀ P : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)),
    P.IsMonoidal → isTilting C ζ ≤ P → P M

instance quantumGroupCategory.tilting_isMonoidal :
    (quantumGroupCategory.tilting C ζ).IsMonoidal where
  prop_unit _ hP _ := hP.prop_unit
  prop_tensor X Y hX hY P hP hle := hP.prop_tensor X Y (hX P hP hle) (hY P hP hle)

/-- The quantum trace on the endomorphisms of a tensor product `X` of tilting modules: the trace
of the action of `K_{2ρ}` composed with the endomorphism, for `2ρ` the sum of the positive
roots. -/
noncomputable def quantumGroupCategory.trace [Fintype I]
    (X : (quantumGroupCategory.tilting C ζ).FullSubcategory) : (X ⟶ X) →ₗ[k] k where
  toFun f := Hopf.quantumTraceB X.obj.ρ
    (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho) f.hom.1
  map_add' f g := by
    simp only [Hopf.quantumTraceB]
    rw [← map_add, ← LinearMap.comp_add]
    rfl
  map_smul' a f := by
    simp only [Hopf.quantumTraceB, RingHom.id_apply]
    rw [← map_smul, ← LinearMap.comp_smul]
    rfl

/-- The tensor ideal of negligible homomorphisms of the tensor products of tilting modules: the
sum of all tensor ideals whose members are negligible, where a homomorphism `f : X ⟶ Y` is
negligible when the quantum trace of `f ≫ g` is zero for every `g : Y ⟶ X`.  It is the largest
tensor ideal whose members are negligible, and the set of all negligible homomorphisms when
these form a tensor ideal. -/
noncomputable def quantumGroupCategory.negligible [Fintype I] :
    TensorIdeal k (quantumGroupCategory.tilting C ζ).FullSubcategory :=
  TensorIdeal.sum {J | ∀ (X Y : (quantumGroupCategory.tilting C ζ).FullSubcategory)
    (f : X ⟶ Y), f ∈ J.hom X Y → ∀ g : Y ⟶ X, quantumGroupCategory.trace C ζ X (f ≫ g) = 0}

/-- The category of the quantum group of the Cartan datum `C` at the parameter `ζ`: the quotient
of the category of tilting modules of the restricted quantum group at `q = ζ` by the negligible
morphisms, a linear monoidal category over `k`.  Its objects are the tensor products of tilting
modules; for a datum of finite type these are the tilting modules themselves.  Two homomorphisms
`f, g : X ⟶ Y` have the same class when `f - g` belongs to the largest tensor ideal of negligible
homomorphisms, where `f : X ⟶ Y` is negligible when the quantum trace of `f ≫ h` vanishes for
every `h : Y ⟶ X`, and the quantum trace of an endomorphism `e` is the trace of `K_{2ρ} ∘ e`.
For a datum of finite type, over the complex numbers or over any field in which `ζ` is a power
`s ^ D` with `D` the index of connection, the negligible homomorphisms form a tensor ideal, and
then `f` and `g` have the same class exactly when the quantum traces of `f ≫ h` and
`g ≫ h` agree for every `h`, which is the relation of the source.  Composites, sums, scalar
multiples and tensor products of classes are the classes of those of representatives, and the
unit object and the associativity and unit isomorphisms are the images of those of
representations.  For a simple Lie algebra and a complex root of unity `q`, `q ^ 2` of order `ℓ`
large enough this is a fusion category whose simple objects are the classes of the
indecomposable tilting modules with highest weight in the Weyl alcove; its braiding, duals and
twist are the classes of those of the modules, and `Tilting.quantumGroupCategory.IsRMatrixRibbon`
says which braiding and twist these are.

See more: sawin-roots-of-unity p.25
Convention: any Cartan datum, characteristic zero field, unit `ζ = q`. In finite type the objects are exactly the tilting modules and, at `q = s ^ D` as in the source, the relation is its `f ∼ g`; beyond, ⊗-generated objects and the largest negligible tensor ideal. Braiding, twist: `IsRMatrixRibbon`. -/
noncomputable def quantumGroupCategory [Fintype I] : LinearMonoidalCat.{u, u, max (u + 1) v} k :=
  (quantumGroupCategory.negligible C ζ).Quotient

/-- The functor from the tensor products of tilting modules to the category of the quantum
group: the identity on objects, and on homomorphisms the passage to classes modulo negligible
morphisms.  The class of a tensor product of two objects is the tensor product of their
classes. -/
noncomputable def quantumGroupCategory.functor [Fintype I] :
    (quantumGroupCategory.tilting C ζ).FullSubcategory ⥤ quantumGroupCategory C ζ :=
  (quantumGroupCategory.negligible C ζ).quotientFunctor

end Tilting
