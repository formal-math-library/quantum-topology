/-
The Kauffman bracket skein algebra of a 3-manifold at `A = -1`.
-/
import Canon.Lemmas.Skein.UnionProductExists
import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# The Kauffman bracket skein algebra at `A = -1`

Specialised at `A = -1` over the complex numbers, the Kauffman bracket skein module `V(M)` of an
oriented 3-manifold `M` is a commutative algebra: the product of two links which are disjoint is
their union, this rule is extended bilinearly, and the empty link is the identity.

The rule for disjoint links determines the product: at `A = -1` crossings may be changed, so
any two classes are represented by disjoint links.  That such a product exists and makes `V(M)`
a commutative algebra is proved in `Canon.Lemmas.Skein.UnionProductExists`.

## Main definitions

* `Skein.SkeinModule.unionMul`: the bilinear product of disjoint union.
* `Skein.classicalSkeinAlgebra`: the skein algebra `V(M)`, as an object of `CommAlgCat ℂ`.
-/

open scoped Manifold ContDiff

noncomputable section

universe u

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- The product of disjoint union on the skein module over `ℂ` at `A = -1`: the bilinear map,
the only one, which sends the classes of two disjoint framed links to the class of their
union. -/
def SkeinModule.unionMul (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) :
    SkeinModule o ℂ (-1) →ₗ[ℂ] SkeinModule o ℂ (-1) →ₗ[ℂ] SkeinModule o ℂ (-1) :=
  Classical.choose
    (p := fun μ : SkeinModule o ℂ (-1) →ₗ[ℂ] SkeinModule o ℂ (-1) →ₗ[ℂ] SkeinModule o ℂ (-1) =>
      ∀ L L' L'' : FramedLink I M, Disjoint (L : Set M) (L' : Set M) →
        (L'' : Set M) = (L : Set M) ∪ (L' : Set M) →
        μ (SkeinModule.mk o ℂ (-1) L) (SkeinModule.mk o ℂ (-1) L') = SkeinModule.mk o ℂ (-1) L'')
    (SkeinModule.existsUnique_bilinear_union o hE).exists

/-- The product of the classes of two disjoint framed links is the class of their union. -/
theorem SkeinModule.unionMul_mk_mk (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) :
    ∀ L L' L'' : FramedLink I M, Disjoint (L : Set M) (L' : Set M) →
      (L'' : Set M) = (L : Set M) ∪ (L' : Set M) →
      SkeinModule.unionMul o hE (SkeinModule.mk o ℂ (-1) L) (SkeinModule.mk o ℂ (-1) L') =
        SkeinModule.mk o ℂ (-1) L'' :=
  Classical.choose_spec (SkeinModule.existsUnique_bilinear_union o hE).exists

/-- **The Kauffman bracket skein algebra `V(M)` at `A = -1`** of the oriented 3-manifold `M`.
Its underlying vector space is the skein module of `M` over `ℂ` at `A = -1`: the span of the
framed links, the empty one included, modulo the skein relations at `A = -1`.  Its multiplication
is `Skein.SkeinModule.unionMul`, the bilinear extension of `L₁ L₂ = L₁ ∪ L₂` for disjoint links,
and its identity is the class of the empty link.

See more: bullock-characters p.2
See more: bullock-characters p.3
Convention: a manifold is Hausdorff and may be disconnected, empty or with boundary; the algebra is an object of Mathlib's `CommAlgCat`. -/
def classicalSkeinAlgebra (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) :
    CommAlgCat.{u} ℂ :=
  letI laws := SkeinModule.bilinear_union_laws o hE (SkeinModule.unionMul_mk_mk o hE)
  letI : CommRing (SkeinModule o ℂ (-1)) :=
    { (inferInstance : AddCommGroup (SkeinModule o ℂ (-1))) with
      mul := fun x y => SkeinModule.unionMul o hE x y
      one := SkeinModule.mk o ℂ (-1) ∅
      left_distrib := fun x y z => map_add (SkeinModule.unionMul o hE x) y z
      right_distrib := fun x y z => LinearMap.map_add₂ (SkeinModule.unionMul o hE) x y z
      zero_mul := fun x => LinearMap.map_zero₂ (SkeinModule.unionMul o hE) x
      mul_zero := fun x => map_zero (SkeinModule.unionMul o hE x)
      mul_assoc := laws.2.1
      one_mul := laws.2.2
      mul_one := fun x => (laws.1 x _).trans (laws.2.2 x)
      mul_comm := laws.1 }
  letI : Algebra ℂ (SkeinModule o ℂ (-1)) :=
    Algebra.ofModule
      (fun r x y => LinearMap.map_smul₂ (SkeinModule.unionMul o hE) r x y)
      (fun r x y => map_smul (SkeinModule.unionMul o hE x) r y)
  CommAlgCat.of ℂ (SkeinModule o ℂ (-1))

end Skein
