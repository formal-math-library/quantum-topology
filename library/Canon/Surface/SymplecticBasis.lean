import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.SymplecticGroup
import Canon.Manifold.HomologyIntersectionForm
import Canon.Surface.Homeotopy
import Canon.Lemmas.SingularHomology.Basic

/-!
# The action of mapping classes on homology, and symplectic bases

The mapping class group of an oriented surface by homeomorphisms acts on the first homology of
the surface.  A symplectic basis of this homology turns the action into integral matrices, which
for a closed surface are symplectic.

## Main definitions

* `Surface.HomeoMod.homologyAction o`: the action on `H₁(S; ℤ)`.
* `Surface.IsSymplecticBasis o b`: the basis `b` of `H₁(S; ℤ)` is symplectic for the algebraic
  intersection form.
-/

open scoped Manifold
open CategoryTheory AlgebraicTopology

noncomputable section

namespace Surface

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]

/-- The endomorphism of `H₁(S; ℤ)` that a self-homeomorphism induces. -/
def homeomorphHomology (f : S ≃ₜ S) :
    (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
    (TopCat.of S)) →ₗ[ℤ]
    (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
    (TopCat.of S)) :=
  (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
    (TopCat.ofHom (f : C(S, S)))).hom

/-- The endomorphism induced by a composite is the composite of the induced endomorphisms. -/
theorem homeomorphHomology_mul (f g : S ≃ₜ S) :
    homeomorphHomology (f * g) = homeomorphHomology f ∘ₗ homeomorphHomology g := by
  rw [homeomorphHomology, homeomorphHomology, homeomorphHomology, ← ModuleCat.hom_comp,
    ← Functor.map_comp]
  rfl

/-- The identity induces the identity. -/
theorem homeomorphHomology_one : homeomorphHomology (1 : S ≃ₜ S) = LinearMap.id := by
  have h : TopCat.ofHom ((1 : S ≃ₜ S) : C(S, S)) = 𝟙 (TopCat.of S) := rfl
  rw [homeomorphHomology, h, CategoryTheory.Functor.map_id]
  rfl

variable [FiniteDimensional ℝ E] (o : Manifold.Orientation I S) {P : Set S}

/-- The induced endomorphisms, on a group of orientation-preserving homeomorphisms. -/
def homeoHomologyAction : homeoGroup o P →* Module.End ℤ
    (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
    (TopCat.of S)) where
  toFun f := homeomorphHomology (f : S ≃ₜ S)
  map_one' := homeomorphHomology_one
  map_mul' f g := homeomorphHomology_mul (f : S ≃ₜ S) g

/-- An isotopy is a homotopy, so a homeomorphism isotopic to the identity acts trivially. -/
theorem isotopicToOne_le_ker_homeoHomologyAction :
    Homeomorph.isotopicToOne (homeoGroup o P) ≤ (homeoHomologyAction o).ker := by
  intro f hf
  obtain ⟨F, h0, h1, -⟩ := Homeomorph.isotopicThrough_iff.1 (Homeomorph.mem_isotopicToOne.1 hf)
  rw [MonoidHom.mem_ker]
  refine Eq.trans ?_ homeomorphHomology_one
  change homeomorphHomology (f : S ≃ₜ S) = homeomorphHomology (1 : S ≃ₜ S)
  rw [homeomorphHomology, homeomorphHomology]
  congr 1
  exact singularHomologyFunctor_map_eq_of_homotopic _ _ ⟨⟨F, h0, h1⟩⟩

/-- The action of the mapping class group `Mod(S, P)` of the oriented manifold `S` on
`H₁(S; ℤ)`: the class of an orientation-preserving homeomorphism `f` that fixes the boundary
pointwise and keeps the set `P` of marked points acts by the induced map `f_*`, which depends only
on the class, and a product of classes acts by the composite.

See more: hain-looijenga-mapping-class-groups p.21
See more: putman-johnson-homomorphism-its p.2
Convention: any dimension and any marked set; the action is on the homology of S itself, which for a surface with at most one boundary circle is that of the closed surface of the same genus, and with more circles induces the action on that one by fixing the boundary classes; values are all linear endomorphisms, preservation of the intersection form not being part of the definition. -/
def HomeoMod.homologyAction :
    HomeoMod o P →* Module.End ℤ
        (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
    (TopCat.of S)) :=
  QuotientGroup.lift _ (homeoHomologyAction o) (isotopicToOne_le_ker_homeoHomologyAction o)

/-- The basis `b = (a₁, …, a_g, b₁, …, b_g)` of `H₁(S; ℤ)` is **symplectic** for the algebraic
intersection form of the oriented surface `S`: the form takes the value `1` at `(a_i, b_i)`, the
value `-1` at `(b_i, a_i)`, and the value `0` at every other pair of basis vectors.

See more: putman-johnson-homomorphism-its p.6
Convention: the index `inl i` stands for `a_i` and `inr i` for `b_i`; the intersection form is `Manifold.IsHomologyIntersectionForm`, and the definition is false where the manifold has no such form. -/
def IsSymplecticBasis {g : ℕ} (b : Module.Basis (Fin g ⊕ Fin g) ℤ
    (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
    (TopCat.of S))) : Prop :=
  ∃ Q, Manifold.IsHomologyIntersectionForm o (k := 1) Q ∧
    ∀ i j, Q (b i) (b j) = -Matrix.J (Fin g) ℤ i j

end Surface
