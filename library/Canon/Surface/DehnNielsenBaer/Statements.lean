/-
The theorem of Dehn, Nielsen and Baer.
-/
import Canon.Surface.Basic
import Canon.Surface.DehnNielsenBaer
import Canon.GroupTheory.OuterHomology
import Canon.Manifold.OrientedHomeomorphic
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The theorem of Dehn, Nielsen and Baer

For a closed orientable surface of positive genus, mapping classes are the same as outer
automorphisms of the fundamental group, and the orientation-preserving ones correspond to the
outer classes that fix the second homology.
-/

open scoped Manifold ContDiff
open CategoryTheory Homeomorph

/-- Dehn–Nielsen–Baer, injectivity: in positive genus the map from extended mapping classes to
`Out π₁`, given by `a ↦ γ · (f ∘ a) · γ⁻¹`, has trivial kernel.

Catalogue: qt-thm-w-dehnnielsenbaer-injectivity-of-mod-s-g-out-1-s-g
First proved or stated (we believe): Baer (1928), Isotopie von Kurven auf orientierbaren, geschlossenen Flächen und ihr Zusammenhang mit der topologischen Deformation der Flächen. -/
theorem Surface.toOuterMulAut_injective {S : Type*} [TopologicalSpace S] [PathConnectedSpace S]
    {g : ℕ} (hg : 1 ≤ g) (hS : Surface.IsOfType S g 0 0) (x : S) :
    (∀ (f : S ≃ₜ S) (γ : Path x (f x)), ∃ φ : MulAut (FundamentalGroup.Concat S x),
        (∀ a : Path x x, φ (FundamentalGroup.Concat.mk a) =
          FundamentalGroup.Concat.mk (γ.trans ((a.map f.continuous).trans γ.symm))) ∧
        MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f) = QuotientGroup.mk φ) ∧
      Function.Injective (MappingClassGroup.toOuterMulAut x) := sorry

/-- Dehn–Nielsen–Baer, surjectivity: in positive genus each automorphism of `π₁`, after an
inner correction, comes from a homeomorphism that fixes the base point; equivalently the map on mapping classes is onto.

Catalogue: qt-thm-w-dehnnielsenbaer-theorem-surjectivity-part
First proved or stated (we believe): Dehn (early 1920s, unpublished; proof lost); Nielsen (1927), Untersuchungen zur Topologie der geschlossenen zweiseitigen Flächen (first published proof, credited to Dehn). -/
theorem Surface.toOuterMulAut_surjective {S : Type*} [TopologicalSpace S] [PathConnectedSpace S]
    {g : ℕ} (hg : 1 ≤ g) (hS : Surface.IsOfType S g 0 0) (x : S) :
    (∀ φ : MulAut (FundamentalGroup.Concat S x), ∃ (f : S ≃ₜ S) (hf : f x = x)
        (c : FundamentalGroup.Concat S x), ∀ a : Path x x,
        φ (FundamentalGroup.Concat.mk a) =
          c * FundamentalGroup.Concat.mk ((a.map f.continuous).cast hf.symm hf.symm) * c⁻¹) ∧
      (∀ (f : S ≃ₜ S) (γ : Path (f x) x), ∃ φ : MulAut (FundamentalGroup.Concat S x),
        (∀ a : Path x x, φ (FundamentalGroup.Concat.mk a) =
          FundamentalGroup.Concat.mk (γ.symm.trans ((a.map f.continuous).trans γ))) ∧
        MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f) = QuotientGroup.mk φ) ∧
      Function.Surjective (MappingClassGroup.toOuterMulAut x) := sorry

/-- Dehn–Nielsen–Baer: in positive genus extended mapping classes and outer classes of
`π₁` correspond one to one under the natural homomorphism.

Catalogue: qt-thm-w-dehnnielsenbaer-extended-mapping-class-group-is
First proved or stated (we believe): Dehn (early 1920s) [unpublished]; Nielsen (1927), Untersuchungen zur Topologie der geschlossenen zweiseitigen Flächen; Baer (1928), Isotopie von Kurven auf orientierbaren, geschlossenen Flächen und ihr Zusammenhang mit der topologischen Deformation der Flächen. -/
theorem Surface.toOuterMulAut_bijective {S : Type*} [TopologicalSpace S] [PathConnectedSpace S]
    {g : ℕ} (hg : 1 ≤ g) (hS : Surface.IsOfType S g 0 0) (x : S) :
    (∀ (f : S ≃ₜ S) (γ : Path x (f x)), ∃ φ : MulAut (FundamentalGroup.Concat S x),
        (∀ a : Path x x, φ (FundamentalGroup.Concat.mk a) =
          FundamentalGroup.Concat.mk (γ.trans ((a.map f.continuous).trans γ.symm))) ∧
        MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f) = QuotientGroup.mk φ) ∧
      Function.Bijective (MappingClassGroup.toOuterMulAut x) := sorry

/-- Dehn–Nielsen–Baer for orientation-preserving classes, for a closed orientable topological
surface of positive genus: inner automorphisms act as the identity on the second homology of the
surface group, which is infinite cyclic, and every automorphism acts on it by a sign; the outer
classes that fix it form a subgroup of index two, and these are exactly the images of the classes
of orientation-preserving homeomorphisms.

Catalogue: qt-thm-w-dehnnielsenbaer-orientation-preserving-mapping-c
Convention: preservation of orientation is local degree one, read in any smooth structure and orientation of the surface (one is stated to exist); the surface is a type of the lowest universe, as integral group homology asks.
First proved or stated (we believe): Nielsen (1927), Untersuchungen zur Topologie der geschlossenen zweiseitigen Flächen (surjectivity; an earlier unpublished proof is credited to Dehn); Baer (1928), Isotopie von Kurven auf orientierbaren, geschlossenen Flächen und ihr Zusammenhang mit der topologischen Deformation der Flächen. -/
theorem Surface.range_orientationPreserving_toOuterMulAut {S : Type} [TopologicalSpace S]
    [PathConnectedSpace S] {g : ℕ} (hg : 1 ≤ g) (hS : Surface.IsOfType S g 0 0) (x : S) :
    (∀ (f : S ≃ₜ S) (γ : Path x (f x)), ∃ φ : MulAut (FundamentalGroup.Concat S x),
        (∀ a : Path x x, φ (FundamentalGroup.Concat.mk a) =
          FundamentalGroup.Concat.mk (γ.trans ((a.map f.continuous).trans γ.symm))) ∧
        MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f) = QuotientGroup.mk φ) ∧
      (∀ a : FundamentalGroup.Concat S x,
        groupHomology.map (MulAut.conj a : FundamentalGroup.Concat S x ≃* _).toMonoidHom
          (𝟙 (Rep.trivial ℤ (FundamentalGroup.Concat S x) ℤ)) 2 =
            𝟙 (groupHomology (Rep.trivial ℤ (FundamentalGroup.Concat S x) ℤ) 2)) ∧
      Nonempty (groupHomology (Rep.trivial ℤ (FundamentalGroup.Concat S x) ℤ) 2 ≅
        ModuleCat.of ℤ ℤ) ∧
      (∀ φ : MulAut (FundamentalGroup.Concat S x),
        groupHomology.map (φ : FundamentalGroup.Concat S x ≃* _).toMonoidHom
            (𝟙 (Rep.trivial ℤ (FundamentalGroup.Concat S x) ℤ)) 2 =
              𝟙 (groupHomology (Rep.trivial ℤ (FundamentalGroup.Concat S x) ℤ) 2) ∨
          groupHomology.map (φ : FundamentalGroup.Concat S x ≃* _).toMonoidHom
            (𝟙 (Rep.trivial ℤ (FundamentalGroup.Concat S x) ℤ)) 2 =
              -𝟙 (groupHomology (Rep.trivial ℤ (FundamentalGroup.Concat S x) ℤ) 2)) ∧
      (OuterMulAut.secondHomologyFixing (FundamentalGroup.Concat S x)).index = 2 ∧
      (∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S) (_ : IsManifold (𝓡 2) ∞ S),
        Nonempty (Manifold.Orientation (𝓡 2) S)) ∧
      ∀ [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
        (o : Manifold.Orientation (𝓡 2) S) (c : OuterMulAut (FundamentalGroup.Concat S x)),
        c ∈ OuterMulAut.secondHomologyFixing (FundamentalGroup.Concat S x) ↔
          ∃ f : S ≃ₜ S, o.HomeomorphPreserves o f ∧
            MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f) = c := sorry
