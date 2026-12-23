/-
The symmetries of modified 6j-symbols.
-/
import Canon.RelativeModular.Spherical.AmbidextrousTrace
import Canon.RelativeModular.Spherical.ModifiedSixJ
import Canon.RelativeModular.Spherical.SemisimpleClass
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# The symmetries of modified 6j-symbols

In a relative spherical category the number `d(V)⟨T⟩` of a coloured graph cut at an edge with a
generic simple colour is an invariant of the graph on the sphere, and the symmetries of an
oriented tetrahedron hold for the modified 6j-symbols.
-/

namespace RelativeModular

open CategoryTheory CategoryTheory.Limits MonoidalCategory PivotalCategoryB

universe w₁ w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G]

/-- **Tetrahedral symmetry of modified 6j-symbols.** Let `C` be an `X`-relative `G`-spherical
category: it is graded by `G`, the homogeneous objects of a degree outside the small symmetric set
`X` form a semisimple category, and `d` is a modified dimension, which is invariant under duality
and consists of the values at the identities of an ambidextrous trace on the generic simple objects.

(a) The number `d(V)⟨T⟩` of a coloured graph on the sphere cut open at a point of an edge with
generic simple colour `V` depends only on the graph up to isotopy: not on the edge, not on the
point. This holds outright when all edges have generic simple colours. For arbitrary colours it
holds when the objects are sums of homogeneous ones, as in clause (i) of the setting, and the
generic simples are abundant: for every degree `g` and generic simple `V` some generic simple
`U` of a degree `h` with `g + h ∉ X` has `Uᘁ ⊗ V` non-zero.

(b) For a tetrahedron with generic simple colours on its oriented edges, the modified 6j-symbol
may be computed from any drawing of its tetrahedral graph cut at any point with such a colour; one
vector in each symmetrised multiplicity space is the same as an arbitrary vector at one chosen
first edge of each vertex, and the modified 6j-symbol is multilinear in these four vectors. It
does not change when an edge is reversed, its colour replaced by the dual and the vectors
transported by the pivotal isomorphism.

(c) It is invariant under the rotations of the tetrahedron, the even permutations of the
vertices, acting on colours, orientations and symmetrised vectors; hence it does not depend on
the orientation-preserving embedding of the one-skeleton either.

Convention: (a) is for any valence and components, free loops included; for colours not all generic simple it assumes abundance, without which it is false for connected trivalent graphs with simple colours: `RelativeModular.StatementNotions.exists_cutValue_ne`, two cuts with values `i` and `-i`.

Catalogue: qt-thm-w-tetrahedral-symmetry-of-modified-6j-symbols-in-a
First proved or stated (we believe): Geer, Patureau-Mirand, Turaev (2009), Modified 6j-symbols and 3-manifold invariants. -/
theorem modifiedSixJ_symmetric (𝒞 : G → ObjectProperty C) (X : Set G) (d : C → k)
    (h𝒞 : IsGrading 𝒞) (hX : IsSmallSymmetric X)
    (hs : ∀ g, g ∉ X → FurtherTheory.IsSemisimpleClass k (𝒞 g))
    (hd : ∃ t : ∀ V : C, (V ⟶ V) →ₗ[k] k,
      FurtherTheory.IsAmbidextrousTrace k (IsGenericSimple k 𝒞 X) t ∧
        ∀ V, IsGenericSimple k 𝒞 X V → t V (𝟙 V) = d V ∧ d (Vᘁ : C) = d V) :
    (∀ P P' : MarkedDrawing C, IsGenericSimple k 𝒞 X P.edge.1 →
      IsGenericSimple k 𝒞 X P'.edge.1 → P.SameGraph P' →
        (P.IsColouredBy (IsGenericSimple k 𝒞 X) ∨
          (∀ V : C, ∃ (n : ℕ) (g : Fin n → G) (W : Fin n → C) (b : Bicone W),
            b.pt = V ∧ Nonempty b.IsBilimit ∧ ∀ i, 𝒞 (g i) (W i)) ∧
          ∀ (g : G) (V : C), IsGenericSimple k 𝒞 X V → ∃ (e : G) (U : C),
            g + e ∉ X ∧ 𝒞 e U ∧ IsGenericSimple k 𝒞 X U ∧ ¬IsZero ((Uᘁ : C) ⊗ V)) →
          P.cutValue k d = P'.cutValue k d) ∧
    ∀ L : TetrahedralLabelling C,
      (∀ (a b : Fin 4) (hab : a ≠ b), IsGenericSimple k 𝒞 X (L.edgeEnd a b hab).1) →
      (∀ t : Fin 4 → alternatingGroup (Fin 4), (∀ v, (t v).1 0 = v) →
        Function.Bijective
          (fun (x : {x : ∀ τ, L.multiplicitySpace τ // L.IsSymmetrized x}) (v : Fin 4) =>
            x.1 (t v)) ∧
        ∃ Φ : MultilinearMap k (fun v => L.multiplicitySpace (t v)) k,
          ∀ x, L.IsSymmetrized x →
            L.modifiedSixJ k (IsGenericSimple k 𝒞 X) d x = Φ fun v => x (t v)) ∧
      ∀ x, L.IsSymmetrized x →
        (∀ P : MarkedDrawing C, IsGenericSimple k 𝒞 X P.edge.1 →
          (L.tetrahedralGraph x).SameGraph P →
            P.cutValue k d = L.modifiedSixJ k (IsGenericSimple k 𝒞 X) d x) ∧
        (∀ s : Sym2 (Fin 4), (L.reverse s).IsSymmetrized (L.reverseVectors s x) ∧
          (L.reverse s).modifiedSixJ k (IsGenericSimple k 𝒞 X) d (L.reverseVectors s x) =
            L.modifiedSixJ k (IsGenericSimple k 𝒞 X) d x) ∧
        ∀ σ : alternatingGroup (Fin 4), (L.relabel σ).IsSymmetrized (fun τ => x (σ * τ)) ∧
          (L.relabel σ).modifiedSixJ k (IsGenericSimple k 𝒞 X) d (fun τ => x (σ * τ)) =
            L.modifiedSixJ k (IsGenericSimple k 𝒞 X) d x := sorry

end RelativeModular
