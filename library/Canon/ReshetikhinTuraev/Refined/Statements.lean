/-
Refinements of the Reshetikhin–Turaev invariant by spin structures and cohomology classes:
statements.
-/
import Canon.AlgebraicTopology.BettiNumber
import Canon.ReshetikhinTuraev.Refined
import Canon.TensorCat.Invertible
import Canon.Manifold.OrientedHomeomorphic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Int.ModEq
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Refined Reshetikhin–Turaev invariants

* The generalised spin refinement for a modular category graded by a finite abelian group whose
  characters are the monodromies with invertible objects of trivial degree.
* Its cohomological case, where all these objects have twist one.
* The spin refinement for a modular category with a fermion.

Groups of degrees are written multiplicatively.
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

universe w v u

namespace ReshetikhinTuraev

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [TensorCat.IsFusion ℂ C]

/-- **Generalised spin refinements of the Reshetikhin–Turaev invariant** (Beliakova, Blanchet,
Contreras).  Let `C` with twist `θ` be a modular category over `ℂ`, let `D` be a square root of
`p⁺ p⁻`, and let `γ` grade `C` by the finite abelian group `G`.  Let `c * c = 1`, and let every
character `χ` of `G` have an invertible simple object of degree one whose double braiding with each
simple object `b` is `χ (deg b)` and whose twist is `χ c`.

* The 3-sphere has exactly one `(G, c)`-spin structure.
* For a framed link `L` with linking matrix `l` and the result `M` of surgery on it, the values of
  a `(G, c)`-spin structure on the meridians give a bijection from `Spin_c(M; G)` onto the
  families `d` with `∏_j d_j ^ l_ij = c ^ l_ii` for every `i`.
* The `(G, c)`-spin structures of a closed connected oriented 3-manifold `M` are finite in number,
  and each has a refined invariant `τ σ`.  It is the number `(p⁻) ^ s * D ^ (-s - m - 1) * F` for
  every surgery on a framed link, with `m` components and signature `s`, that gives `M` or a
  manifold with a structure to which an orientation-preserving diffeomorphism carries `M` and `σ`;
  here `F` is the evaluation of the link, its components coloured by the parts of the Kirby colour
  whose degrees are the values of the structure on the meridians.  So `τ σ` depends on `M` and `σ`
  alone.  Times `D ^ (b₁(M) + 1)` it is the invariant that is normalised by the unknots.
* The invariant of Reshetikhin and Turaev of `M` is the sum of the `τ σ`.

Catalogue: qt-thm-w-generalised-spin-refinements-of-the-reshetikhint
Convention: the manifold is connected, the invariants being defined by surgery on the 3-sphere; structures are taken at a base frame, and the statement is made for every base frame.
First proved or stated (we believe): Beliakova, Blanchet, Contreras (2014), Spin Modular Categories. -/
theorem generalised_spin_refinement (θ : 𝟭 C ≅ 𝟭 C) (hC : TensorCat.IsModular ℂ θ) (D : ℂ)
    (hD : D ^ 2 = TensorCat.gaussSum ℂ θ 1 * TensorCat.gaussSum ℂ θ (-1))
    {G : Type w} [CommGroup G] [Finite G] (γ : TensorCat.FusionGrading ℂ G C) (c : G)
    (hc : c * c = 1)
    (hγ : ∀ χ : G →* ℂˣ, ∃ a : TensorCat.SimpleClass C,
      (TensorCat.IsInvertible a.out ∧ ∀ b : TensorCat.SimpleClass C,
        (β_ a.out b.out).hom ≫ (β_ b.out a.out).hom =
          ((χ (γ.deg b) : ℂˣ) : ℂ) • 𝟙 (a.out ⊗ b.out)) ∧
        γ.deg a = 1 ∧ TensorCat.twistScalar ℂ θ a.out = χ c) :
    (haveI : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
        Subtype.connectedSpace
          (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 zero_le_one)
      ∀ q₀ : Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3),
        Nat.card (Manifold.GeneralisedSpinStructure (Manifold.sphereOrientation 3) q₀ c) = 1) ∧
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (o : Manifold.Orientation (𝓡 3) M) (p₀ : Manifold.OrientedFrameBundle o),
      (∀ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        (T : Knot.Tube L.toLink) (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
        Kirby.IsSurgeryExterior L T M o g →
          (∀ σ : Manifold.GeneralisedSpinStructure o p₀ c,
            ∃! d : Fin m → G, ∀ i, σ.IsMeridianValue g T i (d i)) ∧
          (∀ (σ : Manifold.GeneralisedSpinStructure o p₀ c) (d : Fin m → G),
            (∀ i, σ.IsMeridianValue g T i (d i)) →
              ∀ i, ∏ j, d j ^ L.toLink.linkingMatrix L.framing i j =
                c ^ L.toLink.linkingMatrix L.framing i i) ∧
          ∀ d : Fin m → G,
            (∀ i, ∏ j, d j ^ L.toLink.linkingMatrix L.framing i j =
              c ^ L.toLink.linkingMatrix L.framing i i) →
              ∃! σ : Manifold.GeneralisedSpinStructure o p₀ c,
                ∀ i, σ.IsMeridianValue g T i (d i)) ∧
      Finite (Manifold.GeneralisedSpinStructure o p₀ c) ∧
      ∃ τ : Manifold.GeneralisedSpinStructure o p₀ c → ℂ,
        (∀ σ, IsStabilisedSpinValue ℂ θ γ.deg σ
          (D ^ ((AlgebraicTopology.bettiNumber 1 M).toNat + 1) * τ σ)) ∧
        (∀ (M' : Type) [TopologicalSpace M'] [T2Space M'] [CompactSpace M'] [ConnectedSpace M']
          [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
          (o' : Manifold.Orientation (𝓡 3) M') (p₀' : Manifold.OrientedFrameBundle o')
          (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M') (σ : Manifold.GeneralisedSpinStructure o p₀ c)
          (σ' : Manifold.GeneralisedSpinStructure o' p₀' c),
          o.Preserves o' Φ → σ.IsPullback Φ σ' →
          ∀ (m : ℕ)
            (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
            (T : Knot.Tube L.toLink) (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M')
            (d : Fin m → G) (F : ℂ),
            Kirby.IsSurgeryExterior L T M' o' g → (∀ i, σ'.IsMeridianValue g T i (d i)) →
              IsGradedEvaluation ℂ θ γ.deg L d F →
                let s := ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature
                τ σ = TensorCat.gaussSum ℂ θ (-1) ^ s * D ^ (-s - (m : ℤ) - 1) * F) ∧
        ∀ z : ℂ, IsInvariant ℂ θ D M o z ↔ z = ∑ᶠ σ, τ σ :=
  sorry

/-- **Cohomological refinement of the Reshetikhin–Turaev invariant** (Beliakova, Blanchet,
Contreras).  Let `C` with twist `θ` be a modular category over `ℂ`, `D` a square root of its
dimension, and `γ` a grading by the finite abelian group `G`.  Say that an invertible simple object
`a` realises a character `χ` of `G` if its double braiding with each simple object `b` is
`χ (deg b)`, and let every object realising a character have twist one.

* Every character of `G` is realised by an invertible simple object.
* The classes `h ∈ H¹(M; G)` of a closed connected oriented 3-manifold `M` are finite in number,
  and `M` is the result of surgery on a framed link, whose evaluation `F` is defined, its components
  coloured by the parts of the Kirby colour whose degrees are the values of `h` on the meridians.
* Each class has a refined invariant `τ h`.  It is the number `Δ ^ s * D ^ (-s - m - 1) * F` for
  every surgery on a framed link, with `m` components and signature `s`, that gives `M` or a
  manifold with a class to which an orientation-preserving homeomorphism carries `M` and `h`.  So
  `τ h` depends on `M` and `h` alone.
* The invariant of Reshetikhin and Turaev of `M` is the sum of the `τ h`.
* On a presentation of `M`, degrees of the components that are not the values on the meridians of
  any class contribute zero to the sum over colours.

Catalogue: qt-thm-w-cohomological-refinement-of-the-reshetikhinturae
First proved or stated (we believe): Le, Turaev (2001), Quantum groups and ribbon G-categories; Blanchet (2003), A spin decomposition of the Verlinde formulas for type A modular categories. -/
theorem cohomological_refinement (θ : 𝟭 C ≅ 𝟭 C) (hC : TensorCat.IsModular ℂ θ) (D : ℂ)
    (hD : D ^ 2 = TensorCat.premodularDim ℂ θ) {G : Type w} [CommGroup G] [Finite G]
    (γ : TensorCat.FusionGrading ℂ G C)
    (hγ : ∀ (χ : G →* ℂˣ) (a : TensorCat.SimpleClass C),
      (TensorCat.IsInvertible a.out ∧ ∀ b : TensorCat.SimpleClass C,
        (β_ a.out b.out).hom ≫ (β_ b.out a.out).hom =
          ((χ (γ.deg b) : ℂˣ) : ℂ) • 𝟙 (a.out ⊗ b.out)) →
      TensorCat.twistScalar ℂ θ a.out = 1) :
    (∀ χ : G →* ℂˣ, ∃ a : TensorCat.SimpleClass C,
      TensorCat.IsInvertible a.out ∧ ∀ b : TensorCat.SimpleClass C,
        (β_ a.out b.out).hom ≫ (β_ b.out a.out).hom =
          ((χ (γ.deg b) : ℂˣ) : ℂ) • 𝟙 (a.out ⊗ b.out)) ∧
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (o : Manifold.Orientation (𝓡 3) M) (x₀ : M),
      Finite (FundamentalGroup M x₀ →* G) ∧
      (∀ h : FundamentalGroup M x₀ →* G, ∃ (m : ℕ)
        (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        (T : Knot.Tube L.toLink) (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
        (d : Fin m → G) (F : ℂ), Kirby.IsSurgeryExterior L T M o g ∧
          (∀ i, Kirby.IsMeridianClassValue h g T i (d i)) ∧ IsGradedEvaluation ℂ θ γ.deg L d F) ∧
      (∃ τ : (FundamentalGroup M x₀ →* G) → ℂ,
        (∀ (M' : Type) [TopologicalSpace M'] [T2Space M'] [CompactSpace M'] [ConnectedSpace M']
          [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
          (o' : Manifold.Orientation (𝓡 3) M') (f : M ≃ₜ M')
          (h : FundamentalGroup M x₀ →* G) (h' : FundamentalGroup M' (f x₀) →* G),
          o.HomeomorphPreserves o' f → h'.comp (FundamentalGroup.map (f : C(M, M')) x₀) = h →
          ∀ (m : ℕ)
            (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
            (T : Knot.Tube L.toLink) (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M')
            (d : Fin m → G) (F : ℂ), Kirby.IsSurgeryExterior L T M' o' g →
              (∀ i, Kirby.IsMeridianClassValue h' g T i (d i)) →
              IsGradedEvaluation ℂ θ γ.deg L d F →
                let s := ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature
                τ h = TensorCat.gaussSum ℂ θ (-1) ^ s * D ^ (-s - (m : ℤ) - 1) * F) ∧
        ∀ z : ℂ, IsInvariant ℂ θ D M o z ↔ z = ∑ᶠ h, τ h) ∧
      ∀ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        (T : Knot.Tube L.toLink) (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
        (d : Fin m → G) (F : ℂ),
        Kirby.IsSurgeryExterior L T M o g →
          (¬ ∃ h : FundamentalGroup M x₀ →* G, ∀ i, Kirby.IsMeridianClassValue h g T i (d i)) →
            IsGradedEvaluation ℂ θ γ.deg L d F → F = 0 :=
  sorry

/-- **Spin refinement of the Reshetikhin–Turaev invariant from a fermion** (Beliakova, Blanchet,
Contreras).  Let `C` with twist `θ` be a modular category over `ℂ` and `f` a simple object with
`f ⊗ f ≅ 𝟙` and twist `-1`.

* The double braiding of `f` with each simple object is a sign `ε`, and the two unknots with
  framings `±1` have non-zero invariants.
* For a framed link with linking matrix `l` and the result `M` of surgery on it, the spin
  structures of `M` correspond bijectively to the characteristic sublinks `S`: the components on
  whose meridians the spin structure differs from that of the 3-sphere.
* For this `ε` every spin structure of a closed connected oriented 3-manifold has a value of the
  spin invariant, and values agree for spin structures that correspond under an
  orientation-preserving diffeomorphism; in particular they do not depend on the presentation.
* The spin structures are finite in number and `τ(M)` is the sum of their values.

Catalogue: qt-thm-w-spin-refinement-of-the-reshetikhinturaev-invaria
Convention: the manifold is connected, the invariants being defined by surgery on the 3-sphere; spin structures are taken at a base frame, and the statement is made for every base frame.
First proved or stated (we believe): Sawin (2002), Invariants of spin three-manifolds from Chern-Simons theory and finite-dimensional Hopf algebras; Blanchet (2003), A spin decomposition of the Verlinde formulas for type A modular categories. -/
theorem fermion_spin_refinement (θ : 𝟭 C ≅ 𝟭 C) (hC : TensorCat.IsModular ℂ θ) (f : C)
    [Simple f] (hff : Nonempty (f ⊗ f ≅ 𝟙_ C)) (hθ : TensorCat.twistScalar ℂ θ f = -1) :
    TensorCat.gaussSum ℂ θ 1 ≠ 0 ∧ TensorCat.gaussSum ℂ θ (-1) ≠ 0 ∧
    (∀ a : TensorCat.SimpleClass C, ∃! e : ℤˣ,
      (β_ f a.out).hom ≫ (β_ a.out f).hom = ((e : ℤ) : ℂ) • 𝟙 (f ⊗ a.out)) ∧
    ∀ ε : TensorCat.SimpleClass C → ℤˣ,
      (∀ a : TensorCat.SimpleClass C, (β_ f a.out).hom ≫ (β_ a.out f).hom = ((ε a : ℤ) : ℂ) • 𝟙 (f ⊗ a.out)) →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (o : Manifold.Orientation (𝓡 3) M) (p₀ : Manifold.OrientedFrameBundle o),
      (∀ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        (T : Knot.Tube L.toLink) (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
        Kirby.IsSurgeryExterior L T M o g →
          (∀ σ : Manifold.SpinStructureB o p₀, ∃! S : Finset (Fin m),
            (∀ j, ∑ i ∈ S, L.toLink.linkingMatrix L.framing j i ≡
              L.toLink.linkingMatrix L.framing j j [ZMOD 2]) ∧
            ∀ i, Manifold.GeneralisedSpinStructure.IsMeridianValue (c := (-1 : ℤˣ)) σ g T i
              (if i ∈ S then -1 else 1)) ∧
          ∀ S : Finset (Fin m),
            (∀ j, ∑ i ∈ S, L.toLink.linkingMatrix L.framing j i ≡
              L.toLink.linkingMatrix L.framing j j [ZMOD 2]) →
              ∃! σ : Manifold.SpinStructureB o p₀,
                ∀ i, Manifold.GeneralisedSpinStructure.IsMeridianValue (c := (-1 : ℤˣ)) σ g T i
                  (if i ∈ S then -1 else 1)) ∧
      (∀ σ : Manifold.SpinStructureB o p₀, ∃ z, IsStabilisedSpinValue ℂ θ ε σ z) ∧
      (∀ (M' : Type) [TopologicalSpace M'] [T2Space M'] [CompactSpace M'] [ConnectedSpace M']
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
        (o' : Manifold.Orientation (𝓡 3) M') (p₀' : Manifold.OrientedFrameBundle o')
        (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M') (σ : Manifold.SpinStructureB o p₀)
        (σ' : Manifold.SpinStructureB o' p₀') (z z' : ℂ),
        o.Preserves o' Φ →
          Manifold.GeneralisedSpinStructure.IsPullback (c := (-1 : ℤˣ)) σ Φ σ' →
            IsStabilisedSpinValue ℂ θ ε σ z → IsStabilisedSpinValue ℂ θ ε σ' z' → z = z') ∧
      Finite (Manifold.SpinStructureB o p₀) ∧
      ∀ τ : Manifold.SpinStructureB o p₀ → ℂ,
        (∀ σ, IsStabilisedSpinValue ℂ θ ε σ (τ σ)) →
          ∀ z : ℂ, IsStabilisedValue ℂ θ o z ↔ z = ∑ᶠ σ, τ σ :=
  sorry

end ReshetikhinTuraev
