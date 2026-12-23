/-
The maps over the integers that isotopies and handleslides have for one regular choice of the data.
-/
import Canon.FloerApplications.ContactIndependence.ImageOrientation
import Canon.FloerApplications.ContactIndependence.IntegralTriangleMap
import Canon.FloerAnalysis.Naturality.StripTransversality
import Canon.Published5.HolomorphicTriangle

/-!
# Signed triangle maps for one regular choice

An isotopy or a handleslide of one family of circles has a map of Floer groups over the integers,
the signed count of holomorphic triangles with a top generator in one corner.  The count is formed
with a path of almost complex structures for that corner and a family of them over the triangle;
here both are one regular choice.

## Main definitions

* `StatementNotions.HasCoefficients F e`: the map `e` of Floer groups over the integers is induced by
  the map of chains with the coefficients `F`.
* `StatementNotions.IsSignedUpperMap σ o o' e`: the map `e` is that of a change of the upper circles.
* `StatementNotions.IsSignedLowerMap σ o o' e`: the same for the lower circles.
-/

open FarFloer.ContactIndependence FloerAnalysis HeegaardFloer Set

open scoped Manifold ContDiff Polynomial

noncomputable section

namespace StatementNotions

section Triple

variable {X X' : BasedThreeManifold} {D : AnalyticDiagram X.orientation}
  {D' : AnalyticDiagram X'.orientation} {J : D.StructurePath} {J' : D'.StructurePath} {f : Flavour}
  {G : Set D.Generator} {G' : Set D'.Generator}

/-- The linear map `e` of Floer groups over the integers *has the coefficients* `F`: it is induced
by the map of chains that sends `[x, i]` to the sum of the `F x y n [y, i - n]`.

See more: standard textbooks
Convention: an auxiliary construction for any coefficients; that this map of chains commutes with the differentials is part of being induced; a sum with infinitely many terms is zero. -/
def HasCoefficients {o : D.Orientations} {o' : D'.Orientations} (F : G → G' → ℤ → ℤ)
    (e : D.integralHomology o J f G →ₗ[ℤ[X]] D'.integralHomology o' J' f G') : Prop :=
  InducesOnHomology (Finsupp.linearCombination ℤ fun p : G × f.levels =>
    ∑ᶠ q : G' × f.levels, Finsupp.single q (F p.1 q.1 ((p.2 : ℤ) - q.2))) e

/-- For a triple `σ = (Σ, α, β, γ)` on the diagram `D = (Σ, α, β)` and a diagram `D'` with the
families `α` and `γ`, read on its surface through the identification `h`: the linear map `e` is
induced by the signed count of the triangles of `σ` with a top generator `θ` of `(β, γ)` in the
middle corner, for one regular choice of the path `J₂` of that corner and of the family `K` over the
triangle, with the path `out` in the last corner. -/
def IsSignedUpperMap.ofTriple (σ : TripleData D) (out : D.StructurePath)
    (h : D.Surface ≃ₜ D'.Surface) (o : D.Orientations) (o' : D'.Orientations)
    (e : D.integralHomology o J f G →ₗ[ℤ[X]] D'.integralHomology o' J' f G') : Prop :=
  ∃ (J₂ : D.StructurePath)
    (oβ : CoherentOrientation (nearlySymmetricFor σ.nearDiagonal σ.metric)
      (torus (range ∘ D.upper)) (torus (range ∘ σ.third)))
    (oγ : CoherentOrientation (nearlySymmetricFor σ.nearDiagonal σ.metric)
      (torus (range ∘ D.lower)) (torus (range ∘ σ.third)))
    (θ : ↥(torus (range ∘ D.upper) ∩ torus (range ∘ σ.third)) × ↥(Iic (0 : ℤ)) →₀ ℤ)
    (τ : TriangleOrientation o oβ oγ J J₂ out (triangleFamilies (range ∘ D.lower) (range ∘ D.upper)
      (range ∘ σ.third) σ.marked σ.nearDiagonal σ.metric J J₂ out) ∅)
    (K : EndomorphismFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)
    (Φ : D.SymProduct ≃ₘ^∞⟮𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ), 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ)⟯
      D'.SymProduct),
    IsIntegralTopGenerator _ _ D.basepoint σ.marked oβ J₂ θ ∧
    K ∈ triangleFamilies (range ∘ D.lower) (range ∘ D.upper) (range ∘ σ.third) σ.marked
      σ.nearDiagonal σ.metric J J₂ out ∧
    Published5.HasRegularTriangles K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (torus (range ∘ σ.third)) ∧
    (∀ x, Carries h x (Φ x)) ∧ IsImageOrientation Φ out J' oγ o' ∧
    HasCoefficients (fun (x : G) (y : G') => middleCoefficient τ D.basepoint K h θ 1 x.1 y.1.1) e

end Triple

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath} {J' : D'.StructurePath}

/-- The linear map `e` is *induced by the signed count of the triangles* of the change `σ` of the
upper circles with a top generator `θ` in the middle corner, `x ↦ f(x ⊗ θ)`, for one regular choice
of the path `J₂` of that corner and of the family `K` over the triangle.  The systems of
orientations of the three pairs of circles have a coherent system `τ` for the triangles, which gives
each triangle of index zero a sign, and that of the last pair is `o'`, read through the
identification of the surfaces.

See more: ozsvath-szabo-holomorphic-disks p.68 ; ozsvath-szabo-holomorphic-disks p.66 ; jtz-naturality-mapping-class p.98
Convention: every flavour; one choice of `J₂` and `K` that is cut out transversally, in place of a generic one; that the map depends on no choice but the sign of `θ` is a theorem. -/
def IsSignedUpperMap (σ : UpperTriangleStep f s D J D' J') (o : D.Orientations)
    (o' : D'.Orientations)
    (e : D.integralHomology o J f (D.spinGenerators s) →ₗ[ℤ[X]]
      D'.integralHomology o' J' f (D'.spinGenerators s)) : Prop :=
  IsSignedUpperMap.ofTriple σ.toTripleData σ.output σ.surfaceEquiv o o' e

/-- The linear map `e` is *induced by the signed count of the triangles* of the change `σ` of the
lower circles with a top generator `θ` in the first corner, `x ↦ f(θ ⊗ x)`, for one regular choice,
in the same sense.

See more: ozsvath-szabo-holomorphic-disks p.68 ; ozsvath-szabo-holomorphic-disks p.66 ; jtz-naturality-mapping-class p.98
Convention: every flavour; one choice of `J₂` and `K` that is cut out transversally, in place of a generic one; that the map depends on no choice but the sign of `θ` is a theorem. -/
def IsSignedLowerMap (σ : LowerTriangleStep f s D J D' J') (o : D.Orientations)
    (o' : D'.Orientations)
    (e : D.integralHomology o J f (D.spinGenerators s) →ₗ[ℤ[X]]
      D'.integralHomology o' J' f (D'.spinGenerators s)) : Prop :=
  ∃ (J₂ : D.StructurePath)
    (oα : CoherentOrientation (nearlySymmetricFor σ.nearDiagonal σ.metric)
      (torus (range ∘ σ.third)) (torus (range ∘ D.lower)))
    (oγ : CoherentOrientation (nearlySymmetricFor σ.nearDiagonal σ.metric)
      (torus (range ∘ σ.third)) (torus (range ∘ D.upper)))
    (θ : ↥(torus (range ∘ σ.third) ∩ torus (range ∘ D.lower)) × ↥(Iic (0 : ℤ)) →₀ ℤ)
    (τ : TriangleOrientation oα o oγ J₂ J σ.output (triangleFamilies (range ∘ σ.third)
      (range ∘ D.lower) (range ∘ D.upper) σ.marked σ.nearDiagonal σ.metric J₂ J σ.output)
      {q | ∃ k, (q, k) ∈ θ.support})
    (K : EndomorphismFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)
    (Φ : D.SymProduct ≃ₘ^∞⟮𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ), 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ)⟯
      D'.SymProduct),
    IsIntegralTopGenerator _ _ D.basepoint σ.marked oα J₂ θ ∧
    K ∈ triangleFamilies (range ∘ σ.third) (range ∘ D.lower) (range ∘ D.upper) σ.marked
      σ.nearDiagonal σ.metric J₂ J σ.output ∧
    Published5.HasRegularTriangles K (torus (range ∘ σ.third)) (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) ∧
    (∀ x, Carries σ.surfaceEquiv x (Φ x)) ∧ IsImageOrientation Φ σ.output J' oγ o' ∧
    HasCoefficients (fun (x : D.spinGenerators s) (y : D'.spinGenerators s) =>
      firstCoefficient τ D.basepoint K σ.surfaceEquiv θ 1 x.1 y.1.1) e

end StatementNotions

end
