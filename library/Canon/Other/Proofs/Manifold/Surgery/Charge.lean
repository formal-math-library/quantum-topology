import Canon.Other.Proofs.FiniteType.SingularKnot
import Canon.Other.Proofs.Manifold.Surgery.Gluing
import Canon.Other.Proofs.Manifold.Torsion.SmoothEulerStructure
import Mathlib.Data.Real.Sign

/-!
# Charges of smooth Euler structures on surgery presentations

Every smooth Euler structure of a manifold obtained by surgery on an oriented link has a
representative that runs backwards along the new solid tori. On the exterior of the link its
Chern class, the zero locus of a transverse field that is radial at the link, is a combination of
the meridians; the coefficients are a charge of the structure.

## Main definitions

* `tubeSign`: whether a tube respects the orientation of space.
* `Link.IsChargeField`: adapted fields with the zero locus of a transverse field.
* `Link.HasCharge`: a charge of a smooth Euler structure.
-/

noncomputable section

open scoped Manifold ContDiff Topology

namespace Canon

/-- `1` when the parametrised tube respects the orientation of space along its core and `-1` when
it reverses it; in the first case its circles `t ↦ τ (u, r exp (2πit))` are positive meridians. -/
def tubeSign (τ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sign (tripleProduct (fderiv ℝ τ (0, 0) (1, 0)) (fderiv ℝ τ (0, 0) (0, 1))
    (fderiv ℝ τ (0, 0) (0, Complex.I)))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

namespace Link

/-- The nonsingular field `u` on the result of surgery runs along each new solid torus against its
positive meridian of the link, and `w` is a field transverse to it, radial on the new solid tori,
whose zeros off the new cores form the oriented link `C` in the exterior: at each point of `C`
the derivative of `w`, read in space modulo `u`, carries the positive normal planes of `C` to the
positively oriented planes transverse to `u`. -/
def IsChargeField (L : Link)
    (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (ψ : SphereThree → M)
    (σ : Fin L.numComponents → ℝ × ℂ → M) (u : NonsingularVectorField 3 M)
    (w : ∀ x : M, TangentSpace (𝓡 3) x) (C : Link) : Prop :=
  (Continuous fun x => (⟨x, w x⟩ : TangentBundle (𝓡 3) M)) ∧
  (∀ i (p : ℝ × ℂ), ‖p.2‖ < 1 → (u (σ i p) : EuclideanSpace ℝ (Fin 3)) =
    -tubeSign (τ i) • differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (1, 0)) ∧
  (∀ i (p : ℝ × ℂ), ‖p.2‖ < 1 → (w (σ i p) : EuclideanSpace ℝ (Fin 3)) =
    differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (0, p.2)) ∧
  (∀ j t, C.curve j t ∉ L.image) ∧
  (∀ j t, w (ψ (toSphereThree (C.curve j t))) = 0) ∧
  (∀ q : M, (∀ i t, q ≠ σ i (t, 0)) →
    (∀ j t, q ≠ ψ (toSphereThree (C.curve j t))) →
      LinearIndependent ℝ ![(u q : EuclideanSpace ℝ (Fin 3)), (w q : EuclideanSpace ℝ (Fin 3))]) ∧
  (∀ j t, ∃ (v : EuclideanSpace ℝ (Fin 3))
      (W : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
    differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (C.curve j t) v =
      (u (ψ (toSphereThree (C.curve j t))) : EuclideanSpace ℝ (Fin 3)) ∧
    (∀ᶠ y in 𝓝 (C.curve j t), differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) y (W y) =
      (w (ψ (toSphereThree y)) : EuclideanSpace ℝ (Fin 3))) ∧
    DifferentiableAt ℝ W (C.curve j t) ∧
    ∀ a b, 0 < tripleProduct (deriv (C.curve j) t) a b →
      0 < tripleProduct v (fderiv ℝ W (C.curve j t) a) (fderiv ℝ W (C.curve j t) b))

/-- The coefficient at the meridian of the `i`-th component of the class of the oriented link `C`
in the exterior of the link: its linking number with that component. -/
def locusCharge (L C : Link) (h : ∀ i j, AreDisjointLoops (C.curve j) (L.curve i))
    (i : Fin L.numComponents) : ℤ :=
  ∑ j, Canon.linkingNumber (h i j)

/-- The integers `k i` are a charge of the Euler structure of `u` on the surgery presentation: the
structure is that of the gluing of the Euler structure on the exterior with Chern class
`∏ tᵢ ^ k i` and the distinguished structures on the new solid tori, directed by positive
meridians of the link.


-/
def HasCharge [ConnectedSpace M] (L : Link) (o : ManifoldOrientation (𝓡 3) M)
    (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (ψ : SphereThree → M)
    (σ : Fin L.numComponents → ℝ × ℂ → M) (u : NonsingularVectorField 3 M)
    (k : Fin L.numComponents → ℤ) : Prop :=
  L.IsSurgeryGluing o τ ψ σ ∧
    ∃ (v : NonsingularVectorField 3 M) (w : ∀ x : M, TangentSpace (𝓡 3) x) (C : Link)
      (h : ∀ i j, AreDisjointLoops (C.curve j) (L.curve i)),
      u.IsHomologous v ∧ L.IsChargeField τ ψ σ v w C ∧
        ∀ i, k i = locusCharge L C h i

end Link

end Canon

end
