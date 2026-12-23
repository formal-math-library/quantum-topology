/-
Tests for `Canon.Published2.OrientationSystem.Triangle`.
-/
import Canon.FloerApplications.ContactIndependence.TriangleOrientation.Sanity
import Canon.Published2.OrientationSystem
import Canon.Published2.OrientationSystem.Triangle

/-!
# Tests for coherent orientations that extend to triangles

* Three families of smooth circles on a Riemann surface that cross pairwise and have no common point
  have coherent systems that extend to the triangles, for the tamed structures.
* Signs at the intersection points, which give equivalent systems, change nothing.
* For three curves of the plane, with a disk of index one between their two first corners, these
  cannot both have even degree.
* Fewer corners of even degree keep the property, and without structures there is no condition.
-/

namespace Published2.OrientationSystemTriangleSanity

open FarFloer.ContactIndependence FloerAnalysis FloerAnalysis.Orientation HeegaardFloer
  HeegaardFloer.CurveFamily Published2.OrientationSystem Set

open scoped Manifold ContDiff

/-- **Heegaard triples.**  The tori of three families of circles have coherent systems with one for
the triangles. -/
theorem exists_hasTriangleSystem {d : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {a b c : Fin d → Circle → S}
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω (SymmetricProductSpace S d)] [T2Space (SymmetricProductSpace S d)]
    (hd : 0 < d) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ))
    (hno : ∀ i j k, range (a i) ∩ range (b j) ∩ range (c k) = ∅) :
    ∃ (oab : CoherentOrientation {J | IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J}
        (torus (range ∘ a)) (torus (range ∘ b)))
      (obc : CoherentOrientation {J | IsTamedPath (torus (range ∘ b)) (torus (range ∘ c)) J}
        (torus (range ∘ b)) (torus (range ∘ c)))
      (oac : CoherentOrientation {J | IsTamedPath (torus (range ∘ a)) (torus (range ∘ c)) J}
        (torus (range ∘ a)) (torus (range ∘ c))),
      HasTriangleSystem (d := d) (X := SymmetricProductSpace S d) oab obc oac
        {K | FarFloer.Signs.IsTamedTriangleFamily (torus (range ∘ a)) (torus (range ∘ b))
          (torus (range ∘ c)) K} ∅ := by
  obtain ⟨oab, obc, oac, h⟩ := FloerTheory.TriangleSystems.exists_systems hd ha hb hc hab hbc hac has
    hbs hcs hno
  exact ⟨oab, obc, oac, fun Jab h1 Jbc _ Jac _ => (h Jab Jbc Jac h1).1⟩

section General

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ Tγ : Set X} {oab : CoherentOrientation 𝒥ab Tα Tβ} {obc : CoherentOrientation 𝒥bc Tβ Tγ}
  {oac : CoherentOrientation 𝒥ac Tα Tγ} {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)}
  {G G' : Set ↥(Tα ∩ Tβ)}

/-- All paths of structures are meant: where the first pair has none, there is no condition. -/
theorem hasTriangleSystem_of_empty (oab : CoherentOrientation ∅ Tα Tβ) :
    HasTriangleSystem oab obc oac 𝒦 G :=
  fun _ h => h.elim

/-- Fewer corners of even degree are easier to satisfy. -/
theorem mono (h : HasTriangleSystem oab obc oac 𝒦 G) (hG : G' ⊆ G) :
    HasTriangleSystem oab obc oac 𝒦 G' :=
  fun Jab h1 Jbc h2 Jac h3 => (h Jab h1 Jbc h2 Jac h3).map fun o =>
    { o with glue_corner := fun _ _ _ _ ψ φ K r r' b b' R hx =>
        o.glue_corner ψ φ K r r' b b' R (hG hx) }

/-- **Equivalent systems.**  Signs at the intersection points of the three pairs change the systems
for the disks to equivalent ones, and these extend to the triangles too. -/
theorem hasTriangleSystem_rescale [T2Space X] (σ : ↥(Tα ∩ Tβ) → ℤˣ) (τ : ↥(Tβ ∩ Tγ) → ℤˣ)
    (υ : ↥(Tα ∩ Tγ) → ℤˣ) (h : HasTriangleSystem oab obc oac 𝒦 G) :
    HasTriangleSystem (rescale σ oab) (rescale τ obc) (rescale υ oac) 𝒦 G := by
  have sq : ∀ e : ℤˣ, e * e = 1 := Int.units_mul_self
  refine fun Jab h1 Jbc h2 Jac h3 => (h Jab h1 Jbc h2 Jac h3).map fun o =>
    FarFloer.Signs.twistTriangle o (fun x y v _ => σ x * τ y * υ v)
      (χab := fun x' x _ => σ x' * σ x) (χbc := fun y' y _ => τ y' * τ y)
      (χac := fun v v' _ => υ v * υ v') (fun _ _ _ _ _ _ _ _ _ => rfl)
      (fun _ _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ => rfl)
      (fun x' x y v _ _ => ?_) (fun x y' y v _ _ => ?_) fun x y v v' _ _ => ?_
  · rw [show σ x' * σ x * (σ x * τ y * υ v) = σ x' * (σ x * σ x) * τ y * υ v by ac_rfl, sq, mul_one]
  · rw [show τ y' * τ y * (σ x * τ y * υ v) = σ x * τ y' * (τ y * τ y) * υ v by ac_rfl, sq, mul_one]
  · rw [show σ x * τ y * υ v * (υ v * υ v') = σ x * τ y * (υ v * υ v) * υ v' by ac_rfl, sq, mul_one]

end General

open TrianglePlane in
/-- The graphs of `0` and `√3 x (1 - x)` in the plane bound a disk of index one between their two
points.  With the graph of `-√3 x (1 - x)` as the third curve, not both points can be even. -/
theorem not_hasTriangleSystem
    (oab : CoherentOrientation {J | IsTamedPath (graphSet fun _ => 0) (graphSet arch) J}
      (graphSet fun _ => 0) (graphSet arch))
    (obc : CoherentOrientation {J | IsTamedPath (graphSet arch) (graphSet fun x => -arch x) J}
      (graphSet arch) (graphSet fun x => -arch x))
    (oac : CoherentOrientation
      {J | IsTamedPath (graphSet fun _ => 0) (graphSet fun x => -arch x) J}
      (graphSet fun _ => 0) (graphSet fun x => -arch x)) :
    ¬ HasTriangleSystem (d := 1) oab obc oac
      {K | FarFloer.Signs.IsTamedTriangleFamily (graphSet fun _ => 0) (graphSet arch)
        (graphSet fun x => -arch x) K} univ := fun h => by
  obtain ⟨o⟩ := h _ (isTamedPath_graph isSlope_zero isSlope_arch)
    _ (isTamedPath_graph isSlope_arch isSlope_neg_arch)
    _ (isTamedPath_graph isSlope_zero isSlope_neg_arch)
  exact TriangleOrientationTest.isEmpty_curveSystem.false ⟨oab, obc, oac, o⟩

end Published2.OrientationSystemTriangleSanity
