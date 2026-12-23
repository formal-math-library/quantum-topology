/-
Tests for `Canon.Published2.OrientationSystem.Twist`.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SphereRatio.Diagram
import Canon.Published2.OrientationSystem.Sanity
import Canon.Published2.OrientationSystem.Twist

/-!
# Tests for twisting a coherent system of orientations

* For a Heegaard diagram any two systems differ by a twist, and by one only: the signs act simply
  transitively on the systems.
* The difference of a system and its twist, in the sense of Ozsváth and Szabó, is given by the signs
  of the periodic classes.
* The signs of disks are multiplied by the sign of their class.
* Twisting by signs at the intersection points is `rescale`; on the twisted bigon in the plane `ℂ²`
  it changes the system.
-/

namespace Published2.OrientationSystemTwistSanity

open FloerAnalysis FloerAnalysis.Orientation HeegaardFloer Published2.OrientationSystem
  Published2.OrientationSystemTest Set

open scoped Manifold ContDiff

section General

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [T2Space X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ : Set X} (o : CoherentOrientation 𝒥 Tα Tβ)
  {ε : ∀ ⦃x y : ↥(Tα ∩ Tβ)⦄, WhitneyClass Tα Tβ (x : X) y → ℤˣ}
  (hg : ∀ ⦃x y z : ↥(Tα ∩ Tβ)⦄ (φ : WhitneyClass Tα Tβ (x : X) y)
    (φ' : WhitneyClass Tα Tβ (y : X) z), ε (juxtapose φ φ') = ε φ * ε φ')
  (hs : ∀ (x : ↥(Tα ∩ Tβ)) (w : C(Metric.closedBall (0 : ℂ) 1, X))
    (hw : IsWhitneyDisk Tα Tβ (x : X) x w),
      (∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → w z = x) →
        ε (Quot.mk _ ⟨w, hw⟩ : WhitneyClass Tα Tβ (x : X) x) = 1)

/-- Signs at the intersection points give the change of a system that is called `rescale`. -/
theorem twist_eq_rescale (σ : ↥(Tα ∩ Tβ) → ℤˣ) :
    twist (fun x y _ => σ x * σ y)
      (fun x y z _ _ => by rw [mul_assoc, ← mul_assoc (σ y), Int.units_mul_self, one_mul])
      (fun x _ _ _ => Int.units_mul_self (σ x)) o = rescale σ o :=
  ext_sign fun x y φ J r b => by simp [twist, rescale]

/-- Twisting twice by the same signs gives the old system back. -/
theorem twist_twist : twist ε hg hs (twist ε hg hs o) = o :=
  ext_sign fun x y φ J r b => by
    simp only [twist, ← mul_assoc]
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

/-- The sign of a disk is multiplied by the sign of its class. -/
theorem hasDiskSign_twist {x y : ↥(Tα ∩ Tβ)} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {φ : WhitneyClass Tα Tβ (x : X) y} {O : Set C(Metric.closedBall (0 : ℂ) 1, X)} {δ : ℤ}
    (h : o.HasDiskSign J φ O δ) : (twist ε hg hs o).HasDiskSign J φ O (ε φ * δ) := by
  obtain ⟨hJ, hO, u, hu, r, b, hr, hm, hl, h0, h1, hb, hv, rfl⟩ := h
  exact ⟨hJ, hO, u, hu, r, b, hr, hm, hl, h0, h1, hb, hv, rfl⟩

end General

section Diagram

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {m : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram m}

/-- **Any two systems differ by a twist.** -/
theorem exists_twist (hD : 0 < D.genus) (o o' : D.Orientations) :
    ∃ (ε : ∀ ⦃x y : D.Generator⦄, WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : D.SymProduct) y → ℤˣ) (hg : _) (hs : _),
      ∀ (x y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : D.SymProduct) y), HasSignRatio (twist ε hg hs o) o' φ 1 := by
  choose ε hε using fun (x y : D.Generator) => exists_hasSignRatio_of_analyticDiagram D hD o o'
    (x := x) (y := y)
  have hu {x y : D.Generator} {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : D.SymProduct) y} {δ δ' : ℤˣ} (h : HasSignRatio o o' φ δ) (h' : HasSignRatio o o' φ δ') :
      δ = δ' := by
    obtain ⟨J, r, b, hJ, hr, hb⟩ := exists_framed_operator D hD φ
    exact (h J r hJ hr).unique (h' J r hJ hr) hJ hr hb
  refine ⟨fun x y => ε x y, fun x y z φ φ' => hu (hε x z _)
    (hasSignRatio_juxtapose_of_analyticDiagram D hD o o' (hε x y φ) (hε y z φ')),
    fun x w hw hc => hu (hε x x _) (hasSignRatio_one_of_analyticDiagram D hD o o' ⟨w, hw, rfl, hc⟩),
    fun x y φ J r hJ hr b hb => ?_⟩
  exact (hε x y φ J r hJ hr b hb).trans (one_mul _).symm

/-- **Different signs give different systems.** -/
theorem eq_of_twist_eq (hD : 0 < D.genus) (o : D.Orientations)
    {ε ε' : ∀ ⦃x y : D.Generator⦄, WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : D.SymProduct) y → ℤˣ} {hg hs hg' hs'}
    (h : twist ε hg hs o = twist ε' hg' hs' o) {x y : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y) :
    ε φ = ε' φ := by
  obtain ⟨J, r, b, hJ, hr, hb⟩ := exists_framed_operator D hD φ
  have h1 : (ε φ : ℤ) * CoherentOrientation.sign o φ J r b =
      ε' φ * CoherentOrientation.sign o φ J r b :=
    congrArg (fun q : D.Orientations => CoherentOrientation.sign q φ J r b) h
  refine Units.ext (mul_right_cancel₀ ?_ h1)
  rcases CoherentOrientation.sign_eq_one_or o φ J r b hJ hr hb with e | e <;> simp [e]

/-- **The difference of a system and its twist** is the homomorphism `δ` on `H¹(Y; ℤ)` with
`δ(H) = ε(φ)` for the periodic classes `φ` that represent `H`. -/
theorem hasOrientationDifference_twist (o : D.Orientations)
    {ε : ∀ ⦃x y : D.Generator⦄, WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : D.SymProduct) y → ℤˣ} {hg hs} {G : Set D.Generator} {δ : C(M, Circle) →* ℤˣ}
    (h : ∀ x ∈ G, ∀ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : D.SymProduct) x) (P : M → ℤ) (θ : C(M, Circle)), D.IsComparedClass x φ →
      (∀ p : D.Surface, p ∉ (⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i) →
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) p φ
          (P (D.inclusion p))) →
      HasChernPairing.IsDual D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
        (fun i => D.inclusion ∘ D.upper i) P (fun y => (θ y : ℂ)) → ε φ = δ θ) :
    AnalyticDiagram.HasOrientationDifference o (twist ε hg hs o) G δ := by
  intro x hx φ P θ hc hP hθ J _ r _ b _
  rw [← h x hx φ P θ hc hP hθ]
  rfl

end Diagram

open FloerTheory.ContactIndependence.TwistedBigon in
/-- The twisted bigon of the plane `ℂ²` has a system that changes when the class of the bigon gets
the sign `-1`. -/
theorem exists_twist_ne :
    ∃ (o : CoherentOrientation {standardPath} realPlane twistedCylinder)
      (ε : ∀ ⦃x y : ↥(realPlane ∩ twistedCylinder)⦄, WhitneyClass realPlane twistedCylinder
        (x : Fin 2 → ℂ) y → ℤˣ) (hg : _) (hs : _), twist ε hg hs o ≠ o := by
  obtain ⟨o, σ, h⟩ := exists_rescale_ne
  exact ⟨o, _, _, _, (twist_eq_rescale o σ).trans_ne h⟩

end Published2.OrientationSystemTwistSanity
