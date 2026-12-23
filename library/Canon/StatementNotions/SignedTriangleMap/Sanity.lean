/-
Tests of the signed triangle maps for one regular choice.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.WeightedCone
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Diagram
import Canon.Lemmas.StatementNotions.SignedStepMap.Parity
import Canon.Models.StatementNotions.SignedStepMap.SphereCircle
import Canon.StatementNotions.SignedTriangleMap
import Canon.StatementNotions.SignedTriangleMap.Witnesses.FingerMaps
import Canon.StatementNotions.SignedTriangleMap.Witnesses.GenusZero
import Canon.Lemmas.FloerTheory.TriangleStepTests.FingerTriangle.Points
import Canon.Models.StatementNotions.SignedTriangleMap.LowerFinger
import Canon.Models.StatementNotions.SignedTriangleMap.NoCircles

/-!
# Tests for `StatementNotions.HasCoefficients` and the signed triangle maps

* A map is determined by its coefficients.  The coefficients `1` at the same level give the
  identity, those one level down the multiplication by `U`, and those of a signed relation the map
  that it induces.
* Signs: where the systems of orientations change by signs at the generators, the coefficients of
  the signed maps change by their products.  The negative of a signed map is one.
* Signed maps keep the parity of the generators, so on the diagram of genus one of `S² × S¹` an
  automorphism of `ℤ²` carries no signed isomorphism to a signed map.
* Every signed map comes from a count in which each triangle of index zero has a sign in the
  coherent system; so none is left out.
* With no circles the signed maps are the identity and its negative in every flavour; zero is none.
* On the standard diagram of genus one of the three-sphere, the finger move of either family of
  circles has a signed map for all systems of orientations, an isomorphism of infinite cyclic
  groups.  For every other choice of the data the signed map is an odd multiple of it.  The same
  triangles give no map to the diagram with the circles before the move.
-/

noncomputable section

namespace StatementNotions.SignedTriangleMapSanity

open FarFloer.ContactIndependence FloerTheory.CliffordMoves FloerAnalysis HeegaardFloer Set
open FarFloer.ContactIndependence.ScalarMaps (inducesOnHomology_smul_id)
open FurtherTheory.OrientationSystems (DiskClass)
open FloerTheory.FingerTriangle (single coord_single mem_torus_iff)
open FloerAnalysis.CliffordFinger (finger finger' no_triple_point)
open FloerAnalysis.Orientation (HasSignRatio)
open FurtherProofs.OpenBook (IsHomogeneousModulo)
open StabilisationExample (base baseSphere)
open StepParity

open scoped Manifold ContDiff Polynomial Real

open FloerAnalysis.FlavourLevels in
/-- On the levels of a flavour `U` commutes with the differential. -/
private theorem commute_lowerLevel {G : Type*} [Finite G] {c : G → G → ℤ → ℤ} (f : Flavour)
    (hs : IsSummable c f.levels) (hc : ∀ x y n, n < 0 → c x y n = 0) :
    Commute (lowerLevel ℤ G f.levels) (levelDifferential c f.levels) := by
  refine LinearMap.ext fun v => ?_
  change lowerLevel ℤ G f.levels (levelMap c f.levels v) =
    levelMap c f.levels (lowerLevel ℤ G f.levels v)
  exact lowerLevel_levelMap f hs hc v

section Coefficients

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath}
  {J' : D'.StructurePath} {f : Flavour} {o : D.Orientations} {o' : D'.Orientations}
  {G : Set D.Generator} {G' : Set D'.Generator} {F : G → G' → ℤ → ℤ}

/-- A map is determined by its coefficients. -/
theorem hasCoefficients_unique
    {e e' : D.integralHomology o J f G →ₗ[ℤ[X]] D'.integralHomology o' J' f G'}
    (h : HasCoefficients F e) (h' : HasCoefficients F e') : e = e' :=
  InducesOnHomology.unique h h'

open Classical in
/-- Value: the coefficients `1` from each generator to itself at the same level give the
identity. -/
theorem hasCoefficients_id : HasCoefficients (J := J) (J' := J) (f := f) (o := o) (o' := o)
    (fun (x y : G) n => if x = y ∧ n = 0 then 1 else 0) LinearMap.id := by
  rw [hasCoefficients_iff, show levelMap (fun (x y : G) n => if x = y ∧ n = 0 then (1 : ℤ) else 0)
    f.levels = LinearMap.id by convert LevelMapSanity.levelMap_diagonal]
  exact InducesOnHomology.id

/-- Value: one sign `u` from each generator to itself gives the multiplication by `u`. -/
theorem hasCoefficients_sign (u : ℤˣ) : HasCoefficients (J := J) (J' := J) (f := f) (o := o)
    (o' := o) (signedPointCoefficient Eq fun _ _ : G => u) ((u : ℤ) • LinearMap.id) := by
  rw [hasCoefficients_iff, levelMap_sign_const]
  exact inducesOnHomology_smul_id u

open Classical in
/-- Value: on `HF⁺` the coefficient `1` one level down gives the multiplication by `U`. -/
theorem hasCoefficients_variable (o : D.Orientations) (J : D.StructurePath) (G : Set D.Generator) :
    HasCoefficients (fun x y n => if x = y ∧ n = 1 then 1 else 0)
      ((Polynomial.X : ℤ[X]) • (LinearMap.id :
        D.integralHomology o J .plus G →ₗ[ℤ[X]] D.integralHomology o J .plus G)) := by
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have hc : ∀ x y n, n < 0 → integralCoefficients o J G x y n = 0 := fun _ _ _ h => if_pos h
  rw [hasCoefficients_iff, show levelMap (fun (x y : G) n => if x = y ∧ n = 1 then (1 : ℤ) else 0)
    Flavour.plus.levels = lowerLevel ℤ G Flavour.plus.levels by
      convert LevelMapSanity.levelMap_shift]
  exact inducesOnHomology_lowerLevel
    (commute_lowerLevel .plus (FlavourLevels.isSummable_hat_plus hc).2 hc)

/-- Link: the map that a signed relation between the generators induces has the coefficients of the
relation. -/
theorem isInducedBySignedRelation_iff {r : D.SymProduct → D'.SymProduct → Prop}
    {ε : D.Generator → D'.Generator → ℤˣ}
    {e : D.integralHomology o J f G →ₗ[ℤ[X]] D'.integralHomology o' J' f G'} :
    IsInducedBySignedRelation r ε o o' f J J' G G' e ↔
      HasCoefficients (signedPointCoefficient (fun x y => r x.1.1 y.1.1) fun x y => ε x.1 y.1) e :=
  Iff.rfl

end Coefficients

section Signs

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath} {J' : D'.StructurePath}
  {o : D.Orientations} {o' : D'.Orientations}

/-- The systems of orientations `o` and `o₁` differ by the signs `ε` at the generators, and `e`
multiplies the generators by these signs. -/
def IsResigning (ε : D.Generator → ℤˣ) {o o₁ : D.Orientations}
    (e : D.integralHomology o J f (D.spinGenerators s) ≃ₗ[ℤ[X]]
      D.integralHomology o₁ J f (D.spinGenerators s)) : Prop :=
  (∀ ⦃x y⦄ (φ : DiskClass D x y), HasSignRatio o o₁ φ (ε x * ε y)) ∧
    HasCoefficients (signedPointCoefficient Eq fun x _ => ε x.1) e.toLinearMap

/-- **Signs at the generators.**  For all signs `ε` and `ε'` at the generators of the two diagrams
some systems of orientations `o₁` and `o₁'` differ by them from `o` and `o'`.  The signed maps for
`o₁` and `o₁'` are those for `o` and `o'` with the sign `ε x * ε' y` from `x` to `y`. -/
theorem exists_forall_isSignedUpperMap_iff (o : D.Orientations) (o' : D'.Orientations)
    (ε : D.Generator → ℤˣ) (ε' : D'.Generator → ℤˣ) :
    ∃ (o₁ : D.Orientations) (o₁' : D'.Orientations)
      (e₀ : D.integralHomology o J f (D.spinGenerators s) ≃ₗ[ℤ[X]]
        D.integralHomology o₁ J f (D.spinGenerators s))
      (e₁ : D'.integralHomology o' J' f (D'.spinGenerators s) ≃ₗ[ℤ[X]]
        D'.integralHomology o₁' J' f (D'.spinGenerators s)),
      IsResigning ε e₀ ∧ IsResigning ε' e₁ ∧ ∀ (σ : UpperTriangleStep f s D J D' J') e,
        IsSignedUpperMap σ o₁ o₁' (e₁.toLinearMap ∘ₗ e ∘ₗ e₀.symm.toLinearMap) ↔
          IsSignedUpperMap σ o o' e := by
  obtain ⟨o₁, h⟩ := exists_hasSignRatio o ε
  obtain ⟨o₁', h'⟩ := exists_hasSignRatio o' ε'
  obtain ⟨e₀, h₀, h₀'⟩ := exists_equiv_of_hasSignRatio h J f (D.spinGenerators s)
  obtain ⟨e₁, h₁, h₁'⟩ := exists_equiv_of_hasSignRatio h' J' f (D'.spinGenerators s)
  refine ⟨o₁, o₁', e₀, e₁, ⟨h, h₀⟩, ⟨h', h₁⟩, fun σ e => ⟨fun he => ?_,
    fun he => he.signs h h' h₀' h₁⟩⟩
  convert he.signs (fun _ _ φ => hasSignRatio_symm (h φ)) (fun _ _ φ => hasSignRatio_symm (h' φ))
    h₀ h₁'
  ext a
  simp

/-- **Signs at the generators**, for the lower circles. -/
theorem exists_forall_isSignedLowerMap_iff (o : D.Orientations) (o' : D'.Orientations)
    (ε : D.Generator → ℤˣ) (ε' : D'.Generator → ℤˣ) :
    ∃ (o₁ : D.Orientations) (o₁' : D'.Orientations)
      (e₀ : D.integralHomology o J f (D.spinGenerators s) ≃ₗ[ℤ[X]]
        D.integralHomology o₁ J f (D.spinGenerators s))
      (e₁ : D'.integralHomology o' J' f (D'.spinGenerators s) ≃ₗ[ℤ[X]]
        D'.integralHomology o₁' J' f (D'.spinGenerators s)),
      IsResigning ε e₀ ∧ IsResigning ε' e₁ ∧ ∀ (σ : LowerTriangleStep f s D J D' J') e,
        IsSignedLowerMap σ o₁ o₁' (e₁.toLinearMap ∘ₗ e ∘ₗ e₀.symm.toLinearMap) ↔
          IsSignedLowerMap σ o o' e := by
  obtain ⟨o₁, h⟩ := exists_hasSignRatio o ε
  obtain ⟨o₁', h'⟩ := exists_hasSignRatio o' ε'
  obtain ⟨e₀, h₀, h₀'⟩ := exists_equiv_of_hasSignRatio h J f (D.spinGenerators s)
  obtain ⟨e₁, h₁, h₁'⟩ := exists_equiv_of_hasSignRatio h' J' f (D'.spinGenerators s)
  refine ⟨o₁, o₁', e₀, e₁, ⟨h, h₀⟩, ⟨h', h₁⟩, fun σ e => ⟨fun he => ?_,
    fun he => he.signs h h' h₀' h₁⟩⟩
  convert he.signs (fun _ _ φ => hasSignRatio_symm (h φ)) (fun _ _ φ => hasSignRatio_symm (h' φ))
    h₀ h₁'
  ext a
  simp

/-- The negative of a signed map for the upper circles is one. -/
theorem isSignedUpperMap_neg {σ : UpperTriangleStep f s D J D' J'}
    {e : D.integralHomology o J f (D.spinGenerators s) →ₗ[ℤ[X]]
      D'.integralHomology o' J' f (D'.spinGenerators s)} (he : IsSignedUpperMap σ o o' e) :
    IsSignedUpperMap σ o o' (-e) := by
  have h := he.signs (ε := 1) (ε' := -1) (o₁ := o) (o₁' := o')
    (fun _ _ _ _ _ _ _ _ _ => (one_mul _).symm) (fun _ _ _ _ _ _ _ _ _ => (one_mul _).symm)
    (hasCoefficients_sign 1) (hasCoefficients_sign (-1))
  simpa using h

/-- The negative of a signed map for the lower circles is one. -/
theorem isSignedLowerMap_neg {σ : LowerTriangleStep f s D J D' J'}
    {e : D.integralHomology o J f (D.spinGenerators s) →ₗ[ℤ[X]]
      D'.integralHomology o' J' f (D'.spinGenerators s)} (he : IsSignedLowerMap σ o o' e) :
    IsSignedLowerMap σ o o' (-e) := by
  have h := he.signs (ε := 1) (ε' := -1) (o₁ := o) (o₁' := o')
    (fun _ _ _ _ _ _ _ _ _ => (one_mul _).symm) (fun _ _ _ _ _ _ _ _ _ => (one_mul _).symm)
    (hasCoefficients_sign 1) (hasCoefficients_sign (-1))
  simpa using h

end Signs

section Parity

variable {X : BasedThreeManifold} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {n n' : FloerVertex X .hat s} {o : n.diagram.Orientations} {o' : n'.diagram.Orientations}

/-- Signed maps for the upper circles keep the parity: for the signs of the intersections of the two
tori at the generators they carry even and odd classes to such classes. -/
theorem isHomogeneousModulo_of_isSignedUpperMap
    {σ : UpperTriangleStep .hat s n.diagram n.path n'.diagram n'.path}
    {e : integralGroup n o →ₗ[ℤ[X]] integralGroup n' o'} (he : IsSignedUpperMap σ o o' e)
    {a : integralGroup n o}
    (ha : IsHomogeneousModulo (fun x : n.diagram.spinGenerators s => parity x.1) 2 a) :
    IsHomogeneousModulo (fun x : n'.diagram.spinGenerators s => parity x.1) 2 (e a) :=
  (keepsParts_of_isSignedUpperMap he).isHomogeneousModulo ha

/-- Signed maps for the lower circles keep the parity. -/
theorem isHomogeneousModulo_of_isSignedLowerMap
    {σ : LowerTriangleStep .hat s n.diagram n.path n'.diagram n'.path}
    {e : integralGroup n o →ₗ[ℤ[X]] integralGroup n' o'} (he : IsSignedLowerMap σ o o' e)
    {a : integralGroup n o}
    (ha : IsHomogeneousModulo (fun x : n.diagram.spinGenerators s => parity x.1) 2 a) :
    IsHomogeneousModulo (fun x : n'.diagram.spinGenerators s => parity x.1) 2 (e a) :=
  (keepsParts_of_isSignedLowerMap he).isHomogeneousModulo ha

/-- Non-example in rank two: on the diagram of genus one of `S² × S¹` an automorphism `F` of the
group `ℤ²` mixes the parities.  So for every step from there and every signed isomorphism `e` the
map `e ∘ F` is no signed map. -/
theorem exists_forall_not_isSignedUpperMap_comp :
    ∃ (X : BasedThreeManifold) (s : X.SpinClass) (n : FloerVertex X .hat s)
      (o : n.diagram.Orientations) (F : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n o),
      ∀ (n' : FloerVertex X .hat s) (o' : n'.diagram.Orientations)
        (σ : UpperTriangleStep .hat s n.diagram n.path n'.diagram n'.path)
        (e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'),
        IsSignedUpperMap σ o o' e.toLinearMap →
          ¬ IsSignedUpperMap σ o o' (F.trans e).toLinearMap := by
  obtain ⟨s, o, h, F, h₁, h₂⟩ := SphereCircle.exists_equiv_not_isHomogeneousModulo
  refine ⟨_, s, SphereCircle.vertex s, o, F, fun n' o' σ e he hF => h₂ ?_⟩
  rw [← e.symm_apply_apply (F h)]
  exact (keepsParts_of_isSignedUpperMap he).symm.isHomogeneousModulo
    (isHomogeneousModulo_of_isSignedUpperMap hF h₁)

end Parity

section Triangles

/-- Each triangle of index zero of the family `K` has a sign, `1` or `-1`, in the system `τ`. -/
def HasAllSigns {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
    {d : ℕ} {a b c : Fin d → Set S}
    {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    {oab : CoherentOrientation 𝒥ab (torus a) (torus b)}
    {obc : CoherentOrientation 𝒥bc (torus b) (torus c)}
    {oac : CoherentOrientation 𝒥ac (torus a) (torus c)}
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    {G : Set ↥(torus a ∩ torus b)} (τ : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) : Prop :=
  ∀ (x : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c)) (v : ↥(torus a ∩ torus c))
    (ψ : TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S d) y v),
    IsTriangleIndex a b c ψ 0 → ∀ u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ,
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ τ.HasTriangleSign K ψ u ε

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath} {J' : D'.StructurePath}
  {o : D.Orientations} {o' : D'.Orientations}

/-- The map `e` comes from a signed count of triangles with a third family in place of the upper
circles, in which each triangle of index zero has a sign. -/
def IsFullUpperCount (σ : UpperTriangleStep f s D J D' J')
    (e : D.integralHomology o J f (D.spinGenerators s) →ₗ[ℤ[X]]
      D'.integralHomology o' J' f (D'.spinGenerators s)) : Prop :=
  ∃ (J₂ : D.StructurePath)
    (oβ : CoherentOrientation (nearlySymmetricFor σ.nearDiagonal σ.metric)
      (torus (range ∘ D.upper)) (torus (range ∘ σ.third)))
    (oγ : CoherentOrientation (nearlySymmetricFor σ.nearDiagonal σ.metric)
      (torus (range ∘ D.lower)) (torus (range ∘ σ.third)))
    (θ : ↥(torus (range ∘ D.upper) ∩ torus (range ∘ σ.third)) × ↥(Iic (0 : ℤ)) →₀ ℤ)
    (τ : TriangleOrientation o oβ oγ J J₂ σ.output (triangleFamilies (range ∘ D.lower)
      (range ∘ D.upper) (range ∘ σ.third) σ.marked σ.nearDiagonal σ.metric J J₂ σ.output) ∅)
    (K : EndomorphismFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct),
    HasAllSigns τ K ∧ HasCoefficients (fun (x : D.spinGenerators s) (y : D'.spinGenerators s) =>
      middleCoefficient τ D.basepoint K σ.surfaceEquiv θ 1 x.1 y.1.1) e

/-- The map `e` comes from such a count with a third family in place of the lower circles. -/
def IsFullLowerCount (σ : LowerTriangleStep f s D J D' J')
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
    (K : EndomorphismFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct),
    HasAllSigns τ K ∧ HasCoefficients (fun (x : D.spinGenerators s) (y : D'.spinGenerators s) =>
      firstCoefficient τ D.basepoint K σ.surfaceEquiv θ 1 x.1 y.1.1) e

/-- **No triangle is left out** of the count that gives a signed map for the upper circles. -/
theorem isFullUpperCount_of_isSignedUpperMap {σ : UpperTriangleStep f s D J D' J'}
    {e : D.integralHomology o J f (D.spinGenerators s) →ₗ[ℤ[X]]
      D'.integralHomology o' J' f (D'.spinGenerators s)} (he : IsSignedUpperMap σ o o' e) :
    IsFullUpperCount σ e := by
  obtain ⟨J₂, oβ, oγ, θ, τ, K, _, hθ, hK, hreg, -, -, he⟩ := he
  refine ⟨J₂, oβ, oγ, θ, τ, K, fun x y v ψ hψ u hu => ?_, he⟩
  rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with hd | hd
  · exact GenusZeroMaps.exists_hasTriangleSign_of_eq_zero hd τ hK hu
  · obtain ⟨ε, hε, h, -⟩ := exists_hasTriangleSign_of_isTransverse σ.toTripleData hd (i := 0)
      (j := 1) (l := 2) (by decide) (by decide) (by decide) σ.isNearlySymmetric.1 hθ.1.1.1
      σ.isNearlySymmetric.2 τ hK hreg hψ hu
    exact ⟨ε, hε, h⟩

/-- **No triangle is left out** of the count that gives a signed map for the lower circles. -/
theorem isFullLowerCount_of_isSignedLowerMap {σ : LowerTriangleStep f s D J D' J'}
    {e : D.integralHomology o J f (D.spinGenerators s) →ₗ[ℤ[X]]
      D'.integralHomology o' J' f (D'.spinGenerators s)} (he : IsSignedLowerMap σ o o' e) :
    IsFullLowerCount σ e := by
  obtain ⟨J₂, oα, oγ, θ, τ, K, _, hθ, hK, hreg, -, -, he⟩ := he
  refine ⟨J₂, oα, oγ, θ, τ, K, fun x y v ψ hψ u hu => ?_, he⟩
  rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with hd | hd
  · exact GenusZeroMaps.exists_hasTriangleSign_of_eq_zero hd τ hK hu
  · obtain ⟨ε, hε, h, -⟩ := exists_hasTriangleSign_of_isTransverse σ.toTripleData hd (i := 2)
      (j := 0) (l := 1) (by decide) (by decide) (by decide) hθ.1.1.1 σ.isNearlySymmetric.1
      σ.isNearlySymmetric.2 τ hK hreg hψ hu
    exact ⟨ε, hε, h⟩

end Triangles

section GenusZero

/-- Value: on the diagram of genus zero of the three-sphere, with no circles in the third family,
the signed maps for the upper circles are the identity and its negative, and zero is none, in every
flavour. -/
theorem exists_isSignedUpperMap_iff (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) (J : base.StructurePath) :
    ∃ (σ : UpperTriangleStep (X := baseSphere) f s base J base J) (o : base.Orientations),
      (∀ e, IsSignedUpperMap σ o o e ↔ e = LinearMap.id ∨ e = -LinearMap.id) ∧
        ¬ IsSignedUpperMap σ o o 0 :=
  GenusZeroMaps.exists_isSignedUpperMap_iff f s J

/-- Value: the same for the lower circles. -/
theorem exists_isSignedLowerMap_iff (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) (J : base.StructurePath) :
    ∃ (σ : LowerTriangleStep (X := baseSphere) f s base J base J) (o : base.Orientations),
      (∀ e, IsSignedLowerMap σ o o e ↔ e = LinearMap.id ∨ e = -LinearMap.id) ∧
        ¬ IsSignedLowerMap σ o o 0 :=
  GenusZeroMaps.exists_isSignedLowerMap_iff f s J

end GenusZero

section Finger

/-- The maps with the property `P` are odd multiples of an isomorphism among them, whose multiples
by integers differ. -/
def AreOddMultiples {A B : ModuleCat ℤ[X]} (P : (A →ₗ[ℤ[X]] B) → Prop) : Prop :=
  ∃ e, P e ∧ Function.Bijective e ∧ (∀ k : ℤ, k • e = 0 → k = 0) ∧
    ∀ e', P e' → ∃ k : ℤ, Odd k ∧ e' = k • e

/-- The finger move of the longitude of the three-sphere has an isomorphism of infinite cyclic
groups as signed map, for all systems of orientations.  The signed maps for all other choices of the
path, the family over the triangle and the top generator are odd multiples of it; so zero is
none. -/
theorem exists_isSignedUpperMap (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) :
    ∃ σ : UpperTriangleStep (X := baseSphere) .hat s upperBase
        (complexStructurePath upperBase.SymProduct) upperImage
        (complexStructurePath upperImage.SymProduct),
      σ.third = finger ∧ ∀ o o', AreOddMultiples (IsSignedUpperMap σ o o') :=
  exists_forall_isSignedUpperMap s

/-- The finger move of the meridian of the three-sphere likewise. -/
theorem exists_isSignedLowerMap (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) :
    ∃ σ : LowerTriangleStep (X := baseSphere) .hat s lowerBase
        (complexStructurePath lowerBase.SymProduct) lowerImage
        (complexStructurePath lowerImage.SymProduct),
      σ.third = finger' ∧ ∀ o o', AreOddMultiples (IsSignedLowerMap σ o o') :=
  exists_forall_isSignedLowerMap s

/-- The target has the circles of the third family: the triangles of the finger move of the
longitude give no map to the diagram that still has the longitude, whatever its generators and
systems of orientations. -/
theorem exists_forall_not_isSignedUpperMap_ofTriple
    (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) :
    ∃ σ : UpperTriangleStep (X := baseSphere) .hat s upperBase
        (complexStructurePath upperBase.SymProduct) upperImage
        (complexStructurePath upperImage.SymProduct),
      (∃ o o' e, IsSignedUpperMap σ o o' e) ∧
        ∀ (o o' : upperBase.Orientations) (G : Set upperBase.Generator)
          (e : upperBase.integralHomology o (complexStructurePath upperBase.SymProduct) .hat
              (upperBase.spinGenerators s) →ₗ[ℤ[X]]
            upperBase.integralHomology o' (complexStructurePath upperBase.SymProduct) .hat G),
          ¬ IsSignedUpperMap.ofTriple σ.toTripleData σ.output (Homeomorph.refl _) o o' e := by
  obtain ⟨σ, hσ, h⟩ := exists_forall_isSignedUpperMap s
  obtain ⟨o⟩ := upperBase.nonempty_orientations
  obtain ⟨o'⟩ := upperImage.nonempty_orientations
  obtain ⟨e, he, -⟩ := h o o'
  refine ⟨σ, ⟨o, o', e, he⟩, ?_⟩
  rintro - _ - - ⟨-, -, _, -, -, -, Φ, -, -, -, hΦ, hI, -⟩
  have h' := hI.image_upper
  rw [hσ, image_congr fun x _ => (carries_id_iff x _).1 (hΦ x), image_id'] at h'
  -- the point of the meridian on the longitude does not lie on the finger
  have hp : single (AngleTorus.mk (Circle.exp π) (Circle.exp π)) ∈ torus (range ∘ finger) :=
    h' ▸ (mem_torus_iff _ _).2 ⟨Circle.exp π, (coord_single _).symm⟩
  rw [mem_torus_iff, coord_single] at hp
  exact (no_triple_point 0 0 0).le ⟨⟨⟨Circle.exp π, rfl⟩, ⟨Circle.exp π, rfl⟩⟩, hp⟩

end Finger

end StatementNotions.SignedTriangleMapSanity

end
