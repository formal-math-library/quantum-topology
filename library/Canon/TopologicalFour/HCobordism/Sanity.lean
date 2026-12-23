import Canon.Bordism.Witnesses.ThreeTorus
import Canon.Lemmas.Bordism.BoundaryConvention
import Canon.Lemmas.Bordism.OrientedBoundaryCollar
import Canon.Lemmas.Manifold.HomeomorphLocalCycle
import Canon.Lemmas.Manifold.RealFundamentalClass
import Canon.Lemmas.TopologicalFour.HCobordism.SmallForms
import Canon.Manifold.HomologyIntersectionForm.Sanity
import Canon.TopologicalFour.HCobordism
import Canon.TopologicalFour.HCobordism.Witnesses.Examples
import Canon.TopologicalFour.HCobordism.Witnesses.ProjectivePlane
import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv

/-!
# Tests for isometric intersection forms and orientations of boundaries

* **Isometry**: for given forms it is the existence of an isometry, which is Mathlib's isometric
  equivalence; the relation is symmetric and transitive, is reflexive where there is a form, and
  with both orientations reversed it is the same.
* **Examples**: the torus, the closed ball of dimension four, the point and the projective plane,
  whose form is not zero, are isometric to themselves; the plane and the point are not isometric
  to themselves with the opposite orientation, the annulus not to the torus, the ball not to the
  real line; an empty manifold is isometric neither to the point nor, in the wrong dimension, to
  an empty one.
* **Boundary orientations**: the identity preserves them where there is a fundamental cycle;
  inverses and composites of homeomorphisms that preserve them do so too, and the choices of
  cycles do not matter.
* **Conventions**: an orientation-preserving homeomorphism of oriented boundaries, outward normal
  first, and a map of bordisms that preserves the orientation of each end preserve them.
* **Non-examples**: the exchange of the ends of the interval; the identity to the opposite
  orientation, for the interval and for every bordism with a nonempty outgoing end of positive
  dimension, as the cylinder over the three-torus.
-/

noncomputable section

namespace TopologicalFour.HCobordism

open scoped Manifold
open Module CategoryTheory Simplicial Opposite AlgebraicTopology

universe u v w

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {M' : Type v} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {M'' : Type w} [TopologicalSpace M''] [ChartedSpace H'' M''] [IsManifold I'' 1 M'']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}
  {o'' : Manifold.Orientation I'' M''} {k : ℕ}

/-- A manifold with an intersection form has a form isometric to itself. -/
theorem isometric_refl
    {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))}
    (h : Manifold.IsHomologyIntersectionForm o Q) : IsometricIntersectionForms o o k :=
  ⟨Q, Q, LinearEquiv.refl ℤ _, h, h, fun _ _ => rfl⟩

/-- Isometry of intersection forms is symmetric. -/
theorem isometric_symm (h : IsometricIntersectionForms o o' k) :
    IsometricIntersectionForms o' o k := by
  obtain ⟨Q, Q', e, hQ, hQ', he⟩ := h
  exact ⟨Q', Q, e.symm, hQ', hQ, fun x y => by
    rw [← he, e.apply_symm_apply, e.apply_symm_apply]⟩

/-- Isometry of intersection forms is transitive. -/
theorem isometric_trans (h : IsometricIntersectionForms o o' k)
    (h' : IsometricIntersectionForms o' o'' k) : IsometricIntersectionForms o o'' k := by
  obtain ⟨Q, Q₁, e, hQ, hQ₁, he⟩ := h
  obtain ⟨Q₂, Q', e', hQ₂, hQ', he'⟩ := h'
  cases Manifold.HomologyIntersectionFormTest.unique hQ₁ hQ₂
  exact ⟨Q, Q', e.trans e', hQ, hQ', fun x y => (he' _ _).trans (he x y)⟩

/-- For given intersection forms, it is the existence of an isomorphism carrying one to the
other. -/
theorem isometric_iff
    {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))}
    {Q' : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{v} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{v} ℤ))).obj (TopCat.of M'))}
    (h : Manifold.IsHomologyIntersectionForm o Q)
    (h' : Manifold.IsHomologyIntersectionForm o' Q') :
    IsometricIntersectionForms o o' k ↔ ∃ e : _ ≃ₗ[ℤ] _, ∀ x y, Q' (e x) (e y) = Q x y := by
  refine ⟨?_, fun ⟨e, he⟩ => ⟨Q, Q', e, h, h', he⟩⟩
  rintro ⟨R, R', e, hR, hR', he⟩
  rw [Manifold.HomologyIntersectionFormTest.unique h hR,
    Manifold.HomologyIntersectionFormTest.unique h' hR']
  exact ⟨e, he⟩

/-- For given forms, it is Mathlib's isometric equivalence of bilinear forms. -/
theorem isometric_iff_isometryEquiv
    {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))}
    {Q' : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{v} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{v} ℤ))).obj (TopCat.of M'))}
    (h : Manifold.IsHomologyIntersectionForm o Q)
    (h' : Manifold.IsHomologyIntersectionForm o' Q') :
    IsometricIntersectionForms o o' k ↔ Nonempty (Q.IsometryEquiv Q') := by
  rw [isometric_iff h h']
  exact ⟨fun ⟨e, he⟩ => ⟨⟨e, he⟩⟩, fun ⟨e⟩ => ⟨e.toLinearEquiv, e.map_app'⟩⟩

/-- Reversing both orientations does not matter. -/
theorem isometric_neg (h : IsometricIntersectionForms o o' k) :
    IsometricIntersectionForms (-o) (-o') k := by
  obtain ⟨Q, Q', e, hQ, hQ', he⟩ := h
  exact ⟨-Q, -Q', e, Manifold.HomologyIntersectionFormTest.neg_orientation hQ,
    Manifold.HomologyIntersectionFormTest.neg_orientation hQ', fun x y => by
      simp only [LinearMap.neg_apply, he]⟩

end General

section Examples

attribute [local instance] isEmpty_bot

/-- The torus is isometric to itself. -/
theorem torus_isometric :
    IsometricIntersectionForms (Manifold.FlatTorus.orientation 2)
      (Manifold.FlatTorus.orientation 2) 1 :=
  isometric_refl Manifold.HomologyIntersectionFormTest.torus

/-- The closed ball of dimension four is isometric to itself. -/
theorem ball_isometric :
    IsometricIntersectionForms (Manifold.ClosedBall.orientation 4)
      (Manifold.ClosedBall.orientation 4) 2 :=
  isometric_refl ((Manifold.HomologyIntersectionFormTest.ball_four 0).2 rfl)

/-- The annulus, whose form vanishes, is not isometric to the torus. -/
theorem not_annulus_torus :
    ¬ IsometricIntersectionForms Manifold.Annulus.cyl.orientation
      (Manifold.FlatTorus.orientation 2) 1 := by
  rintro ⟨Q, Q', e, hQ, hQ', he⟩
  have h0 := (Manifold.HomologyIntersectionFormTest.annulus.2 Q).1 hQ
  have h1 := (Manifold.HomologyIntersectionFormTest.torus_values hQ').1
  obtain ⟨x, hx⟩ := e.surjective Manifold.FlatTorus.circleOne
  obtain ⟨y, hy⟩ := e.surjective Manifold.FlatTorus.circleTwo
  rw [← hx, ← hy, he, h0] at h1
  simp at h1

/-- The closed ball of dimension four is not isometric to the real line, which has no form. -/
theorem not_ball_real (o : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ) :
    ¬ IsometricIntersectionForms (Manifold.ClosedBall.orientation 4) o 2 :=
  fun ⟨_, Q', _, _, hQ', _⟩ => Manifold.HomologyIntersectionFormTest.not_real 2 o Q' hQ'

/-- The empty manifold of dimension zero is not isometric to the empty one of dimension one, which
has no form. -/
theorem not_empty_empty_line :
    ¬ IsometricIntersectionForms
      (emptyOrientation (I := 𝓡 0) (M := (⊥ : TopologicalSpace.Opens Point)))
      (emptyOrientation (I := 𝓘(ℝ, ℝ)) (M := (⊥ : TopologicalSpace.Opens ℝ))) 0 := by
  rintro ⟨_, Q', _, _, hQ', _⟩
  have h := Manifold.HomologyIntersectionFormTest.finrank_eq hQ'
  rw [Module.finrank_self] at h
  omega

/-- The empty manifold of dimension zero is not isometric to the point, whose form is not
zero. -/
theorem not_empty_point :
    ¬ IsometricIntersectionForms
      (emptyOrientation (I := 𝓡 0) (M := (⊥ : TopologicalSpace.Opens Point)))
      pointOrientation 0 := by
  rintro ⟨Q, Q', e, hQ, hQ', he⟩
  obtain ⟨-, x, hx⟩ := point_apply_self hQ'
  obtain ⟨y, rfl⟩ := e.surjective x
  rw [eq_zero_of_isEmpty y, map_zero, map_zero] at hx
  omega

/-- The point is isometric to itself. -/
theorem point_isometric : IsometricIntersectionForms pointOrientation pointOrientation 0 :=
  isometric_refl exists_pointForm.choose_spec

/-- The point is not isometric to the point with the opposite orientation: the form of the one
is positive and that of the other negative. -/
theorem not_point_neg : ¬ IsometricIntersectionForms pointOrientation (-pointOrientation) 0 := by
  rintro ⟨Q, Q', e, hQ, hQ', he⟩
  rw [Manifold.HomologyIntersectionFormTest.unique hQ'
    (Manifold.HomologyIntersectionFormTest.neg_orientation hQ)] at he
  obtain ⟨hnn, x, hx⟩ := point_apply_self hQ
  have h := he x x
  simp only [LinearMap.neg_apply, hx] at h
  have := hnn (e x)
  omega

/-- **A nonzero form in dimension four.**  The projective plane is isometric to itself, and its
form takes a unit value. -/
theorem plane_isometric :
    IsometricIntersectionForms Kirby.ProjectivePlane.orientation
        Kirby.ProjectivePlane.orientation 2 ∧
      ∃ Q, Manifold.IsHomologyIntersectionForm Kirby.ProjectivePlane.orientation (k := 2) Q ∧
        ∃ x, Q x x = 1 ∨ Q x x = -1 := by
  obtain ⟨Q, hQ, x, hx, -⟩ := exists_planeForm
  exact ⟨isometric_refl hQ, Q, hQ, x, hx⟩

/-- **A non-example in dimension four.**  The projective plane is not isometric to the plane with
the opposite orientation. -/
theorem not_plane_neg :
    ¬ IsometricIntersectionForms Kirby.ProjectivePlane.orientation
      (-Kirby.ProjectivePlane.orientation) 2 := by
  rintro ⟨Q, Q', e, hQ, hQ', he⟩
  obtain ⟨R, hR, x, hx, hgen⟩ := exists_planeForm
  rw [Manifold.HomologyIntersectionFormTest.unique hQ hR,
    Manifold.HomologyIntersectionFormTest.unique hQ'
      (Manifold.HomologyIntersectionFormTest.neg_orientation hR)] at he
  obtain ⟨r, hr⟩ := hgen (e x)
  have h := he x x
  have hsq : R (e x) (e x) = r * r * R x x := by
    have e1 : R (r • x) = r • R x := R.toAddMonoidHom.map_zsmul r x
    have e2 : R x (r • x) = r * R x x := ((R x).toAddMonoidHom.map_zsmul r x).trans (smul_eq_mul ..)
    rw [hr, e1, LinearMap.smul_apply, e2, smul_eq_mul]
    ring
  simp only [LinearMap.neg_apply, hsq] at h
  have h0 := mul_self_nonneg r
  rcases hx with hx | hx <;> rw [hx] at h <;> omega

end Examples

section Boundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M M' : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}

/-- The identity preserves the boundary orientation of a manifold with a fundamental cycle. -/
theorem preserves_refl {n : ℕ} {z : singularChain M (n + 1)}
    (hz : Manifold.IsFundamentalCycle o z) :
    PreservesBoundaryOrientation o o (Homeomorph.refl _) := by
  obtain ⟨c, hc⟩ := hz.2.1
  refine ⟨n, z, z, c, c, 0, hz, hz, hc, hc, ?_⟩
  rw [map_zero, eq_comm, sub_eq_zero]
  refine (Finsupp.mapDomain_congr fun σ _ => ?_).trans Finsupp.mapDomain_id
  exact SingularSimplex.ext_toMap fun t => rfl

/-- The inverse of a homeomorphism that preserves boundary orientations preserves them. -/
theorem preserves_symm {f : I.boundary M ≃ₜ I'.boundary M'}
    (h : PreservesBoundaryOrientation o o' f) :
    PreservesBoundaryOrientation o' o f.symm := by
  obtain ⟨n, z, z', c, c', w, hz, hz', hc, hc', hw⟩ := h
  let p := TopCat.ofHom (f.symm : C(I'.boundary M', I.boundary M))
  refine ⟨n, z', z, c', c, -Finsupp.mapDomain ((TopCat.toSSet.map p).app (op ⦋n + 1⦌)) w, hz',
    hz, hc', hc, ?_⟩
  have h1 : Finsupp.mapDomain ((TopCat.toSSet.map p).app (op ⦋n⦌))
      (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom (f : C(_, _)))).app (op ⦋n⦌)) c) =
        c := by
    rw [← Finsupp.mapDomain_comp]
    refine (Finsupp.mapDomain_congr fun σ _ => ?_).trans Finsupp.mapDomain_id
    exact SingularSimplex.ext_toMap fun t => f.symm_apply_apply _
  have hp : singularChainBoundary (I.boundary M) (n + 1)
      (Finsupp.mapDomain ((TopCat.toSSet.map p).app (op ⦋n + 1⦌)) w) =
        Finsupp.mapDomain ((TopCat.toSSet.map p).app (op ⦋n⦌))
          (singularChainBoundary (I'.boundary M') (n + 1) w) :=
    singularChainBoundary_singularChainPush (n + 1) (f.symm : C(I'.boundary M', I.boundary M)) w
  rw [map_neg, hp, hw, Finsupp.mapDomain_sub, h1]
  abel

/-- The real line has no homeomorphism of boundaries that preserves orientations, as it has no
fundamental cycle of dimension one. -/
theorem not_preserves_real (o : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ)
    (f : 𝓘(ℝ, ℝ).boundary ℝ ≃ₜ 𝓘(ℝ, ℝ).boundary ℝ) :
    ¬ PreservesBoundaryOrientation o o f := by
  rintro ⟨n, z, -, -, -, -, hz, -, -, -, -⟩
  obtain rfl : n = 0 := by
    have h := hz.1
    rw [Module.finrank_self] at h
    omega
  exact Manifold.not_isFundamentalCycle_real o z hz

/-- The identity preserves the boundary orientation of the closed ball of dimension four. -/
theorem preserves_ball :
    PreservesBoundaryOrientation (Manifold.ClosedBall.orientation 4)
      (Manifold.ClosedBall.orientation 4) (Homeomorph.refl _) :=
  preserves_refl (n := 3) (Manifold.ClosedBall.isFundamentalCycle_ballChain 4)

/-- **The choices do not matter.**  Where fundamental cycles differ by boundaries and chains in
the boundary, a homeomorphism that preserves boundary orientations does so for every choice of
fundamental cycles and of chains of the boundaries carried to their boundaries. -/
theorem preserves_choice {n : ℕ}
    (hM : ∀ z z₁ : singularChain M (n + 1), Manifold.IsFundamentalCycle o z →
      Manifold.IsFundamentalCycle o z₁ → ∃ v ∈ singularChainsIn M (I.boundary M) (n + 1),
        ∃ b, singularChainBoundary M (n + 1 + 1) b = z₁ - z - v)
    (hM' : ∀ z z₁ : singularChain M' (n + 1), Manifold.IsFundamentalCycle o' z →
      Manifold.IsFundamentalCycle o' z₁ → ∃ v ∈ singularChainsIn M' (I'.boundary M') (n + 1),
        ∃ b, singularChainBoundary M' (n + 1 + 1) b = z₁ - z - v)
    {f : I.boundary M ≃ₜ I'.boundary M'} (h : PreservesBoundaryOrientation o o' f)
    {z : singularChain M (n + 1)} {z' : singularChain M' (n + 1)}
    (hz : Manifold.IsFundamentalCycle o z) (hz' : Manifold.IsFundamentalCycle o' z')
    {c : singularChain (I.boundary M) n} {c' : singularChain (I'.boundary M') n}
    (hc : singularChainPush n ((ContinuousMap.id M).restrict (I.boundary M)) c =
      singularChainBoundary M (n + 1) z)
    (hc' : singularChainPush n ((ContinuousMap.id M').restrict (I'.boundary M')) c' =
      singularChainBoundary M' (n + 1) z') :
    ∃ w, singularChainBoundary (I'.boundary M') (n + 1) w =
      singularChainPush n (f : C(I.boundary M, I'.boundary M')) c - c' := by
  obtain ⟨n₀, z₀, z₀', c₀, c₀', w₀, hz₀, hz₀', hc₀, hc₀', hw₀⟩ := h
  obtain rfl : n₀ = n := by
    have h1 := hz.1
    have h2 := hz₀.1
    omega
  replace hc₀ : singularChainPush n₀ ((ContinuousMap.id M).restrict (I.boundary M)) c₀ =
      singularChainBoundary M (n₀ + 1) z₀ := hc₀
  replace hc₀' : singularChainPush n₀ ((ContinuousMap.id M').restrict (I'.boundary M')) c₀' =
      singularChainBoundary M' (n₀ + 1) z₀' := hc₀'
  replace hw₀ : singularChainBoundary (I'.boundary M') (n₀ + 1) w₀ =
      singularChainPush n₀ (f : C(I.boundary M, I'.boundary M')) c₀ - c₀' := hw₀
  obtain ⟨v, hv, b, hb⟩ := hM z₀ z hz₀ hz
  obtain ⟨v', hv', b', hb'⟩ := hM' z₀' z' hz₀' hz'
  rw [singularChainsIn_eq_range_singularChainPush] at hv hv'
  obtain ⟨a, rfl⟩ := hv
  obtain ⟨a', rfl⟩ := hv'
  have ha : singularChainBoundary (I.boundary M) (n₀ + 1) a = c - c₀ := by
    apply singularChainPush_injective n₀ (f := (ContinuousMap.id M).restrict (I.boundary M))
      fun _ _ e => Subtype.ext e
    have h0 := congrArg (singularChainBoundary M (n₀ + 1)) hb
    rw [singularChainBoundary_singularChainBoundary, map_sub, map_sub,
      singularChainBoundary_singularChainPush] at h0
    rw [map_sub, hc, hc₀]
    exact (sub_eq_zero.1 h0.symm).symm
  have ha' : singularChainBoundary (I'.boundary M') (n₀ + 1) a' = c' - c₀' := by
    apply singularChainPush_injective n₀ (f := (ContinuousMap.id M').restrict (I'.boundary M'))
      fun _ _ e => Subtype.ext e
    have h0 := congrArg (singularChainBoundary M' (n₀ + 1)) hb'
    rw [singularChainBoundary_singularChainBoundary, map_sub, map_sub,
      singularChainBoundary_singularChainPush] at h0
    rw [map_sub, hc', hc₀']
    exact (sub_eq_zero.1 h0.symm).symm
  refine ⟨w₀ + singularChainPush (n₀ + 1) (f : C(I.boundary M, I'.boundary M')) a - a', ?_⟩
  have hfa : singularChainBoundary (I'.boundary M') (n₀ + 1)
      (singularChainPush (n₀ + 1) (f : C(I.boundary M, I'.boundary M')) a) =
        singularChainPush n₀ (f : C(I.boundary M, I'.boundary M')) (c - c₀) := by
    rw [← ha]
    exact singularChainBoundary_singularChainPush _ _ a
  rw [map_sub, map_add, hfa, hw₀, ha', map_sub]
  module

/-- Where the fundamental cycles of the middle manifold differ by boundaries and chains in its
boundary, a composite of two homeomorphisms that preserve boundary orientations preserves them. -/
theorem preserves_trans {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
    {M'' : Type u} [TopologicalSpace M''] [ChartedSpace H'' M''] [IsManifold I'' 1 M'']
    {o'' : Manifold.Orientation I'' M''}
    (hM' : ∀ (n : ℕ) (z z₁ : singularChain M' (n + 1)), Manifold.IsFundamentalCycle o' z →
      Manifold.IsFundamentalCycle o' z₁ → ∃ v ∈ singularChainsIn M' (I'.boundary M') (n + 1),
        ∃ b, singularChainBoundary M' (n + 1 + 1) b = z₁ - z - v)
    {f : I.boundary M ≃ₜ I'.boundary M'} {g : I'.boundary M' ≃ₜ I''.boundary M''}
    (hf : PreservesBoundaryOrientation o o' f) (hg : PreservesBoundaryOrientation o' o'' g) :
    PreservesBoundaryOrientation o o'' (f.trans g) := by
  obtain ⟨n, z, z', c, c', w, hz, hz', hc, hc', hw⟩ := hf
  obtain ⟨n₁, y, y'', d, d'', u, hy, hy'', hd, hd'', hu⟩ := hg
  obtain rfl : n₁ = n := by
    have h1 := hz'.1
    have h2 := hy.1
    omega
  obtain ⟨v, hv, b, hb⟩ := hM' n₁ y z' hy hz'
  rw [singularChainsIn_eq_range_singularChainPush] at hv
  obtain ⟨a, rfl⟩ := hv
  replace hc' : singularChainPush n₁ ((ContinuousMap.id M').restrict (I'.boundary M')) c' =
      singularChainBoundary M' (n₁ + 1) z' := hc'
  replace hd : singularChainPush n₁ ((ContinuousMap.id M').restrict (I'.boundary M')) d =
      singularChainBoundary M' (n₁ + 1) y := hd
  replace hw : singularChainBoundary (I'.boundary M') (n₁ + 1) w =
      singularChainPush n₁ (f : C(I.boundary M, I'.boundary M')) c - c' := hw
  replace hu : singularChainBoundary (I''.boundary M'') (n₁ + 1) u =
      singularChainPush n₁ (g : C(I'.boundary M', I''.boundary M'')) d - d'' := hu
  have ha : singularChainBoundary (I'.boundary M') (n₁ + 1) a = c' - d := by
    apply singularChainPush_injective n₁ (f := (ContinuousMap.id M').restrict (I'.boundary M'))
      fun _ _ e => Subtype.ext e
    have h0 := congrArg (singularChainBoundary M' (n₁ + 1)) hb
    rw [singularChainBoundary_singularChainBoundary, map_sub, map_sub,
      singularChainBoundary_singularChainPush] at h0
    rw [map_sub, hc', hd]
    exact (sub_eq_zero.1 h0.symm).symm
  refine ⟨n₁, z, y'', c, d'',
    singularChainPush (n₁ + 1) (g : C(I'.boundary M', I''.boundary M'')) (w + a) + u,
    hz, hy'', hc, hd'', ?_⟩
  change _ = singularChainPush n₁ ((g : C(I'.boundary M', I''.boundary M'')).comp
    (f : C(I.boundary M, I'.boundary M'))) c - d''
  have hga : singularChainBoundary (I''.boundary M'') (n₁ + 1)
      (singularChainPush (n₁ + 1) (g : C(I'.boundary M', I''.boundary M'')) (w + a)) =
        singularChainPush n₁ (g : C(I'.boundary M', I''.boundary M''))
          (singularChainPush n₁ (f : C(I.boundary M, I'.boundary M')) c - d) := by
    refine (singularChainBoundary_singularChainPush _ _ _).trans (congrArg _ ?_)
    rw [map_add, hw, ha]
    module
  rw [singularChainPush_comp, map_add, hga, hu, map_sub]
  module

end Boundary

section OrientedBoundary

open scoped ContDiff

variable {m : ℕ} [NeZero m]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
  {X' : Type} [TopologicalSpace X'] [T2Space X'] [CompactSpace X']
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X'] [IsManifold (𝓡∂ (m + 1)) ∞ X']
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y] [IsManifold (𝓡 m) ∞ Y]
  {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y'] [IsManifold (𝓡 m) ∞ Y']
  {o : Manifold.Orientation (𝓡∂ (m + 1)) X} {o' : Manifold.Orientation (𝓡∂ (m + 1)) X'}
  {oY : Manifold.Orientation (𝓡 m) Y} {oY' : Manifold.Orientation (𝓡 m) Y'}

/-- **Agreement with oriented boundaries.**  If `Y` and `Y'` are the oriented boundaries, outward
normal first, and `g : Y ≃ Y'` preserves orientation, the homeomorphism of the boundaries that
`g` gives preserves the boundary orientations. -/
theorem preserves_of_isBoundary {j : Y → X} {j' : Y' → X'} (hb : oY.IsBoundary j o)
    (hb' : oY'.IsBoundary j' o') (hj : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ j)
    (hj' : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ j') (g : Y ≃ₜ Y') (hg : oY.HomeomorphPreserves oY' g)
    (f : (𝓡∂ (m + 1)).boundary X ≃ₜ (𝓡∂ (m + 1)).boundary X')
    (hf : ∀ (y : Y) (h : j y ∈ (𝓡∂ (m + 1)).boundary X), (f ⟨j y, h⟩).1 = j' (g y)) :
    PreservesBoundaryOrientation o o' f := by
  obtain ⟨y, hy⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace oY
    finrank_euclideanSpace_fin
  have hy' : Manifold.IsFundamentalCycle oY' (singularChainPush m (g : C(Y, Y')) y) :=
    hy.push_homeomorphPreserves g hg finrank_euclideanSpace_fin fun x =>
      iff_of_true BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint
  obtain ⟨z, hz, hzy⟩ := (hb.exists_bordism_fundamentalCycle hj).1 y hy
  obtain ⟨z', hz', hzy'⟩ := (hb'.exists_bordism_fundamentalCycle hj').1 _ hy'
  let i : C(Y, (𝓡∂ (m + 1)).boundary X) :=
    ⟨fun x => ⟨j x, hb.2.2.1 ▸ Set.mem_range_self x⟩, hj.continuous.subtype_mk _⟩
  let i' : C(Y', (𝓡∂ (m + 1)).boundary X') :=
    ⟨fun x => ⟨j' x, hb'.2.2.1 ▸ Set.mem_range_self x⟩, hj'.continuous.subtype_mk _⟩
  refine ⟨m, z, z', singularChainPush m i y,
    singularChainPush m i' (singularChainPush m (g : C(Y, Y')) y), 0, hz, hz', ?_, ?_, ?_⟩
  · exact (singularChainPush_comp m _ i y).symm.trans hzy.symm
  · exact (singularChainPush_comp m _ i' _).symm.trans hzy'.symm
  · have e : (f : C((𝓡∂ (m + 1)).boundary X, (𝓡∂ (m + 1)).boundary X')).comp i =
        i'.comp (g : C(Y, Y')) := ContinuousMap.ext fun x => Subtype.ext (hf x _)
    rw [map_zero, eq_comm, sub_eq_zero]
    exact (singularChainPush_comp m _ i y).symm.trans
      ((congrArg (singularChainPush m · y) e).trans (singularChainPush_comp m i' _ y))

end OrientedBoundary

section Bordism

variable {m : ℕ} {S S' T T' : BordismB.ClosedOrientedManifold m}

/-- The outgoing end of a bordism lies in its boundary. -/
theorem outEnd_mem (W : BordismB S S') (x : S'.carrier) :
    W.outEnd x ∈ (𝓡∂ (m + 1)).boundary W.carrier := by
  rw [W.boundary_eq, W.image_inCollar_zero, W.image_outCollar_zero]
  exact Or.inr ⟨x, rfl⟩

/-- The incoming end of a bordism lies in its boundary. -/
theorem inEnd_mem (W : BordismB S S') (x : S.carrier) :
    W.inEnd x ∈ (𝓡∂ (m + 1)).boundary W.carrier := by
  rw [W.boundary_eq, W.image_inCollar_zero, W.image_outCollar_zero]
  exact Or.inl ⟨x, rfl⟩

/-- The outgoing end, as a map into the boundary. -/
def outBoundary (W : BordismB S S') : C(S'.carrier, (𝓡∂ (m + 1)).boundary W.carrier) :=
  ⟨fun x => ⟨W.outEnd x, outEnd_mem W x⟩, W.outEnd.continuous.subtype_mk _⟩

/-- The incoming end, as a map into the boundary. -/
def inBoundary (W : BordismB S S') : C(S.carrier, (𝓡∂ (m + 1)).boundary W.carrier) :=
  ⟨fun x => ⟨W.inEnd x, inEnd_mem W x⟩, W.inEnd.continuous.subtype_mk _⟩

/-- **Agreement with the convention of bordisms.**  The boundary of a bordism is oriented as the
outgoing end and the incoming end reversed: a homeomorphism of the boundaries of two bordisms
which is an orientation-preserving map on each of the ends, in the sense of fundamental cycles,
preserves the boundary orientations. -/
theorem preserves_of_ends (W : BordismB S S') (W' : BordismB T T')
    (g₀ : C(S.carrier, T.carrier)) (g₁ : C(S'.carrier, T'.carrier))
    (h₀ : ∀ y, Manifold.IsFundamentalCycle S.orientation y →
      Manifold.IsFundamentalCycle T.orientation (singularChainPush m g₀ y))
    (h₁ : ∀ y, Manifold.IsFundamentalCycle S'.orientation y →
      Manifold.IsFundamentalCycle T'.orientation (singularChainPush m g₁ y))
    (f : (𝓡∂ (m + 1)).boundary W.carrier ≃ₜ (𝓡∂ (m + 1)).boundary W'.carrier)
    (hin : ∀ x, f (inBoundary W x) = inBoundary W' (g₀ x))
    (hout : ∀ x, f (outBoundary W x) = outBoundary W' (g₁ x)) :
    PreservesBoundaryOrientation W.orientation W'.orientation f := by
  obtain ⟨z, hz⟩ := W.exists_isFundamentalCycle
  obtain ⟨y, y', hy, hy', hzy⟩ := W.exists_isFundamentalCycle_ends hz
  obtain ⟨z', hz', hzy'⟩ := W'.exists_isFundamentalCycle_boundary_eq (h₀ y hy) (h₁ y' hy')
  refine ⟨m, z, z', singularChainPush m (outBoundary W) y' - singularChainPush m (inBoundary W) y,
    singularChainPush m (outBoundary W') (singularChainPush m g₁ y') -
      singularChainPush m (inBoundary W') (singularChainPush m g₀ y), 0, hz, hz', ?_, ?_, ?_⟩
  · change singularChainPush m
      ((ContinuousMap.id W.carrier).restrict ((𝓡∂ (m + 1)).boundary W.carrier)) _ = _
    rw [map_sub, ← singularChainPush_comp, ← singularChainPush_comp, hzy]
    rfl
  · change singularChainPush m
      ((ContinuousMap.id W'.carrier).restrict ((𝓡∂ (m + 1)).boundary W'.carrier)) _ = _
    have ho : ∀ v, singularChainPush m
        ((ContinuousMap.id W'.carrier).restrict ((𝓡∂ (m + 1)).boundary W'.carrier))
          (singularChainPush m (outBoundary W') v) = singularChainPush m W'.outEnd v := fun v =>
      (singularChainPush_comp m _ (outBoundary W') v).symm
    have hi : ∀ v, singularChainPush m
        ((ContinuousMap.id W'.carrier).restrict ((𝓡∂ (m + 1)).boundary W'.carrier))
          (singularChainPush m (inBoundary W') v) = singularChainPush m W'.inEnd v := fun v =>
      (singularChainPush_comp m _ (inBoundary W') v).symm
    rw [map_sub, ho, hi, hzy']
  · have e₀ : ∀ v, singularChainPush m (f : C(_, _)) (singularChainPush m (inBoundary W) v) =
        singularChainPush m (inBoundary W') (singularChainPush m g₀ v) := fun v => by
      rw [← singularChainPush_comp, ← singularChainPush_comp]
      exact congrArg (fun g => singularChainPush m g v) (ContinuousMap.ext hin)
    have e₁ : ∀ v, singularChainPush m (f : C(_, _)) (singularChainPush m (outBoundary W) v) =
        singularChainPush m (outBoundary W') (singularChainPush m g₁ v) := fun v => by
      rw [← singularChainPush_comp, ← singularChainPush_comp]
      exact congrArg (fun g => singularChainPush m g v) (ContinuousMap.ext hout)
    have h := e₁ y'
    rw [map_zero, eq_comm, sub_eq_zero]
    exact (map_sub (singularChainPush m
      (f : C((𝓡∂ (m + 1)).boundary W.carrier, (𝓡∂ (m + 1)).boundary W'.carrier))) _ _).trans
        (congrArg₂ (· - ·) h (e₀ y))

/-- In every positive dimension of the boundary, the identity of a bordism with a nonempty
outgoing end does not preserve boundary orientations to the bordism with the opposite
orientation. -/
theorem not_preserves_neg_bordism {d : ℕ} {S S' : BordismB.ClosedOrientedManifold (d + 1)}
    (W : BordismB S S') [Nonempty S'.carrier] :
    ¬ PreservesBoundaryOrientation W.orientation (-W.orientation)
      (Homeomorph.refl ((𝓡∂ (d + 1 + 1)).boundary W.carrier)) := by
  intro h
  obtain ⟨z, hz⟩ := W.exists_isFundamentalCycle
  obtain ⟨y, y', hy, hy', hzy⟩ := W.exists_isFundamentalCycle_ends hz
  let ι := (ContinuousMap.id W.carrier).restrict ((𝓡∂ (d + 1 + 1)).boundary W.carrier)
  let c := singularChainPush (d + 1) (outBoundary W) y' - singularChainPush (d + 1) (inBoundary W) y
  have hc : singularChainPush (d + 1) ι c = singularChainBoundary W.carrier (d + 1 + 1) z := by
    rw [map_sub, ← singularChainPush_comp, ← singularChainPush_comp, hzy]
    rfl
  have hneg : ∀ u : singularChain W.carrier (d + 1 + 1),
      Manifold.IsFundamentalCycle (-W.orientation) u →
      Manifold.IsFundamentalCycle W.orientation (-u) := fun u hu =>
    Manifold.isFundamentalCycle_neg_iff.1 hu
  obtain ⟨w, hw⟩ := preserves_choice
    (fun z z₁ hz hz₁ => by
      obtain ⟨b, v, hv, hb⟩ := W.exists_boundary_eq_sub_sub rfl hz hz₁
      exact ⟨v, hv, b, hb⟩)
    (fun z z₁ hz hz₁ => by
      obtain ⟨b, v, hv, hb⟩ := W.exists_boundary_eq_sub_sub rfl (hneg z hz) (hneg z₁ hz₁)
      exact ⟨-v, Submodule.neg_mem _ hv, -b, by rw [map_neg, hb]; abel⟩)
    h hz (Manifold.isFundamentalCycle_neg_iff.2 (by rwa [neg_neg])) (c := c) (c' := -c) hc
    (z' := -z) (by rw [map_neg, map_neg, hc])
  have hid : singularChainPush (d + 1)
      ((Homeomorph.refl ((𝓡∂ (d + 1 + 1)).boundary W.carrier)) : C(_, _)) c = c :=
    singularChainPush_id (d + 1) c
  rw [hid] at hw
  -- split the bounding chain between the two ends
  have hbd : (𝓡∂ (d + 1 + 1)).boundary W.carrier = Set.range W.inEnd ∪ Set.range W.outEnd := by
    rw [W.boundary_eq, W.image_inCollar_zero, W.image_outCollar_zero]
    rfl
  have hdisj : Disjoint (Set.range W.inEnd) (Set.range W.outEnd) :=
    W.disjoint_range.mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩)
      (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩)
  have hmem : singularChainPush (d + 1 + 1) ι w ∈
      singularChainsIn W.carrier (Set.range W.inEnd ∪ Set.range W.outEnd) (d + 1 + 1) := by
    rw [← hbd, singularChainsIn_eq_range_singularChainPush]
    exact ⟨w, rfl⟩
  obtain ⟨wA, hwA, wB, hwB, hsplit⟩ := exists_add_of_mem_singularChainsIn_union_of_isClosed
    W.isClosedEmbedding_inCollar_zero.isClosed_range
    W.isClosedEmbedding_outCollar_zero.isClosed_range hdisj hmem
  obtain ⟨vA, rfl⟩ := exists_singularChainPush_eq_of_isEmbedding (f := W.inEnd)
    W.isClosedEmbedding_inCollar_zero.isEmbedding hwA
  obtain ⟨vB, rfl⟩ := exists_singularChainPush_eq_of_isEmbedding (f := W.outEnd)
    W.isClosedEmbedding_outCollar_zero.isEmbedding hwB
  have hA : singularChainBoundary W.carrier (d + 1 + 1)
      (singularChainPush (d + 1 + 1) W.inEnd vA) =
      singularChainPush (d + 1) W.inEnd (singularChainBoundary S.carrier (d + 1 + 1) vA) :=
    singularChainBoundary_singularChainPush _ W.inEnd vA
  have hB : singularChainBoundary W.carrier (d + 1 + 1)
      (singularChainPush (d + 1 + 1) W.outEnd vB) =
      singularChainPush (d + 1) W.outEnd (singularChainBoundary S'.carrier (d + 1 + 1) vB) :=
    singularChainBoundary_singularChainPush _ W.outEnd vB
  have h1 : singularChainPush (d + 1) ι (c - -c) = singularChainBoundary W.carrier (d + 1 + 1)
      (singularChainPush (d + 1 + 1) W.inEnd vA + singularChainPush (d + 1 + 1) W.outEnd vB) := by
    rw [← hw, ← hsplit]
    exact (singularChainBoundary_singularChainPush _ ι w).symm
  obtain ⟨p, hp⟩ : ∃ p : singularChain S.carrier (d + 1),
      singularChainBoundary S.carrier (d + 1 + 1) vA = p := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : singularChain S'.carrier (d + 1),
      singularChainBoundary S'.carrier (d + 1 + 1) vB = q := ⟨_, rfl⟩
  rw [hp] at hA
  rw [hq] at hB
  rw [map_sub, map_neg, hc, hzy, map_add, hA, hB] at h1
  have h2 : singularChainPush (d + 1) W.outEnd
      (q - (2 : ℤ) • y') =
        singularChainPush (d + 1) W.inEnd
          (-p - (2 : ℤ) • y) := by
    rw [map_sub, map_sub, map_neg, map_zsmul, map_zsmul]
    linear_combination (norm := module) -h1
  have hinj : Function.Injective W.outEnd :=
    W.isClosedEmbedding_outCollar_zero.isEmbedding.injective
  exact hy'.zsmul_ne_boundary two_ne_zero vB
    (hq.trans (sub_eq_zero.1 (singularChainPush_eq_zero_of_disjoint_range hinj hdisj.symm h2)))

/-- **A non-example in dimension four.**  The identity of the cylinder over the three-torus does
not preserve boundary orientations to the cylinder with the opposite orientation. -/
theorem not_preserves_neg_cylinder :
    let T : BordismB.ClosedOrientedManifold (2 + 1) :=
      { carrier := Manifold.FlatTorus (2 + 1), orientation := Manifold.FlatTorus.orientation _ }
    ¬ PreservesBoundaryOrientation (BordismB.cylinder T).orientation
      (-(BordismB.cylinder T).orientation) (Homeomorph.refl _) := by
  intro T
  have : Nonempty T.carrier := ⟨Manifold.FlatTorus.projMap _ 0⟩
  exact not_preserves_neg_bordism (BordismB.cylinder T)

end Bordism

section Interval

/-- The exchange of the two ends of the interval. -/
def flipEnds : Ends ≃ₜ Ends :=
  unitInterval.symmHomeomorph.subtype fun t => by
    rw [Ends, boundary_Icc]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    have hs : ((unitInterval.symmHomeomorph t : unitInterval) : ℝ) = 1 - t := rfl
    simp only [Subtype.ext_iff, hs, Set.Icc.coe_bot, Set.Icc.coe_top]
    constructor <;> rintro (h | h) <;> first
      | exact Or.inl (by linarith)
      | exact Or.inr (by linarith)

/-- The identity preserves the boundary orientation of the interval. -/
theorem preserves_interval :
    PreservesBoundaryOrientation (Manifold.Orientation.icc 0 1) (Manifold.Orientation.icc 0 1)
      (Homeomorph.refl _) :=
  preserves_refl (n := 0) Manifold.isFundamentalCycle_unitInterval

/-- A chain carried to minus the boundary of a fundamental cycle has coefficient `-1` at the end
`1`. -/
theorem endValue_eq_neg_one {z : singularChain unitInterval 1}
    (hz : Manifold.IsFundamentalCycle (-Manifold.Orientation.icc 0 1) z)
    {c : singularChain Ends 0}
    (hc : Finsupp.mapDomain inclEnds c = singularChainBoundary unitInterval 1 z) :
    Finsupp.linearCombination ℤ endValue c = -1 := by
  have hz' : Manifold.IsFundamentalCycle (Manifold.Orientation.icc 0 1) (-z) :=
    Manifold.isFundamentalCycle_neg_iff.1 hz
  have hc' : Finsupp.mapDomain inclEnds (-c) = singularChainBoundary unitInterval 1 (-z) := by
    rw [map_neg, ← hc]
    exact map_neg (Finsupp.lmapDomain ℤ ℤ inclEnds) c
  have h := endValue_eq_one hz' hc'
  rw [map_neg] at h
  omega

/-- Exchanging the ends negates the coefficient of the end `1` in a chain with sum zero. -/
theorem endValue_flip {z : singularChain unitInterval 1} {c : singularChain Ends 0}
    (hc : Finsupp.mapDomain inclEnds c = singularChainBoundary unitInterval 1 z) :
    Finsupp.linearCombination ℤ endValue (Finsupp.mapDomain
      ((TopCat.toSSet.map (TopCat.ofHom (flipEnds : C(_, _)))).app (op ⦋0⦌)) c) =
        -Finsupp.linearCombination ℤ endValue c := by
  have h1 := linearCombination_one_eq_zero hc
  rw [Finsupp.linearCombination_mapDomain, eq_neg_iff_add_eq_zero, ← h1,
    ← linearCombination_add_fun]
  congr 2
  funext v
  simp only [Pi.add_apply, Function.comp_apply, endValue]
  have hv : ((SingularSimplex.toMap v default : Ends) : unitInterval) = 0 ∨
      ((SingularSimplex.toMap v default : Ends) : unitInterval) = 1 := by
    exact boundary_Icc.subset (SingularSimplex.toMap v default : Ends).2
  have hflip : (((SingularSimplex.toMap ((TopCat.toSSet.map (TopCat.ofHom
      (flipEnds : C(_, _)))).app (op ⦋0⦌) v) default : Ends) : unitInterval) : ℝ) =
        1 - (((SingularSimplex.toMap v default : Ends) : unitInterval) : ℝ) := rfl
  rw [hflip]
  rcases hv with h | h <;> rw [h] <;> norm_num

/-- The exchange of the two ends does not preserve the boundary orientation. -/
theorem not_preserves_flip :
    ¬ PreservesBoundaryOrientation (Manifold.Orientation.icc 0 1) (Manifold.Orientation.icc 0 1)
      flipEnds := by
  rintro ⟨n, z, z', c, c', w, hz, hz', hc, hc', hw⟩
  obtain rfl : n = 0 := by
    have := hz.1
    rw [finrank_euclideanSpace_fin] at this
    omega
  have h := endValue_boundary w
  rw [hw, map_sub, endValue_flip hc, endValue_eq_one hz hc, endValue_eq_one hz' hc'] at h
  omega

/-- The identity does not preserve the boundary orientations to the interval with the opposite
orientation. -/
theorem not_preserves_neg :
    ¬ PreservesBoundaryOrientation (Manifold.Orientation.icc 0 1)
      (-Manifold.Orientation.icc 0 1) (Homeomorph.refl Ends) := by
  rintro ⟨n, z, z', c, c', w, hz, hz', hc, hc', hw⟩
  obtain rfl : n = 0 := by
    have := hz.1
    rw [finrank_euclideanSpace_fin] at this
    omega
  have h := endValue_boundary w
  rw [hw, map_sub, Finsupp.linearCombination_mapDomain, endValue_eq_neg_one hz' hc'] at h
  have h1 := endValue_eq_one hz hc
  change Finsupp.linearCombination ℤ endValue c - -1 = 0 at h
  omega

end Interval

end TopologicalFour.HCobordism

end
