/-
Sides with incompressible inclusion in an irreducible open set of space are rigid: proof.
-/
import Canon.Lemmas.Port.Compare.Irreducible
import Canon.Lemmas.Port.Compare.SmoothOrientation
import Canon.Lemmas.Port.Manifold.PeripheralRigid.OfDiscsRetreat
import Canon.Port.PeripheralRigidity.Statements

/-!
# Peripheral rigidity of compact sides in Euclidean space, proof

The hierarchy theorem `Port.Chartwise.isPeripherallyRigid_of_discsRetreat` is read through the
notions of the library: spheres bound smooth balls in irreducible open sets, π₁-injectivity of the
side makes discs retreat into it, and a matching of path classes is a correspondence of classes
of paths between points of the edges.
-/

open Set
open scoped Manifold ContDiff

-- the same instance as in the statement, whatever the imports
attribute [local instance 10000] chartedSpaceSelf

namespace Port

/-- A compact side of space with π₁-injective inclusion in an irreducible open set, whose inside
is irreducible, is peripherally rigid.

Route: induction along a hierarchy of the side by two-sided surfaces and discs; smoothing turns
the topological balls of irreducibility into smooth ones, and injectivity on fundamental groups
turns loops that bound discs in the open set into loops that bound discs in the side. -/
theorem isPeripherallyRigid_of_discsRetreat_proved {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    [SigmaCompactSpace M] [ConnectedSpace M] (_oM : Manifold.Orientation (𝓡 3) M)
    {O : Set (EuclideanSpace ℝ (Fin 3))} (hO : IsOpen O) (hOb : Manifold3.IsIrreducible O)
    {h : EuclideanSpace ℝ (Fin 3) → ℝ} (hh : Manifold3.IsCompactSide h)
    (hb : Manifold3.IsIrreducible {x | 0 < h x}) (hsub : {x | 0 ≤ h x} ⊆ O)
    (hr : Manifold3.IsPi1Injective {x : O | 0 ≤ h x}) :
    Manifold3.IsPeripherallyRigid M h := by
  have hopen : IsOpen {x | 0 < h x} := isOpen_lt continuous_const hh.contMDiff.continuous
  have hretreat : Chartwise.DiscsRetreat O {x | 0 ≤ h x} := by
    refine .of_nullhomotopic fun γ γ' he hnull => ?_
    have hmem : ∀ z, γ' z ∈ {x : O | 0 ≤ h x} := fun z => by
      show 0 ≤ h (γ' z : EuclideanSpace ℝ (Fin 3))
      rw [← he z]
      exact (γ z).2
    let γ₁ : C(Circle, {x : O | 0 ≤ h x}) :=
      ⟨fun z => ⟨γ' z, hmem z⟩, γ'.continuous.subtype_mk hmem⟩
    have h₁ : γ₁.Nullhomotopic := nullhomotopic_of_injective
      (⟨Subtype.val, continuous_subtype_val⟩ : C({x : O | 0 ≤ h x}, O)) γ₁ (hr (γ₁ 1)) hnull
    let back : C({x : O | 0 ≤ h x}, {x | 0 ≤ h x}) :=
      ⟨fun w => ⟨w.1.1, w.2⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    have hγ : back.comp γ₁ = γ := ContinuousMap.ext fun z => Subtype.ext (he z).symm
    exact hγ ▸ h₁.comp_right back
  have hrigid := Chartwise.isPeripherallyRigid_of_discsRetreat (M := M) _oM.toPort hO
    (Chartwise.spheresBoundBalls_of_isIrreducible (standardOrientation 3) hO hOb)
    ⟨hh.contMDiff, hh.mfderiv_ne_zero, hh.isCompact⟩
    (Chartwise.spheresBoundBalls_of_isIrreducible (standardOrientation 3) hopen hb) hsub hretreat
  intro k hk hkirr hkne b Θ
  -- the edges, read in the side and in the whole space
  let a : {x // k x = 0} ≃ₜ {p : {x // 0 ≤ k x} | k p = 0} :=
    { toFun := fun x => ⟨Chartwise.edgeIncl k x, x.2⟩
      invFun := fun p => ⟨p.1.1, p.2⟩
      left_inv := fun x => rfl
      right_inv := fun p => rfl
      continuous_toFun := (Chartwise.edgeIncl k).continuous.subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let a' : {p : {x // 0 ≤ h x} | h p = 0} ≃ₜ {x // h x = 0} :=
    { toFun := fun p => ⟨p.1.1, p.2⟩
      invFun := fun x => ⟨Chartwise.edgeIncl h x, x.2⟩
      left_inv := fun p => rfl
      right_inv := fun x => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (Chartwise.edgeIncl h).continuous.subtype_mk _ }
  let Θ' : BoundaryPathIso (Chartwise.edgeIncl k) (Chartwise.edgeIncl h)
      ((a.trans (b.trans a')) : C({x // k x = 0}, {x // h x = 0})) :=
    { toEquiv := fun x y => Θ.toEquiv (a x) (a y)
      map_trans := fun x y z => Θ.map_trans (a x) (a y) (a z)
      map_boundary := fun x y α => by
        have hα := Θ.map_subspace (a x) (a y)
          (α.map (a : C({x // k x = 0}, {p : {x // 0 ≤ k x} | k p = 0})))
        induction α using Path.Homotopic.Quotient.ind with | mk c => ?_
        exact hα }
  obtain ⟨H, hH, hHΘ⟩ := hrigid k ⟨hk.contMDiff, hk.mfderiv_ne_zero, hk.isCompact⟩
    (Chartwise.spheresBoundBalls_of_isIrreducible _oM.toPort
      (isOpen_lt continuous_const hk.contMDiff.continuous) hkirr)
    hkne (a.trans (b.trans a')) Θ'
  exact ⟨H, fun p => hH (a.symm p), fun p q γ => hHΘ (a.symm p) (a.symm q) γ⟩

end Port
