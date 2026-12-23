import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.Invariant
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.ClosedValue
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DegreeShiftCalculus
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.Crossing

/-!
# The value of a closed decorated manifold shifted across a cut sphere

If a sphere separates, the shift of the class along its crossing function is none, and otherwise
it changes the class of one component alone. So the value is multiplied by `q` when every sum
along such a sphere has an invariant fixed by the factor `q` and every self-sum shifted along its
crossing function has `q` times the invariant.

The components of the cut manifold are a hypothesis here.

## Main results

* `Canon.DecoratedCobordism.IsSphereCut.windingClass_eq_zero`;
* `Canon.DecoratedCobordism.IsSphereCut.zValue_shiftAlong`.
-/

noncomputable section

open Set Function Metric
open scoped Real Manifold ContDiff

namespace Canon.DecoratedCobordism

open Skein (RibbonPicture SpacePicture)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo]
  {M M' : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)}
  {φ₁ φ₂ : E3 → M'.Carrier} {e : M'.Carrier → M.Carrier}
  {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ}
  {P₁ P₂ : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
  {L : C(M'.Carrier, ℝ)} {F : C(M.Carrier, {z : ℂ // z ≠ 0})}

/-- Where the two balls lie on two sides, the crossing function of a closed cut gives no class. -/
theorem IsSphereCut.windingClass_eq_zero (h : IsSphereCut M M' φ₁ φ₂ e t x P₁ P₂)
    (hF : ∀ p ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1,
      (F (e p) : ℂ) = Complex.exp (2 * π * Complex.I * L p))
    (hL₁ : ∀ v ∈ closedBall (0 : E3) 4, L (φ₁ v) = crossingStep ‖v‖ - 1)
    (hL₂ : ∀ w ∈ closedBall (0 : E3) 4, L (φ₂ w) = crossingStep (4 / max ‖w‖ 1))
    (hL₀ : ∀ p, p ∉ φ₁ '' closedBall 0 4 → p ∉ φ₂ '' closedBall 0 4 → L p = 0)
    {U : Set M'.Carrier} (hU : IsClopen U) (h₁ : φ₁ '' closedBall 0 4 ⊆ U)
    (h₂ : Disjoint (φ₂ '' closedBall 0 4) U) (β : ℂ) :
    M.windingClass F (CircleWinding.turnDegree (-β)) = 0 := by
  have : IsEmpty (DecoratedSurface.empty r).surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  have e := h.omega_degreeShift hF hL₁ hL₂ hL₀ hU (fun y ↦ isEmptyElim y) h₁ h₂ β (ϕ := 0)
    fun y ↦ isEmptyElim y
  have e' : M.omega + RelativeCohomologyOne.connecting (M.topFunction 0 M.finite_basePoints) =
      M.omega + M.windingClass F (CircleWinding.turnDegree (-β)) := e
  refine ((neg_add_cancel_left M.omega _).symm.trans
    ((congrArg (-M.omega + ·) e'.symm).trans (neg_add_cancel_left M.omega _))).trans ?_
  refine (congrArg RelativeCohomologyOne.connecting
    (LocallyConstant.ext fun p ↦ ?_ : M.topFunction 0 M.finite_basePoints = 0)).trans (map_zero _)
  rcases p.2 with ⟨y, -, -⟩ | ⟨y, -, -⟩ <;> exact isEmptyElim y

/-- Away from the collar of the sphere the crossing function is one. -/
private lemma IsSphereCut.crossing_eq_one (h : IsSphereCut M M' φ₁ φ₂ e t x P₁ P₂)
    (hF : ∀ p ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1,
      (F (e p) : ℂ) = Complex.exp (2 * π * Complex.I * L p))
    (hL₁ : ∀ v ∈ closedBall (0 : E3) 4, L (φ₁ v) = crossingStep ‖v‖ - 1)
    (hL₂ : ∀ w ∈ closedBall (0 : E3) 4, L (φ₂ w) = crossingStep (4 / max ‖w‖ 1))
    (hL₀ : ∀ p, p ∉ φ₁ '' closedBall 0 4 → p ∉ φ₂ '' closedBall 0 4 → L p = 0)
    {q : M.Carrier} (hq : q ∉ e '' (φ₁ '' collarShell)) : (F q : ℂ) = 1 := by
  obtain ⟨p, hp, rfl⟩ := h.exterior.image_compl.ge (mem_univ q)
  rw [hF p hp]
  suffices L p = 0 by simp [this]
  by_cases h1 : p ∈ φ₁ '' closedBall 0 4
  · obtain ⟨v, hv, rfl⟩ := h1
    have h4 : ‖v‖ ≤ 4 := mem_closedBall_zero_iff.1 hv
    have hlow : 1 < ‖v‖ := not_le.1 fun hle ↦
      hp (Or.inl ⟨v, mem_closedBall_zero_iff.2 hle, rfl⟩)
    have h4' : ‖v‖ = 4 := h4.antisymm (not_lt.1 fun hlt ↦ hq ⟨_, ⟨v, ⟨hlow, hlt⟩, rfl⟩, rfl⟩)
    rw [hL₁ v hv, h4', crossingStep_of_ge (by norm_num), sub_self]
  by_cases h2 : p ∈ φ₂ '' closedBall 0 4
  · obtain ⟨w, hw, rfl⟩ := h2
    have h4 : ‖w‖ ≤ 4 := mem_closedBall_zero_iff.1 hw
    have hlow : 1 < ‖w‖ := not_le.1 fun hle ↦
      hp (Or.inr ⟨w, mem_closedBall_zero_iff.2 hle, rfl⟩)
    have h4' : ‖w‖ = 4 := h4.antisymm (not_lt.1 fun hlt ↦ hq ⟨φ₁ (sphereTurn w),
      ⟨_, sphereTurn_mem_collarShell ⟨hlow, hlt⟩, rfl⟩, by
        rw [h.turn _ (sphereTurn_mem_collarShell ⟨hlow, hlt⟩), sphereTurn_sphereTurn]⟩)
    rw [hL₂ w hw, h4', crossingStep_of_le (by norm_num)]
  exact hL₀ p h1 h2

/-- The value of a closed decorated manifold shifted along the crossing function of a cut sphere
is `q` times the value, when `q` fixes the invariant of every sum along such a sphere and every
self-sum shifted along its crossing function has `q` times the invariant. -/
theorem IsSphereCut.zValue_shiftAlong (hr : ¬ 4 ∣ r) (h : IsSphereCut M M' φ₁ φ₂ e t x P₁ P₂)
    (hF : ∀ p ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1,
      (F (e p) : ℂ) = Complex.exp (2 * π * Complex.I * L p))
    (hL₁ : ∀ v ∈ closedBall (0 : E3) 4, L (φ₁ v) = crossingStep ‖v‖ - 1)
    (hL₂ : ∀ w ∈ closedBall (0 : E3) 4, L (φ₂ w) = crossingStep (4 / max ‖w‖ 1))
    (hL₀ : ∀ p, p ∉ φ₁ '' closedBall 0 4 → p ∉ φ₂ '' closedBall 0 4 → L p = 0)
    (hcomp : ∀ {n' : ℕ} (Y : Fin n' → ColouredTriple r)
      (ι : ∀ i, (Y i).manifold.carrier → M'.Carrier), M'.IsComponentDecomposition Y ι →
        ∃ (n : ℕ) (Z : Fin n → ColouredTriple r) (κ : ∀ i, (Z i).manifold.carrier → M.Carrier)
          (l₀ : Fin n), M.IsComponentDecomposition Z κ ∧
        ((∃ (l₁ l₂ : Fin n') (ψ₁ : E3 → (Y l₁).manifold.carrier)
            (ψ₂ : E3 → (Y l₂).manifold.carrier),
          l₁ ≠ l₂ ∧ (∀ v, ι l₁ (ψ₁ v) = φ₁ v) ∧ (∀ v, ι l₂ (ψ₂ v) = φ₂ v) ∧
          (∃ e₁ e₂, (Z l₀).IsSphereSum (Y l₁) (Y l₂) ψ₁ ψ₂ e₁ e₂ t x) ∧
          (RibbonPicture.ofGraph (Y l₁).graph).restrict (ψ₁ '' closedBall 0 4) = P₁.map ψ₁ ∧
          (RibbonPicture.ofGraph (Y l₂).graph).restrict (ψ₂ '' closedBall 0 4) = P₂.map ψ₂) ∨
        ∃ (l₁ : Fin n') (ψ₁ ψ₂ : E3 → (Y l₁).manifold.carrier),
          (∀ v, ι l₁ (ψ₁ v) = φ₁ v) ∧ (∀ v, ι l₁ (ψ₂ v) = φ₂ v) ∧
          (∃ e', (Z l₀).IsSelfSum (Y l₁) ψ₁ ψ₂ e' t x ∧
            ∀ y ∉ ψ₁ '' closedBall 0 1 ∪ ψ₂ '' closedBall 0 1, κ l₀ (e' y) = e (ι l₁ y)) ∧
          (∀ l ≠ l₀, Disjoint (range (κ l)) (e '' (φ₁ '' collarShell))) ∧
          (RibbonPicture.ofGraph (Y l₁).graph).restrict (ψ₁ '' closedBall 0 4) = P₁.map ψ₁ ∧
          (RibbonPicture.ofGraph (Y l₁).graph).restrict (ψ₂ '' closedBall 0 4) = P₂.map ψ₂))
    {β q : ℂ}
    (hsum : ∀ {X Y₁ Y₂ : ColouredTriple r} {ψ₁ : E3 → Y₁.manifold.carrier}
      {ψ₂ : E3 → Y₂.manifold.carrier} {e₁ : Y₁.manifold.carrier → X.manifold.carrier}
      {e₂ : Y₂.manifold.carrier → X.manifold.carrier}, X.IsSphereSum Y₁ Y₂ ψ₁ ψ₂ e₁ e₂ t x →
      ConnectedSpace Y₁.manifold.carrier → ConnectedSpace Y₂.manifold.carrier →
      Y₁.IsCompatible → Y₂.IsCompatible →
      (RibbonPicture.ofGraph Y₁.graph).restrict (ψ₁ '' closedBall 0 4) = P₁.map ψ₁ →
      (RibbonPicture.ofGraph Y₂.graph).restrict (ψ₂ '' closedBall 0 4) = P₂.map ψ₂ →
      ∀ v, X.IsExtendedCGPInvariant v → q * v = v)
    (hself : ∀ {X Y : ColouredTriple r} {ψ₁ ψ₂ : E3 → Y.manifold.carrier}
      {e' : Y.manifold.carrier → X.manifold.carrier}, X.IsSelfSum Y ψ₁ ψ₂ e' t x →
      ConnectedSpace Y.manifold.carrier → Y.IsCompatible →
      (RibbonPicture.ofGraph Y.graph).restrict (ψ₁ '' closedBall 0 4) = P₁.map ψ₁ →
      (RibbonPicture.ofGraph Y.graph).restrict (ψ₂ '' closedBall 0 4) = P₂.map ψ₂ →
      ∀ (L' : C(Y.manifold.carrier, ℝ)) (G : C(X.manifold.carrier, {z : ℂ // z ≠ 0})),
      (∀ y ∉ ψ₁ '' closedBall 0 1 ∪ ψ₂ '' closedBall 0 1,
        (G (e' y) : ℂ) = Complex.exp (2 * π * Complex.I * L' y)) →
      (∀ v ∈ closedBall (0 : E3) 4, L' (ψ₁ v) = crossingStep ‖v‖ - 1) →
      (∀ w ∈ closedBall (0 : E3) 4, L' (ψ₂ w) = crossingStep (4 / max ‖w‖ 1)) →
      (∀ y, y ∉ ψ₁ '' closedBall 0 4 → y ∉ ψ₂ '' closedBall 0 4 → L' y = 0) →
      ∀ θ : singularHomology 1 ↥X.graph.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
      (∀ γ : C(Circle, ↥X.graph.imageᶜ), θ (loopHomologyClass γ) = X.omega (loopHomologyClass γ) +
        CircleWinding.turnDegree (-β)
          (CircleWinding.increment ((G.comp ⟨Subtype.val, continuous_subtype_val⟩).comp γ))) →
      ∀ v v', X.IsExtendedCGPInvariant v →
        ColouredTriple.IsExtendedCGPInvariant ⟨X.manifold, X.graph, X.isClosed, θ⟩ v' → v' = q * v)
    {hin hout hadm} {z z' : ℂ} (hz : M.IsZValue z)
    (hz' : (M.shiftAlong F (CircleWinding.turnDegree (-β)) hin hout hadm).IsZValue z') :
    z' = q * z := by
  set χ := CircleWinding.turnDegree (-β)
  set Mβ := M.shiftAlong F χ hin hout hadm
  obtain ⟨n', Y, ι, hD'⟩ : ∃ (n' : ℕ) (Y : Fin n' → ColouredTriple r)
      (ι : ∀ i, (Y i).manifold.carrier → M'.Carrier), M'.IsComponentDecomposition Y ι := by
    obtain ⟨n', Y, ι, hD, -⟩ := M'.exists_isComponentDecomposition
    exact ⟨n', Y, ι, hD⟩
  obtain ⟨n, Z, κ, l₀, hD, hcase⟩ := hcomp Y ι hD'
  choose j hj hjω using hD.2.2.2.2.2.2.2
  let w : ∀ i, singularHomology 1 ↥(Z i).graph.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) :=
    fun i ↦ (RelativeCohomologyOne.toHomologyHom (M.windingClass F χ)).comp
      (singularHomologyMap 1 (j i))
  let Zβ : Fin n → ColouredTriple r := fun i ↦
    ⟨(Z i).manifold, (Z i).graph, (Z i).isClosed, (Z i).omega + w i⟩
  have hDβ : Mβ.IsComponentDecomposition Zβ κ :=
    ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1, hD.2.2.2.2.2.1, hD.2.2.2.2.2.2.1,
      fun i ↦ ⟨j i, hj i, fun a ↦ by
        show (Z i).omega a + w i a =
          RelativeCohomologyOne.toHomologyHom (M.omega + M.windingClass F χ) _
        rw [map_add, hjω i a]
        rfl⟩⟩
  have hE := ColouredTriple.existsUnique_isExtendedCGPInvariant hr
  choose v hv using fun i ↦ (hE (Z i) (hD.connectedSpace i) (hD.isAdmissible i)).exists
  choose v' hv' using fun i ↦ (hE (Zβ i) (hDβ.connectedSpace i) (hDβ.isAdmissible i)).exists
  have huniq :=
    existsUnique_isZValue hE (ColouredTriple.IsExtendedCGPInvariant.of_isDiffeomorphic hr)
  obtain rfl := (huniq M).unique hz ⟨n, Z, κ, v, hD, hv, rfl⟩
  obtain rfl := (huniq Mβ).unique hz' ⟨n, Zβ, κ, v', hDβ, hv', rfl⟩
  have hsame : ∀ i, w i = 0 → v' i = v i := fun i hw ↦ by
    refine (hE (Z i) (hD.connectedSpace i) (hD.isAdmissible i)).unique ?_ (hv i)
    have h' := hv' i
    rwa [show Zβ i = Z i from
      congrArg (fun o ↦ (⟨_, _, (Z i).isClosed, o⟩ : ColouredTriple r)) (by
        rw [hw]
        exact add_zero (Z i).omega)] at h'
  suffices v' l₀ = q * v l₀ ∧ ∀ i ≠ l₀, v' i = v i by
    show cgpDelta r ^ M.weight * _ * cgpLambda r ^ (∑ i, (bettiNumber ℚ 1
      (Z i).manifold.carrier).toNat) * ∏ i, v' i = _
    rw [← Finset.mul_prod_erase _ v (Finset.mem_univ l₀),
      ← Finset.mul_prod_erase _ v' (Finset.mem_univ l₀), this.1,
      Finset.prod_congr rfl fun i hi ↦ this.2 i (Finset.ne_of_mem_erase hi)]
    ring
  rcases hcase with ⟨l₁, l₂, ψ₁, ψ₂, hl, hψ₁, hψ₂, ⟨e₁, e₂, hs⟩, hp₁, hp₂⟩ |
    ⟨l₁, ψ₁, ψ₂, hψ₁, hψ₂, ⟨e', hs, hκ⟩, hoff, hp₁, hp₂⟩
  · have hW : M.windingClass F χ = 0 := by
      refine h.windingClass_eq_zero hF hL₁ hL₂ hL₀ (hD'.isClopen_range l₁) ?_ ?_ β
      · rintro _ ⟨v, -, rfl⟩
        exact ⟨ψ₁ v, hψ₁ v⟩
      · refine disjoint_left.2 ?_
        rintro _ ⟨v, -, rfl⟩ ⟨y, hy⟩
        exact hl (hD'.eq_of_apply_eq (hy.trans (hψ₂ v).symm))
    have hw : ∀ i, w i = 0 := fun i ↦ AddMonoidHom.ext fun a ↦ by
      show RelativeCohomologyOne.toHomologyHom (M.windingClass F χ) _ = 0
      rw [hW, map_zero]
      rfl
    exact ⟨(hsame l₀ (hw l₀)).trans (hsum hs (hD'.connectedSpace _)
      (hD'.connectedSpace _) (hD'.isCompatible _) (hD'.isCompatible _) hp₁ hp₂ _ (hv l₀)).symm,
        fun i _ ↦ hsame i (hw i)⟩
  refine ⟨?_, fun i hi ↦ hsame i ?_⟩
  · have hmem₁ : ∀ y (c : ℝ), ι l₁ y ∈ φ₁ '' closedBall 0 c → y ∈ ψ₁ '' closedBall 0 c := by
      rintro y c ⟨v, hv, he⟩
      exact ⟨v, hv, hD'.injective l₁ ((hψ₁ v).trans he)⟩
    have hmem₂ : ∀ y (c : ℝ), ι l₁ y ∈ φ₂ '' closedBall 0 c → y ∈ ψ₂ '' closedBall 0 c := by
      rintro y c ⟨v, hv, he⟩
      exact ⟨v, hv, hD'.injective l₁ ((hψ₂ v).trans he)⟩
    refine hself hs (hD'.connectedSpace _) (hD'.isCompatible _) hp₁ hp₂ (L.comp ⟨ι l₁,
      (hD'.isLocalDiffeomorph l₁).contMDiff.continuous⟩)
      (F.comp ⟨κ l₀, (hD.isLocalDiffeomorph l₀).contMDiff.continuous⟩) (fun y hy ↦ ?_)
      (fun v hv ↦ ?_) (fun v hv ↦ ?_) (fun y h₁ h₂ ↦ hL₀ _ (mt (hmem₁ y 4) h₁) (mt (hmem₂ y 4) h₂))
      ((Z l₀).omega + w l₀) (fun γ ↦ ?_) _ _ (hv l₀) (hv' l₀)
    · show (F (κ l₀ (e' y)) : ℂ) = _
      rw [hκ y hy]
      exact hF _ fun hB ↦ hy (hB.imp (hmem₁ y 1) (hmem₂ y 1))
    · exact (congrArg L (hψ₁ v)).trans (hL₁ v hv)
    · exact (congrArg L (hψ₂ v)).trans (hL₂ v hv)
    · refine congrArg ((Z l₀).omega _ + ·) ?_
      show RelativeCohomologyOne.toHomologyHom (M.windingClass F χ)
        (singularHomologyMap 1 (j l₀) (loopHomologyClass γ)) = _
      rw [singularHomologyMap_loopHomologyClass, toHomologyHom_windingClass]
      congr 2
      exact ContinuousMap.ext fun s ↦ congrArg F (hj l₀ (γ s))
  · refine AddMonoidHom.ext fun a ↦ ?_
    have hm : MapsTo (j i) (∅ : Set _) (Subtype.val ⁻¹' M.basePoints) := mapsTo_empty _ _
    show RelativeCohomologyOne.toHomologyHom (M.windingClass F χ) _ = 0
    rw [← RelativeCohomologyOne.toHomologyHom_map (j i) hm, windingClass,
      CircleWinding.map_mk_logCocycle_eq_zero _ χ _ (j i) hm 0 (fun p ↦ ?_) fun _ _ ↦ rfl]
    · simp
    · show (F (j i p).1 : ℂ) = Complex.exp 0
      rw [hj, Complex.exp_zero]
      exact h.crossing_eq_one hF hL₁ hL₂ hL₀ (disjoint_left.1 (hoff i hi) ⟨p, rfl⟩)

end Canon.DecoratedCobordism

end
