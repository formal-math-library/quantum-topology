/-
Deck transformations of lifts of curves: classes, roots and common powers.
-/
import Canon.Bridge.Proofs.Surface.OfType
import Canon.Bridge.Proofs.Surface.CurveGraph.MinimalPosition
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveCentraliser
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HomTwoCard
import Canon.Surface.ConjugacyProblem.Proofs.Lengths.DeckClass

/-!
# Deck transformations of lifts of curves

Loops with lifts moved by one deck transformation are freely homotopic, so a simple closed curve
with a lift moved by another transformation than the identity carries a class.  On a surface of
genus at least two the transformation of such a lift is no proper power, and two curves whose
transformations have a common power other than the identity are homotopic up to direction.

## Main results

* `NormalSurfaces.Conjugacy.loopHomotopic_of_deck`
* `NormalSurfaces.Conjugacy.MarkedSurface.exists_carries_of_deck`
* `NormalSurfaces.Conjugacy.MarkedSurface.isHomotopicTo_of_zpow_eq`
-/

noncomputable section

open Set Function Topology Canon Surface
open scoped Manifold ContDiff
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy

section Covering

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] {p : E → X}

omit [TopologicalSpace X] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- The projection of a path moved by a period has period one. -/
theorem periodic_proj {g : Canon.deckTransformations p} {γ : ℝ → E}
    (hγ : ∀ t, γ (t + 1) = g • γ t) :
    Periodic (fun t => p (γ t)) 1 := fun t => by
  show p (γ (t + 1)) = p (γ t)
  rw [hγ]
  exact g.2 _

/-- **Loops with lifts moved alike are freely homotopic.** -/
theorem loopHomotopic_of_deck (hp : IsCoveringMap p) {γ δ : C(ℝ, E)}
    {g : Canon.deckTransformations p} (hγ : ∀ t, γ (t + 1) = g • γ t)
    (hδ : ∀ t, δ (t + 1) = g • δ t) :
    LoopHomotopic (fun t => p (γ t)) fun t => p (δ t) := by
  obtain ⟨Φ, hΦ⟩ := exists_deckEquiv hp (γ 0)
  obtain ⟨H, hH, hH0, hH1⟩ := (hΦ γ g hγ).exists_homotopy (hΦ δ g hδ) (periodic_proj hγ)
    (periodic_proj hδ)
  exact ⟨H, H.continuous, hH0 0 le_rfl, hH1 1 le_rfl, hH⟩

omit [TopologicalSpace X] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- A lift moved by a power runs along the lift moved by one period, the parameter scaled. -/
theorem lift_scaled {γ : C(ℝ, E)} {g : Canon.deckTransformations p} (hg : ∀ t, γ (t + 1) = g • γ t)
    (n : ℤ) : ∀ t, γ ((n : ℝ) * (t + 1)) = g ^ n • γ (n * t) := fun t => by
  rw [mul_add, mul_one, Canon.deckTransformations_apply_add_int g hg]

end Covering

namespace MarkedSurface

variable {G : ℕ} (M : MarkedSurface G) {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] {p : E → M.carrier}

/-- The closed oriented surface under a marked one, with a count of homomorphisms to `ℤ/2`. -/
theorem exists_closedOriented : ∃ o : ManifoldOrientation (𝓡 2) M.carrier,
    homTwoCard ({ carrier := M.carrier, orientation := o } : ClosedOrientedManifold 2).carrier =
      2 ^ (2 * G) := by
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨φ, -⟩ := Canon.StandardSurface.exists_diffeomorph_of_isSurfaceOfType
    ({ carrier := M.carrier, orientation := o } : ClosedOrientedManifold 2)
    (Surface.IsOfType.isSurfaceOfType M.isOfType)
  exact ⟨o, (Canon.homTwoCard_congr φ.toHomeomorph).trans
    (Canon.StandardSurface.homTwoCard_surface G)⟩

/-- A curve with a lift moved by another transformation than the identity carries a class. -/
theorem exists_carries_of_deck (hp : IsCoveringMap p) {s : SimpleClosedCurve (𝓡 2) M.carrier}
    {γ : C(ℝ, E)} {g : Canon.deckTransformations p} (hγ : ∀ t, p (γ t) = s t)
    (hg : ∀ t, γ (t + 1) = g • γ t) (hg1 : g ≠ 1) : ∃ z : M.Curve, M.Carries s z.1 := by
  obtain ⟨Φ, hΦ⟩ := exists_deckEquiv hp (γ 0)
  let c : Path (p (γ 0)) M.base := PathConnectedSpace.somePath _ _
  set e := FundamentalGroup.fundamentalGroupMulEquivOfPath c
  obtain ⟨y, hy⟩ := M.marking.surjective (MulOpposite.op (e (Φ g).unop))
  have helt : M.elt y = e (Φ g).unop := by rw [elt, hy, MulOpposite.unop_op]
  have hrep : LoopRepresents s.toFun (M.elt y) := by
    rw [helt, show s.toFun = fun t => p (γ t) from funext fun t => (hγ t).symm]
    exact (hΦ γ g hg).mulEquivOfPath c
  have hy1 : y ≠ 1 := fun h => hg1 <| by
    rw [← M.elt_eq_one_iff, helt, map_eq_one_iff _ e.injective, MulOpposite.unop_eq_one_iff,
      map_eq_one_iff _ Φ.injective] at h
    exact h
  exact ⟨⟨elementClass y, s, y, hy1, rfl, hrep⟩, y, hy1, rfl, hrep⟩

variable {a b : SimpleClosedCurve (𝓡 2) M.carrier} {A B : C(ℝ, E)}
  {g h : Canon.deckTransformations p}

/-- The transformation of a lift of a simple curve is no proper power. -/
theorem natAbs_eq_one_of_deck_zpow (hp : IsCoveringMap p)
    (ha : ∀ z, ¬ LoopHomotopic a.toFun fun _ => z) (hA : ∀ t, p (A t) = a t)
    (hg : ∀ t, A (t + 1) = g • A t) {d : Canon.deckTransformations p} {n : ℤ} (hn : d ^ n = g) :
    n.natAbs = 1 := by
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨Φ, hΦ⟩ := exists_deckEquiv hp (A 0)
  have hrep : LoopRepresents a.toFun (Φ g).unop := by
    rw [show a.toFun = fun t => p (A t) from funext fun t => (hA t).symm]
    exact hΦ A g hg
  obtain ⟨ℓ, q, hℓ, he⟩ := hrep
  set e := FundamentalGroup.fundamentalGroupMulEquivOfPath q with hedef
  have hne : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ) ≠ 1 := fun h1 => by
    obtain ⟨K⟩ := Path.Homotopic.Quotient.eq.1 (congrArg FundamentalGroup.toPath h1 :
      Path.Homotopic.Quotient.mk ℓ = Path.Homotopic.Quotient.mk (Path.refl _))
    refine ha (a 0) (loopHomotopic_of_homotopy a.periodic (fun _ => rfl) K K.continuous
      (fun u => by rw [Path.Homotopy.source, Path.Homotopy.target])
      (fun t => (K.apply_zero t).trans (hℓ t)) fun t => (K.apply_one t).trans rfl)
  refine a.natAbs_eq_one_of_zpow_eq o ℓ hℓ hne (d := e (Φ d).unop) (n := n) ?_
  rw [← map_zpow, ← MulOpposite.unop_zpow, ← map_zpow, hn, he, hedef]
  simp only [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  show FundamentalGroup.fromPath _ = _
  congr 1
  simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

/-- **Common powers.**  Curves whose transformations have a common power other than the identity
are homotopic up to direction. -/
theorem isHomotopicTo_of_zpow_eq (hp : IsCoveringMap p)
    (ha : ∀ z, ¬ LoopHomotopic a.toFun fun _ => z)
    (hb : ∀ z, ¬ LoopHomotopic b.toFun fun _ => z) (hA : ∀ t, p (A t) = a t)
    (hg : ∀ t, A (t + 1) = g • A t) (hB : ∀ t, p (B t) = b t)
    (hh : ∀ t, B (t + 1) = h • B t) {n k : ℤ} (hk : k ≠ 0) (hnk : g ^ n = h ^ k) :
    a.IsHomotopicTo b := by
  obtain ⟨o, hcard⟩ := M.exists_closedOriented
  let S : ClosedOrientedManifold 2 := { carrier := M.carrier, orientation := o }
  have : ConnectedSpace S.carrier := inferInstanceAs (ConnectedSpace M.carrier)
  have hna := exists_not_commute_of_four_lt_homTwoCard (M := S.carrier) S.orientation (by
    rw [hcard]
    calc 4 < 2 ^ 4 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by have := M.two_le; omega)) (p (A 0))
  have : SecondCountableTopology M.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) M.carrier
  obtain ⟨-, hfree⟩ := isMulTorsionFree_and_noncommutingPairsFree_of_surface (I := 𝓡 2)
    finrank_euclideanSpace_fin (fun _ => BoundarylessManifold.isInteriorPoint) o (p (A 0))
  obtain ⟨Φ, -⟩ := exists_deckEquiv hp (A 0)
  set u := (Φ g).unop with hu
  set v := (Φ h).unop with hv
  have huv : u ^ n = v ^ k := by
    rw [hu, hv, ← MulOpposite.unop_zpow, ← MulOpposite.unop_zpow, ← map_zpow, ← map_zpow, hnk]
  have hcomm : Commute u v := by
    by_contra hne
    have hw : FreeGroup.of (0 : Fin 2) ^ n = FreeGroup.of (1 : Fin 2) ^ k :=
      hfree u v hne (by simp [map_zpow, huv])
    have := congrArg (fun w => (FreeGroup.lift
      (Pi.mulSingle (1 : Fin 2) (Multiplicative.ofAdd (1 : ℤ))) w).toAdd) hw
    simp at this
    exact hk this.symm
  obtain ⟨d, ⟨i, hi⟩, ⟨j, hj⟩⟩ := inCyclic_of_commute_of_not_commute (S := S) hna hcomm
  obtain ⟨D, hD⟩ := Φ.surjective (MulOpposite.op d)
  have hDi : D ^ i = g := Φ.injective (MulOpposite.unop_injective
    (by rw [map_zpow, MulOpposite.unop_zpow, hD]; exact hi))
  have hDj : D ^ j = h := Φ.injective (MulOpposite.unop_injective
    (by rw [map_zpow, MulOpposite.unop_zpow, hD]; exact hj))
  have hi1 := M.natAbs_eq_one_of_deck_zpow hp ha hA hg hDi
  have hj1 := M.natAbs_eq_one_of_deck_zpow hp hb hB hh hDj
  refine ⟨((i * j : ℤ) : ℝ), ?_, ?_⟩
  · rcases Int.natAbs_eq i with hi' | hi' <;> rcases Int.natAbs_eq j with hj' | hj' <;>
      rw [hi', hj', hi1, hj1] <;> simp
  have hgh : h ^ (i * j) = g := by
    rw [← hDj, ← zpow_mul, ← hDi]
    rcases Int.natAbs_eq j with hj' | hj' <;> rw [hj', hj1] <;> simp
  have hscaled := lift_scaled hh (i * j)
  rw [hgh] at hscaled
  let B' : C(ℝ, E) := ⟨fun t => B (((i * j : ℤ) : ℝ) * t), by fun_prop⟩
  have e : LoopHomotopic (fun t => p (A t)) fun t => p (B' t) :=
    loopHomotopic_of_deck hp hg hscaled
  rwa [show (fun t => p (A t)) = a.toFun from funext hA,
    show (fun t => p (B' t)) = fun t => b.toFun (((i * j : ℤ) : ℝ) * t) from
      funext fun t => hB _] at e

end MarkedSurface

end NormalSurfaces.Conjugacy

end
