import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.LegCongr
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.ShowsDrawing
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.TurnVector

/-!
# The curves of a turning family with turned frames

Where the squares are flat, a shell with turned frames turns the flat leg round the centre by the
whole turns times the shell. So at the end of the interval of a turning family the curves are those
of the second drawing at the separate time with the legs turned.

## Main statements

* `Canon.Skein.RibbonLevel.TurningFamily.legPoint_turned`: the turned legs.
* `Canon.Skein.RibbonLevel.TurningFamily.curve_turned`: the curves.
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff Real

namespace Canon.Skein.RibbonLevel

universe u v

open RibbonGraphCategory (cubePoint)
open CouponGraph (legArg)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y : SkeinObject V (𝓡 2) Plane} {T T' : SkeinDiagram X Y}

namespace TurningFamily

variable (F : TurningFamily T T') (S : F.graph.Shelling)

/-- The time of the turned frames and the separate one differ only in the shells. -/
theorem isLike : F.graph.IsLike (.inl 1) (.inr ()) := by
  have ht : turningPathTime (.inl 1) = turningPathTime (.inr ()) := by simp [turningPathTime]
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun c => ?_, fun c => ?_, fun c => ?_⟩
  · exact congrArg (F.path.loop i) ht
  · exact congrArg (F.path.edge i).curve ht
  · exact congrArg (F.path.edge i).velocity ht
  · exact congrArg (fun τ => F.path.square c τ squareMiddle) ht
  · funext q
    exact congrArg (fun τ => F.path.squareDeriv c τ (q + squareMiddle)) ht
  · show F.frames.frame c _ 0 = F.frames.frame c _ 0
    rw [F.frame_turned, F.frame_straight]
    simp [turnFrame, flatFrame]

/-- The turns round the coupon at a height parameter of the leg to a place. -/
def legAngle (p : Σ c, (T.graph.label c).Port) (σ : ℝ) : ℝ :=
  F.turns p.1 * shellTime (S.delta p.1) (S.eps p.1) (σ * (centredPlace (T.graph.label p.1) p.2).2)

/-- With flat squares the shell with turned frames turns the flat one. -/
theorem map_turned (c : Fin T.graph.numCoupons) {q : ℝ × ℝ} (hq : q ∈ centredSquare) (e : ℝ) :
    (F.graph.shell c).map (S.delta c) (S.eps c) (.inl 1) q =
        turnVector (F.turns c * shellTime (S.delta c) (S.eps c) q.2)
          ((F.graph.shell c).map (S.delta c) (S.eps c) (.inr ()) q) ∧
      (F.graph.shell c).mapDeriv (S.delta c) (S.eps c) (.inl 1) q (e, 0) =
        turnVector (F.turns c * shellTime (S.delta c) (S.eps c) q.2)
          ((F.graph.shell c).mapDeriv (S.delta c) (S.eps c) (.inr ()) q (e, 0)) := by
  have h1 : turningPathTime (.inl 1) = 1 := by simp [turningPathTime]
  have h1' : turningPathTime (.inr ()) = 1 := rfl
  have hm : squareMiddle ∈ Icc (0 : ℝ × ℝ) 1 := by
    simpa using add_squareMiddle_mem (CouponGraph.zero_mem_centredSquare)
  have hflat := F.isFlatSquare_end c
  have hsq : ∀ a, turningPathTime a = 1 → (F.graph.shell c).square a q =
      !₂[F.endWidth c * q.1, F.endHeight c * q.2, 0] := by
    intro a ha
    show F.path.square c (turningPathTime a) (q + squareMiddle) -
      F.path.square c (turningPathTime a) squareMiddle = _
    rw [ha, hflat.2.2 _ (add_squareMiddle_mem hq), hflat.2.2 _ hm]
    ext i; fin_cases i <;> simp [flatCoupon, squareMiddle] <;> ring
  have hD : ∀ a, turningPathTime a = 1 → (F.graph.shell c).squareDeriv a q (e, 0) =
      !₂[F.endWidth c * e, 0, 0] := by
    intro a ha
    show F.path.squareDeriv c (turningPathTime a) (q + squareMiddle) (e, 0) = _
    rw [hflat.deriv (add_squareMiddle_mem hq) (ha ▸ F.path.hasFDerivAt_square c _ _)]
    simp
  have e1 : (F.graph.shell c).frame (.inl 1) =
      turnFrame (F.turns c) (F.endWidth c) (F.endHeight c) :=
    F.frame_turned c
  have e2 : ∀ ρ, (F.graph.shell c).frame (.inr ()) ρ = flatFrame (F.endWidth c) (F.endHeight c) :=
    F.frame_straight c
  have hcos : Real.cos (2 * π * (F.turns c : ℝ)) = 1 := by
    rw [mul_comm]; exact Real.cos_int_mul_two_pi (F.turns c)
  have hsin : Real.sin (2 * π * (F.turns c : ℝ)) = 0 := by
    rw [mul_comm (2 * π), show (F.turns c : ℝ) * (2 * π) = ((2 * F.turns c : ℤ) : ℝ) * π by
      push_cast; ring]
    exact Real.sin_int_mul_pi _
  constructor
  · simp only [ShellData.map, ShellData.rest, hsq _ h1, hsq _ h1', e1, e2]
    ext i
    fin_cases i <;>
      simp [frameMap, turnFrame, flatFrame, turnVector, planeCoords, rotate, hcos, hsin] <;> ring_nf
  · simp only [ShellData.mapDeriv, ShellData.rest, hsq _ h1, hsq _ h1', hD _ h1, hD _ h1', e1, e2,
      zero_mul, zero_smul, add_zero, zero_add]
    ext i
    fin_cases i <;>
      simp [frameMap, turnFrame, flatFrame, turnVector, planeCoords, rotate, hcos, hsin] <;> ring_nf

variable {g g' : ℝ → TurningTime} (hg : Continuous g) (hg' : Continuous g') {s s' : ℝ}

/-- The turned leg is the flat one turned round the centre. -/
theorem legPoint_turned (p : Σ c, (T.graph.label c).Port) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    S.legPoint p (.inl 1) σ = F.graph.centre p.1 (.inr ()) + turnVector (F.legAngle S p σ)
      (S.legPoint p (.inr ()) σ - F.graph.centre p.1 (.inr ())) := by
  have hq : legArg (K := diagramStrands T) p σ ∈ centredSquare :=
    (CouponGraph.Shelling.legArg_mem (K := diagramStrands T) p hσ).1
  show F.graph.centre p.1 (.inl 1) + (F.graph.shell p.1).map _ _ _ (legArg (K := diagramStrands T)
    p σ) = _ + turnVector _ (F.graph.centre p.1 (.inr ()) + _ - _)
  rw [add_sub_cancel_left, (F.map_turned S p.1 hq 0).1, F.isLike.centre]
  rfl

lemma legAngle_one (p : Σ c, (T.graph.label c).Port) : F.legAngle S p 1 = F.turns p.1 := by
  have he := (S.isFine p.1).eps_lt
  rw [legAngle, shellTime_eq_one (S.isFine p.1).delta_pos (S.isFine p.1).eps_pos ?_, mul_one]
  rw [one_mul]
  simp only [centredPlace]
  split_ifs <;> nlinarith

/-- At the end of the interval a point on a leg is turned round the centre with its framing, and
every other point of the curves is the same as at the separate time. -/
theorem curve_turned (hs : g s = .inl 1) (hs' : g' s' = .inr ())
    (q : Fin T.graph.numLoops ⊕ Fin T.graph.numEdges) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∀ p, ∀ σ ∈ Icc (0 : ℝ) 1, ((S.family g' hg').curve q s' t).1 = S.legPoint p (.inr ()) σ →
        (S.family g hg).curve q s t =
          (F.graph.centre p.1 (.inr ()) + turnVector (F.legAngle S p σ)
              (((S.family g' hg').curve q s' t).1 - F.graph.centre p.1 (.inr ())),
            turnVector (F.legAngle S p σ) ((S.family g' hg').curve q s' t).2)) ∧
      ((∀ p, ∀ σ ∈ Icc (0 : ℝ) 1, ((S.family g' hg').curve q s' t).1 ≠ S.legPoint p (.inr ()) σ) →
        (S.family g hg).curve q s t = (S.family g' hg').curve q s' t) := by
  rcases q with i | i
  · have e : (S.family g hg).curve (.inl i) s t = (S.family g' hg').curve (.inl i) s' t := by
      show F.graph.loop i (g s) t = F.graph.loop i (g' s') t
      rw [hs, hs', F.isLike.loop]
    refine ⟨fun p σ hσ h => absurd h.symm ?_, fun _ => e⟩
    show S.legPoint p (.inr ()) σ ≠ (F.graph.loop i (g' s') t).1
    rw [hs']
    exact S.legPoint_ne_loop p _ hσ i t
  show (∀ p, ∀ σ ∈ Icc (0 : ℝ) 1, ((S.fullArc i).curve (g' s') t).1 = _ →
    (S.fullArc i).curve (g s) t = (_ + turnVector _ (((S.fullArc i).curve (g' s') t).1 - _),
      turnVector _ ((S.fullArc i).curve (g' s') t).2)) ∧
    ((∀ p, ∀ σ ∈ Icc (0 : ℝ) 1, ((S.fullArc i).curve (g' s') t).1 ≠ _) →
      (S.fullArc i).curve (g s) t = (S.fullArc i).curve (g' s') t)
  rw [hs, hs']
  rcases S.fullArc_congr F.isLike i ht with ⟨p, σ, hσ, e, hx, hx'⟩ | ⟨u, hu, hx, hx'⟩
  · refine ⟨fun p' σ' hσ' h => ?_, fun h => absurd (congrArg Prod.fst hx') (h p σ hσ)⟩
    have hq : legArg (K := diagramStrands T) p σ ∈ centredSquare :=
      (CouponGraph.Shelling.legArg_mem (K := diagramStrands T) p hσ).1
    have hsame : p'.1 = p.1 ∧ F.legAngle S p' σ' = F.legAngle S p σ := by
      rcases S.legPoint_inj p p' (.inr ()) hσ hσ' (by rw [← h, hx']) with
        ⟨rfl, rfl⟩ | ⟨hc, rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · refine ⟨hc.symm, ?_⟩
        simp [legAngle, shellTime, hc]
    rw [hsame.1, hsame.2, hx, hx', F.legPoint_turned S p hσ]
    exact Prod.ext rfl (F.map_turned S p.1 hq e).2
  · refine ⟨fun p σ hσ h => ?_, fun _ => hx.trans hx'.symm⟩
    rw [hx'] at h ⊢
    obtain rfl : σ = 1 := by
      by_contra hne
      exact S.legPoint_ne_edge p _ ⟨hσ.1, hσ.2.lt_of_ne hne⟩ i hu
        (by rw [← h, F.isLike.curve i])
    rw [hx, F.legAngle_one, turnVector_intCast, turnVector_intCast, add_sub_cancel]

end TurningFamily

end Canon.Skein.RibbonLevel

end
