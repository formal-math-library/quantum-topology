import Canon.Other.Proofs.Lemmas.StableHomotopy.EquatorModel
import Canon.Other.Proofs.Lemmas.StableHomotopy.StageLift

/-!
# The loops of the equator are a stable equivalence

One stage later the loops of the equator are inverted by taking the new axis as the unit vector.
One composite is the suspension. The other is homotopic to the reversed suspension by turning the
plane of the unit vector and the new axis.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory OnePoint Topology
open scoped unitInterval

variable {κ : Type} [Fintype κ] {k : ℕ}

namespace UnitVector

/-- The new first axis as a unit vector. -/
def axis : UnitVector (k + 1) := ⟨Pi.single 0 1, by simp⟩

theorem raise_dotProduct_axis (v : UnitVector k) :
    v.raise.1 ⬝ᵥ (axis : UnitVector (k + 1)).1 = 0 := by
  simp [axis, raise]

end UnitVector

/-- The rotation, at the stage `r`, of the plane of a unit vector and the new axis. -/
def axisTurn (r : I) (v : UnitVector k) : (Fin (k + 1) → ℝ) →ₗ[ℝ] Fin (k + 1) → ℝ :=
  planeRotation (Real.cos (r * (Real.pi / 2))) (Real.sin (r * (Real.pi / 2))) v.raise.1
    UnitVector.axis.1

theorem axisTurn_dotProduct (r : I) (v : UnitVector k) (w w' : Fin (k + 1) → ℝ) :
    axisTurn r v w ⬝ᵥ axisTurn r v w' = w ⬝ᵥ w' :=
  planeRotation_dotProduct (Real.cos_sq_add_sin_sq _) v.raise.2 UnitVector.axis.2
    v.raise_dotProduct_axis w w'

theorem continuous_axisTurn :
    Continuous fun p : (I × UnitVector k) × (Fin (k + 1) → ℝ) => axisTurn p.1.1 p.1.2 p.2 := by
  have ha : Continuous fun p : (I × UnitVector k) × (Fin (k + 1) → ℝ) =>
      (p.1.1 : ℝ) * (Real.pi / 2) :=
    ((continuous_subtype_val.comp continuous_fst).comp continuous_fst).mul continuous_const
  exact (continuous_planeRotation UnitVector.axis.1).comp
    (f := fun p : (I × UnitVector k) × (Fin (k + 1) → ℝ) =>
      ((Real.cos ((p.1.1 : ℝ) * (Real.pi / 2)), Real.sin ((p.1.1 : ℝ) * (Real.pi / 2)),
        p.1.2.raise.1), p.2))
    (((Real.continuous_cos.comp ha).prodMk ((Real.continuous_sin.comp ha).prodMk
      (continuous_subtype_val.comp (UnitVector.continuous_raise.comp
        (continuous_snd.comp continuous_fst))))).prodMk continuous_snd)

theorem axisTurn_zero (v : UnitVector k) (w : Fin (k + 1) → ℝ) : axisTurn 0 v w = w := by
  simp [axisTurn, planeRotation_one_zero]

theorem axisTurn_one (v : UnitVector k) (w : Fin (k + 1) → ℝ) :
    axisTurn 1 v w = w + (-(w ⬝ᵥ v.raise.1) - w ⬝ᵥ UnitVector.axis.1) • v.raise.1 +
      (w ⬝ᵥ v.raise.1 - w ⬝ᵥ UnitVector.axis.1) • UnitVector.axis.1 := by
  simp [axisTurn, planeRotation_apply, sub_eq_add_neg]

/-- The turned unit vector. -/
def turnedVector (r : I) (v : UnitVector k) : UnitVector (k + 1) :=
  ⟨axisTurn r v v.raise.1, (axisTurn_dotProduct r v _ _).trans v.raise.2⟩

theorem continuous_turnedVector :
    Continuous fun p : I × UnitVector k => turnedVector p.1 p.2 :=
  ((continuous_axisTurn.comp (f := fun p : I × UnitVector k => (p, p.2.raise.1))
    (continuous_id.prodMk (continuous_subtype_val.comp
      (UnitVector.continuous_raise.comp continuous_snd))))).subtype_mk _

theorem turnedVector_one (v : UnitVector k) : turnedVector 1 v = UnitVector.axis := by
  refine Subtype.ext ?_
  show axisTurn 1 v v.raise.1 = _
  simp [axisTurn_one, v.raise.2, v.raise_dotProduct_axis]

/-- The rotation in the auxiliary coordinates of the ambient space. -/
def ambientTurn (r : I) (v : UnitVector k) (w : Ambient κ (k + 1)) : Ambient κ (k + 1) :=
  Sum.elim (w ∘ Sum.inl) (axisTurn r v (w ∘ Sum.inr))

theorem ambientTurn_dotProduct (r : I) (v : UnitVector k) (w : Ambient κ (k + 1)) :
    ambientTurn r v w ⬝ᵥ ambientTurn r v w = w ⬝ᵥ w := by
  obtain ⟨z, y, rfl⟩ : ∃ z y, Sum.elim z y = w := ⟨_, _, Sum.elim_comp_inl_inr w⟩
  simp [ambientTurn, sumElim_dotProduct_sumElim, axisTurn_dotProduct]

omit [Fintype κ] in
theorem continuous_ambientTurn :
    Continuous fun p : (I × UnitVector k) × Ambient κ (k + 1) =>
      ambientTurn p.1.1 p.1.2 p.2 := by
  refine continuous_pi fun a => ?_
  rcases a with a | a
  · simp only [ambientTurn, Sum.elim_inl, Function.comp_apply]
    exact (continuous_apply (Sum.inl a)).comp continuous_snd
  · simp only [ambientTurn, Sum.elim_inr]
    exact (continuous_apply a).comp (continuous_axisTurn.comp
      (f := fun p : (I × UnitVector k) × Ambient κ (k + 1) => (p.1, p.2 ∘ Sum.inr))
      (continuous_fst.prodMk (continuous_pi fun i =>
        (continuous_apply (Sum.inr i)).comp continuous_snd)))

omit [Fintype κ] in
theorem ambientTurn_zero (v : UnitVector k) (w : Ambient κ (k + 1)) : ambientTurn 0 v w = w := by
  simp [ambientTurn, axisTurn_zero]

/-- The last coordinate read as the first one. -/
def equatorUnshear (w : Ambient κ (1 + k)) : Ambient κ (k + 1) :=
  fun a => w (a.map id fun i => Fin.cast (Nat.add_comm k 1) (lastFirst k i))

theorem equatorUnshear_dotProduct (w : Ambient κ (1 + k)) :
    equatorUnshear w ⬝ᵥ equatorUnshear w = w ⬝ᵥ w :=
  (Equiv.sumCongr (Equiv.refl κ) ((lastFirst k).trans (finCongr (Nat.add_comm k 1)))).sum_comp
    fun a => w a * w a

omit [Fintype κ] in
theorem continuous_equatorUnshear : Continuous (equatorUnshear : Ambient κ (1 + k) → _) :=
  continuous_pi fun _ => continuous_apply _

/-- A point of the coordinates as a point of the equator one stage later, over the new axis. -/
def equatorLift (p : OnePoint (Ambient κ (1 + k))) : OnePoint (EquatorPoint κ (k + 1)) :=
  pairPoint (UnitVector.axis, OnePoint.map equatorUnshear p)

theorem continuous_equatorLift :
    Continuous (equatorLift : OnePoint (Ambient κ (1 + k)) → _) := by
  have h := continuous_onePointMap_of_dotProduct (X := PUnit.{1})
    (F := fun _ => (equatorUnshear : Ambient κ (1 + k) → Ambient κ (k + 1)))
    (continuous_equatorUnshear.comp continuous_snd) fun _ => equatorUnshear_dotProduct
  exact continuous_pairPoint.comp (continuous_const.prodMk
    (h.comp ((continuous_const (y := PUnit.unit)).prodMk continuous_id)))

omit [Fintype κ] in
theorem equatorShear_axis (b : ℝ) (w : Ambient κ (1 + k)) :
    equatorShear UnitVector.axis ((splitFirst (k + 1)).symm (b, equatorUnshear w)) =
      (splitFirst (1 + k)).symm (b, w) := by
  funext a
  rcases a with a | a
  · rfl
  · simp only [equatorShear, splitFirst, Homeomorph.homeomorph_mk_coe_symm, Equiv.coe_fn_symm_mk,
      Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inr, Fin.tail_cons, Fin.cons_zero]
    generalize hj : Fin.cast (Nat.add_comm 1 (k + 1)) a = j
    obtain rfl : a = Fin.cast (Nat.add_comm (k + 1) 1) j := by subst hj; simp
    induction j using Fin.lastCases with
    | last =>
      simp [UnitVector.axis, equatorUnshear]
      rw [show Fin.last (1 + k) = (Fin.cast (Nat.add_comm k 1) (Fin.last k)).succ from
        Fin.ext (by simp; omega), Fin.cons_succ]
      rfl
    | cast j =>
      induction j using Fin.cases with
      | zero => simp [UnitVector.axis, equatorUnshear]
      | succ j =>
        simp [UnitVector.axis, equatorUnshear]
        rw [Fin.succ_castSucc, Fin.snoc_castSucc]
        simp [equatorUnshear]

omit [Fintype κ] in
theorem equatorUnshear_shear (v : UnitVector k) (a : ℝ) (w : Ambient κ k) :
    equatorUnshear (equatorShear v ((splitFirst k).symm (a, w))) =
      ambientTurn 1 v ((splitFirst k).symm (-a, w)) := by
  funext i
  rcases i with i | i
  · rfl
  · induction i using Fin.cases with
    | zero =>
      simp [equatorUnshear, equatorShear, ambientTurn, axisTurn_one, splitFirst, UnitVector.raise,
        UnitVector.axis, dotProduct, Fin.sum_univ_succ]
    | succ i =>
      simp [equatorUnshear, equatorShear, ambientTurn, axisTurn_one, splitFirst, UnitVector.raise,
        UnitVector.axis, dotProduct, Fin.sum_univ_succ]
      exact Or.inl (by ring)

/-- The turned suspension of a point of the equator, at the stage and time `s`. -/
def equatorSweep (s : I × I) (q : UnitVector k × OnePoint (Ambient κ k)) :
    OnePoint (EquatorPoint κ (k + 1)) :=
  pairPoint (turnedVector s.1 q.1,
    OnePoint.map (ambientTurn s.1 q.1) (suspendVector k (σ s.2, q.2)))

omit [Fintype κ] in
theorem equatorSweep_collapse (s : I × I) (v : UnitVector k) (y : OnePoint (Ambient κ k))
    (h : s.2 = 0 ∨ s.2 = 1 ∨ y = ∞) : equatorSweep s (v, y) = ∞ := by
  have h' : σ s.2 = 0 ∨ σ s.2 = 1 ∨ y = ∞ := by
    rcases h with h | h | h
    · simp [h]
    · simp [h]
    · exact Or.inr (Or.inr h)
  simp [equatorSweep, suspendVector_collapse k _ y h']

theorem continuous_equatorSweep :
    Continuous (Function.uncurry
      (equatorSweep : I × I → UnitVector k × OnePoint (Ambient κ k) → _)) := by
  have hm := continuous_onePointMap_of_dotProduct
    (F := fun (x : I × UnitVector k) (w : Ambient κ (k + 1)) => ambientTurn x.1 x.2 w)
    continuous_ambientTurn fun x w => ambientTurn_dotProduct x.1 x.2 w
  have hr : Continuous fun p : (I × I) × (UnitVector k × OnePoint (Ambient κ k)) =>
      (p.1.1, p.2.1) :=
    (continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)
  have hs : Continuous fun p : (I × I) × (UnitVector k × OnePoint (Ambient κ k)) =>
      suspendVector k (σ p.1.2, p.2.2) :=
    (continuous_suspendVector k).comp
      (f := fun p : (I × I) × (UnitVector k × OnePoint (Ambient κ k)) => (σ p.1.2, p.2.2))
      ((unitInterval.continuous_symm.comp (continuous_snd.comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_snd))
  have hu : Continuous fun p : (I × I) × (UnitVector k × OnePoint (Ambient κ k)) =>
      OnePoint.map (ambientTurn p.1.1 p.2.1) (suspendVector k (σ p.1.2, p.2.2)) :=
    hm.comp (f := fun p : (I × I) × (UnitVector k × OnePoint (Ambient κ k)) =>
      ((p.1.1, p.2.1), suspendVector k (σ p.1.2, p.2.2))) (hr.prodMk hs)
  refine (continuous_pairPoint.comp ((continuous_turnedVector.comp hr).prodMk hu)).congr
    fun p => ?_
  simp only [Function.comp_apply, Function.uncurry, equatorSweep]

/-- The homotopy from the reversed suspension of the equator to the lift of its loops. -/
def equatorHomotopy (κ : Type) [Fintype κ] (k : ℕ) :
    C(I × I × OnePoint (EquatorPoint κ k), OnePoint (EquatorPoint κ (k + 1))) :=
  ⟨fun p => collapseLift (equatorSweep (p.1, p.2.1)) ∞ p.2.2,
    (continuous_collapseLift_param continuous_equatorSweep
      fun s v => equatorSweep_collapse s v ∞ (.inr (.inr rfl))).comp
      ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd))⟩

theorem equatorHomotopy_zero (t : I) (p : OnePoint (EquatorPoint κ k)) :
    equatorHomotopy κ k (0, t, p) = suspendEquator (σ t, p) := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe q =>
    obtain ⟨v, y⟩ := q
    show equatorSweep (0, t) (v, (y : OnePoint (Ambient κ k))) =
      pairPoint (v.raise, suspendVector k (σ t, (y : OnePoint (Ambient κ k))))
    refine congrArg pairPoint (Prod.ext (Subtype.ext (axisTurn_zero v v.raise.1)) ?_)
    generalize suspendVector k (σ t, (y : OnePoint (Ambient κ k))) = u
    induction u using OnePoint.rec with
    | infty => rfl
    | coe u => exact congrArg OnePoint.some (ambientTurn_zero v u)

theorem equatorHomotopy_one (t : I) (p : OnePoint (EquatorPoint κ k)) :
    equatorHomotopy κ k (1, t, p) =
      equatorLift (collapseLift equatorPath (Path.refl _) p t) := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe q =>
    obtain ⟨v, y⟩ := q
    show equatorSweep (1, t) (v, (y : OnePoint (Ambient κ k))) =
      equatorLift (equatorLoopPoint ((v, (y : OnePoint (Ambient κ k))), t))
    rcases intervalChart_cases t with rfl | rfl | ⟨a, rfl⟩
    · rw [equatorSweep_collapse _ _ _ (.inl rfl), equatorLoopPoint_collapse _ _ _ (.inl rfl)]
      rfl
    · rw [equatorSweep_collapse _ _ _ (.inr (.inl rfl)),
        equatorLoopPoint_collapse _ _ _ (.inr (.inl rfl))]
      rfl
    · simp [equatorSweep, equatorLift, equatorLoopPoint, turnedVector_one, ← intervalChart_neg,
        suspendVector_chart, equatorUnshear_shear]

theorem equatorLoopPoint_lift (t : I) (p : OnePoint (Ambient κ (1 + k))) :
    collapseLift equatorPath (Path.refl _) (equatorLift p) t = suspendVector (1 + k) (t, p) := by
  induction p using OnePoint.rec with
  | infty => exact (suspendVector_collapse (1 + k) t ∞ (.inr (.inr rfl))).symm
  | coe w =>
    show equatorLoopPoint ((UnitVector.axis, ((equatorUnshear w : Ambient κ (k + 1)) :
      OnePoint (Ambient κ (k + 1)))), t) = _
    rcases intervalChart_cases t with rfl | rfl | ⟨b, rfl⟩
    · rw [equatorLoopPoint_collapse _ _ _ (.inl rfl), suspendVector_collapse _ 0 _ (.inl rfl)]
    · rw [equatorLoopPoint_collapse _ _ _ (.inr (.inl rfl)),
        suspendVector_collapse _ 1 _ (.inr (.inl rfl))]
    · simp [equatorLoopPoint, suspendVector_chart, equatorShear_axis]

/-- The loops of the equator are a stable equivalence. -/
theorem stableEquivalences_equatorLoop (κ : Type) [Fintype κ] :
    stableEquivalences (equatorLoop κ).hom := by
  refine Spectrum.stableEquivalences_of_stageLift (equatorLoopHom κ)
    (fun q => ⟨equatorLift, continuous_equatorLift⟩) (fun q => rfl)
    (fun q p t => equatorLoopPoint_lift t p) (fun q => equatorHomotopy κ q)
    (fun q t p => equatorHomotopy_zero t p) (fun q t p => equatorHomotopy_one t p)
    fun q r t p h => ?_
  change OnePoint (EquatorPoint κ q) at p
  induction p using OnePoint.rec with
  | infty => rfl
  | coe x =>
    exact equatorSweep_collapse (r, t) x.1 (x.2 : OnePoint (Ambient κ q))
      (h.imp_right (Or.imp_right fun e => absurd e (coe_ne_infty x)))

end StableHomotopy

end Canon

end
