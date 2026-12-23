import Canon.Other.Proofs.Lemmas.StableHomotopy.CofibreBoundary

/-!
# Homotopies in a mapping cone

The image of a collapse under the map contracts, and pushing the cone coordinate into the
suspension coordinate turns a loop of the cone with null collapse into one of the target. These
are the homotopies behind the exactness of the cone sequence on stable homotopy.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

namespace Spectrum

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy

variable {E F : Spectrum} {n m : ℕ}

/-- A real number as a time, cut off at the ends of the interval. -/
def timeOf (r : ℝ) : I := Set.projIcc 0 1 zero_le_one r

@[fun_prop]
theorem continuous_timeOf : Continuous timeOf :=
  (continuous_projIcc : Continuous (Set.projIcc (0 : ℝ) 1 zero_le_one))

theorem timeOf_of_le {r : ℝ} (h : r ≤ 0) : timeOf r = 0 := Set.projIcc_of_le_left _ h

theorem timeOf_of_ge {r : ℝ} (h : 1 ≤ r) : timeOf r = 1 := Set.projIcc_of_right_le _ h

@[simp]
theorem timeOf_coe (t : I) : timeOf t = t := Set.projIcc_val _ _

/-- The first half of the interval, stretched. -/
def firstHalf : C(I, I) := ⟨fun t => timeOf (2 * t), by fun_prop⟩

/-- The second half of the interval, stretched. -/
def secondHalf : C(I, I) := ⟨fun t => timeOf (2 * t - 1), by fun_prop⟩

theorem firstHalf_of_ge {t : I} (h : 1 / 2 ≤ (t : ℝ)) : firstHalf t = 1 :=
  timeOf_of_ge (by linarith)

theorem secondHalf_of_le {t : I} (h : (t : ℝ) ≤ 1 / 2) : secondHalf t = 0 :=
  timeOf_of_le (by linarith)

@[simp]
theorem firstHalf_zero : firstHalf 0 = 0 := timeOf_of_le (by simp)

@[simp]
theorem firstHalf_one : firstHalf 1 = 1 := firstHalf_of_ge (by norm_num)

@[simp]
theorem secondHalf_zero : secondHalf 0 = 0 := secondHalf_of_le (by norm_num)

@[simp]
theorem secondHalf_one : secondHalf 1 = 1 := timeOf_of_ge (by norm_num)

/-- A loop as a loop in the next level along the adjoint structure map and a change of time. -/
def adjointLoop (E : Spectrum) (τ : C(I, I)) (hτ : ∀ t, t = 0 ∨ t = 1 → τ t = 0 ∨ τ t = 1)
    (g : Ω^ (Fin m) (E.space n) (E.base n)) :
    Ω^ (Fin (m + 1)) (E.space (1 + n)) (E.base (1 + n)) :=
  ⟨(E.levelCast (Nat.add_comm n 1)).comp (E.timedLoop
      ⟨fun t => flipTime n (τ t), (continuous_flipTime n).comp τ.continuous⟩
      (fun t ht => flipTime_ends n (hτ t ht)) g).1,
    fun y hy => (congrArg (E.levelCast _) ((E.timedLoop _ _ g).2 y hy)).trans (E.levelCast_base _)⟩

/-- A loop carried to the next level along the adjoint structure map has the same class up to
sign. -/
theorem mk_adjointLoop_eq_or_neg {k : ℤ} (h : ((m + 1 : ℕ) : ℤ) = n + k)
    (h' : ((m + 2 : ℕ) : ℤ) = (1 + n : ℕ) + k) (τ : C(I, I))
    (hτ : ∀ t, t = 0 ∨ t = 1 → τ t = 0 ∨ τ t = 1) (hne : τ 0 ≠ τ 1)
    (g : Ω^ (Fin (m + 1)) (E.space n) (E.base n)) :
    StableHomotopyGroup.mk (⟨1 + n, m + 2, h', E.adjointLoop τ hτ g⟩ : E.Representative k) =
        StableHomotopyGroup.mk ⟨n, m + 1, h, g⟩ ∨
      StableHomotopyGroup.mk (⟨1 + n, m + 2, h', E.adjointLoop τ hτ g⟩ : E.Representative k) =
        -StableHomotopyGroup.mk ⟨n, m + 1, h, g⟩ := by
  rw [show StableHomotopyGroup.mk (⟨1 + n, m + 2, h', E.adjointLoop τ hτ g⟩ : E.Representative k) =
    StableHomotopyGroup.mk ⟨n + 1, m + 2, by push_cast at h' ⊢; omega, E.timedLoop
      ⟨fun t => flipTime n (τ t), (continuous_flipTime n).comp τ.continuous⟩
      (fun t ht => flipTime_ends n (hτ t ht)) g⟩ from mk_levelCast _ _ _ _]
  exact mk_timedLoop_eq_or_neg h (by push_cast at h' ⊢; omega) _ _
    (fun e => hne (flipTime_injective n e)) g

/-- The contraction of the image of the collapse: the cone on the source is pushed to its top
while the target is suspended. -/
def coneSqueeze (φ : E ⟶ F) (n : ℕ) (u : I) : C(CofibreSpace φ n, F.space (1 + n)) :=
  cofibreLift
    ⟨fun p => F.adjointApp n (φ.app n p.2) (σ (σ u * σ p.1)),
      (F.continuous_adjointApp n).comp (((φ.app n).continuous.comp continuous_snd).prodMk
        (by fun_prop))⟩
    ⟨fun y => F.adjointApp n y u,
      (F.continuous_adjointApp n).comp (continuous_id.prodMk continuous_const)⟩
    (fun x => by
      show F.adjointApp n (φ.app n x) (σ (σ u * σ 0)) = F.adjointApp n (φ.app n x) u
      simp)
    (fun x => by
      show F.adjointApp n (φ.app n x) (σ (σ u * σ 1)) = F.adjointApp n (F.base n) u
      simp [adjointApp_base, adjointApp_ends])
    (fun s => by
      show F.adjointApp n (φ.app n (E.base n)) (σ (σ u * σ s)) = F.adjointApp n (F.base n) u
      simp [φ.map_base, adjointApp_base])

theorem continuous_coneSqueeze (φ : E ⟶ F) (n : ℕ) :
    Continuous fun p : I × CofibreSpace φ n => coneSqueeze φ n p.1 p.2 :=
  continuous_of_cofibre
    ((F.continuous_adjointApp n).comp (((φ.app n).continuous.comp
      (continuous_snd.comp continuous_snd)).prodMk (by fun_prop)))
    ((F.continuous_adjointApp n).comp (continuous_snd.prodMk continuous_fst))

/-- The contraction, as one continuous map. -/
def coneSqueezeMap (φ : E ⟶ F) (n : ℕ) : C(I × CofibreSpace φ n, F.space (1 + n)) :=
  ⟨fun p => coneSqueeze φ n p.1 p.2, continuous_coneSqueeze φ n⟩

theorem coneSqueezeMap_base (φ : E ⟶ F) (u : I) :
    coneSqueezeMap φ n (u, coneTarget φ n (F.base n)) = F.base (1 + n) :=
  adjointApp_base n u

theorem coneSqueezeMap_zero (φ : E ⟶ F) (c : CofibreSpace φ n) :
    coneSqueezeMap φ n (0, c) = φ.app (1 + n) (coneCollapse φ n c) := by
  induction c using cofibre_induction with
  | cone s x =>
    show F.adjointApp n (φ.app n x) (σ (σ 0 * σ s)) = _
    rw [coneCollapse_coneMap, app_adjointApp, unitInterval.symm_zero, one_mul,
      unitInterval.symm_symm]
  | target y =>
    exact (adjointApp_ends n y (.inl rfl)).trans (φ.map_base _).symm

theorem coneSqueezeMap_one (φ : E ⟶ F) (c : CofibreSpace φ n) :
    coneSqueezeMap φ n (1, c) = F.base (1 + n) := by
  induction c using cofibre_induction with
  | cone s x =>
    show F.adjointApp n (φ.app n x) (σ (σ 1 * σ s)) = _
    rw [unitInterval.symm_one, zero_mul, unitInterval.symm_zero]
    exact adjointApp_ends n _ (.inr rfl)
  | target y => exact adjointApp_ends n y (.inr rfl)

/-- The image under the map of the collapse of a loop of the cone is null. -/
theorem homotopic_mapLoop_collapseLoop (φ : E ⟶ F)
    (f : Ω^ (Fin m) ((cofibre φ).space n) ((cofibre φ).base n)) :
    GenLoop.Homotopic (mapLoop (shiftMap φ 1) (collapseLoop φ f)) GenLoop.const := by
  refine ⟨⟨⟨⟨fun q => coneSqueezeMap φ n (q.1, f q.2), (coneSqueezeMap φ n).continuous.comp
    (continuous_fst.prodMk (f.1.continuous.comp continuous_snd))⟩,
    fun y => coneSqueezeMap_zero φ _, fun y => coneSqueezeMap_one φ _⟩,
    fun u y hy => Eq.trans ?_ ((mapLoop (shiftMap φ 1) (collapseLoop φ f)).2 y hy).symm⟩⟩
  exact (congrArg (fun c => coneSqueezeMap φ n (u, c)) (f.2 y hy)).trans
    (coneSqueezeMap_base φ u)

/-- The cone coordinate reached in pushing the cone coordinate into the suspension coordinate. -/
def pushCone (u r s : I) : I :=
  σ (σ (timeOf (s * min (2 * (u : ℝ)) 1)) * σ (secondHalf r))

/-- The suspension coordinate reached in pushing the cone coordinate into the suspension
coordinate. -/
def pushSuspension (u r s : I) : I :=
  σ (firstHalf r * σ (timeOf (s * min (2 - 2 * (u : ℝ)) 1)))

@[fun_prop]
theorem continuous_pushCone {X : Type} [TopologicalSpace X] {u r s : X → I} (hu : Continuous u)
    (hr : Continuous r) (hs : Continuous s) : Continuous fun x => pushCone (u x) (r x) (s x) := by
  unfold pushCone
  fun_prop

theorem pushTurn_bottom (u r : I) (h : pushCone u r 0 ≠ 0) : pushSuspension u r 0 = 0 := by
  rcases le_total (r : ℝ) (1 / 2) with hr | hr
  · exact absurd (by simp [pushCone, timeOf_of_le, secondHalf_of_le hr]) h
  · simp [pushSuspension, timeOf_of_le, firstHalf_of_ge hr]

/-- The pushing of the cone coordinate into the suspension coordinate. -/
def pushTurn (φ : E ⟶ F) (n : ℕ) (q : I × I) : C(CofibreSpace φ n, CofibreSpace φ (1 + n)) :=
  cofibreLift
    ⟨fun p => coneMap φ (1 + n)
        (pushCone q.1 q.2 p.1, E.adjointApp n p.2 (pushSuspension q.1 q.2 p.1)),
      (coneMap φ (1 + n)).continuous.comp (Continuous.prodMk
        (by fun_prop)
        ((E.continuous_adjointApp n).comp (continuous_snd.prodMk
          (by fun_prop))))⟩
    ⟨fun y => coneTarget φ (1 + n) (F.adjointApp n y (σ (firstHalf q.2))),
      (coneTarget φ (1 + n)).continuous.comp ((F.continuous_adjointApp n).comp
        (continuous_id.prodMk continuous_const))⟩
    (fun x => by
      show coneMap φ (1 + n) (pushCone q.1 q.2 0, E.adjointApp n x (pushSuspension q.1 q.2 0)) =
        coneTarget φ (1 + n) (F.adjointApp n (φ.app n x) (σ (firstHalf q.2)))
      have hs : pushSuspension q.1 q.2 0 = σ (firstHalf q.2) := by
        simp [pushSuspension, timeOf_of_le]
      by_cases hc : pushCone q.1 q.2 0 = 0
      · rw [hc, coneMap_zero, app_adjointApp, hs]
      · have h0 := pushTurn_bottom q.1 q.2 hc
        rw [← hs, h0, adjointApp_ends n x (.inl rfl), adjointApp_ends n _ (.inl rfl), coneMap_base])
    (fun x => by
      show coneMap φ (1 + n) (pushCone q.1 q.2 1, E.adjointApp n x (pushSuspension q.1 q.2 1)) =
        coneTarget φ (1 + n) (F.adjointApp n (F.base n) (σ (firstHalf q.2)))
      rw [adjointApp_base]
      rcases le_total (1 / 2) (q.1 : ℝ) with hu | hu
      · rw [show pushCone q.1 q.2 1 = 1 by
          simp [pushCone, min_eq_right (show (1 : ℝ) ≤ 2 * q.1 by linarith), timeOf_of_ge],
          coneMap_one]
      · rw [show pushSuspension q.1 q.2 1 = 1 by
          simp [pushSuspension, min_eq_right (show (1 : ℝ) ≤ 2 - 2 * q.1 by linarith),
            timeOf_of_ge],
          adjointApp_ends n x (.inr rfl), coneMap_base])
    (fun s => by
      show coneMap φ (1 + n) (_, E.adjointApp n (E.base n) _) =
        coneTarget φ (1 + n) (F.adjointApp n (F.base n) _)
      rw [adjointApp_base, adjointApp_base, coneMap_base])

theorem continuous_pushTurn (φ : E ⟶ F) (n : ℕ) :
    Continuous fun p : (I × I) × CofibreSpace φ n => pushTurn φ n p.1 p.2 :=
  continuous_of_cofibre
    ((coneMap φ (1 + n)).continuous.comp (Continuous.prodMk
      (by fun_prop)
      ((E.continuous_adjointApp n).comp ((continuous_snd.comp continuous_snd).prodMk
        (by fun_prop)))))
    ((coneTarget φ (1 + n)).continuous.comp ((F.continuous_adjointApp n).comp
      (continuous_snd.prodMk (by fun_prop))))

/-- The pushing of the cone coordinate, as one continuous map. -/
def pushTurnMap (φ : E ⟶ F) (n : ℕ) :
    C((I × I) × CofibreSpace φ n, CofibreSpace φ (1 + n)) :=
  ⟨fun p => pushTurn φ n p.1 p.2, continuous_pushTurn φ n⟩

theorem pushTurnMap_base (φ : E ⟶ F) (u r : I) :
    pushTurnMap φ n ((u, r), coneTarget φ n (F.base n)) = coneTarget φ (1 + n) (F.base (1 + n)) :=
  congrArg (coneTarget φ (1 + n)) (adjointApp_base n _)

theorem pushTurnMap_ends (φ : E ⟶ F) (u r : I) (hr : r = 0 ∨ r = 1) (c : CofibreSpace φ n) :
    pushTurnMap φ n ((u, r), c) = coneTarget φ (1 + n) (F.base (1 + n)) := by
  induction c using cofibre_induction with
  | cone s x =>
    show coneMap φ (1 + n) (pushCone u r s, E.adjointApp n x (pushSuspension u r s)) = _
    rcases hr with rfl | rfl
    · rw [show pushSuspension u 0 s = 1 by simp [pushSuspension],
        adjointApp_ends n x (.inr rfl), coneMap_base]
    · rw [show pushCone u 1 s = 1 by simp [pushCone], coneMap_one]
  | target y =>
    show coneTarget φ (1 + n) (F.adjointApp n y (σ (firstHalf r))) = _
    rw [adjointApp_ends n y (by rcases hr with rfl | rfl <;> simp)]

/-- At the start of the pushing, the first half is the contraction. -/
theorem pushTurnMap_zero_left (φ : E ⟶ F) {r : I} (hr : (r : ℝ) ≤ 1 / 2) (c : CofibreSpace φ n) :
    pushTurnMap φ n ((0, r), c) =
      coneTarget φ (1 + n) (coneSqueezeMap φ n (σ (firstHalf r), c)) := by
  induction c using cofibre_induction with
  | cone s x =>
    show coneMap φ (1 + n) (pushCone 0 r s, E.adjointApp n x (pushSuspension 0 r s)) =
      coneTarget φ (1 + n) (F.adjointApp n (φ.app n x) (σ (σ (σ (firstHalf r)) * σ s)))
    rw [show pushCone 0 r s = 0 by simp [pushCone, secondHalf_of_le hr, timeOf_of_le],
      show pushSuspension 0 r s = σ (firstHalf r * σ s) by
        norm_num [pushSuspension],
      coneMap_zero, app_adjointApp, unitInterval.symm_symm]
  | target y => rfl

/-- At the start of the pushing, the second half is the cone on the collapse. -/
theorem pushTurnMap_zero_right (φ : E ⟶ F) {r : I} (hr : 1 / 2 ≤ (r : ℝ))
    (c : CofibreSpace φ n) :
    pushTurnMap φ n ((0, r), c) = coneMap φ (1 + n) (secondHalf r, coneCollapse φ n c) := by
  induction c using cofibre_induction with
  | cone s x =>
    show coneMap φ (1 + n) (pushCone 0 r s, E.adjointApp n x (pushSuspension 0 r s)) = _
    rw [show pushCone 0 r s = secondHalf r by simp [pushCone, timeOf_of_le],
      show pushSuspension 0 r s = s by norm_num [pushSuspension, firstHalf_of_ge hr],
      coneCollapse_coneMap]
  | target y =>
    show coneTarget φ (1 + n) (F.adjointApp n y (σ (firstHalf r))) = _
    rw [firstHalf_of_ge hr, coneCollapse_coneTarget, coneMap_base,
      adjointApp_ends n y (.inl unitInterval.symm_one)]

theorem levelCast_coneMap (φ : E ⟶ F) {i j : ℕ} (e : i = j) (s : I) (x : E.space i) :
    (cofibre φ).levelCast e (coneMap φ i (s, x)) = coneMap φ j (s, E.levelCast e x) := by
  subst e; rfl

/-- At the end of the pushing, a point is suspended over the first half. -/
theorem pushTurnMap_one (φ : E ⟶ F) (r : I) (c : CofibreSpace φ n) :
    pushTurnMap φ n ((1, r), c) = (cofibre φ).adjointApp n c (σ (firstHalf r)) := by
  induction c using cofibre_induction with
  | cone s x =>
    refine Eq.trans ?_ (levelCast_coneMap φ (Nat.add_comm n 1) s
      (E.structureMap n (flipTime n (σ (firstHalf r)), x))).symm
    show coneMap φ (1 + n) (pushCone 1 r s, E.adjointApp n x (pushSuspension 1 r s)) =
      coneMap φ (1 + n) (s, E.adjointApp n x (σ (firstHalf r)))
    rw [show pushSuspension 1 r s = σ (firstHalf r) by norm_num [pushSuspension, timeOf_of_le]]
    rcases le_total (r : ℝ) (1 / 2) with hr | hr
    · rw [show pushCone 1 r s = s by norm_num [pushCone, secondHalf_of_le hr]]
    · rw [firstHalf_of_ge hr, adjointApp_ends n x (.inl unitInterval.symm_one), coneMap_base,
        coneMap_base]
  | target y => exact app_adjointApp (cofibreInclusion φ) n y (σ (firstHalf r))

end Spectrum

end StableHomotopy

end Canon

end
