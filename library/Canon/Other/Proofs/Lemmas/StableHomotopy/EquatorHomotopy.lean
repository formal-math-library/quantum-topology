import Canon.Other.Proofs.Lemmas.StableHomotopy.AuxiliaryCoordinates
import Canon.Other.Proofs.Lemmas.StableHomotopy.BorelHomotopies
import Canon.Other.Proofs.Lemmas.StableHomotopy.EquatorModel

/-!
# The collapse of the spheres over the equator

For a family of spheres the coordinate spectrum goes to the base point of the family and collapses.
Over the equator the two last coordinates, the component along the unit vector and the radius, can
be turned into one another, and the base can move with the unit vector: the result is the twisted
collapse composed with the loops of the equator.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory OnePoint Topology Matrix
open scoped unitInterval

/-- The sign change of the last coordinate. -/
def lastFlip : ∀ m : ℕ, Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ
  | 0 => -1
  | m + 1 => succMatrix (lastFlip m)

theorem transpose_lastFlip_mul : ∀ m, (lastFlip m)ᵀ * lastFlip m = 1
  | 0 => by simp [lastFlip]
  | m + 1 => by rw [lastFlip, transpose_succMatrix_mul, transpose_lastFlip_mul m, succMatrix_one]

/-- The reflection of the plane of the last two coordinates that turns with the angle `θ`: the
exchange at `0`, the sign change of the last at `π / 2`. -/
def lastTurn (θ : ℝ) : ∀ k : ℕ, Matrix (Fin (1 + k + 1)) (Fin (1 + k + 1)) ℝ
  | 0 => !![Real.sin θ, Real.cos θ; Real.cos θ, -Real.sin θ]
  | k + 1 => succMatrix (lastTurn θ k)

theorem transpose_lastTurn_mul (θ : ℝ) : ∀ k, (lastTurn θ k)ᵀ * lastTurn θ k = 1
  | 0 => by
    have h := Real.sin_sq_add_cos_sq θ
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lastTurn, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  | k + 1 => by
    exact (transpose_succMatrix_mul _).trans
      ((congrArg succMatrix (transpose_lastTurn_mul θ k)).trans succMatrix_one)

theorem continuous_lastTurn : ∀ k, Continuous fun θ : ℝ => lastTurn θ k
  | 0 => by
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [lastTurn] <;> fun_prop
  | k + 1 => by
    refine continuous_matrix fun i j => ?_
    induction i using Fin.cases with
    | zero => induction j using Fin.cases <;> simp [lastTurn, succMatrix] <;> fun_prop
    | succ i =>
      induction j using Fin.cases with
      | zero => simp [lastTurn, succMatrix]; fun_prop
      | succ j => simpa [lastTurn, succMatrix] using (continuous_lastTurn k).matrix_elem i j

theorem lastTurn_pi_div_two : ∀ k, lastTurn (Real.pi / 2) k = lastFlip (1 + k)
  | 0 => by
    show _ = succMatrix (lastFlip 0)
    refine Matrix.ext fun i j => ?_
    induction i using Fin.cases <;> induction j using Fin.cases <;>
      simp only [succMatrix, lastFlip, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
        Fin.fin_one_eq_zero] <;>
      simp [lastTurn]
  | k + 1 => congrArg succMatrix (lastTurn_pi_div_two k)

/-- At the angle `0` the last two coordinates are exchanged. -/
theorem lastTurn_zero_mulVec : ∀ (k : ℕ) (u : Fin (1 + k + 1) → ℝ) (i : Fin (1 + k + 1)),
    (lastTurn 0 k *ᵥ u) i =
      if (i : ℕ) = k then u ⟨k + 1, by omega⟩
      else if (i : ℕ) = k + 1 then u ⟨k, by omega⟩ else u i
  | 0, u, i => by
    fin_cases i <;> simp [lastTurn, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  | k + 1, u, i => by
    induction i using Fin.cases with
    | zero =>
      refine (Fin.sum_univ_succ _).trans ?_
      simp [lastTurn, succMatrix]
    | succ i =>
      have h := lastTurn_zero_mulVec k (u ∘ Fin.succ) i
      refine Eq.trans ?_ (h.trans ?_)
      · refine (Fin.sum_univ_succ _).trans ?_
        simp [lastTurn, succMatrix, Matrix.mulVec, dotProduct]
        rfl
      · simp only [Function.comp_apply, Fin.val_succ, Nat.succ_inj, Fin.succ_mk]

theorem Frame.raise_standard (ι : Type) [Fintype ι] [DecidableEq ι] (q : ℕ) :
    (Frame.standard ι q).raise = Frame.standard ι (q + 1) := by
  refine Subtype.ext (funext fun i => funext fun a => ?_)
  rcases a with a | a
  · rfl
  · induction a using Fin.cases <;> simp [Frame.raise, Frame.standard]

theorem collapseLift_pairPoint {U A X : Type} {g : U × OnePoint A → X} {x₀ : X}
    (h : ∀ u, g (u, ∞) = x₀) (p : U × OnePoint A) : collapseLift g x₀ (pairPoint p) = g p := by
  obtain ⟨u, y⟩ := p
  induction y using OnePoint.rec with
  | infty => exact (h u).symm
  | coe a => rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem equatorLoopPoint_negate {k : ℕ} (v : UnitVector k) (y : OnePoint (Ambient ι k)) (t : I) :
    equatorLoopPoint ((v.negate, OnePoint.map (equatorReflect v) y), t) =
      equatorLoopPoint ((v, y), σ t) := by
  induction y using OnePoint.rec with
  | infty =>
    rw [equatorLoopPoint_collapse v ∞ _ (.inr (.inr rfl))]
    exact equatorLoopPoint_collapse _ ∞ _ (.inr (.inr rfl))
  | coe y => exact congrArg (fun p : Path _ _ => p t) (equatorPath_flip (v, y))

omit [DecidableEq ι] in
theorem equatorLoopPoint_raise {k : ℕ} (v : UnitVector k) (s : I) (y : OnePoint (Ambient ι k))
    (t : I) : equatorLoopPoint ((v.raise, suspendVector k (s, y)), t) =
      suspendVector (1 + k) (s, equatorLoopPoint ((v, y), t)) := by
  induction y using OnePoint.rec with
  | infty =>
    rw [suspendVector_collapse k s ∞ (.inr (.inr rfl)),
      equatorLoopPoint_collapse v ∞ t (.inr (.inr rfl)),
      suspendVector_collapse (1 + k) s ∞ (.inr (.inr rfl))]
    exact equatorLoopPoint_collapse _ ∞ t (.inr (.inr rfl))
  | coe y =>
    refine Eq.trans ?_ (equatorPath_suspend s (v, y) t)
    exact (congrArg (fun p : Path _ _ => p t)
      (collapseLift_pairPoint (g := equatorPath) equatorPath_infty
        (v.raise, suspendVector k (s, (y : OnePoint (Ambient ι k)))))).symm

namespace ThomDatum.SphereFibration

variable {D : ThomDatum ι} (S : D.SphereFibration) {q : ℕ}

theorem sphereClass_infty (e : UniversalSpace D.K) (f : Frame ι q) :
    S.sphereClass (Quotient.mk _ (e, f, ∞)) = D.basePoint (q + 1) := by
  rw [S.sphereClass_mk (h := 1) fun x hx => absurd hx.symm (coe_ne_infty x)]
  exact Quotient.sound (Or.inl ⟨rfl, rfl⟩)

/-- A vector over a point of `EK` and the standard frame, as a class of the family's source. -/
def baseClass (e : UniversalSpace D.K) (y : OnePoint (Ambient ι q)) :
    Quotient (S.sphereSetoid q) :=
  Quotient.mk _ (e, Frame.standard ι q, y)

theorem continuous_baseClass :
    Continuous fun p : UniversalSpace D.K × OnePoint (Ambient ι q) => S.baseClass p.1 p.2 :=
  continuous_quotient_mk'.comp
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))

theorem sphereClass_baseClass_suspend (e : UniversalSpace D.K) (t : I)
    (y : OnePoint (Ambient ι q)) :
    S.sphereClass (S.baseClass e (suspendVector q (t, y))) =
      D.suspendClass (t, S.sphereClass (S.baseClass e y)) := by
  rw [baseClass, ← Frame.raise_standard ι q]
  exact S.sphereMap.comm (q + 1) t (S.baseClass e y)

/-- The collapse of the base point's vectors, the radius reversed. -/
def flippedCollapseLevel : ∀ j, C(CoordinateSpace ι j, D.madsenTillmann.space j)
  | 0 => ContinuousMap.const _ (D.basePoint 0)
  | k + 1 => (D.auxClass (lastFlip k) (transpose_lastFlip_mul k)).comp
      ⟨fun y : OnePoint (Ambient ι k) => S.sphereClass (S.baseClass UniversalSpace.point y),
        S.continuous_sphereClass.comp (S.continuous_baseClass.comp
          (f := fun y : OnePoint (Ambient ι k) => ((UniversalSpace.point : UniversalSpace D.K), y))
          (continuous_const.prodMk continuous_id))⟩

/-- The Pontryagin–Thom collapse of one sphere of the family, the radius reversed, on the
coordinate spectrum. -/
def flippedCollapse : coordinateSpectrum ι ⟶ D.madsenTillmann where
  app := S.flippedCollapseLevel
  map_base j := by
    rcases j with _ | k
    · rfl
    · refine (congrArg (D.auxClass _ _) (S.sphereClass_infty _ _)).trans ?_
      exact D.auxClass_basePoint _ _
  comm j t := by
    rcases j with _ | k
    · intro x
      refine Eq.trans ?_ (D.madsenTillmann.structureMap_collapse 0 t _ (.inr (.inr rfl))).symm
      refine (congrArg (D.auxClass _ _) (S.sphereClass_infty _ _)).trans ?_
      exact D.auxClass_basePoint _ _
    · intro y
      refine (congrArg (D.auxClass _ _) (S.sphereClass_baseClass_suspend _ t y)).trans ?_
      exact (D.suspendClass_auxClass (lastFlip k) (transpose_lastFlip_mul k) _ t _).symm

variable (b : ∀ k, C(I × UnitVector k, UniversalSpace D.K))

/-- The turned collapse over a point of the equator, at a time and a loop parameter. -/
def turnedPoint (k : ℕ) (p : ((UnitVector k × OnePoint (Ambient ι k)) × I) × I) :
    D.ThomSpace (1 + k + 1) :=
  D.auxClass (lastTurn (Real.pi / 2 * (p.1.2 : ℝ)) k) (transpose_lastTurn_mul _ k)
    (S.sphereClass (S.baseClass (b k (p.1.2, p.1.1.1)) (equatorLoopPoint (p.1.1, p.2))))

theorem continuous_turnedPoint (k : ℕ) : Continuous (S.turnedPoint b k) := by
  refine (D.continuous_auxClass (P := fun r : I => lastTurn (Real.pi / 2 * (r : ℝ)) k)
    ((continuous_lastTurn k).comp (continuous_const.mul continuous_subtype_val))
    fun r => transpose_lastTurn_mul _ k).comp
      ((continuous_snd.comp continuous_fst).prodMk (S.continuous_sphereClass.comp
        (S.continuous_baseClass.comp (Continuous.prodMk ((b k).continuous.comp ?_) ?_))))
  · exact (continuous_snd.comp continuous_fst).prodMk
      (continuous_fst.comp (continuous_fst.comp continuous_fst))
  · exact continuous_equatorLoopPoint.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)

theorem turnedPoint_collapse (k : ℕ) (v : UnitVector k) (y : OnePoint (Ambient ι k)) (r t : I)
    (h : t = 0 ∨ t = 1 ∨ y = ∞) :
    S.turnedPoint b k (((v, y), r), t) = D.basePoint (1 + k + 1) := by
  refine (congrArg (fun y => D.auxClass _ (transpose_lastTurn_mul _ k)
    (S.sphereClass (S.baseClass (b k (r, v)) y))) (equatorLoopPoint_collapse v y t h)).trans ?_
  exact (congrArg _ (S.sphereClass_infty _ _)).trans (D.auxClass_basePoint _ _)

/-- The turned loop over a point of the equator at a time. -/
def turnedLoop (k : ℕ) (p : (UnitVector k × OnePoint (Ambient ι k)) × I) :
    Path (D.basePoint (1 + k + 1)) (D.basePoint (1 + k + 1)) where
  toFun t := S.turnedPoint b k (p, t)
  continuous_toFun :=
    (S.continuous_turnedPoint b k).comp (continuous_const.prodMk continuous_id)
  source' := S.turnedPoint_collapse b k _ _ _ _ (.inl rfl)
  target' := S.turnedPoint_collapse b k _ _ _ _ (.inr (.inl rfl))

theorem continuous_turnedLoop (k : ℕ) : Continuous (S.turnedLoop b k) :=
  Path.continuous_uncurry_iff.1 (S.continuous_turnedPoint b k)

/-- The turned loops over a point of the equator. -/
def turnedPath (k : ℕ) (q : UnitVector k × OnePoint (Ambient ι k)) :
    C(I, Path (D.basePoint (1 + k + 1)) (D.basePoint (1 + k + 1))) :=
  ⟨fun r => S.turnedLoop b k (q, r),
    (S.continuous_turnedLoop b k).comp (continuous_const.prodMk continuous_id)⟩

theorem turnedPath_infty (k : ℕ) (v : UnitVector k) :
    S.turnedPath b k (v, ∞) = ContinuousMap.const I (Path.refl _) :=
  ContinuousMap.ext fun r => Path.ext (funext fun t =>
    S.turnedPoint_collapse b k v ∞ r t (.inr (.inr rfl)))

/-- The turned loops in each level. -/
def turnedLevel : ∀ j,
    C(EquatorSpace ι j, (borelPaths (gammaTwistFunctor.obj D.madsenTillmann)).V.space j)
  | 0 => ContinuousMap.const _ ((borelPaths (gammaTwistFunctor.obj D.madsenTillmann)).V.base 0)
  | k + 1 => ⟨collapseLift (S.turnedPath b k) (ContinuousMap.const I (Path.refl _)),
      continuous_collapseLift
        (ContinuousMap.continuous_of_continuous_uncurry (S.turnedPath b k)
          (S.continuous_turnedLoop b k))
        (S.turnedPath_infty b k)⟩

variable (hraise : ∀ k r v, b (k + 1) (r, UnitVector.raise v) = b k (r, v))
  (hneg : ∀ k r v, b k (r, UnitVector.negate v) = b k (r, v))

/-- The turned loops, a map of the underlying spectra. -/
def turnHom : (equatorSpectrum ι).V ⟶
    (borelPaths (gammaTwistFunctor.obj D.madsenTillmann)).V where
  app := S.turnedLevel b
  map_base j := by rcases j with _ | k <;> rfl
  comm j t := by
    rcases j with _ | k
    · intro _
      exact ((borelPaths (gammaTwistFunctor.obj D.madsenTillmann)).V.structureMap_collapse 0 t _
        (.inr (.inr rfl))).symm
    · intro p
      induction (p : OnePoint (EquatorPoint ι k)) using OnePoint.rec with
      | infty =>
        exact ((borelPaths (gammaTwistFunctor.obj D.madsenTillmann)).V.structureMap_collapse _ t _
          (.inr (.inr rfl))).symm
      | coe x =>
        obtain ⟨v, y⟩ := x
        refine ContinuousMap.ext fun r => Path.ext (funext fun u => ?_)
        refine (congrArg (fun φ : C(I, Path _ _) => φ r u)
          (collapseLift_pairPoint (g := S.turnedPath b (k + 1)) (S.turnedPath_infty b (k + 1))
            (v.raise, suspendVector k (t, (y : OnePoint (Ambient ι k)))))).trans ?_
        show D.auxClass _ _ (S.sphereClass (S.baseClass (b (k + 1) (r, v.raise))
          (equatorLoopPoint ((v.raise, suspendVector k (t, (y : OnePoint (Ambient ι k)))), u)))) =
            D.suspendClass (t, S.turnedPoint b k (((v, (y : OnePoint (Ambient ι k))), r), u))
        rw [hraise, equatorLoopPoint_raise]
        refine (congrArg (D.auxClass _ _) (S.sphereClass_baseClass_suspend _ t _)).trans ?_
        exact (D.suspendClass_auxClass (lastTurn _ k) (transpose_lastTurn_mul _ k) _ t _).symm

/-- The turned loops, equivariantly. -/
def turn : equatorSpectrum ι ⟶ borelPaths (gammaTwistFunctor.obj D.madsenTillmann) where
  hom := S.turnHom b hraise
  comm g := by
    change equatorAction ι g ≫ S.turnHom b hraise = S.turnHom b hraise ≫
      Spectrum.pathsMap ((gammaTwist (trivialBorel TwoGroup D.madsenTillmann)).ρ g)
    rw [gammaTwist_trivialBorel_ρ, equatorAction, reflectLoop]
    split_ifs
    · refine (Category.id_comp (S.turnHom b hraise)).trans ?_
      exact Spectrum.Hom.ext (funext fun j => ContinuousMap.ext fun _ => rfl)
    · refine Spectrum.Hom.ext (funext fun j => ContinuousMap.ext ?_)
      rcases j with _ | k
      · intro _
        exact ContinuousMap.ext fun _ => Path.refl_symm.symm
      · intro p
        induction (p : OnePoint (EquatorPoint ι k)) using OnePoint.rec with
        | infty => exact ContinuousMap.ext fun _ => Path.refl_symm.symm
        | coe x =>
          obtain ⟨v, y⟩ := x
          refine ContinuousMap.ext fun r => Path.ext (funext fun u => ?_)
          refine (congrArg (fun φ : C(I, Path _ _) => φ r u)
            (collapseLift_pairPoint (g := S.turnedPath b k) (S.turnedPath_infty b k)
              (v.negate, OnePoint.map (equatorReflect v) (y : OnePoint (Ambient ι k))))).trans ?_
          show D.auxClass _ _ (S.sphereClass (S.baseClass (b k (r, v.negate))
            (equatorLoopPoint ((v.negate,
              OnePoint.map (equatorReflect v) (y : OnePoint (Ambient ι k))), u)))) =
              S.turnedPoint b k (((v, (y : OnePoint (Ambient ι k))), r), σ u)
          rw [hneg, equatorLoopPoint_negate]
          rfl

include hraise hneg in
/-- A map of the equator given by the exchange of the last two coordinates and the base `b` at
time `0` is in the Borel homotopy category the loops of the equator followed by the twisted
collapse, if `b` ends at the base point. -/
theorem Q_map_eq_equatorLoop_comp (hone : ∀ k v, b k (1, v) = UniversalSpace.point)
    (φ : equatorSpectrum ι ⟶ gammaTwistFunctor.obj D.madsenTillmann)
    (hφ : ∀ k (x : EquatorPoint ι k) t, (show Path (D.basePoint (1 + k + 1))
        (D.basePoint (1 + k + 1)) from φ.hom.app (k + 1) (x : OnePoint (EquatorPoint ι k))) t =
      D.auxClass (lastTurn 0 k) (transpose_lastTurn_mul 0 k) (S.sphereClass
        (S.baseClass (b k (0, x.1))
          (equatorLoopPoint ((x.1, (x.2 : OnePoint (Ambient ι k))), t))))) :
    (borelEquivalences TwoGroup).Q.map φ =
      (borelEquivalences TwoGroup).Q.map
        (equatorLoop ι ≫ gammaTwistFunctor.map S.flippedCollapse) := by
  refine borel_Q_map_eq_of_homotopy (S.turn b hraise hneg) ?_ ?_
  · refine Spectrum.Hom.ext (funext fun j => ContinuousMap.ext ?_)
    rcases j with _ | k
    · intro _; exact (φ.hom.map_base 0).symm
    · intro p
      induction (p : OnePoint (EquatorPoint ι k)) using OnePoint.rec with
      | infty => exact (φ.hom.map_base _).symm
      | coe x =>
        obtain ⟨v, y⟩ := x
        refine Path.ext (funext fun t => Eq.trans ?_ (hφ k (v, y) t).symm)
        have e : Real.pi / 2 * ((0 : I) : ℝ) = 0 := mul_zero _
        change S.turnedPoint b k (((v, (y : OnePoint (Ambient ι k))), (0 : I)), t) = _
        simp only [turnedPoint, e]
  · refine Spectrum.Hom.ext (funext fun j => ContinuousMap.ext ?_)
    rcases j with _ | k
    · intro _
      exact ((equatorLoop ι ≫ gammaTwistFunctor.map S.flippedCollapse).hom.map_base 0).symm
    · intro p
      induction (p : OnePoint (EquatorPoint ι k)) using OnePoint.rec with
      | infty =>
        exact ((equatorLoop ι ≫ gammaTwistFunctor.map S.flippedCollapse).hom.map_base _).symm
      | coe x =>
        refine Path.ext (funext fun t => ?_)
        show D.auxClass (lastTurn (Real.pi / 2 * ((1 : I) : ℝ)) k) _
          (S.sphereClass (S.baseClass (b k (1, x.1)) _)) =
          D.auxClass (lastFlip (1 + k)) _ (S.sphereClass (S.baseClass UniversalSpace.point _))
        simp only [Set.Icc.coe_one, mul_one, hone, lastTurn_pi_div_two]
        rfl

end ThomDatum.SphereFibration

end StableHomotopy

end Canon

end
