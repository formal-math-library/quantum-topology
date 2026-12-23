import Canon.Other.Proofs.Lemmas.StableHomotopy.CubeSymmetry
import Canon.Other.Proofs.Lemmas.StableHomotopy.HomotopicMaps
import Canon.Other.Proofs.Lemmas.StableHomotopy.Shift

/-!
# Multiples in the two coordinates of a twofold loop spectrum

Concatenation of a twofold loop with itself in the outer coordinate becomes concatenation in the
inner one on turning the square of the two coordinates through a quarter turn. So the two
multiplications by `m` on a twofold loop spectrum are one morphism of the stable homotopy category.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

namespace Spectrum

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy

variable {Z : Spectrum} {n : ℕ}

/-- The time of a loop that its `m`-fold concatenation passes at a given time. -/
def multipleTime : ℕ → I → I
  | 0, _ => 0
  | m + 1, s => if (s : ℝ) ≤ 1 / 2 then multipleTime m (Set.projIcc 0 1 zero_le_one (2 * s))
      else Set.projIcc 0 1 zero_le_one (2 * s - 1)

/-- The iterated concatenation of a loop is the loop at the multiple times. -/
theorem iterateLoop_apply :
    ∀ (m : ℕ) (p : Path (Z.base n) (Z.base n)) (s : I), iterateLoop m p s = p (multipleTime m s)
  | 0, p, _ => p.source.symm
  | m + 1, p, s => by
    rw [iterateLoop, Path.trans_apply]
    split_ifs with h
    · rw [iterateLoop_apply m, multipleTime, if_pos h, Set.projIcc_of_mem]
    · rw [multipleTime, if_neg h, Set.projIcc_of_mem]

/-- The two coordinates turned through an angle about the centre of the square. -/
def turnPair (θ : ℝ) (z : I × I) : I × I :=
  (turnPlane (0 : Fin 2) 1 θ ![z.1, z.2] 0, turnPlane (0 : Fin 2) 1 θ ![z.1, z.2] 1)

theorem continuous_turnPair : Continuous fun q : ℝ × (I × I) => turnPair q.1 q.2 := by
  have h : Continuous fun q : ℝ × (I × I) => turnPlane (0 : Fin 2) 1 q.1 ![q.2.1, q.2.2] := by
    refine (continuous_turnPlane (0 : Fin 2) 1).comp
      (f := fun q : ℝ × (I × I) => (q.1, ![q.2.1, q.2.2]))
      (continuous_fst.prodMk (continuous_pi fun i => ?_))
    fin_cases i
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd
  exact ((continuous_apply _).comp h).prodMk ((continuous_apply _).comp h)

theorem turnPair_zero (z : I × I) : turnPair 0 z = z := by
  simp [turnPair, turnPlane_zero]

theorem turnPair_quarter (z : I × I) :
    turnPair (Real.pi / 2) z = (unitInterval.symm z.2, z.1) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;>
    simp only [turnPair, turnPlane, squareTurn_quarter, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Function.update_self,
      Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide), unitInterval.coe_symm_eq]
  · rw [show (-(2 * (z.2 : ℝ) - 1) + 1) / 2 = 1 - z.2 by ring,
      Set.projIcc_of_mem _ (by constructor <;> linarith [z.2.2.1, z.2.2.2])]
  · rw [show (2 * (z.1 : ℝ) - 1 + 1) / 2 = z.1 by ring, Set.projIcc_val]

theorem squareTurn_neg_quarter (u v : ℝ) : squareTurn (-(Real.pi / 2)) u v = (v, -u) := by
  by_cases h : u = 0 ∧ v = 0
  · simp [squareTurn, h.1, h.2]
  · have hd : max |v| |u| ≠ 0 := fun e => h
      ⟨abs_nonpos_iff.1 (e ▸ le_max_right _ _), abs_nonpos_iff.1 (e ▸ le_max_left _ _)⟩
    simp [squareTurn, max_comm |u| |v|, hd]

theorem turnPair_neg_quarter (z : I × I) :
    turnPair (-(Real.pi / 2)) z = (z.2, unitInterval.symm z.1) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;>
    simp only [turnPair, turnPlane, squareTurn_neg_quarter, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Function.update_self,
      Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide), unitInterval.coe_symm_eq]
  · rw [show (2 * (z.2 : ℝ) - 1 + 1) / 2 = z.2 by ring, Set.projIcc_val]
  · rw [show (-(2 * (z.1 : ℝ) - 1) + 1) / 2 = 1 - z.1 by ring,
      Set.projIcc_of_mem _ (by constructor <;> linarith [z.1.2.1, z.1.2.2])]

/-- A twofold loop is at the base point on the boundary of the square. -/
theorem twofold_boundary (P : Path (Z.loop.base n) (Z.loop.base n)) {z : I × I}
    (h : (z.1 = 0 ∨ z.1 = 1) ∨ z.2 = 0 ∨ z.2 = 1) : asPath (P z.1) z.2 = Z.base n := by
  rcases h with h | h | h
  · rcases h with h | h <;> rw [h]
    · rw [P.source]; rfl
    · rw [P.target]; rfl
  · rw [h]; exact Path.source _
  · rw [h]; exact Path.target _

theorem turnPair_boundary (θ : ℝ) {z : I × I}
    (h : (z.1 = 0 ∨ z.1 = 1) ∨ z.2 = 0 ∨ z.2 = 1) :
    ((turnPair θ z).1 = 0 ∨ (turnPair θ z).1 = 1) ∨
      (turnPair θ z).2 = 0 ∨ (turnPair θ z).2 = 1 := by
  obtain ⟨i, hi⟩ := turnPlane_mapsTo (show (0 : Fin 2) ≠ 1 by decide) θ
    (show (![z.1, z.2] : Fin 2 → I) ∈ Cube.boundary (Fin 2) from
      h.elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩)
  fin_cases i
  · exact .inl hi
  · exact .inr hi

section Turn

variable (R : C(ℝ × (I × I), I × I))
  (hb : ∀ θ (z : I × I), ((z.1 = 0 ∨ z.1 = 1) ∨ z.2 = 0 ∨ z.2 = 1) →
    ((R (θ, z)).1 = 0 ∨ (R (θ, z)).1 = 1) ∨ (R (θ, z)).2 = 0 ∨ (R (θ, z)).2 = 1)

/-- The value of a twofold loop at a point of the square is continuous in both. -/
theorem continuous_twofold_apply :
    Continuous fun q : Path (Z.loop.base n) (Z.loop.base n) × (I × I) =>
      asPath (q.1 q.2.1) q.2.2 :=
  Continuous.eval (F := Path (Z.base n) (Z.base n))
    (Continuous.eval (F := Path (Z.loop.base n) (Z.loop.base n)) continuous_fst
      (continuous_fst.comp continuous_snd))
    (continuous_snd.comp continuous_snd)

theorem continuous_turned_apply (θ : ℝ) (P : Path (Z.loop.base n) (Z.loop.base n)) :
    Continuous fun z : I × I => asPath (P (R (θ, z)).1) (R (θ, z)).2 :=
  continuous_twofold_apply.comp (f := fun z : I × I => (P, R (θ, z)))
    (continuous_const.prodMk ((map_continuous R).comp (continuous_const.prodMk continuous_id)))

/-- A twofold loop read in turned coordinates. -/
def turnedLoop (θ : ℝ) (P : Path (Z.loop.base n) (Z.loop.base n)) :
    Path (Z.loop.base n) (Z.loop.base n) where
  toFun a :=
    { toFun := fun b => asPath (P (R (θ, (a, b))).1) (R (θ, (a, b))).2
      continuous_toFun := (continuous_turned_apply R θ P).comp (continuous_const.prodMk continuous_id)
      source' := twofold_boundary P (hb θ (_, _) (.inr (.inl rfl)))
      target' := twofold_boundary P (hb θ (_, _) (.inr (.inr rfl))) }
  continuous_toFun := Path.continuous_uncurry_iff.1 (continuous_turned_apply R θ P)
  source' := Path.ext (funext fun _ => twofold_boundary P (hb θ (_, _) (.inl (.inl rfl))))
  target' := Path.ext (funext fun _ => twofold_boundary P (hb θ (_, _) (.inl (.inr rfl))))

theorem continuous_turnedLoop :
    Continuous fun q : ℝ × Path (Z.loop.base n) (Z.loop.base n) => turnedLoop R hb q.1 q.2 := by
  refine Path.continuous_uncurry_iff.1 (Path.continuous_uncurry_iff.1 ?_)
  exact continuous_twofold_apply.comp
    (f := fun r : ((ℝ × Path (Z.loop.base n) (Z.loop.base n)) × I) × I =>
      (r.1.1.2, R (r.1.1.1, (r.1.2, r.2))))
    (((continuous_snd.comp continuous_fst).comp continuous_fst).prodMk ((map_continuous R).comp
      (((continuous_fst.comp continuous_fst).comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))

theorem turnedLoop_apply (θ : ℝ) (P : Path (Z.loop.base n) (Z.loop.base n)) (a b : I) :
    asPath (turnedLoop R hb θ P a) b = asPath (P (R (θ, (a, b))).1) (R (θ, (a, b))).2 :=
  rfl

/-- The multiple of the turned loop, turned back. -/
def turnedMultiple (m : ℕ) (u : I) (P : Path (Z.loop.base n) (Z.loop.base n)) :
    Path (Z.loop.base n) (Z.loop.base n) :=
  turnedLoop R hb (-((u : ℝ) * (Real.pi / 2))) (iterateLoop m (turnedLoop R hb ((u : ℝ) * (Real.pi / 2)) P))

theorem continuous_turnedMultiple (m : ℕ) :
    Continuous fun q : Path (Z.loop.base n) (Z.loop.base n) × I => turnedMultiple R hb m q.2 q.1 := by
  have hθ : Continuous fun q : Path (Z.loop.base n) (Z.loop.base n) × I =>
      (q.2 : ℝ) * (Real.pi / 2) :=
    (continuous_subtype_val.comp continuous_snd).mul continuous_const
  exact (continuous_turnedLoop R hb).comp (f := fun q : Path (Z.loop.base n) (Z.loop.base n) × I =>
      (-((q.2 : ℝ) * (Real.pi / 2)), iterateLoop m (turnedLoop R hb ((q.2 : ℝ) * (Real.pi / 2)) q.1)))
    (hθ.neg.prodMk ((Z.loop.continuous_iterateLoop n m).comp
      ((continuous_turnedLoop R hb).comp (hθ.prodMk continuous_fst))))

theorem turnedMultiple_apply (m : ℕ) (u : I) (P : Path (Z.loop.base n) (Z.loop.base n)) (t s : I) :
    asPath (turnedMultiple R hb m u P t) s =
      asPath (P (R ((u : ℝ) * (Real.pi / 2),
          (multipleTime m (R (-((u : ℝ) * (Real.pi / 2)), (t, s))).1,
            (R (-((u : ℝ) * (Real.pi / 2)), (t, s))).2))).1)
        (R ((u : ℝ) * (Real.pi / 2),
          (multipleTime m (R (-((u : ℝ) * (Real.pi / 2)), (t, s))).1,
            (R (-((u : ℝ) * (Real.pi / 2)), (t, s))).2))).2 := by
  rw [turnedMultiple, turnedLoop_apply, iterateLoop_apply, turnedLoop_apply]

/-- The homotopy between the two multiplications. -/
def turnHomotopy (Z : Spectrum) (m : ℕ) : Z.loop.loop ⟶ Z.loop.loop.paths where
  app n := ⟨fun P => (⟨fun u => turnedMultiple R hb m u P, (continuous_turnedMultiple R hb m).comp
      (continuous_const.prodMk continuous_id)⟩ : C(I, Z.loop.loop.space n)),
    ContinuousMap.continuous_of_continuous_uncurry _ (continuous_turnedMultiple R hb (Z := Z) (n := n) m)⟩
  map_base n := ContinuousMap.ext fun u => Path.ext (funext fun t => Path.ext (funext fun s =>
    (turnedMultiple_apply R hb m u (Path.refl _) t s).trans rfl))
  comm n τ P := ContinuousMap.ext fun u => Path.ext (funext fun t => Path.ext (funext fun s =>
    (turnedMultiple_apply R hb m u (Z.loop.structureLoop (τ, P)) t s).trans
      (congrArg (fun x => Z.structureMap n (τ, x)) (turnedMultiple_apply R hb m u P t s)).symm))

end Turn

/-- The multiplications by `m` in the two coordinates of a twofold loop spectrum are one morphism
of the stable homotopy category. -/
theorem Q_loopMultiple_loop (Z : Spectrum) (m : ℕ) :
    stableEquivalences.Q.map (Z.loop.loopMultiple m) =
      stableEquivalences.Q.map (loopMap (Z.loopMultiple m)) := by
  obtain ⟨R, hb, h0, h1, h2⟩ : ∃ R : C(ℝ × (I × I), I × I),
      (∀ θ (z : I × I), ((z.1 = 0 ∨ z.1 = 1) ∨ z.2 = 0 ∨ z.2 = 1) →
        ((R (θ, z)).1 = 0 ∨ (R (θ, z)).1 = 1) ∨ (R (θ, z)).2 = 0 ∨ (R (θ, z)).2 = 1) ∧
      (∀ z, R (0, z) = z) ∧ (∀ z, R (Real.pi / 2, z) = (unitInterval.symm z.2, z.1)) ∧
      ∀ z, R (-(Real.pi / 2), z) = (z.2, unitInterval.symm z.1) :=
    ⟨⟨_, continuous_turnPair⟩, fun θ _ h => turnPair_boundary θ h, turnPair_zero, turnPair_quarter,
      turnPair_neg_quarter⟩
  refine Q_map_eq_of_homotopy (turnHomotopy R hb Z m) ?_ ?_
  · refine Hom.ext (funext fun n => ContinuousMap.ext fun P => Path.ext (funext fun t =>
      Path.ext (funext fun s => ?_)))
    refine (turnedMultiple_apply R hb m 0 P t s).trans ?_
    simp only [Set.Icc.coe_zero, zero_mul, neg_zero, h0]
    exact (congrArg (fun r : Z.loop.space n => asPath r s)
      (iterateLoop_apply m (asPath (E := Z.loop) P) t)).symm
  · refine Hom.ext (funext fun n => ContinuousMap.ext fun P => Path.ext (funext fun t =>
      Path.ext (funext fun s => ?_)))
    refine (turnedMultiple_apply R hb m 1 P t s).trans ?_
    simp only [Set.Icc.coe_one, one_mul, h1, h2, unitInterval.symm_symm]
    exact (iterateLoop_apply m (asPath ((asPath (E := Z.loop) P) t)) s).symm

/-- A single copy of a loop, concatenated after the constant one, is the loop up to homotopy. -/
def singleCopyHomotopy (E : Spectrum) : E.loop ⟶ E.loop.paths where
  app n := ⟨fun p => (⟨fun u =>
      { toFun := fun s => asPath p (Set.projIcc 0 1 zero_le_one
          (max ((1 - (u : ℝ)) * (2 * s - 1) + u * s) 0))
        continuous_toFun := (map_continuous (asPath p)).comp
          (continuous_projIcc.comp (by fun_prop))
        source' := by
          refine (congrArg (asPath p) (Set.projIcc_of_le_left _ (le_of_eq (max_eq_right ?_)))).trans
            (asPath p).source
          simp [u.2.2]
        target' := by
          refine (congrArg (asPath p) ?_).trans (asPath p).target
          norm_num },
      Path.continuous_uncurry_iff.1 ((map_continuous (asPath p)).comp
        (continuous_projIcc.comp (by fun_prop)))⟩ : C(I, E.loop.space n)),
    ContinuousMap.continuous_of_continuous_uncurry _ (Path.continuous_uncurry_iff.1
      (show Continuous fun r : (Path (E.base n) (E.base n) × I) × I =>
          r.1.1 (Set.projIcc 0 1 zero_le_one
            (max ((1 - (r.1.2 : ℝ)) * (2 * r.2 - 1) + r.1.2 * r.2) 0)) from
        Continuous.eval (F := Path (E.base n) (E.base n))
          (continuous_fst.comp continuous_fst) (continuous_projIcc.comp (by fun_prop))))⟩
  map_base n := ContinuousMap.ext fun _ => Path.ext rfl
  comm n t p := ContinuousMap.ext fun _ => Path.ext rfl

/-- The multiple by one is the identity in the stable homotopy category. -/
theorem Q_loopMultiple_one (E : Spectrum) :
    stableEquivalences.Q.map (E.loopMultiple 1) = 𝟙 (stableEquivalences.Q.obj E.loop) := by
  refine (Q_map_eq_of_homotopy (singleCopyHomotopy E) ?_ ?_).trans (stableEquivalences.Q.map_id _)
  · refine Hom.ext (funext fun n => ContinuousMap.ext fun p => Path.ext (funext fun s => ?_))
    refine Eq.trans ?_ (iterateLoop_apply 1 (asPath p) s).symm
    refine congrArg (asPath p) ?_
    rw [multipleTime]
    split_ifs with h
    · exact Set.projIcc_of_le_left _ (le_of_eq (max_eq_right (by norm_num; linarith)))
    · refine congrArg (Set.projIcc 0 1 zero_le_one) ?_
      rw [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero, max_eq_left]
      linarith
  · refine Hom.ext (funext fun n => ContinuousMap.ext fun p => Path.ext (funext fun s => ?_))
    refine congrArg (asPath p) ((congrArg (Set.projIcc 0 1 zero_le_one) ?_).trans (Set.projIcc_val _ s))
    rw [Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul, max_eq_left s.2.1]

end Spectrum

end StableHomotopy

end Canon

end
