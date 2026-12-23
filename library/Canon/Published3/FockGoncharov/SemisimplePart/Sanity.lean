/-
Tests of the semisimple part of the monodromy about a puncture.
-/
import Canon.FockGoncharov.HigherTeichmuller.FramedLocalSystem.Sanity
import Canon.FockGoncharov.HigherTeichmuller.FramingActions
import Canon.Lemmas.BordismPresentation.GenusZero.ChartOrientation
import Canon.Lemmas.FurtherTheory.DualSystem.Puncture
import Canon.Lemmas.FurtherNotions.LegoGraph.HoleWinding
import Canon.Lemmas.Topology.LocalSignComp
import Canon.Published3.FockGoncharov.SemisimplePart
import Canon.Published3.Skein.PuncturedPlane
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic

/-!
# Tests of the semisimple part of the monodromy about a puncture

The eigenvalues at a flag exist exactly for the elements that fix the flag, are unique up to a
common factor and are multiplicative.  Every puncture of an oriented surface has a semisimple part,
which is one point of the Cartan group and depends neither on the coordinate nor on the system
within its isomorphism class; the Weyl group permutes the eigenvalues.  On the punctured plane a
system with the monodromy `diag (1, 2, 3)` has these eigenvalues in the order of the framing.
-/

namespace Published3.SemisimplePartSanity

open FockGoncharov Matrix Filter Topology Metric
open scoped ContDiff Manifold MatrixGroups

universe u v

variable {K : Type v} [Field K] {m : ℕ} {A A' : PGL(m, K)} {F F' : Flag K m} {t t' : Fin m → K}

/-- The diagonal entries of upper triangular matrices multiply. -/
private theorem mul_apply_self {b b' : GL (Fin m) K} (hb : b ∈ HigherTeichmuller.borelUpper m K)
    (hb' : b' ∈ HigherTeichmuller.borelUpper m K) (i : Fin m) :
    ((b * b' : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) i i =
      (b : Matrix (Fin m) (Fin m) K) i i * (b' : Matrix (Fin m) (Fin m) K) i i := by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i (fun k _ hk => ?_) (by simp)]
  rcases lt_or_gt_of_ne hk with h | h
  · rw [show (b : Matrix (Fin m) (Fin m) K) i k = 0 from hb h, zero_mul]
  · rw [show (b' : Matrix (Fin m) (Fin m) K) k i = 0 from hb' h, mul_zero]

/-- The diagonal entries of an upper triangular invertible matrix and of its inverse. -/
private theorem inv_apply_self {b : GL (Fin m) K} (hb : b ∈ HigherTeichmuller.borelUpper m K)
    (i : Fin m) : ((b⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) i i *
      (b : Matrix (Fin m) (Fin m) K) i i = 1 := by
  rw [← mul_apply_self (inv_mem hb) hb, inv_mul_cancel, Units.val_one, Matrix.one_apply_eq]

/-- Two matrices have the same class when they differ by a scalar. -/
private theorem mk_eq_mk {a a' : GL (Fin m) K} :
    ProjGenLinGroup.mk a' = ProjGenLinGroup.mk a ↔
      ∃ c : Kˣ, a' = GeneralLinearGroup.scalar (Fin m) c * a := by
  refine eq_comm.trans (QuotientGroup.eq.trans ?_)
  rw [GeneralLinearGroup.center_eq_range_scalar]
  refine exists_congr fun c => ?_
  rw [eq_inv_mul_iff_mul_eq, eq_comm, show GeneralLinearGroup.scalar (Fin m) c * a =
    a * GeneralLinearGroup.scalar (Fin m) c from (Subgroup.mem_center_iff.1
      (GeneralLinearGroup.center_eq_range_scalar (n := Fin m) (R := K) ▸ ⟨c, rfl⟩) a).symm]

/-- The eigenvalues can be read off in any basis that spans the flag. -/
theorem exists_upperTriangular (g : GL (Fin m) K) (h : IsFlagSpectrum A (g : Flag K m) t) :
    ∃ b ∈ HigherTeichmuller.borelUpper m K, ProjGenLinGroup.mk (g * b * g⁻¹) = A ∧
      ∀ i, (b : Matrix (Fin m) (Fin m) K) i i = t i := by
  obtain ⟨g', b, hg, hb, rfl, ht⟩ := h
  have ha := QuotientGroup.eq.1 hg
  refine ⟨(g'⁻¹ * g)⁻¹ * b * (g'⁻¹ * g), mul_mem (mul_mem (inv_mem ha) hb) ha,
    congrArg _ (by group), fun i => ?_⟩
  rw [mul_apply_self (mul_mem (inv_mem ha) hb) ha, mul_apply_self (inv_mem ha) hb, ht,
    mul_right_comm, inv_apply_self ha, one_mul]

/-- An element with eigenvalues at a flag fixes the flag. -/
theorem smul_eq (h : IsFlagSpectrum A F t) : A • F = F := by
  obtain ⟨g, b, rfl, hb, rfl, -⟩ := h
  exact (projGenLinGroup_smul_flag_eq_iff _ _).2 (by simpa [mul_assoc] using hb)

/-- Every element that fixes a flag has eigenvalues at it, and these are not zero. -/
theorem exists_isFlagSpectrum (h : A • F = F) : ∃ t, IsFlagSpectrum A F t ∧ ∀ i, t i ≠ 0 := by
  induction A using ProjGenLinGroup.induction_on with
  | mk a =>
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective F
    have hb := (projGenLinGroup_smul_flag_eq_iff _ _).1 h
    exact ⟨_, ⟨g, g⁻¹ * a * g, rfl, hb, congrArg _ (by group), fun _ => rfl⟩,
      fun i => right_ne_zero_of_mul_eq_one (inv_apply_self hb i)⟩

/-- The eigenvalues are determined up to a common factor, and to nothing better: together they are
one point of the Cartan group of `PGL_m`. -/
theorem isFlagSpectrum_iff (h : IsFlagSpectrum A F t) :
    IsFlagSpectrum A F t' ↔ ∃ c : Kˣ, ∀ i, t' i = c * t i := by
  obtain ⟨g, b, rfl, hb, rfl, ht⟩ := h
  constructor
  · intro h'
    obtain ⟨b', -, e, ht'⟩ := exists_upperTriangular g h'
    rw [map_mul, map_mul, map_mul, map_mul, mul_left_inj, mul_right_inj] at e
    obtain ⟨c, rfl⟩ := mk_eq_mk.1 e
    refine ⟨c, fun i => ?_⟩
    rw [← ht', ← ht]
    simp [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_mul]
  · rintro ⟨c, hc⟩
    have hs : GeneralLinearGroup.scalar (Fin m) c ∈ HigherTeichmuller.borelUpper m K :=
      show (GeneralLinearGroup.scalar (Fin m) c : Matrix (Fin m) (Fin m) K).BlockTriangular id from
        blockTriangular_diagonal _
    refine ⟨g, GeneralLinearGroup.scalar (Fin m) c * b, rfl, mul_mem hs hb, ?_, fun i => ?_⟩
    · rw [map_mul, map_mul, mk_eq_mk.2 ⟨c, rfl⟩, map_mul, map_mul]
    · rw [mul_apply_self hs hb, hc, ht]
      simp [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]

/-- The eigenvalues of a product are the products of the eigenvalues. -/
theorem mul (h : IsFlagSpectrum A F t) (h' : IsFlagSpectrum A' F t') :
    IsFlagSpectrum (A * A') F (t * t') := by
  obtain ⟨g, b, rfl, hb, rfl, ht⟩ := h
  obtain ⟨b', hb', rfl, ht'⟩ := exists_upperTriangular g h'
  exact ⟨g, b * b', rfl, mul_mem hb hb', by rw [← map_mul]; congr 1; group, fun i => by
    rw [mul_apply_self hb hb', ht, ht', Pi.mul_apply]⟩

/-- The eigenvalues do not change when the element and the flag are moved together. -/
theorem smul_flag (C : PGL(m, K)) (h : IsFlagSpectrum A F t) :
    IsFlagSpectrum (C * A * C⁻¹) (C • F) t := by
  induction C using ProjGenLinGroup.induction_on with
  | mk c =>
    obtain ⟨g, b, rfl, hb, rfl, ht⟩ := h
    exact ⟨c * g, b, rfl, hb, by rw [← map_inv, ← map_mul, ← map_mul]; congr 1; group, ht⟩

/-- The eigenvalues at a flag are, with their multiplicities and up to the common factor, the roots
of the characteristic polynomial. -/
theorem charpoly_eq {a : GL (Fin m) K} (h : IsFlagSpectrum (ProjGenLinGroup.mk a) F t) :
    ∃ c : Kˣ, (a : Matrix (Fin m) (Fin m) K).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (c * t i)) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective F
  have hb := (projGenLinGroup_smul_flag_eq_iff _ _).1 (smul_eq h)
  obtain ⟨c, hc⟩ := (isFlagSpectrum_iff h).1
    ⟨g, g⁻¹ * a * g, rfl, hb, congrArg _ (by group), fun _ => rfl⟩
  refine ⟨c, ?_⟩
  rw [← Matrix.charpoly_units_conj' g, ← Matrix.coe_units_inv]
  refine (Matrix.charpoly_of_isUpperTriangular _ hb).trans (Finset.prod_congr rfl fun i _ => ?_)
  rw [hc]

/-- In a flag in the position `w` to the first one the eigenvalues stand in the order `w`: the Weyl
group acts on the Cartan group by permutations. -/
theorem comp_perm (h : IsFlagSpectrum A F t) (hF' : A • F' = F') {w : Equiv.Perm (Fin m)}
    (hw : HasRelativePosition F F' w) : IsFlagSpectrum A F' (t ∘ w) := by
  obtain ⟨g, g', rfl, rfl, e⟩ := hw
  obtain ⟨b, hb, rfl, ht⟩ := exists_upperTriangular g h
  obtain rfl : g' = g * permGL w := Units.ext (e.trans (mul_permGL g w).symm)
  refine ⟨_, _, rfl, (projGenLinGroup_smul_flag_eq_iff _ _).1 hF', congrArg _ (by group),
    fun i => ?_⟩
  rw [show (g * permGL w)⁻¹ * (g * b * g⁻¹) * (g * permGL w) = (permGL w)⁻¹ * b * permGL w by group,
    mul_permGL]
  show ((1 : Matrix (Fin m) (Fin m) K).submatrix w id * (b : Matrix (Fin m) (Fin m) K)) i (w i) = _
  simp [Matrix.mul_apply, Matrix.one_apply, ht]

/-! ### Two by two matrices -/

/-- The matrix `(2 1; 0 3)` has the eigenvalue `2` on the line of `(1, 0)` and `3` on that of
`(1, 1)`: at the flag of the first line the eigenvalues are `2, 3`, at that of the second `3, 2`. -/
theorem isFlagSpectrum_shear {a g : GL (Fin 2) ℚ}
    (ha : (a : Matrix (Fin 2) (Fin 2) ℚ) = !![2, 1; 0, 3])
    (hg : (g : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 0; 1, 1]) :
    IsFlagSpectrum (ProjGenLinGroup.mk a) ((1 : GL (Fin 2) ℚ) : Flag ℚ 2) ![2, 3] ∧
      IsFlagSpectrum (ProjGenLinGroup.mk a) (g : Flag ℚ 2) ![3, 2] := by
  constructor
  · refine ⟨1, a, rfl, fun i j hij => ?_, congrArg _ (by group), fun i => ?_⟩
    · rw [ha]
      fin_cases i <;> fin_cases j <;> simp_all
    · rw [ha]
      fin_cases i <;> simp
  · refine ⟨g, GeneralLinearGroup.mkOfDetNeZero !![3, 1; 0, 2] (by norm_num [det_fin_two_of]), rfl,
      fun i j hij => ?_, congrArg _ (mul_inv_eq_iff_eq_mul.2 (Units.ext ?_)), fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all
    · rw [Units.val_mul, Units.val_mul, ha, hg]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases i <;> simp

/-- The eigenvalues at a flag come in an order. -/
theorem not_isFlagSpectrum_shear_swap {a : GL (Fin 2) ℚ}
    (ha : (a : Matrix (Fin 2) (Fin 2) ℚ) = !![2, 1; 0, 3]) :
    ¬ IsFlagSpectrum (ProjGenLinGroup.mk a) ((1 : GL (Fin 2) ℚ) : Flag ℚ 2) ![3, 2] := by
  intro h
  obtain ⟨c, hc⟩ := (isFlagSpectrum_iff (isFlagSpectrum_shear ha
    (g := GeneralLinearGroup.mkOfDetNeZero _ (by norm_num [det_fin_two_of])) rfl).1).1 h
  have h0 := hc 0
  have h1 := hc 1
  simp at h0 h1
  linarith

/-- At a line that is no eigenline there are no eigenvalues. -/
theorem not_isFlagSpectrum_shear_line {a g : GL (Fin 2) ℚ}
    (ha : (a : Matrix (Fin 2) (Fin 2) ℚ) = !![2, 1; 0, 3])
    (hg : (g : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 0; -1, 1]) (t : Fin 2 → ℚ) :
    ¬ IsFlagSpectrum (ProjGenLinGroup.mk a) (g : Flag ℚ 2) t := by
  intro h
  have hb := (projGenLinGroup_smul_flag_eq_iff _ _).1 (smul_eq h)
    (show id (0 : Fin 2) < id 1 by decide)
  norm_num [ha, hg, Matrix.inv_def, Matrix.mul_apply, Fin.sum_univ_two, det_fin_two,
    adjugate_fin_two] at hb

/-! ### The monodromy about a puncture -/

section Puncture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {P : Finset M} {o : Manifold.Orientation I M}
  {L L' : FramedLocalSystem K m P} {p : P} {e e' : OpenPartialHomeomorph M ℂ}

/-- The origin belongs to a coordinate about the puncture. -/
private theorem zero_mem_target (he : IsPunctureCoordinate o p e) : (0 : ℂ) ∈ e.target :=
  he.2.2.1 (mem_closedBall_self zero_le_one)

/-- A coordinate about the puncture vanishes there. -/
private theorem apply_eq_zero (he : IsPunctureCoordinate o p e) : e p = 0 := by
  rw [← he.1, e.right_inv (zero_mem_target he)]

/-- The loop once round the circle. -/
private noncomputable def turn : Path (1 : Circle) 1 where
  toFun s := Circle.exp (2 * Real.pi * s)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The flags at `p` are carried to one another by the transport in `V`. -/
private def IsFlat (L : FramedLocalSystem K m P) (p : P) (V : Set M) : Prop :=
  ∀ (x y : ↥((P : Set M)ᶜ)) (γ : Path x y), (∀ s, (γ s : M) ∈ V) →
    L.flag p y = transport L.localSystem γ • L.flag p x

/-- The eigenvalues along a map of the circle. -/
private def Along (L : FramedLocalSystem K m P) (p : P) (f : C(Circle, ↥((P : Set M)ᶜ)))
    (t : Fin m → K) : Prop :=
  IsFlagSpectrum (transport L.localSystem (turn.map f.continuous)) (L.flag p (f 1)) t

omit [ChartedSpace H M] [IsManifold I ∞ M] in
/-- Freely homotopic loops have the same eigenvalues. -/
private theorem Along.of_homotopy {V : Set M} (hV : IsFlat L p V)
    {f g : C(Circle, ↥((P : Set M)ᶜ))} (F : f.Homotopy g) (hF : ∀ q, (F q : M) ∈ V)
    (h : Along L p f t) : Along L p g t := by
  have e : transport L.localSystem (turn.map g.continuous) =
      transport L.localSystem (F.evalAt 1) * transport L.localSystem (turn.map f.continuous) *
        (transport L.localSystem (F.evalAt 1))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, ← FramedLocalSystemSanity.transport_trans,
      ← FramedLocalSystemSanity.transport_trans]
    exact (congrArg L.localSystem.map
      (Quotient.sound (Path.Homotopic.map_trans_evalAt F turn))).symm
  rw [Along, e, hV _ _ (F.evalAt 1) fun s => hF _]
  exact smul_flag _ h

/-- A map to the punctured unit disc, seen on the surface. -/
private noncomputable def onSurface (he : IsPunctureCoordinate o p e) {X : Type*}
    [TopologicalSpace X] (w : C(X, ℂ)) (hw : ∀ x, w x ≠ 0 ∧ ‖w x‖ ≤ 1) : C(X, ↥((P : Set M)ᶜ)) where
  toFun x := ⟨e.symm (w x), fun h => (hw x).1
    (he.2.2.2 _ (mem_closedBall_zero_iff.2 (hw x).2) h)⟩
  continuous_toFun := (e.continuousOn_symm.comp_continuous w.continuous fun x =>
    he.2.2.1 (mem_closedBall_zero_iff.2 (hw x).2)).subtype_mk _

/-- A free homotopy in the punctured unit disc keeps the eigenvalues. -/
private theorem Along.of_disc (he : IsPunctureCoordinate o p e)
    (hV : IsFlat L p (e.symm '' closedBall 0 1)) {f g : C(Circle, ↥((P : Set M)ᶜ))}
    (w : C(unitInterval × Circle, ℂ)) (hw : ∀ x, w x ≠ 0 ∧ ‖w x‖ ≤ 1)
    (h0 : ∀ u, (f u : M) = e.symm (w (0, u))) (h1 : ∀ u, (g u : M) = e.symm (w (1, u)))
    (h : Along L p f t) : Along L p g t :=
  h.of_homotopy hV
    { toContinuousMap := onSurface he w hw
      map_zero_left := fun u => Subtype.ext (h0 u).symm
      map_one_left := fun u => Subtype.ext (h1 u).symm }
    fun q => ⟨w q, mem_closedBall_zero_iff.2 (hw q).2, rfl⟩

/-- The circle of radius `r` about the puncture. -/
private noncomputable def ringMap (he : IsPunctureCoordinate o p e) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) : C(Circle, ↥((P : Set M)ᶜ)) :=
  onSurface he ⟨fun u => r * u, by fun_prop⟩ fun u =>
    ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero u),
      (show ‖(r : ℂ) * u‖ = r by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hr.le]).trans_le hr1⟩

/-- The eigenvalues along the circles about the puncture are the same. -/
private theorem Along.of_ring {he : IsPunctureCoordinate o p e}
    (hV : IsFlat L p (e.symm '' closedBall 0 1)) {r s : ℝ} {hr : 0 < r} {hr1 : r ≤ 1} (hs : 0 < s)
    (hs1 : s ≤ 1) (h : Along L p (ringMap he hr hr1) t) : Along L p (ringMap he hs hs1) t := by
  have key (a : unitInterval) :
      0 < (1 - a : ℝ) * r + a * s ∧ (1 - a : ℝ) * r + a * s ≤ 1 := by
    have h0 := a.2.1
    have h1 := a.2.2
    constructor
    · rcases eq_or_lt_of_le h0 with h | h
      · rw [← h]; simpa
      · have := mul_pos h hs
        nlinarith
    · nlinarith
  refine h.of_disc he hV ⟨fun q => (((1 - q.1 : ℝ) * r + q.1 * s : ℝ) : ℂ) * q.2, by fun_prop⟩
    (fun q => ?_) (fun u => ?_) fun u => ?_
  · have := key q.1
    refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 this.1.ne') (Circle.coe_ne_zero _), ?_⟩
    show ‖(((1 - q.1 : ℝ) * r + q.1 * s : ℝ) : ℂ) * q.2‖ ≤ 1
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg this.1.le]
    exact this.2
  · show e.symm _ = e.symm _
    simp
  · show e.symm _ = e.symm _
    simp

/-- The eigenvalues about the puncture are those along the unit circle of a coordinate. -/
private theorem hasPunctureSpectrum_iff_along : HasPunctureSpectrum o L p t ↔
    ∃ (e : OpenPartialHomeomorph M ℂ) (he : IsPunctureCoordinate o p e),
      IsFlat L p (e.symm '' closedBall 0 1) ∧ Along L p (ringMap he one_pos le_rfl) t := by
  constructor
  · rintro ⟨e, he, hV, x, γ, hγ, h⟩
    have hr : ∀ u, (ringMap he one_pos le_rfl u : M) = e.symm u := fun u => by
      show e.symm _ = e.symm _
      simp
    obtain rfl : x = ringMap he one_pos le_rfl 1 := Subtype.ext (by
      rw [hr, ← γ.source, hγ]
      simp)
    have hγ' : turn.map (ringMap he one_pos le_rfl).continuous = γ :=
      Path.ext (funext fun s => Subtype.ext ((hr _).trans (hγ s).symm))
    exact ⟨e, he, hV, show IsFlagSpectrum _ _ _ from hγ'.symm ▸ h⟩
  · rintro ⟨e, he, hV, h⟩
    refine ⟨e, he, hV, _, turn.map (ringMap he one_pos le_rfl).continuous, fun s => ?_, h⟩
    show e.symm _ = e.symm _
    simp [turn]

/-- A coordinate that vanishes at the puncture is one about the puncture when it is stretched. -/
private theorem exists_stretched (h0 : e.symm 0 = p)
    (ho : Surface.PreservesOrientationAt o e.symm 0) {r : ℝ} (hr : 0 < r)
    (ht : closedBall 0 r ⊆ e.target) (hP : ∀ z ∈ closedBall (0 : ℂ) r, e.symm z ∈ P → z = 0) :
    ∃ e' : OpenPartialHomeomorph M ℂ, IsPunctureCoordinate o p e' ∧
      e'.symm '' closedBall 0 1 ⊆ e.symm '' closedBall 0 r := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  let e' := e.transHomeomorph (Homeomorph.mulLeft₀ (r : ℂ)⁻¹ (inv_ne_zero hr0))
  have hsymm : ∀ z, e'.symm z = e.symm (r * z) := fun z => by
    show e.symm ((Homeomorph.mulLeft₀ (r : ℂ)⁻¹ _).symm z) = _
    simp
  have hball : ∀ z ∈ closedBall (0 : ℂ) 1, r * z ∈ closedBall (0 : ℂ) r := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hz
  refine ⟨e', ⟨?_, ?_, fun z hz => ?_, fun z hz h => ?_⟩, ?_⟩
  · rw [hsymm, mul_zero, h0]
  · have h : e'.symm = e.symm ∘ fun z => r * z := funext hsymm
    rw [h]
    exact Surface.PreservesOrientationAt.comp_right (by simpa using ho)
      (Complex.isOrientationPreservingAt_of_hasDerivAt (c := r)
        (by simpa using (hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ)) hr0
        (.of_forall fun y => by fun_prop))
  · show (Homeomorph.mulLeft₀ (r : ℂ)⁻¹ _).symm z ∈ e.target
    simpa using ht (hball z hz)
  · rw [hsymm] at h
    exact (mul_eq_zero.1 (hP _ (hball z hz) h)).resolve_left hr0
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, hball z hz, (hsymm z).symm⟩

/-- A coordinate that vanishes at the puncture gives coordinates about it with small discs. -/
private theorem exists_small [T1Space M] (hs : e.symm 0 = p) (ht : (0 : ℂ) ∈ e.target)
    (ho : Surface.PreservesOrientationAt o e.symm 0) {U : Set M} (hU : U ∈ 𝓝 (p : M)) :
    ∃ e' : OpenPartialHomeomorph M ℂ, IsPunctureCoordinate o p e' ∧
      e'.symm '' closedBall 0 1 ⊆ U := by
  have hP : ((P : Set M) \ {(p : M)})ᶜ ∈ 𝓝 (p : M) :=
    (P.finite_toSet.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  have hN : U ∩ ((P : Set M) \ {(p : M)})ᶜ ∈ 𝓝 (e.symm 0) := by
    rw [hs]
    exact inter_mem hU hP
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem (e.open_target.mem_nhds ht) ((e.continuousAt_symm ht).preimage_mem_nhds hN))
  obtain ⟨e', he', hsub⟩ := exists_stretched hs ho hr (fun z hz => (hball hz).1)
    fun z hz hzP => by
      by_contra hz0
      refine (hball hz).2.2 ⟨hzP, fun h => hz0 ?_⟩
      exact e.symm.injOn (hball hz).1 ht ((Set.mem_singleton_iff.1 h).trans hs.symm)
  refine ⟨e', he', hsub.trans ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (hball hz).2.1

/-- The change between two coordinates about the puncture preserves orientation. -/
private theorem isOrientationPreservingAt_change [FiniteDimensional ℝ E]
    (he : IsPunctureCoordinate o p e) (he' : IsPunctureCoordinate o p e') :
    IsOrientationPreservingAt (e' ∘ e.symm) 0 := by
  have hU := e.isOpen_inter_preimage_symm e'.open_source
  have hm : (0 : ℂ) ∈ e.target ∩ e.symm ⁻¹' e'.source := ⟨zero_mem_target he, by
    rw [Set.mem_preimage, he.1, ← he'.1]
    exact e'.map_target (zero_mem_target he')⟩
  refine (Complex.isOrientationPreservingAt_or_conj hU (e'.continuousOn.comp
    (e.continuousOn_symm.mono Set.inter_subset_left) fun _ hz => hz.2) (fun a ha b hb hab =>
      e.symm.injOn ha.1 hb.1 (e'.injOn ha.2 hb.2 hab)) hm).resolve_right fun h => ?_
  have h1 := Complex.isOrientationPreservingAt_comp_conj h
  refine BordismPresentation.not_preservesOrientationAt_conj he.2.1
    ((Surface.PreservesOrientationAt.comp_right (φ := e'.symm) ?_ h1).congr ?_)
  · simpa [he.1, apply_eq_zero he'] using he'.2.1
  · have hc : Continuous (starRingEnd ℂ) := Complex.continuous_conj
    filter_upwards [hc.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simpa using hm))] with z hz
    exact e'.left_inv hz.2

/-- The eigenvalues along the unit circles of two coordinates are the same. -/
private theorem Along.change [FiniteDimensional ℝ E] {he : IsPunctureCoordinate o p e}
    (hV : IsFlat L p (e.symm '' closedBall 0 1)) (he' : IsPunctureCoordinate o p e')
    (hV' : IsFlat L p (e'.symm '' closedBall 0 1)) (h : Along L p (ringMap he one_pos le_rfl) t) :
    Along L p (ringMap he' one_pos le_rfl) t := by
  have hg0 : (e' ∘ e.symm) 0 = 0 := by rw [Function.comp_apply, he.1, apply_eq_zero he']
  obtain ⟨ε, hε, hlog⟩ := FurtherNotions.LegoGraph.exists_hasLogOn_div
    (isOrientationPreservingAt_change he he')
  have hU := e.isOpen_inter_preimage_symm e'.open_source
  have hm : (0 : ℂ) ∈ e.target ∩ e.symm ⁻¹' e'.source := ⟨zero_mem_target he, by
    rw [Set.mem_preimage, he.1, ← he'.1]
    exact e'.map_target (zero_mem_target he')⟩
  have hc : ContinuousOn (e' ∘ e.symm) (e.target ∩ e.symm ⁻¹' e'.source) :=
    e'.continuousOn.comp (e.continuousOn_symm.mono Set.inter_subset_left) fun _ hz => hz.2
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (hU.mem_nhds hm)
    ((hc.continuousAt (hU.mem_nhds hm)).preimage_mem_nhds
      (hg0.symm ▸ ball_mem_nhds (0 : ℂ) one_pos)))
  rw [hg0] at hball
  let r := min (min (ε / 2) (δ / 2)) 1
  have hr : 0 < r := by positivity
  have hr1 : r ≤ 1 := min_le_right _ _
  have hrε : r < ε := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hrδ : r < δ := (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
  obtain ⟨ψ, hψ, hψg⟩ := hlog r ⟨hr, hrε⟩
  have hnorm : ∀ u : Circle, ‖(r : ℂ) * u‖ = r := fun u => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hne : ∀ u : Circle, (r : ℂ) * u ≠ 0 := fun u =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero u)
  have hmem : ∀ u : Circle, (r : ℂ) * u ∈ sphere (0 : ℂ) r := fun u =>
    mem_sphere_zero_iff_norm.2 (hnorm u)
  have hg (u : Circle) : (r : ℂ) * u * Complex.exp (ψ (r * u)) = (e' ∘ e.symm) (r * u) := by
    have h := hψg _ (hmem u)
    simp only [hg0, sub_zero] at h
    rw [← h, mul_div_cancel₀ _ (hne u)]
  have hin : ∀ u : Circle, (r : ℂ) * u ∈ ball (0 : ℂ) δ := fun u =>
    mem_ball_zero_iff.2 ((hnorm u).trans_lt hrδ)
  have hψc : Continuous fun u : Circle => ψ (r * u) :=
    hψ.comp_continuous (by fun_prop) hmem
  have hlt : ∀ u : Circle, ‖(r : ℂ) * u * Complex.exp (ψ (r * u))‖ ≤ 1 := fun u => by
    rw [hg]
    exact (mem_ball_zero_iff.1 (hball (hin u)).2).le
  refine Along.of_ring hV' (hr := hr) (hr1 := hr1) one_pos le_rfl (Along.of_disc he' hV'
    ⟨fun q => r * q.2 * Complex.exp ((1 - q.1 : ℝ) * ψ (r * q.2)), ?_⟩ (fun q => ⟨?_, ?_⟩)
      (fun u => ?_) (fun u => ?_) (Along.of_ring hV hr hr1 h))
  · exact (continuous_const.mul (by fun_prop)).mul (Complex.continuous_exp.comp
      (Continuous.mul (by fun_prop) (hψc.comp continuous_snd)))
  · exact mul_ne_zero (hne _) (Complex.exp_ne_zero _)
  · have h := hlt q.2
    have h0 := q.1.2.1
    have h1 := q.1.2.2
    rw [norm_mul, hnorm, Complex.norm_exp] at h
    show ‖(r : ℂ) * q.2 * Complex.exp ((1 - q.1 : ℝ) * ψ (r * q.2))‖ ≤ 1
    rw [norm_mul, hnorm, Complex.norm_exp, Complex.re_ofReal_mul]
    rcases le_total (ψ (r * q.2)).re 0 with hψ0 | hψ0
    · exact mul_le_one₀ hr1 (Real.exp_pos _).le
        (Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (by linarith) hψ0))
    · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hr.le) h
      nlinarith
  · show e.symm (r * u) =
      e'.symm (r * u * Complex.exp (((1 - (0 : unitInterval) : ℝ) : ℂ) * ψ (r * u)))
    rw [show (((1 - (0 : unitInterval) : ℝ) : ℂ) * ψ (r * u)) = ψ (r * u) by simp, hg]
    exact (e'.left_inv (hball (hin u)).1.2).symm
  · show e'.symm (r * u) =
      e'.symm (r * u * Complex.exp (((1 - (1 : unitInterval) : ℝ) : ℂ) * ψ (r * u)))
    simp

/-- The eigenvalues may be read along the unit circle of any coordinate about the puncture in whose
disc the flags are flat. -/
private theorem along_of_hasPunctureSpectrum [FiniteDimensional ℝ E]
    (h : HasPunctureSpectrum o L p t) (he : IsPunctureCoordinate o p e)
    (hV : IsFlat L p (e.symm '' closedBall 0 1)) :
    Along L p (ringMap he one_pos le_rfl) t := by
  obtain ⟨e', he', hV', h'⟩ := hasPunctureSpectrum_iff_along.1 h
  exact h'.change hV' he hV

/-- The semisimple part about a puncture is determined up to a common factor, and to nothing better:
it is one point of the Cartan group. -/
theorem hasPunctureSpectrum_iff [FiniteDimensional ℝ E] (h : HasPunctureSpectrum o L p t) :
    HasPunctureSpectrum o L p t' ↔ ∃ c : Kˣ, ∀ i, t' i = c * t i := by
  obtain ⟨e, he, hV, ha⟩ := hasPunctureSpectrum_iff_along.1 h
  exact ⟨fun h' =>
    (isFlagSpectrum_iff ha).1 (along_of_hasPunctureSpectrum h' he hV), fun h' =>
    hasPunctureSpectrum_iff_along.2 ⟨e, he, hV, (isFlagSpectrum_iff ha).2 h'⟩⟩

/-- Every puncture of an oriented surface without boundary has small coordinate discs. -/
private theorem exists_coordinate [FiniteDimensional ℝ E] [I.Boundaryless] [T1Space M]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I M) (p : P) {U : Set M}
    (hU : U ∈ 𝓝 (p : M)) : ∃ e : OpenPartialHomeomorph M ℂ, IsPunctureCoordinate o p e ∧
      e.symm '' closedBall 0 1 ⊆ U := by
  let A : E ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofFinrankEq (by rw [hE, Complex.finrank_real_complex])
  let e₀ := (chartAt H (p : M)).transHomeomorph I.toHomeomorph
  let e := e₀.transHomeomorph (A.toHomeomorph.trans (Homeomorph.subRight (A (e₀ p))))
  have hp : (p : M) ∈ e.source := mem_chart_source H (p : M)
  have h0 : e p = 0 := sub_self _
  have hs : e.symm 0 = p := by rw [← h0, e.left_inv hp]
  have ht : (0 : ℂ) ∈ e.target := h0 ▸ e.map_source hp
  rcases BordismPresentation.preservesOrientationAt_or_conj hE o e.open_target e.continuousOn_symm
    e.symm.injOn ht with h | h
  · exact exists_small hs ht h hU
  · rw [map_zero] at h
    refine exists_small (e := e.transHomeomorph Complex.conjCLE.toHomeomorph) ?_ ?_ h hU
    · show e.symm (starRingEnd ℂ 0) = p
      rw [map_zero, hs]
    · show starRingEnd ℂ 0 ∈ e.target
      rwa [map_zero]

/-- Every puncture has a semisimple part. -/
theorem exists_hasPunctureSpectrum [FiniteDimensional ℝ E] [I.Boundaryless] [T1Space M]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I M) (L : FramedLocalSystem K m P)
    (p : P) : ∃ t, HasPunctureSpectrum o L p t ∧ ∀ i, t i ≠ 0 := by
  obtain ⟨U, hU, h⟩ := L.flag_flat p
  obtain ⟨e, he, hsub⟩ := exists_coordinate hE o p hU
  have hV : IsFlat L p (e.symm '' closedBall 0 1) := fun x y γ hγ => h x y γ fun s => hsub (hγ s)
  obtain ⟨t, ht, h0⟩ := exists_isFlagSpectrum (hV _ _
    (turn.map (ringMap he one_pos le_rfl).continuous) fun s =>
      ⟨((1 : ℝ) : ℂ) * turn s, by simp [Circle.norm_coe], rfl⟩).symm
  exact ⟨t, hasPunctureSpectrum_iff_along.2 ⟨e, he, hV, ht⟩, h0⟩

/-- The semisimple part may be read in small discs. -/
private theorem exists_along_small [FiniteDimensional ℝ E] [T1Space M]
    (h : HasPunctureSpectrum o L p t) {U : Set M} (hU : U ∈ 𝓝 (p : M)) :
    ∃ (e : OpenPartialHomeomorph M ℂ) (he : IsPunctureCoordinate o p e),
      e.symm '' closedBall 0 1 ⊆ U ∧ Along L p (ringMap he one_pos le_rfl) t := by
  obtain ⟨e, he, hV, ha⟩ := hasPunctureSpectrum_iff_along.1 h
  have hD : e.symm '' closedBall 0 1 ∈ 𝓝 (p : M) :=
    he.1 ▸ e.symm.image_mem_nhds (zero_mem_target he) (closedBall_mem_nhds _ one_pos)
  obtain ⟨e', he', hsub⟩ := exists_small he.1 (zero_mem_target he) he.2.1
    (inter_mem hU hD)
  exact ⟨e', he', fun x hx => (hsub hx).1, ha.change hV he' fun x y γ hγ =>
    hV x y γ fun s => (hsub (hγ s)).2⟩

/-- The points of the unit circle of a coordinate lie in its disc. -/
private theorem ring_mem (he : IsPunctureCoordinate o p e) (u : Circle) :
    (ringMap he one_pos le_rfl u : M) ∈ e.symm '' closedBall 0 1 :=
  ⟨((1 : ℝ) : ℂ) * u, by simp [Circle.norm_coe], rfl⟩

/-- Isomorphic systems have the same semisimple part. -/
theorem hasPunctureSpectrum_of_isIsomorphism [FiniteDimensional ℝ E] [T1Space M]
    {η : ↥((P : Set M)ᶜ) → PGL(m, K)} (h : L.IsIsomorphism L' η)
    (ht : HasPunctureSpectrum o L p t) : HasPunctureSpectrum o L' p t := by
  obtain ⟨U, hU, hflag⟩ := mem_comap.1 (h.2 p)
  obtain ⟨V, hV, hflat⟩ := L'.flag_flat p
  obtain ⟨e, he, hsub, ha⟩ := exists_along_small ht (inter_mem hU hV)
  refine hasPunctureSpectrum_iff_along.2 ⟨e, he, fun x y γ hγ => hflat x y γ fun s =>
    (hsub (hγ s)).2, ?_⟩
  rw [Along, h.1, hflag (hsub (ring_mem he 1)).1]
  exact smul_flag _ ha

/-- The map to the Cartan group is equivariant for the Weyl group at the puncture, which puts the
eigenvalues into another order. -/
theorem hasPunctureSpectrum_weyl [FiniteDimensional ℝ E] [T1Space M] {w : P → Equiv.Perm (Fin m)}
    (h : IsWeylImage w L L') (hp : (p : M) ∉ TopManifold.boundary 2 M)
    (ht : HasPunctureSpectrum o L p t) : HasPunctureSpectrum o L' p (t ∘ w p) := by
  obtain ⟨U, hU, hflag⟩ := mem_comap.1 (h.2 p)
  obtain ⟨V, hV, hflat⟩ := L'.flag_flat p
  obtain ⟨e, he, hsub, ha⟩ := exists_along_small ht (inter_mem hU hV)
  have hV' : IsFlat L' p (e.symm '' closedBall 0 1) := fun x y γ hγ => hflat x y γ fun s =>
    (hsub (hγ s)).2
  refine hasPunctureSpectrum_iff_along.2 ⟨e, he, hV', ?_⟩
  have hfix := (hV' _ _ (turn.map (ringMap he one_pos le_rfl).continuous)
    fun s => ring_mem he _).symm
  rw [h.1] at hfix
  rw [Along, h.1]
  exact comp_perm ha hfix ((hflag (hsub (ring_mem he 1)).1).2 hp)

end Puncture

/-! ### The punctured plane -/

section Plane

open FurtherTheory.DualPuncture UnipotentPuncture

/-- The usual coordinate of the plane is one about the origin. -/
private theorem isPunctureCoordinate_refl : IsPunctureCoordinate planeOrientation
    (⟨0, Finset.mem_singleton_self 0⟩ : origin) (OpenPartialHomeomorph.refl ℂ) := by
  refine ⟨rfl, ⟨LinearEquiv.refl ℝ ℂ, ?_, isOrientationPreservingAt_id 0⟩, Set.subset_univ _,
    fun z _ hz => Finset.mem_singleton.1 hz⟩
  change _root_.Orientation.reindex ℝ ℂ (finCongr Complex.finrank_real_complex.symm)
    (_root_.Orientation.map (Fin 2) (LinearEquiv.refl ℝ ℂ) Complex.orientation) = _
  rw [_root_.Orientation.map_refl]
  exact (Module.Basis.orientation_reindex _ _).symm

/-- The system on the punctured plane with the monodromy `diag (1, 2, 3)`, framed by the coordinate
lines in the order `σ`, has the eigenvalues `1, 2, 3` in this order. -/
theorem hasPunctureSpectrum_diagonal (σ : Equiv.Perm (Fin 3)) :
    HasPunctureSpectrum planeOrientation (diagonalSystem 1 σ) ⟨0, Finset.mem_singleton_self 0⟩
      (![1, 2, 3] ∘ σ) := by
  refine ⟨_, isPunctureCoordinate_refl, fun x y γ _ => (diagonalShift_smul 1 σ _).symm,
    ⟨1, by simp⟩, UnipotentPuncture.circle ⟨1, by simp⟩, fun s => ?_, ?_⟩
  · show (1 : ℂ) * _ = _
    simp [Circle.coe_exp]
  refine comp_perm (F := ((1 : GL (Fin 3) ℂ) : Flag ℂ 3))
    ⟨1, exponentialGL 1 (.ofAdd (Complex.pathLogChange Subtype.val (circle ⟨1, by simp⟩))), rfl, ?_,
      ?_, fun i => ?_⟩ (diagonalShift_smul 1 σ _) ⟨1, permGL σ, rfl, rfl, by simp [permGL]⟩
  · exact blockTriangular_diagonal _
  · rw [one_mul, inv_one, mul_one]
    rfl
  · rw [pathLogChange_circle, ← exponential_turn]
    exact Matrix.diagonal_apply_eq _ _

/-- Without the framing only the set of the eigenvalues would be known: in another order they are
another point of the Cartan group. -/
theorem not_hasPunctureSpectrum_order : ¬ HasPunctureSpectrum planeOrientation (diagonalSystem 1 1)
    ⟨0, Finset.mem_singleton_self 0⟩ ![2, 1, 3] := by
  intro h
  obtain ⟨c, hc⟩ := (hasPunctureSpectrum_iff (hasPunctureSpectrum_diagonal 1)).1 h
  have h0 := hc 0
  have h1 := hc 1
  simp at h0 h1
  rw [← h0] at h1
  norm_num at h1

/-- The other sense of the loop would give the inverses, another point of the Cartan group. -/
theorem not_hasPunctureSpectrum_inverse :
    ¬ HasPunctureSpectrum planeOrientation (diagonalSystem 1 1)
      ⟨0, Finset.mem_singleton_self 0⟩ ![1, 1 / 2, 1 / 3] := by
  intro h
  obtain ⟨c, hc⟩ := (hasPunctureSpectrum_iff (hasPunctureSpectrum_diagonal 1)).1 h
  have h0 := hc 0
  have h1 := hc 1
  simp at h0 h1
  rw [← h0] at h1
  norm_num at h1

end Plane

end Published3.SemisimplePartSanity
