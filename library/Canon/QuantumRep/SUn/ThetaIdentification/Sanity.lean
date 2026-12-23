/-
Tests of the identification of theta functions with vacua.
-/
import Canon.Algebra.Vertex.SlVacua.Sanity
import Canon.Lemmas.FurtherTheory.Faithful.Marking.RelatorArea
import Canon.Lemmas.FurtherNotions.ThetaIdentification
import Canon.Lemmas.FurtherNotions.ThetaIdentification.HalfTurn
import Canon.Lemmas.FurtherNotions.ThetaIdentification.LoopGroup
import Canon.Lemmas.FurtherNotions.ThetaIdentification.Turn
import Canon.Lemmas.FurtherProofs.LaszloHitchin.GluingUnique
import Canon.QuantumRep.SUn.ThetaIdentification

/-!
# Tests of the identification of theta functions with vacua

* The marking of the conjugate curve is conjugate under `z ↦ -z̄`, an involution fixing `i`, and
  turns the orientation; on it the `(0, 1)`-part of a harmonic form turns by `√-1` under `-*`.
* The trivial bundle is glued by no factor and by a factor of non-negative degree; over the
  trivial group of deck transformations no other representation is glued.
* On a marking with turns about `i` a loop glues one representation, and not its inverse.
* Loops are read in the coordinate `z - i`, as poles over a half turn about `i` show.
* Products of loops are taken with the first factor on the left.
* The orbit vector of no factor is the highest weight vector, and loops of positive degree fix it.
* Every stable bundle is glued by a product of loops, and the product glues no other.
* At every point of Teichmüller space the identification exists, and the others are its non-zero
  multiples; in rank and genus two some isomorphism is none, and the vacua have Verlinde's
  dimension.
* Sections have at a point the ratio of their vacua at the orbit vector; the identifications of all
  levels are, up to a scalar, the pull back to the loop group along one trivialisation.
* Every integrable module of weight zero gives the same orbit vectors and identifications.
-/

noncomputable section

open scoped TensorProduct MatrixGroups Topology ComplexConjugate
open CFT FlatConnection LieAlgebra QuantumGroup UpperHalfPlane

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QuantumRep.SUn.ThetaIdentificationSanity

variable {g N : ℕ}

/-- The matrix of the conjugate marking: the off-diagonal entries change sign. -/
theorem reflectConj_apply (a : SL(2, ℝ)) :
    (reflectConj a).1 = !![a.1 0 0, -a.1 0 1; -a.1 1 0, a.1 1 1] := by
  change reflection * a.1 * reflection = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflection, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- Twice conjugate is the marking itself. -/
theorem mirrorMarking_mirrorMarking (h : SurfaceGroupExtension g →* SL(2, ℝ)) :
    mirrorMarking (mirrorMarking h) = h :=
  MonoidHom.ext fun y => Subtype.ext <| by
    change reflection * (reflection * (h y).1 * reflection) * reflection = _
    rw [← mul_assoc, ← mul_assoc, reflection_mul_self, one_mul, mul_assoc, reflection_mul_self,
      mul_one]

/-- **The conjugate curve**: the deck transformations are those of `h` read in `-z̄`. -/
theorem mirrorMarking_smul (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (y : SurfaceGroupExtension g) (z w : ℍ) (hw : (w : ℂ) = -conj (z : ℂ)) :
    ((mirrorMarking h y • w : ℍ) : ℂ) = -conj (((h y • z : ℍ) : ℂ)) := by
  have e : (mirrorMarking h y).1 = _ := reflectConj_apply (h y)
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply, hw]
  simp only [e, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
    Algebra.algebraMap_self_apply, map_div₀, map_add, map_mul, Complex.conj_ofReal,
    Complex.ofReal_neg]
  rw [neg_div']
  ring

/-- The marked point is fixed, and so is a translation turned back. -/
theorem mirrorMarking_translation (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (y : SurfaceGroupExtension g) (hy : (h y).1 = !![1, 1; 0, 1]) :
    (mirrorMarking h y).1 = !![1, -1; 0, 1] := by
  change (reflectConj (h y)).1 = _
  simp [reflectConj_apply, hy]

/-- **The orientation turns**: the conjugate marking sweeps the opposite area, so it is no point of
the Teichmüller space of the oriented surface. -/
theorem relatorArea_mirrorMarking (h : SurfaceGroupExtension g →* SL(2, ℝ)) :
    relatorArea (mirrorMarking h) UpperHalfPlane.I = -relatorArea h UpperHalfPlane.I ∧
      (IsTeichmullerPoint h → ¬ IsTeichmullerPoint (mirrorMarking h)) := by
  have key : relatorArea (mirrorMarking h) UpperHalfPlane.I =
      -relatorArea h UpperHalfPlane.I := by
    have hI : UpperHalfPlane.J • UpperHalfPlane.I = UpperHalfPlane.I :=
      UpperHalfPlane.ext (by simp [UpperHalfPlane.coe_J_smul])
    have := FurtherTheory.Faithful.Marking.relatorArea_reflect (h := h) (h' := mirrorMarking h)
      (fun y p => UpperHalfPlane.ext (by
        rw [mirrorMarking_smul h y p _ (UpperHalfPlane.coe_J_smul p), UpperHalfPlane.coe_J_smul]))
      UpperHalfPlane.I
    rwa [hI] at this
  refine ⟨key, fun hh hm => ?_⟩
  have h1 := hh.2.2.2
  have h2 := hm.2.2.2
  rw [key] at h2
  linarith

/-- The `(0, 1)`-part of a real linear map at a vector of the surface. -/
def antiHolomorphicPart {V : Type*} [AddCommGroup V] [Module ℂ V] (F : ℂ → V) (v : ℂ) : V :=
  (1 / 2 : ℂ) • (F v + Complex.I • F (Complex.I * v))

/-- **Why the bundles are read on the conjugate curve**: in `z` the rotation `-*` multiplies the
`(0, 1)`-part of a harmonic form, which is the variation of the holomorphic structure, by `-√-1`;
in the coordinate `w = -z̄` of the conjugate curve it multiplies it by `√-1`. -/
theorem antiHolomorphicPart_negStar {n : ℕ} (f : ℂ → Matrix (Fin n) (Fin n) ℂ) (z v : ℂ) :
    antiHolomorphicPart (harmonicForm (negStarDifferential f) z) v =
        (-Complex.I) • antiHolomorphicPart (harmonicForm f z) v ∧
      antiHolomorphicPart (fun w => harmonicForm (negStarDifferential f) z (-conj w)) v =
        Complex.I • antiHolomorphicPart (fun w => harmonicForm f z (-conj w)) v := by
  constructor <;>
  · ext i j
    simp [antiHolomorphicPart, harmonicForm, negStarDifferential, Matrix.star_apply]
    ring_nf
    simp
    try ring

/-- The trivial bundle is glued by no factor. -/
theorem isGluingOf_nil (h : SurfaceGroupExtension g →* SL(2, ℝ)) :
    IsGluingOf h (fun _ => (1 : Matrix (Fin N) (Fin N) ℂ)) [] :=
  ⟨fun _ => 1, fun _ => 1, fun _ _ => differentiableOn_const _, fun _ _ => Matrix.det_one,
    fun _ _ _ => by simp, fun _ _ => analyticAt_const, Matrix.det_one,
    Filter.Eventually.of_forall fun s => by simp [loopMatrix]⟩

/-- The trivial bundle is also glued by a factor without a pole. -/
theorem isGluingOf_holomorphic (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (p : {p : Fin N × Fin N // p.1 ≠ p.2}) (m : ℕ) (a : ℂ) :
    IsGluingOf h (fun _ => (1 : Matrix (Fin N) (Fin N) ℂ)) [(p, (m : ℤ), a)] := by
  refine ⟨fun _ => 1, fun s => 1 + Matrix.single p.1.1 p.1.2 (a * s ^ m),
    fun _ _ => differentiableOn_const _, fun _ _ => Matrix.det_one, fun _ _ _ => by simp,
    fun i j => ?_, ?_, Filter.Eventually.of_forall fun s => by simp [loopMatrix]⟩
  · simp only [Matrix.add_apply, Matrix.single_apply]
    split_ifs
    · exact analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow m))
    · exact analyticAt_const
  · exact Matrix.det_transvection_of_ne _ _ p.2 _

/-- Equivariance bites: over the trivial group of deck transformations only the trivial
representation is glued. -/
theorem eq_one_of_isGluingOf_one {ρ : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ}
    {w : List (RootFactor N)}
    (hw : IsGluingOf (1 : SurfaceGroupExtension g →* SL(2, ℝ)) ρ w) (x : Fin g × Fin 2) :
    ρ x = 1 := by
  obtain ⟨A, -, -, hdet, hequiv, -⟩ := hw
  let z : ℍ := ⟨2 * Complex.I, by simp⟩
  have hz : (z : ℂ) ∉ markedOrbit (1 : SurfaceGroupExtension g →* SL(2, ℝ)) := by
    rintro ⟨y, hy⟩
    simp [z] at hy
  have h1 := hequiv x z hz
  have hu : IsUnit (A z) := (Matrix.isUnit_iff_isUnit_det _).2 (by simp [hdet z hz])
  simp [markedGenerator] at h1
  exact hu.mul_right_cancel (by rw [one_mul]; exact h1.symm)

/-- The order of the factors: the first of a product is on the left, as `E₀₁` times `E₁₀`. -/
theorem loopMatrix_two (a b s : ℂ) :
    loopMatrix [((⟨(0, 1), by decide⟩ : {p : Fin 2 × Fin 2 // p.1 ≠ p.2}), 1, a),
        ((⟨(1, 0), by decide⟩ : {p : Fin 2 × Fin 2 // p.1 ≠ p.2}), -1, b)] s =
      !![1 + a * s * (b * s⁻¹), a * s; b * s⁻¹, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [loopMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]

/-- The loop `diag(s, s, s⁻²)`, up to a holomorphic factor, as a product of five factors. -/
theorem loopMatrix_five {s : ℂ} (hs : s ≠ 0) :
    loopMatrix (N := 3) [(⟨(0, 2), by decide⟩, 1, 1), (⟨(2, 0), by decide⟩, -1, -1),
        (⟨(0, 2), by decide⟩, 1, 1), (⟨(1, 0), by decide⟩, 1, 1),
        (⟨(0, 1), by decide⟩, -1, -1)] s =
      FurtherNotions.ThetaIdentification.turnLoop s := by
  simp only [loopMatrix, FurtherNotions.ThetaIdentification.turnLoop]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply, Matrix.one_apply, hs]
  ring

/-- **The bundle is that of `ρ`, not its dual**: on a marking that turns the upper half-plane by a
third about `i` at every generator, with derivative `ω` at `i`, a loop of rank three glues the
representation with the value `ω⁻¹` at every generator and no other, in particular not its inverse,
that of the dual bundle. -/
theorem exists_isGluingOf_iff (g : ℕ) :
    ∃ h : SurfaceGroupExtension g →* SL(2, ℝ),
      (∀ x, (markedGenerator h x).1 = !![1 / 2, √3 / 2; -(√3 / 2), 1 / 2]) ∧
      ∀ ρ : Fin g × Fin 2 → Matrix (Fin 3) (Fin 3) ℂ,
        IsGluingOf h ρ [(⟨(0, 2), by decide⟩, 1, 1), (⟨(2, 0), by decide⟩, -1, -1),
            (⟨(0, 2), by decide⟩, 1, 1), (⟨(1, 0), by decide⟩, 1, 1),
            (⟨(0, 1), by decide⟩, -1, -1)] ↔
          ∀ x, ρ x = (-(1 / 2) - √3 / 2 * Complex.I : ℂ) • 1 := by
  refine ⟨FurtherNotions.ThetaIdentification.turnMarking g, fun x => by
    rw [FurtherNotions.ThetaIdentification.markedGenerator_turnMarking]; rfl, fun ρ => ?_⟩
  rw [← FurtherNotions.ThetaIdentification.turnRoot_inv]
  constructor
  · rintro ⟨A, B, -, -, hA, hB, hB0, hBA⟩ x
    refine FurtherNotions.ThetaIdentification.eq_smul_one (A := A) (B := B) (fun z hz => ?_)
      (continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (hB i j).continuousAt) hB0 ?_
    · have h1 := hA x z
        (by rw [FurtherNotions.ThetaIdentification.markedOrbit_turnMarking]; exact hz)
      rwa [FurtherNotions.ThetaIdentification.markedGenerator_turnMarking] at h1
    · filter_upwards [hBA, eventually_mem_nhdsWithin] with s hs hs0
      rw [hs, loopMatrix_five hs0]
  · intro hρ
    obtain ⟨A, B, h1, h2, h3, h4, h5, h6⟩ := FurtherNotions.ThetaIdentification.exists_frames
      (FurtherNotions.ThetaIdentification.markedGenerator_turnMarking (g := g))
    refine ⟨A, B, h1, h2, fun x z hz => by rw [h3 x z hz, hρ, smul_mul_assoc, one_mul], h4, h5, ?_⟩
    filter_upwards [h6, eventually_mem_nhdsWithin] with s hs hs0
    rw [hs, loopMatrix_five hs0]

/-- Two loops with poles in one entry add up. -/
theorem loopMatrix_polar (a b s : ℂ) :
    loopMatrix [((⟨(0, 1), by decide⟩ : {p : Fin 2 × Fin 2 // p.1 ≠ p.2}), -1, a),
        (⟨(0, 1), by decide⟩, -2, b)] s = FurtherNotions.ThetaIdentification.polarLoop a b s := by
  have h : s ^ (-2 : ℤ) = (s ^ 2)⁻¹ := by rw [zpow_neg]; rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [loopMatrix, FurtherNotions.ThetaIdentification.polarLoop, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.single_apply, h, add_comm]

/-- **The loops are read in `s = z - i`**: on a marking with half turns about `i` a loop with the
polar part `a / s + b / s ^ 2` glues the trivial bundle exactly for `a + i b = 0`, when this part is
even under the half turn. -/
theorem exists_isGluingOf_polar_iff (hg : 1 ≤ g) :
    ∃ h : SurfaceGroupExtension g →* SL(2, ℝ),
      (∀ x, (markedGenerator h x).1 = !![0, 1; -1, 0]) ∧
      ∀ a b : ℂ, IsGluingOf h (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ))
          [(⟨(0, 1), by decide⟩, -1, a), (⟨(0, 1), by decide⟩, -2, b)] ↔
        a + Complex.I * b = 0 := by
  have hgen : ∀ x, markedGenerator (FurtherNotions.ThetaIdentification.constantMarking g
      FurtherNotions.ThetaIdentification.halfTurn) x = FurtherNotions.ThetaIdentification.halfTurn :=
    FurtherNotions.ThetaIdentification.markedGenerator_constantMarking _
  have horb := FurtherNotions.ThetaIdentification.markedOrbit_constantMarking g
    FurtherNotions.ThetaIdentification.halfTurn_smul_I
  refine ⟨_, fun x => by rw [hgen]; rfl, fun a b => ⟨?_, fun hab => ?_⟩⟩
  · rintro ⟨A, B, -, -, hA, hB, hB0, hBA⟩
    refine FurtherNotions.ThetaIdentification.add_I_mul_eq_zero (A := A) (B := B) (fun z hz => ?_)
      (continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (hB i j).continuousAt) hB0 ?_
    · have h1 := hA (⟨0, hg⟩, 0) z (by rw [horb]; exact hz)
      rwa [hgen, one_mul] at h1
    · filter_upwards [hBA] with s hs
      rw [hs, loopMatrix_polar]
  · obtain rfl : a = -Complex.I * b := by linear_combination hab
    refine ⟨FurtherNotions.ThetaIdentification.polarFrame b, fun _ => !![1, b / 4; 0, 1],
      fun i j z hz => DifferentiableAt.differentiableWithinAt ?_, fun z hz => ?_, fun x z hz => ?_,
      fun i j => analyticAt_const, by simp, ?_⟩
    · have h1 : z - Complex.I ≠ 0 := sub_ne_zero.2 fun h => hz.2 (by rw [horb, h]; rfl)
      fin_cases i <;> fin_cases j <;> simp [FurtherNotions.ThetaIdentification.polarFrame]
      fun_prop (disch := assumption)
    · simp [FurtherNotions.ThetaIdentification.polarFrame]
    · rw [hgen, FurtherNotions.ThetaIdentification.polarFrame_smul, one_mul]
    · filter_upwards [eventually_mem_nhdsWithin] with s hs
      rw [loopMatrix_polar, FurtherNotions.ThetaIdentification.polarFrame_mul_polarLoop b hs]

/-- No factor gives the highest weight vector, and a loop of positive degree fixes it. -/
theorem loopOrbitVector_nil_and_positive (hN : 2 ≤ N) (K : ℕ)
    (p : {p : Fin N × Fin N // p.1 ≠ p.2}) (m : ℤ) (hm : 0 < m) (a : ℂ) :
    loopOrbitVector hN K [] = slHighestVector hN (vacuumWeight hN K) ∧
      loopOrbitVector hN K [(p, m, a)] = slHighestVector hN (vacuumWeight hN K) := by
  refine ⟨rfl, ?_⟩
  have h0 : (a • (vacuumRep hN K).toLieHom (AffineLaurent.rootLoop _ _ p.1.1 p.1.2 p.2 m))
      (slHighestVector hN (vacuumWeight hN K)) = 0 := by
    rw [LinearMap.smul_apply, AffineLaurent.rootLoop,
      (isIntegrableHighestWeight_slRep hN _).2.2.1 _
        (fun k hk => HahnSeries.coeff_single_of_ne (by omega)), smul_zero]
  simp only [loopOrbitVector]
  rw [Module.End.locExp_apply_eq_truncExp _ (N := 1) (I := 1) (by rw [pow_one]; exact h0) le_rfl]
  simp [Module.End.truncExp_apply]

/-- A loop with `Xⁿ v = 0` takes the highest weight vector to `∑ aᵏ Xᵏ v / k!`, `k < n`. -/
theorem loopOrbitVector_single (hN : 2 ≤ N) (K : ℕ)
    (p : {p : Fin N × Fin N // p.1 ≠ p.2}) (m : ℤ) (a : ℂ) (n : ℕ)
    (h : ((vacuumRep hN K).toLieHom (AffineLaurent.rootLoop _ _ p.1.1 p.1.2 p.2 m) ^ n)
      (slHighestVector hN (vacuumWeight hN K)) = 0) :
    loopOrbitVector hN K [(p, m, a)] = ∑ k ∈ Finset.range n, ((k.factorial : ℂ)⁻¹ * a ^ k) •
      ((vacuumRep hN K).toLieHom (AffineLaurent.rootLoop _ _ p.1.1 p.1.2 p.2 m) ^ k)
        (slHighestVector hN (vacuumWeight hN K)) := by
  simp only [loopOrbitVector]
  rw [Module.End.locExp_apply_eq_truncExp _ (N := n) (I := n)
    (by rw [smul_pow, LinearMap.smul_apply, h, smul_zero]) le_rfl]
  simp [Module.End.truncExp_apply, smul_pow, smul_smul]

/-- Having the same zeros goes both ways: a constant one and a zero do not, two multiples do. -/
theorem haveSameZeros_example :
    ¬ HaveSameZeros (fun _ : Unit => (1 : ℂ)) (fun _ => 0) ∧
      ¬ HaveSameZeros (fun _ : Unit => (0 : ℂ)) (fun _ => 1) ∧
        HaveSameZeros (fun x : ℂ => x) fun x => 2 * x :=
  ⟨fun h => one_ne_zero ((h ()).2 rfl), fun h => one_ne_zero ((h ()).1 rfl), fun x => by simp⟩

/-- A multiple of an identification is one. -/
theorem isThetaIdentification_smul {Q : QuantumModuli g N 0} (hN : 2 ≤ N) (k : ℕ+)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}
    {e : Q.verlindeFibre k h hh ≃ₗ[ℂ] vacua hN k (mirrorMarking h)}
    (he : Q.IsThetaIdentification hN k h hh e) (a : ℂˣ) :
    Q.IsThetaIdentification hN k h hh (e.trans (LinearEquiv.smulOfUnit a)) := by
  intro ρ w hw p hp s
  refine (he ρ w hw p hp s).trans ?_
  change _ ↔ vacuaForm hN k _ ((a : ℂ) • e s) _ = 0
  simp

/-- **Each stable bundle is glued by a product of loops**, and a product of loops glues one stable
bundle only: the representations glued by it are the conjugates of one. -/
theorem exists_isGluingOf_and_iff (hg : 2 ≤ g) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) (ρ : IrreducibleRep g N 0) :
    (∃ w, IsGluingOf (mirrorMarking h) (fun x => ρ.holonomy (FreeGroup.of x)) w) ∧
      ∀ w, IsGluingOf (mirrorMarking h) (fun x => ρ.holonomy (FreeGroup.of x)) w →
        ∀ ρ' : IrreducibleRep g N 0,
          IsGluingOf (mirrorMarking h) (fun x => ρ'.holonomy (FreeGroup.of x)) w ↔
            ρ'.toModuli = ρ.toModuli := by
  have : NeZero N := ⟨ρ.2.1.ne'⟩
  simp only [LaszloRoute.holonomy_of_eq_value]
  refine ⟨LaszloRoute.exists_glues hg hh ρ.1, fun w hw ρ' => ⟨fun hw' => ?_, fun h1 => ?_⟩⟩
  · exact LaszloHitchin.toModuli_eq_of_glues hg hh (fun _ _ => rfl) hw' hw
  · exact FurtherProofs.LaszloSection.glues_of_toModuli_eq (congrArg Subtype.val h1).symm hw

/-- **Existence and uniqueness**: at every point of Teichmüller space there is an identification,
and the others are its non-zero multiples. -/
theorem exists_isThetaIdentification_iff (Q : QuantumModuli g N 0) (hN : 2 ≤ N) (k : ℕ+)
    (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h) :
    ∃ e, Q.IsThetaIdentification hN k h hh e ∧ ∀ e', Q.IsThetaIdentification hN k h hh e' ↔
      ∃ a : ℂˣ, e' = e.trans (LinearEquiv.smulOfUnit a) :=
  FurtherNotions.ThetaIdentification.exists_forall_iff Q hN k hh

/-- **A non-example**: in rank and genus two some isomorphism is no identification. -/
theorem exists_not_isThetaIdentification (Q : QuantumModuli 2 2 0) (k : ℕ+)
    {h : SurfaceGroupExtension 2 →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) :
    ∃ e, ¬ Q.IsThetaIdentification le_rfl k h hh e :=
  FurtherNotions.ThetaIdentification.exists_not_isThetaIdentification hh k Q

/-- **Value**: in rank and genus two the identification gives the vacua of level `k` the dimension
`(k + 3) (k + 2) (k + 1) / 6` of Verlinde's formula. -/
theorem exists_isThetaIdentification_finrank (Q : QuantumModuli 2 2 0) (k : ℕ+)
    {h : SurfaceGroupExtension 2 →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) :
    (∃ e, Q.IsThetaIdentification le_rfl k h hh e) ∧
      Module.finrank ℂ (vacua le_rfl k (mirrorMarking h)) = ((k : ℕ) + 3).choose 3 :=
  ⟨(exists_isThetaIdentification_iff Q le_rfl k h hh).imp fun _ he => he.1,
    FurtherNotions.ThetaIdentification.finrank_vacua hh k⟩

/-- **The pull back to the loop group**: two sections have at a glued bundle the ratio that their
vacua have at the orbit vector, so that the values agree up to one factor at each bundle. -/
theorem apply_mul_vacuaForm_comm {Q : QuantumModuli g N 0} (hN : 2 ≤ N) (k : ℕ+)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}
    {e : Q.verlindeFibre k h hh ≃ₗ[ℂ] vacua hN k (mirrorMarking h)}
    (he : Q.IsThetaIdentification hN k h hh e) {ρ : IrreducibleRep g N 0}
    {w : List (RootFactor N)}
    (hw : IsGluingOf (mirrorMarking h) (fun x => ρ.holonomy (FreeGroup.of x)) w)
    {p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g N 0}} (hp : Q.projIrr p = ρ.toModuli)
    (s s' : Q.verlindeFibre k h hh) :
    s.1 p * vacuaForm hN k (mirrorMarking h) (e s') (loopOrbitVector hN k w) =
      s'.1 p * vacuaForm hN k (mirrorMarking h) (e s) (loopOrbitVector hN k w) := by
  have h1 := (he ρ w hw p hp (s.1 p • s' - s'.1 p • s)).1 (by simp [mul_comm])
  simpa [sub_eq_zero] using h1

section Choice

/-- A marking by a representation of the extended surface group. -/
abbrev Marking (g : ℕ) : Type :=
  SurfaceGroupExtension g →* SL(2, ℝ)

/-- The points of the prequantum bundle over the irreducible classes. -/
abbrev BundlePoint {g N : ℕ} (Q : QuantumModuli g N 0) : Type :=
  {p : Q.Total // Q.proj p ∈ irreducibleModuli g N 0}

/-- **The pull back to the loop group**: one trivialisation `κ` of the line bundle over the products
of loops serves all levels, and the identifications are, up to one number for the whole moduli
space, the isomorphisms that take a section to the vacuum with the values of its pull back. -/
theorem exists_pullback_iff (Q : QuantumModuli g N 0) (hN : 2 ≤ N) (h : Marking g)
    (hh : IsTeichmullerPoint h) : ∃ κ : Q.Total → List (RootFactor N) → ℂ,
      (∀ (ρ : IrreducibleRep g N 0) (w : List (RootFactor N)),
        IsGluingOf (mirrorMarking h) (fun x => ρ.holonomy (FreeGroup.of x)) w →
          ∀ p : BundlePoint Q, Q.projIrr p = ρ.toModuli →
            κ p.1 w ≠ 0 ∧ ∀ c : Circle, κ (c • p.1) w * c = κ p.1 w) ∧
      ∀ (k : ℕ+) (e : Q.verlindeFibre k h hh ≃ₗ[ℂ] vacua hN k (mirrorMarking h)),
        Q.IsThetaIdentification hN k h hh e ↔ ∃ a : ℂˣ,
          ∀ (ρ : IrreducibleRep g N 0) (w : List (RootFactor N)),
            IsGluingOf (mirrorMarking h) (fun x => ρ.holonomy (FreeGroup.of x)) w →
              ∀ p : BundlePoint Q, Q.projIrr p = ρ.toModuli → ∀ s : Q.verlindeFibre k h hh,
                κ p.1 w ^ (k : ℕ) *
                  vacuaForm hN k (mirrorMarking h) (e s) (loopOrbitVector hN k w) = a * s.1 p :=
  FurtherNotions.ThetaIdentification.exists_pullback Q hN hh

variable {K : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The translate `g v` of a vector `v` of any module by a product `g` of loops. -/
def orbitVectorIn
    (ρ : AffineLaurent.LevelModule (slTraceForm_lieInvariant N) (slTraceForm_isSymm N) (K : ℂ) M)
    (v : M) : List (RootFactor N) → M
  | [] => v
  | (p, m, a) :: w => ∑ᶠ n : ℕ, (n.factorial : ℂ)⁻¹ •
      ((a • ρ.toLieHom (AffineLaurent.rootLoop _ _ p.1.1 p.1.2 p.2 m)) ^ n) (orbitVectorIn ρ v w)

/-- The isomorphisms of the integrable modules keep the orbit vectors. -/
theorem map_loopOrbitVector (hN : 2 ≤ N)
    {ρ : AffineLaurent.LevelModule (slTraceForm_lieInvariant N) (slTraceForm_isSymm N) (K : ℂ) M}
    {v : M} {f : vacuumModule hN K ≃ₗ[ℂ] M}
    (hf : ∀ z u, f ((vacuumRep hN K).toLieHom z u) = ρ.toLieHom z (f u))
    (hv : f (slHighestVector hN (vacuumWeight hN K)) = v) (w : List (RootFactor N)) :
    f (loopOrbitVector hN K w) = orbitVectorIn ρ v w := by
  induction w with
  | nil => exact hv
  | cons x w ih =>
    obtain ⟨p, m, a⟩ := x
    have hpow : ∀ (n : ℕ) u,
        f (((a • (vacuumRep hN K).toLieHom (AffineLaurent.rootLoop _ _ p.1.1 p.1.2 p.2 m)) ^ n) u) =
          ((a • ρ.toLieHom (AffineLaurent.rootLoop _ _ p.1.1 p.1.2 p.2 m)) ^ n) (f u) := by
      intro n u
      induction n with
      | zero => rfl
      | succ n ihn =>
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ihn,
          LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hf]
    rw [orbitVectorIn, ← ih]
    exact (f.toAddEquiv.map_finsum _).trans (finsum_congr fun n => by
      rw [← hpow]
      exact map_smul f _ _)

/-- **The choice of the module is harmless**: every integrable module `M` of weight zero with its
highest weight vector `v` is the chosen one by an equivariant map `f`, and an isomorphism is an
identification exactly when it has the property of one for `M`, the vacua being read on `M`. -/
theorem exists_linearEquiv_isThetaIdentification_iff (Q : QuantumModuli g N 0) (hN : 2 ≤ N)
    (k : ℕ+) {ρM : AffineLaurent.LevelModule (slTraceForm_lieInvariant N) (slTraceForm_isSymm N)
      ((k : ℕ) : ℂ) M} {v : M} (hM : IsIntegrableHighestWeight N k 0 ρM v)
    (h : Marking g) (hh : IsTeichmullerPoint h) :
    ∃ f : vacuumModule hN k ≃ₗ[ℂ] M,
      (∀ z u, f ((vacuumRep hN k).toLieHom z u) = ρM.toLieHom z (f u)) ∧
      f (slHighestVector hN (vacuumWeight hN k)) = v ∧
      ∀ e : Q.verlindeFibre k h hh ≃ₗ[ℂ] vacua hN k (mirrorMarking h),
        Q.IsThetaIdentification hN k h hh e ↔
          ∀ (ρ : IrreducibleRep g N 0) (w : List (RootFactor N)),
            IsGluingOf (mirrorMarking h) (fun x => ρ.holonomy (FreeGroup.of x)) w →
            ∀ p : BundlePoint Q, Q.projIrr p = ρ.toModuli →
              ∀ s : Q.verlindeFibre k h hh, s.1 p = 0 ↔
                (vacuaForm hN k (mirrorMarking h) (e s)).comp f.symm.toLinearMap
                  (orbitVectorIn ρM v w) = 0 := by
  obtain ⟨f, hf, hv⟩ := SlVacuaSanity.exists_linearEquiv_slRep hN (vacuumWeight hN k) hM
  refine ⟨f, hf, hv, fun e => ?_⟩
  simp only [← map_loopOrbitVector hN hf hv, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  rfl

end Choice

/-- A section carried to a flat one has non-zero values along every path. -/
theorem ne_zero_of_carriesToWZWFlatSection {Q : QuantumModuli g N 0} (hN : 2 ≤ N) (k : ℕ+)
    {e : ∀ h hh, Q.verlindeFibre k h hh ≃ₗ[ℂ] vacua hN k (mirrorMarking h)}
    {s : ∀ h hh, Q.verlindeFibre k h hh} (hs : Q.CarriesToWZWFlatSection hN k e s)
    (c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)) (hc : IsSmoothMarkingCurve c) (t : ℝ) :
    s (c t) (hc.1 t) ≠ 0 := fun h0 => by
  obtain ⟨a, ha⟩ := hs c hc
  exact (ha.1 t).2 (by simp [h0])

/-- The images of a section carried to a flat one turn continuously along every path: the ratio of
their values at two vectors is continuous. -/
theorem continuousAt_div_of_carriesToWZWFlatSection {Q : QuantumModuli g N 0} (hN : 2 ≤ N) (k : ℕ+)
    {e : ∀ h hh, Q.verlindeFibre k h hh ≃ₗ[ℂ] vacua hN k (mirrorMarking h)}
    {s : ∀ h hh, Q.verlindeFibre k h hh} (hs : Q.CarriesToWZWFlatSection hN k e s)
    (c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)) (hc : IsSmoothMarkingCurve c) (t : ℝ)
    (u v : vacuumModule hN k)
    (hv : vacuaForm hN k (mirrorMarking (c t)) (e (c t) (hc.1 t) (s (c t) (hc.1 t))) v ≠ 0) :
    ContinuousAt (fun τ =>
      vacuaForm hN k (mirrorMarking (c τ)) (e (c τ) (hc.1 τ) (s (c τ) (hc.1 τ))) u /
        vacuaForm hN k (mirrorMarking (c τ)) (e (c τ) (hc.1 τ) (s (c τ) (hc.1 τ))) v) t := by
  obtain ⟨a, ha⟩ := hs c hc
  obtain ⟨w, ℓ, hw, hℓ⟩ := (ha.2 t).1
  obtain ⟨b, hb⟩ := (ha.2 t).2 w ℓ hw hℓ
  refine ((hb u).continuousAt.div (hb v).continuousAt
    (mul_ne_zero (left_ne_zero_of_smul (ha.1 t).2) hv)).congr (.of_forall fun τ => ?_)
  exact mul_div_mul_left _ _ (left_ne_zero_of_smul (ha.1 τ).2)

/-- Being carried to a flat section depends on the values only up to a scalar at each point. -/
theorem carriesToWZWFlatSection_smul {Q : QuantumModuli g N 0} (hN : 2 ≤ N) (k : ℕ+)
    {e : ∀ h hh, Q.verlindeFibre k h hh ≃ₗ[ℂ] vacua hN k (mirrorMarking h)}
    {s : ∀ h hh, Q.verlindeFibre k h hh} (hs : Q.CarriesToWZWFlatSection hN k e s)
    (b : (SurfaceGroupExtension g →* SL(2, ℝ)) → ℂˣ) :
    Q.CarriesToWZWFlatSection hN k e fun h hh => (b h : ℂ) • s h hh := fun c hc => by
  obtain ⟨a, ha⟩ := hs c hc
  refine ⟨fun t => a t * ((b (c t))⁻¹ : ℂˣ), ?_⟩
  convert ha using 2 with t
  simp [smul_smul]

/-- **The property and its solutions**: of a product of loops the first factor is on the left, one
loop takes the highest weight vector to its exponential series, and zeros have to correspond both
ways; an identification with these zeros exists at every point of Teichmüller space, and the others
are its non-zero multiples. -/
theorem conventions_and_exists_isThetaIdentification :
    (∀ a b s : ℂ,
      loopMatrix [((⟨(0, 1), by decide⟩ : {p : Fin 2 × Fin 2 // p.1 ≠ p.2}), 1, a),
          ((⟨(1, 0), by decide⟩ : {p : Fin 2 × Fin 2 // p.1 ≠ p.2}), -1, b)] s =
        !![1 + a * s * (b * s⁻¹), a * s; b * s⁻¹, 1]) ∧
      (∀ {N : ℕ} (hN : 2 ≤ N) (K : ℕ) (p : {p : Fin N × Fin N // p.1 ≠ p.2}) (m : ℤ) (a : ℂ)
        (n : ℕ) (_ : ((vacuumRep hN K).toLieHom (AffineLaurent.rootLoop _ _ p.1.1 p.1.2 p.2 m) ^ n)
          (slHighestVector hN (vacuumWeight hN K)) = 0),
        loopOrbitVector hN K [(p, m, a)] = ∑ k ∈ Finset.range n, ((k.factorial : ℂ)⁻¹ * a ^ k) •
          ((vacuumRep hN K).toLieHom (AffineLaurent.rootLoop _ _ p.1.1 p.1.2 p.2 m) ^ k)
            (slHighestVector hN (vacuumWeight hN K))) ∧
      ¬ HaveSameZeros (fun _ : Unit => (1 : ℂ)) (fun _ => 0) ∧
      ∀ {g N : ℕ} (Q : QuantumModuli g N 0) (hN : 2 ≤ N) (k : ℕ+) (h : Marking g)
        (hh : IsTeichmullerPoint h),
        ∃ e, Q.IsThetaIdentification hN k h hh e ∧ ∀ e', Q.IsThetaIdentification hN k h hh e' ↔
          ∃ a : ℂˣ, e' = e.trans (LinearEquiv.smulOfUnit a) :=
  ⟨loopMatrix_two, fun hN K p m a n h => loopOrbitVector_single hN K p m a n h,
    haveSameZeros_example.1, fun Q hN k h hh => exists_isThetaIdentification_iff Q hN k h hh⟩

end QuantumRep.SUn.ThetaIdentificationSanity

end
