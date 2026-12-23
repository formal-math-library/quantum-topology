import Canon.TangleGeneral.Generation.Proofs.Pair.DataExists
import Canon.TangleGeneral.Generation.Proofs.Pair.FormSlot
import Canon.TangleGeneral.Generation.Proofs.Pair.Legs.Model
import Canon.TangleGeneral.Generation.Proofs.SmoothParameters

/-!
# Reading forms of a pair at the centre

Pair data are read as their sign and, over each parameter, the path of unit vectors along the
turn at the centre, which starts at the signed horizontal velocity there and so is smooth at its
start.  The reading depends on the family alone, so it is a map from the forms of a pair to the
turns with signs with smooth starts.  Conversely such turns give standard data which read as them.

## Main definitions

* `TangleGeneral.Generation.PairData.readData`: the reading of data.
* `TangleGeneral.Generation.StandardParams.ofTurns`: standard data of turns with a sign.
* `TangleGeneral.Generation.formData`: the data of a family with a form.
* `TangleGeneral.Generation.readForm`: the reading of the forms of a pair.

## Main results

* `TangleGeneral.Generation.StandardParams.readData_eq`: the reading from the values.
* `TangleGeneral.Generation.readForm_eq`: the reading from any data of the family.
-/

open CategoryTheory Simplicial Opposite Set Metric HigherBord HigherTangle
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Generation

variable {k l m : ℕ} {kk : Fin (k + 1) → ℕ} {c : ∀ i, Fin (kk i)}

/-- The squared length of a vector in the box. -/
theorem norm_sq_boxVector (x : Fin (k + 1) → ℝ) : ‖boxVector x‖ ^ 2 = x ⬝ᵥ x := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_empty, zero_add]
  exact Finset.sum_congr rfl fun i _ ↦ sq _

/-- A vector of unit vectors and its box coordinates: a positive multiple has its direction. -/
theorem normalize_boxVector_smul {a : ℝ} (ha : 0 < a)
    (v : sphere (0 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) 1) :
    ‖boxVector (a • fun i ↦ (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i))‖⁻¹ •
        boxVector (a • fun i ↦ (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i)) = v := by
  rw [← boxVectorL_apply, map_smul, boxVectorL_apply, boxVector_eq, norm_smul,
    norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg ha.le, smul_smul,
    inv_mul_cancel₀ ha.ne', one_smul]

/-- The sign of a family of signs is constant. -/
theorem sign_eq (γ : C(ExtSimplex l, Turn 0 k × Bool)) (s s' : ExtSimplex l) :
    (γ s).2 = (γ s').2 :=
  haveI := ExtSimplex.preconnectedSpace l
  PreconnectedSpace.constant inferInstance (continuous_snd.comp γ.continuous)

namespace StandardParams

variable (P : StandardParams kk c l)

/-- The box vector of the turn does not vanish. -/
theorem boxVector_turn_ne_zero (p : ExtSimplex l × unitInterval) : boxVector (P.turn p) ≠ 0 :=
  fun e ↦ P.turn_ne_zero p (funext fun i ↦ congrArg (fun w ↦ w (Sum.inr i)) e)

/-- The unit vectors along the turn. -/
def unitTurn : C(ExtSimplex l × unitInterval,
    sphere (0 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) 1) :=
  ⟨fun p ↦ ⟨‖boxVector (P.turn p)‖⁻¹ • boxVector (P.turn p),
      mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (P.boxVector_turn_ne_zero p))⟩,
    ((((boxVectorL k).continuous.comp P.continuous_turn).norm.inv₀
      fun p ↦ norm_ne_zero_iff.2 (P.boxVector_turn_ne_zero p)).smul
        ((boxVectorL k).continuous.comp P.continuous_turn)).subtype_mk _⟩

/-- The turns of the parameters, as a family of turns. -/
def turns : C(ExtSimplex l, Turn 0 k) :=
  ⟨fun s ↦ ⟨P.unitTurn.curry s, by
      change (‖boxVector (P.turn (s, 0))‖⁻¹ • boxVector (P.turn (s, 0))) (Sum.inr (Fin.last k)) = 0
      rw [PiLp.smul_apply, boxVector_inr, P.turn_zero]
      simp, by
      refine Subtype.ext ?_
      change ‖boxVector (P.turn (s, 1))‖⁻¹ • boxVector (P.turn (s, 1)) = _
      have e : P.turn (s, 1) = (1 : ℝ) • fun i ↦
          (upward 0 k : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i) := by
        rw [P.turn_one, one_smul]
        funext i
        simp [upward, Pi.single_apply]
      rw [e]
      exact normalize_boxVector_smul one_pos _⟩, P.unitTurn.curry.continuous.subtype_mk _⟩

/-- **The reading**: the turns and the sign. -/
def readData : C(ExtSimplex l, Turn 0 k × Bool) :=
  P.turns.prodMk (ContinuousMap.const _ P.up)

/-- **The reading from the values**: unit vectors along the turns, and the sign. -/
theorem readData_eq (γ : C(ExtSimplex l, Turn 0 k × Bool)) (hup : ∀ s, (γ s).2 = P.up)
    (hturn : ∀ s t, ∃ a : ℝ, 0 < a ∧ P.turn (s, t) = a • fun i ↦
      ((γ s).1.1 t : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i)) :
    P.readData = γ :=
  ContinuousMap.ext fun s ↦ Prod.ext (Subtype.ext (ContinuousMap.ext fun t ↦ Subtype.ext (by
    obtain ⟨a, ha, e⟩ := hturn s t
    change ‖boxVector (P.turn (s, t))‖⁻¹ • boxVector (P.turn (s, t)) = _
    rw [e]
    exact normalize_boxVector_smul ha _))) (hup s).symm

/-- The turn is a positive multiple of the unit vectors which are read. -/
theorem turn_eq_smul_readData (s : ExtSimplex l) (t : unitInterval) :
    ∃ a : ℝ, 0 < a ∧ P.turn (s, t) = a • fun i ↦
      ((P.readData s).1.1 t : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i) := by
  refine ⟨_, norm_pos_iff.2 (P.boxVector_turn_ne_zero (s, t)), funext fun i ↦ ?_⟩
  change P.turn (s, t) i = ‖boxVector (P.turn (s, t))‖ *
    (‖boxVector (P.turn (s, t))‖⁻¹ * P.turn (s, t) i)
  rw [mul_inv_cancel_left₀ (norm_ne_zero_iff.2 (P.boxVector_turn_ne_zero (s, t)))]

/-- Parameters with one sign and turns of one direction read equally. -/
theorem readData_congr (Q : StandardParams kk c l) (hup : P.up = Q.up)
    (hturn : ∀ s t, ∃ a : ℝ, 0 < a ∧ Q.turn (s, t) = a • P.turn (s, t)) :
    Q.readData = P.readData :=
  Q.readData_eq _ (fun _ ↦ hup) fun s t ↦ by
    obtain ⟨a, ha, e⟩ := hturn s t
    obtain ⟨b, hb, e'⟩ := P.turn_eq_smul_readData s t
    exact ⟨a * b, mul_pos ha hb, by rw [e, e', smul_smul]⟩

/-- The reading starts at the signed direction. -/
theorem startVector_readData (s : ExtSimplex l) :
    startVector (P.readData s).1 =
      orientation P.up • boxVector (Fin.snoc (α := fun _ ↦ ℝ) (P.dir s) 0) := by
  change ‖boxVector (P.turn (s, 0))‖⁻¹ • boxVector (P.turn (s, 0)) = _
  have hn : ‖boxVector (P.turn (s, 0))‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [norm_sq_boxVector, P.turn_zero, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, orientation_mul_mul, one_pow, dotProduct, Fin.sum_univ_castSucc]
    simpa [Fin.snoc_castSucc, Fin.snoc_last, dotProduct] using P.dir_unit s
  rw [hn, inv_one, one_smul, P.turn_zero, ← boxVectorL_apply, map_smul, boxVectorL_apply]

/-- The reading has smooth starts. -/
theorem isSmooth_startVector_readData :
    ExtSimplex.IsSmooth fun s ↦ startVector (P.readData s).1 := by
  obtain ⟨G, hG, hG'⟩ := P.smooth_dir
  refine ⟨fun x ↦ orientation P.up • boxVectorL k (Fin.snoc (α := fun _ ↦ ℝ) (G x) 0),
    ((boxVectorL k).contDiff.comp (contDiff_pi.2 fun i ↦ ?_)).const_smul _,
    fun s ↦ Eq.trans (by simp only [hG', boxVectorL_apply]) (P.startVector_readData s).symm⟩
  cases i using Fin.lastCases with
  | last => simpa using contDiff_const
  | cast i => simpa using contDiff_pi.1 hG i

variable (c) in
/-- **Standard data of turns with a sign**, in standard intervals at the middle of the cell. -/
def ofTurns (γ : C(ExtSimplex l, Turn 0 k × Bool))
    (hγ : ExtSimplex.IsSmooth fun s ↦ startVector (γ s).1) : StandardParams kk c l where
  I i := standardIntervals (kk i) l
  gap_lt _ := by
    simp only [gapLo, gapHi, standardIntervals, Fin.val_castSucc, Fin.val_succ, Nat.cast_add,
      Nat.cast_one]
    linarith
  centre _ := middle c
  smooth_centre := ExtSimplex.isSmooth_const _
  mem_cell _ i := by
    constructor <;> simp [gapLo, gapHi, standardIntervals, middle]; linarith
  excess _ := 0
  smooth_excess := ExtSimplex.isSmooth_const 0
  excess_nonneg _ := le_rfl
  dir s i := orientation (γ (ExtSimplex.vertex 0)).2 * startVector (γ s).1 (Sum.inr i.castSucc)
  smooth_dir := by
    obtain ⟨G, hG, hG'⟩ := hγ
    exact ⟨fun x i ↦ orientation (γ (ExtSimplex.vertex 0)).2 * G x (Sum.inr i.castSucc),
      contDiff_pi.2 fun i ↦ contDiff_const.mul (contDiff_euclidean.1 hG _),
      fun s ↦ by simp only [hG']⟩
  dir_unit s := by
    have h := norm_sq_boxVector fun i ↦ startVector (γ s).1 (Sum.inr i)
    rw [boxVector_eq, show ‖startVector (γ s).1‖ = 1 from
      norm_eq_of_mem_sphere (Turn.start (γ s).1).1, one_pow, dotProduct, Fin.sum_univ_castSucc,
      show startVector (γ s).1 (Sum.inr (Fin.last k)) = 0 from (Turn.start (γ s).1).2,
      mul_zero, add_zero] at h
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h.symm
    rw [mul_mul_mul_comm, orientation_mul_self, one_mul]
  up := (γ (ExtSimplex.vertex 0)).2
  turn p i := ((γ p.1).1.1 p.2 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i)
  continuous_turn := continuous_pi fun _ ↦ (PiLp.continuous_apply 2 _ _).comp
    (continuous_subtype_val.comp ((continuous_subtype_val.comp
      ((continuous_fst.comp γ.continuous).comp continuous_fst)).eval continuous_snd))
  turn_ne_zero p e := ne_of_mem_sphere ((γ p.1).1.1 p.2).2 one_ne_zero (by
    rw [← boxVector_eq ((γ p.1).1.1 p.2 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))),
      show (fun i ↦ ((γ p.1).1.1 p.2 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i)) = 0
        from e, ← boxVectorL_apply, map_zero])
  turn_zero s := by
    funext i
    cases i using Fin.lastCases with
    | last => simpa using (γ s).1.2.1
    | cast i =>
      simp only [Pi.smul_apply, Fin.snoc_castSucc, smul_eq_mul, orientation_mul_mul]
      rfl
  turn_one s := by
    funext i
    simp [(γ s).1.2.2, upward, Pi.single_apply]

/-- **The standard data of turns with a sign read as them.** -/
theorem readData_ofTurns (γ : C(ExtSimplex l, Turn 0 k × Bool))
    (hγ : ExtSimplex.IsSmooth fun s ↦ startVector (γ s).1) :
    (ofTurns c γ hγ).readData = γ :=
  (ofTurns c γ hγ).readData_eq γ (fun _ ↦ sign_eq γ _ _) fun _ _ ↦
    ⟨1, one_pos, (one_smul _ _).symm⟩

/-- **The standard model is that of the reading.** -/
theorem agree_model (c₀ : ℝ) :
    (P.model.toData c₀).Agree
      ((ofTurns c P.readData P.isSmooth_startVector_readData).toData c₀) := by
  refine P.model.agree_toData c₀ _ rfl rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun s ↦ funext fun i ↦ ?_) fun s t ↦ ?_
  · change P.dir s i = orientation P.up * startVector (P.readData s).1 (Sum.inr i.castSucc)
    rw [P.startVector_readData, PiLp.smul_apply, boxVector_inr, Fin.snoc_castSucc, smul_eq_mul,
      orientation_mul_mul]
  · obtain ⟨a, ha, e⟩ := P.turn_eq_smul_readData s t
    refine ⟨a⁻¹, inv_pos.2 ha, ?_⟩
    change _ = a⁻¹ • P.turn (s, t)
    rw [e, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
    rfl

end StandardParams

namespace PairData

variable (D : PairData kk c l)

/-- **The reading of data**: the unit vectors along the turn at the centre, and the sign. -/
def readData : C(ExtSimplex l, Turn 0 k × Bool) :=
  D.standardParams.readData

/-- Agreeing data read equally. -/
theorem Agree.readData_eq {D D' : PairData kk c l} (h : D.Agree D') :
    D'.readData = D.readData :=
  D.standardParams.readData_congr D'.standardParams h.up_eq fun s t ↦
    h.turn_eq s 0 (D.zero_mem_boxedTimes s) t

/-- The reading commutes with maps of vertices. -/
theorem readData_comap (f : Fin (m + 1) → Fin (l + 1)) (s : ExtSimplex m) :
    (D.comap f).readData s = D.readData (ExtSimplex.map f s) :=
  rfl

end PairData

variable {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {J : Set ℝ} {L : SimplexCategoryᵒᵖ}

/-- The cell of a family with a form. -/
def formCell (z : (pairPart J K : SSet.{0}).obj L) : ∀ i, Fin (K.unop i).len :=
  z.2.choose

/-- The data of a family with a form. -/
def formData (z : (pairPart J K : SSet.{0}).obj L) :
    PairData (fun i ↦ (K.unop i).len) (formCell z) L.unop.len :=
  z.2.choose_spec.choose_spec.1.toData

/-- They give the family. -/
theorem toMarked_formData (z : (pairPart J K : SSet.{0}).obj L) :
    (formData z).toMarked = z.1 :=
  z.2.choose_spec.choose_spec.1.toMarked_toData

/-- All data of a family read equally. -/
theorem readData_formData (z : (pairPart J K : SSet.{0}).obj L) {c : ∀ i, Fin (K.unop i).len}
    (D : PairData (fun i ↦ (K.unop i).len) c L.unop.len) (h : D.toMarked = z.1) :
    (formData z).readData = D.readData := by
  have key : ∀ {c'} (D' : PairData (fun i ↦ (K.unop i).len) c' L.unop.len),
      D'.toMarked = z.1 → D'.readData = D.readData := fun {c'} D' h' ↦ by
    obtain rfl : c' = c := ((h.trans h'.symm) ▸ D'.isFormOf_toMarked).cell_eq D.isFormOf_toMarked
    exact (PairData.agree_of_toMarked_eq (h.trans h'.symm)).readData_eq
  exact key _ (toMarked_formData z)

/-- **The reading of the forms of a pair.** -/
def readForm (J : Set ℝ) (K : (Fin (k + 1) → SimplexCategory)ᵒᵖ) :
    (pairPart J K : SSet.{0}) ⟶ (smoothSignedTurnSet 0 k : SSet.{0}) where
  app _ := ↾fun z ↦
    ⟨(formData z).readData, (formData z).standardParams.isSmooth_startVector_readData⟩
  naturality L L' f := ConcreteCategory.hom_ext _ _ fun z ↦ by
    refine Subtype.ext ((readData_formData ((pairPart J K : SSet.{0}).map f z)
      ((formData z).comap f.unop.toOrderHom) ?_).trans
        (ContinuousMap.ext fun s ↦ (formData z).readData_comap _ s))
    exact (PairData.toMarked_comap _ _).trans
      (congrArg (MarkedSimplex.spatial _) (toMarked_formData z))

/-- **The reading from any data of the family.** -/
theorem readForm_eq (z : (pairPart J K : SSet.{0}).obj L) {c : ∀ i, Fin (K.unop i).len}
    (D : PairData (fun i ↦ (K.unop i).len) c L.unop.len) (h : D.toMarked = z.1) :
    ((readForm J K).app L z).1 = D.readData :=
  readData_formData z D h

end TangleGeneral.Generation
