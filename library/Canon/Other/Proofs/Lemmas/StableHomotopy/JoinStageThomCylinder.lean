import Canon.Other.Proofs.Lemmas.StableHomotopy.ConvexUnions
import Canon.Other.Proofs.Lemmas.StableHomotopy.FrameTurn
import Canon.Other.Proofs.Lemmas.StableHomotopy.JoinStageGlue
import Canon.Other.Proofs.Lemmas.StableHomotopy.StagePlacement
import Canon.Other.Proofs.Lemmas.StableHomotopy.SuspensionMayerVietoris

/-!
# The Thom space of the next stage as a double mapping cylinder

For a datum whose subgroup is the whole group, a class over the stage `L + 1` away from the bottom
has one representative whose last coordinate in the group is one. So the Thom space is the double
mapping cylinder of the bottom and the sphere of the vectors of the stage `L`, glued along the half
smash product of that sphere with the stage `L`: at time `τ` a vector is turned by the rotation
carrying the last block of coordinates to the frame of the point of the line.

## Main definitions

* `Canon.StableHomotopy.ThomDatum.stageCylinderMap`

## Main results

* `Canon.StableHomotopy.ThomDatum.bijective_stageCylinderMap`
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open Matrix OnePoint Topology
open scoped unitInterval

variable {ι : Type} [Fintype ι] [DecidableEq ι] (L : ℕ)

namespace JoinStage

variable {K : Type} [Group K] {L}

theorem smul_joinLast (g : K) (x : JoinStage K L) (k : K) (τ : I) :
    g • joinLast x k τ = joinLast (g • x) (g * k) τ := by
  refine Subtype.ext (funext fun j => ?_)
  induction j using Fin.lastCases with
  | last => simp [smul_coe, joinLast_last]
  | cast i =>
    simp only [smul_coe, joinLast_castSucc]
    induction x.1 i using Quotient.inductionOn with
    | _ a => rfl

end JoinStage

namespace ThomDatum

/-- A vector of a stage as one of the next, the new block zero. -/
def extendVector (w : StageVector ι L) : StageVector ι (L + 1) :=
  fun c => Fin.lastCases 0 (fun i => w (i, c.2)) c.1

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem extendVector_last (w : StageVector ι L) (k : ι) :
    extendVector L w (Fin.last (L + 1), k) = 0 := by simp [extendVector]

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem extendVector_castSucc (w : StageVector ι L) (i : Fin (L + 1)) (k : ι) :
    extendVector L w (i.castSucc, k) = w (i, k) := by simp [extendVector]

omit [DecidableEq ι] in
theorem extendVector_dotProduct (v w : StageVector ι L) :
    extendVector L v ⬝ᵥ extendVector L w = v ⬝ᵥ w := by
  simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_castSucc]

omit [Fintype ι] [DecidableEq ι] in
theorem extendVector_injective : Function.Injective (extendVector (ι := ι) L) := fun v w h =>
  funext fun c => by simpa using congrFun h (c.1.castSucc, c.2)

/-- The rows of the last block of coordinates. -/
def lastBlock : Matrix ι (Fin (L + 2) × ι) ℝ :=
  Matrix.of fun j c => Fin.lastCases (if j = c.2 then 1 else 0) (fun _ => 0) c.1

theorem lastBlock_mul_transpose : (lastBlock L : Matrix ι (Fin (L + 2) × ι) ℝ) *
      (lastBlock L : Matrix ι (Fin (L + 2) × ι) ℝ)ᵀ = 1 := by
  ext a b
  simp [Matrix.mul_apply, lastBlock, Fintype.sum_prod_type, Fin.sum_univ_castSucc,
    Matrix.one_apply]

theorem lastBlock_mulVec (v : StageVector ι (L + 1)) (j : ι) :
    (lastBlock L *ᵥ v) j = v (Fin.last (L + 1), j) := by
  simp [Matrix.mulVec, dotProduct, lastBlock, Fintype.sum_prod_type, Fin.sum_univ_castSucc]

variable (D : ThomDatum ι)

/-- The frame of a stage in the coordinates of the next. -/
def oldBlocks (x : JoinStage D.K L) : Matrix ι (Fin (L + 2) × ι) ℝ :=
  Matrix.of fun j => extendVector L (D.stageFrame L x j)

theorem oldBlocks_mul_transpose (x : JoinStage D.K L) :
    D.oldBlocks L x * (D.oldBlocks L x)ᵀ = 1 := by
  ext a b
  rw [Matrix.one_apply, ← D.stageFrame_orthonormal L x a b]
  exact extendVector_dotProduct L _ _

theorem lastBlock_mul_oldBlocks (x : JoinStage D.K L) :
    (lastBlock L : Matrix ι (Fin (L + 2) × ι) ℝ) * (D.oldBlocks L x)ᵀ = 0 := by
  ext a b
  exact (lastBlock_mulVec L (extendVector L (D.stageFrame L x b)) a).trans (by simp)

/-- The frame of a point of a line is turned between the old blocks and the last one. -/
theorem stageFrame_joinLast (x : JoinStage D.K L) (τ : I) :
    Matrix.of (D.stageFrame (L + 1) (x.joinLast 1 τ)) =
      Real.sqrt τ • lastBlock L + Real.sqrt (σ τ) • D.oldBlocks L x := by
  ext j ⟨i, k⟩
  induction i using Fin.lastCases with
  | last =>
    simp [stageFrame, JoinStage.joinLast_last, lastBlock, oldBlocks, coneMatrix, Cone.mk,
      Matrix.one_apply]
  | cast i =>
    simp only [Matrix.of_apply, stageFrame, JoinStage.joinLast_castSucc, Matrix.add_apply,
      Matrix.smul_apply, oldBlocks, extendVector_castSucc, lastBlock, Fin.lastCases_castSucc,
      smul_eq_mul, mul_zero, zero_add]
    induction x.1 i using Quotient.inductionOn with
    | _ a =>
      show Real.sqrt ((σ τ : ℝ) * (a.1 : ℝ)) * _ = _ * (Real.sqrt (a.1 : ℝ) * _)
      rw [Real.sqrt_mul (σ τ).2.1, mul_assoc]

/-- The rotation along a line. -/
def lineTurn (x : JoinStage D.K L) (τ : I) :
    Matrix (Fin (L + 2) × ι) (Fin (L + 2) × ι) ℝ :=
  frameTurn (Real.sqrt τ) (Real.sqrt (σ τ)) (lastBlock L) (D.oldBlocks L x)

theorem transpose_lineTurn_mul (x : JoinStage D.K L) (τ : I) :
    (D.lineTurn L x τ)ᵀ * D.lineTurn L x τ = 1 :=
  transpose_frameTurn_mul (lastBlock_mul_transpose L) (D.oldBlocks_mul_transpose L x)
    (D.lastBlock_mul_oldBlocks L x)
    (by rw [Real.sq_sqrt τ.2.1, Real.sq_sqrt (σ τ).2.1, unitInterval.coe_symm_eq]; ring)

theorem lastBlock_mul_lineTurn (x : JoinStage D.K L) (τ : I) :
    lastBlock L * (D.lineTurn L x τ)ᵀ =
      Matrix.of (D.stageFrame (L + 1) (x.joinLast 1 τ)) :=
  (mul_transpose_frameTurn (lastBlock_mul_transpose L) (D.lastBlock_mul_oldBlocks L x)).trans
    (D.stageFrame_joinLast L x τ).symm

/-- A vector of the stage turned to a point of a line. -/
def lineVector (x : JoinStage D.K L) (τ : I) (w : StageVector ι L) : StageVector ι (L + 1) :=
  D.lineTurn L x τ *ᵥ extendVector L w

theorem lineVector_one (x : JoinStage D.K L) (w : StageVector ι L) :
    D.lineVector L x 1 w = extendVector L w := by
  simp [lineVector, lineTurn, frameTurn_one_zero]

theorem lineVector_dotProduct (x : JoinStage D.K L) (τ : I) (w : StageVector ι L) :
    D.lineVector L x τ w ⬝ᵥ D.lineVector L x τ w = w ⬝ᵥ w := by
  rw [lineVector, ← extendVector_dotProduct L w w]
  generalize extendVector L w = u
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, D.transpose_lineTurn_mul L x τ,
    one_mulVec]

theorem lineVector_injective (x : JoinStage D.K L) (τ : I) :
    Function.Injective (D.lineVector L x τ) := fun v w h => extendVector_injective L <| by
  have e := congrArg ((D.lineTurn L x τ)ᵀ *ᵥ ·) h
  simpa [lineVector, mulVec_mulVec, D.transpose_lineTurn_mul L x τ] using e

theorem lineVector_orthogonal (x : JoinStage D.K L) (τ : I) (w : StageVector ι L) (j : ι) :
    ∑ c, D.stageFrame (L + 1) (x.joinLast 1 τ) j c * D.lineVector L x τ w c = 0 := by
  show (Matrix.of (D.stageFrame (L + 1) (x.joinLast 1 τ)) *ᵥ D.lineVector L x τ w) j = 0
  rw [← D.lastBlock_mul_lineTurn L x τ, lineVector, mulVec_mulVec, Matrix.mul_assoc,
    D.transpose_lineTurn_mul L x τ, Matrix.mul_one, lastBlock_mulVec, extendVector_last]

theorem exists_lineVector_eq (x : JoinStage D.K L) (τ : I) (v : StageVector ι (L + 1))
    (hv : ∀ j, ∑ c, D.stageFrame (L + 1) (x.joinLast 1 τ) j c * v c = 0) :
    ∃ w, D.lineVector L x τ w = v := by
  let u := (D.lineTurn L x τ)ᵀ *ᵥ v
  have hu : ∀ j, u (Fin.last (L + 1), j) = 0 := fun j => by
    rw [← lastBlock_mulVec L u j, mulVec_mulVec, D.lastBlock_mul_lineTurn L x τ]
    exact hv j
  refine ⟨fun c => u (c.1.castSucc, c.2), ?_⟩
  have e : extendVector L (fun c => u (c.1.castSucc, c.2)) = u := funext fun ⟨i, k⟩ => by
    induction i using Fin.lastCases with
    | last => rw [extendVector_last, hu k]
    | cast i => rw [extendVector_castSucc]
  rw [lineVector, e, mulVec_mulVec, mul_eq_one_comm.1 (D.transpose_lineTurn_mul L x τ),
    one_mulVec]

theorem continuous_lineVector :
    Continuous fun p : (JoinStage D.K L × I) × StageVector ι L =>
      D.lineVector L p.1.1 p.1.2 p.2 := by
  have he : Continuous (extendVector (ι := ι) L) := continuous_pi fun ⟨i, k⟩ => by
    induction i using Fin.lastCases with
    | last => simpa using continuous_const
    | cast i => simpa using continuous_apply (i, k)
  have ho : Continuous (D.oldBlocks L) := continuous_pi fun j =>
    he.comp (continuous_pi fun c => D.continuous_stageFrame L j c)
  have hT : Continuous fun p : JoinStage D.K L × I => D.lineTurn L p.1 p.2 := by
    simp only [lineTurn, frameTurn]
    have hcs : Continuous fun p : JoinStage D.K L × I =>
        (Real.sqrt p.2, Real.sqrt (σ p.2)) :=
      (Real.continuous_sqrt.comp (continuous_subtype_val.comp continuous_snd)).prodMk
        (Real.continuous_sqrt.comp (continuous_subtype_val.comp
          (unitInterval.continuous_symm.comp continuous_snd)))
    have hp : Continuous fun p : JoinStage D.K L × I => D.oldBlocks L p.1 := ho.comp continuous_fst
    fun_prop
  exact (hT.comp continuous_fst).matrix_mulVec (he.comp continuous_snd)

instance : T2Space (D.StageThom L) :=
  have : T2Space (D.madsenTillmann.space (L * Fintype.card ι)) :=
    inferInstanceAs (T2Space (D.ThomSpace (L * Fintype.card ι)))
  T2Space.of_injective_continuous (D.stageLevel_injective L) (D.stageLevel L).continuous

/-- A point of a line. -/
def linePoint (p : (JoinStage D.K L × OnePoint (StageVector ι L)) × I) : D.StagePoint (L + 1) :=
  ⟨(p.1.1.joinLast 1 p.2, OnePoint.map (D.lineVector L p.1.1 p.2) p.1.2), by
    obtain ⟨⟨x, v⟩, τ⟩ := p
    intro u hu j
    induction v using OnePoint.rec with
    | infty => exact absurd hu.symm (coe_ne_infty u)
    | coe w =>
      obtain rfl : D.lineVector L x τ w = u := OnePoint.coe_injective hu
      exact D.lineVector_orthogonal L x τ w j⟩

/-- The class of a point of a line. -/
def stageLineMap : C((JoinStage D.K L × OnePoint (StageVector ι L)) × I, D.StageThom (L + 1)) :=
  ⟨fun p => Quotient.mk _ (D.linePoint L p), continuous_quotient_mk'.comp
    (Continuous.subtype_mk ((JoinStage.continuous_joinLast.comp
      (((continuous_fst.comp continuous_fst).prodMk continuous_const).prodMk continuous_snd)).prodMk
        ((continuous_onePointMap_of_dotProduct
          (F := fun q : JoinStage D.K L × I => D.lineVector L q.1 q.2)
          (D.continuous_lineVector L) (fun q w => D.lineVector_dotProduct L q.1 q.2 w)).comp
            (((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
              (continuous_snd.comp continuous_fst)))) _)⟩

theorem stageLineMap_infty (x : JoinStage D.K L) (τ : I) :
    D.stageLineMap L ((x, ∞), τ) = D.stageBase (L + 1) :=
  Quotient.sound (Or.inl ⟨rfl, rfl⟩)

theorem stageBase_mem_stageBottom : D.stageBase (L + 1) ∈ D.stageBottom L :=
  ⟨_, Or.inl rfl, rfl⟩

/-- The bottom of the next stage, as a space. -/
abbrev bottomSpace : TopCat.{0} := TopCat.of (D.stageBottom L)

/-- The base point of the bottom. -/
abbrev bottomBase : D.bottomSpace L := ⟨D.stageBase (L + 1), D.stageBase_mem_stageBottom L⟩

/-- The sphere of the vectors of a stage. -/
abbrev vectorSphere (ι : Type) (L : ℕ) : TopCat.{0} := TopCat.of (OnePoint (StageVector ι L))

/-- Its base point, the point at infinity. -/
abbrev vectorInfty (ι : Type) (L : ℕ) : vectorSphere ι L := (∞ : OnePoint (StageVector ι L))

/-- The half smash product of a stage with the sphere of its vectors. -/
abbrev sideSpace : TopCat.{0} := halfSmash (JoinStage D.K L) (vectorInfty ι L)

/-- The lines at time zero, in the bottom. -/
def sideToBottom : C(D.sideSpace L, D.bottomSpace L) :=
  HalfSmash.lift
    ⟨fun p => ⟨D.stageLineMap L (p, 0), ⟨_, Or.inr (JoinStage.height_joinLast_last p.1 1 0), rfl⟩⟩,
      Continuous.subtype_mk
        ((D.stageLineMap L).continuous.comp (continuous_id.prodMk continuous_const)) _⟩
    (D.bottomBase L) fun x => Subtype.ext (D.stageLineMap_infty L x 0)

/-- The projection to the sphere of the vectors. -/
def sideToSphere : C(D.sideSpace L, vectorSphere ι L) :=
  HalfSmash.collapse (JoinStage D.K L) (vectorInfty ι L)

theorem sideToBottom_base :
    D.sideToBottom L (HalfSmash.base _ _) = D.bottomBase L := rfl

theorem sideToSphere_base :
    D.sideToSphere L (HalfSmash.base _ _) = vectorInfty ι L := rfl

/-- The double mapping cylinder mapped to the Thom space of the next stage. -/
def stageCylinderMap :
    C(doubleCylinderSpace (D.sideToBottom L) (D.sideToSphere L)
      (HalfSmash.base (JoinStage D.K L) (vectorInfty ι L)) (D.bottomBase L),
    D.StageThom (L + 1)) :=
  DoubleCylinder.desc ⟨Subtype.val, continuous_subtype_val⟩
    ⟨fun v => D.stageLineMap L ((JoinStage.point, v), 1), (D.stageLineMap L).continuous.comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)⟩
    (HalfSmash.liftProd (D.stageLineMap L) (ContinuousMap.const I (D.stageBase (L + 1)))
      fun x τ => D.stageLineMap_infty L x τ)
    (fun a => by
      induction a using HalfSmash.induction with
      | pair p => rfl
      | point => rfl)
    (fun a => by
      induction a using HalfSmash.induction with
      | pair p =>
        obtain ⟨x, v⟩ := p
        refine congrArg (Quotient.mk _) (Subtype.ext (Prod.ext
          (JoinStage.joinLast_one_eq x JoinStage.point 1) ?_))
        show OnePoint.map (D.lineVector L x 1) v = OnePoint.map (D.lineVector L JoinStage.point 1) v
        rw [funext (D.lineVector_one L x), funext (D.lineVector_one L JoinStage.point)]
      | point => exact (D.stageLineMap_infty L JoinStage.point 1).symm)
    (fun τ => rfl)

/-- When the subgroup is the whole group, the cylinder is the Thom space. -/
theorem bijective_stageCylinderMap (hN : D.N = ⊤) :
    Function.Bijective (D.stageCylinderMap L) := by
  refine ⟨fun c c' h => ?_, fun z => ?_⟩
  · have canon : ∀ d : doubleCylinderSpace (D.sideToBottom L) (D.sideToSphere L)
        (HalfSmash.base (JoinStage D.K L) (vectorInfty ι L)) (D.bottomBase L),
        (∃ b, DoubleCylinder.ofLeft _ _ _ _ b = d) ∨
          ∃ (x : JoinStage D.K L) (w : StageVector ι L) (τ : I), τ ≠ 0 ∧
          DoubleCylinder.ofLine _ _ _ _ (HalfSmash.mk _ _ (x, (w : OnePoint _)), τ) = d := by
      refine DoubleCylinder.induction (fun a τ => ?_) (fun b => Or.inl ⟨b, rfl⟩) fun v => ?_
      · induction a using HalfSmash.induction with
        | pair p =>
          obtain ⟨x, v⟩ := p
          induction v using OnePoint.rec with
          | infty =>
            refine Or.inl ⟨D.bottomBase L, (DoubleCylinder.ofLine_base τ).symm.trans ?_⟩
            exact congrArg (fun a => DoubleCylinder.ofLine (D.sideToBottom L) (D.sideToSphere L) _
              (D.bottomBase L) (a, τ)) (HalfSmash.mk_base x).symm
          | coe w =>
            by_cases hτ : τ = 0
            · subst hτ
              exact Or.inl ⟨_, (DoubleCylinder.ofLine_zero _).symm⟩
            · exact Or.inr ⟨x, w, τ, hτ, rfl⟩
        | point => exact Or.inl ⟨D.bottomBase L, (DoubleCylinder.ofLine_base τ).symm⟩
      · induction v using OnePoint.rec with
        | infty =>
          exact Or.inl ⟨D.bottomBase L,
            (DoubleCylinder.ofRight_base (D.sideToSphere_base L)).symm⟩
        | coe w =>
          exact Or.inr ⟨JoinStage.point, w, 1, one_ne_zero, DoubleCylinder.ofLine_one _⟩
    have mixed : ∀ (b : D.bottomSpace L) x (w : StageVector ι L) (τ : I), τ ≠ 0 →
        b.1 ≠ D.stageLineMap L ((x, (w : OnePoint _)), τ) := by
      rintro ⟨_, a, ha, rfl⟩ x w τ hτ e
      rcases Quotient.exact e with ⟨-, hv⟩ | ⟨g, -, hg⟩
      · exact coe_ne_infty _ hv
      · rcases ha with hv | h0
        · exact coe_ne_infty _
            ((congrArg (fun q : D.StagePoint (L + 1) => q.1.2) hg).symm.trans hv)
        · have e2 : Cone.height ((g • a.1.1).1 (Fin.last (L + 1))) = τ :=
            (congrArg (fun q : D.StagePoint (L + 1) =>
              Cone.height (q.1.1.1 (Fin.last (L + 1)))) hg).trans
              (JoinStage.height_joinLast_last x 1 τ)
          rw [JoinStage.smul_coe, Cone.height_map] at e2
          exact hτ (e2.symm.trans h0)
    rcases canon c with ⟨b, rfl⟩ | ⟨x, w, τ, hτ, rfl⟩ <;>
      rcases canon c' with ⟨b', rfl⟩ | ⟨x', w', τ', hτ', rfl⟩
    · exact congrArg _ (Subtype.ext h)
    · exact absurd h (mixed b x' w' τ' hτ')
    · exact absurd h.symm (mixed b' x w τ hτ)
    · rcases Quotient.exact h with ⟨hv, -⟩ | ⟨g, -, hg⟩
      · exact absurd hv (coe_ne_infty _)
      · have e : (g • x).joinLast (g * 1) τ = x'.joinLast 1 τ' :=
          (JoinStage.smul_joinLast g x 1 τ).symm.trans
            (congrArg (fun q : D.StagePoint (L + 1) => q.1.1) hg)
        obtain ⟨rfl, hg1, hx⟩ := JoinStage.eq_of_joinLast_eq e
        obtain rfl : g = 1 := by simpa using hg1 hτ
        have hw : D.lineVector L x τ w = D.lineVector L x' τ w' :=
          OnePoint.coe_injective (congrArg (fun q : D.StagePoint (L + 1) => q.1.2) hg)
        by_cases h1 : τ = 1
        · subst h1
          rw [D.lineVector_one, D.lineVector_one] at hw
          obtain rfl := extendVector_injective L hw
          exact (DoubleCylinder.ofLine_one _).trans (DoubleCylinder.ofLine_one
            (g := D.sideToSphere L)
            (HalfSmash.mk _ (vectorInfty ι L) (x', (w : OnePoint _)))).symm
        · obtain rfl : x = x' := (one_smul D.K x).symm.trans (hx h1)
          rw [D.lineVector_injective L x τ hw]
  · induction z using Quotient.inductionOn with
    | _ a =>
      obtain ⟨⟨y, v⟩, ha⟩ := a
      induction v using OnePoint.rec with
      | infty =>
        exact ⟨DoubleCylinder.base _ _ _ _, Quotient.sound (Or.inl ⟨rfl, rfl⟩)⟩
      | coe v =>
        by_cases h0 : Cone.height (y.1 (Fin.last (L + 1))) = 0
        · exact ⟨DoubleCylinder.ofLeft _ _ _ _ ⟨_, ⟨_, Or.inr h0, rfl⟩⟩, rfl⟩
        · obtain ⟨x, k, τ, rfl⟩ := JoinStage.exists_joinLast_eq y
          have hk : k⁻¹ • x.joinLast k τ = (k⁻¹ • x).joinLast 1 τ := by
            rw [JoinStage.smul_joinLast, inv_mul_cancel]
          obtain ⟨w, hw⟩ := D.exists_lineVector_eq L (k⁻¹ • x) τ v fun j => by
            have := (k⁻¹ • (⟨(x.joinLast k τ, (v : OnePoint _)), ha⟩ :
              D.StagePoint (L + 1))).2 v rfl j
            rwa [← hk]
          refine ⟨DoubleCylinder.ofLine _ _ _ _
            (HalfSmash.mk _ (vectorInfty ι L) (k⁻¹ • x, (w : OnePoint _)), τ),
            Quotient.sound (Or.inr ⟨k, hN ▸ Subgroup.mem_top k, Subtype.ext (Prod.ext ?_ ?_)⟩)⟩
          · show k • (k⁻¹ • x).joinLast 1 τ = x.joinLast k τ
            rw [← hk, smul_inv_smul]
          · exact congrArg (fun u : StageVector ι (L + 1) =>
              (u : OnePoint (StageVector ι (L + 1)))) hw

end ThomDatum

end StableHomotopy

end Canon

end
