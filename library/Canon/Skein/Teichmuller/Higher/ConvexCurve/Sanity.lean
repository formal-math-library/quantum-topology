import Canon.Skein.Teichmuller.Higher.ConvexCurve
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology

noncomputable section
open Matrix Filter Topology MulAction
open scoped LinearAlgebra.Projectivization MatrixGroups UpperHalfPlane

namespace Matrix.SpecialLinearGroup.FlagVariety

section Helpers
variable {K : Type*} [Field K]

/-- A vector with a nonzero coordinate is nonzero. -/
theorem vec_ne_zero {m : ℕ} (v : Fin m → K) (i : Fin m) (h : v i ≠ 0) : v ≠ 0 :=
  fun e => h (by rw [e]; rfl)

/-- `{j | j < 1} = {0}` in `Fin (m + 1)`. -/
theorem setOf_lt_one (m : ℕ) : {j : Fin (m + 1) | (j : ℕ) < 1} = {0} := by
  ext j
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.lt_one_iff, Fin.ext_iff, Fin.val_zero]

/-- The subspaces of the flag `gB⁺`. -/
theorem subspace_mk {n : ℕ} (g : SL(n + 1, K)) (k : ℕ) :
    subspace (QuotientGroup.mk g : FlagVariety n K) k =
      Submodule.span K ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) K)ᵀ '' {j | (j : ℕ) < k}) := rfl

/-- The line of `gB⁺` is spanned by the first column of `g`. -/
theorem subspace_one_mk {n : ℕ} (g : SL(n + 1, K)) :
    subspace (QuotientGroup.mk g : FlagVariety n K) 1 =
      K ∙ (g : Matrix (Fin (n + 1)) (Fin (n + 1)) K)ᵀ 0 :=
  (subspace_mk g 1).trans (by
    rw [setOf_lt_one]; exact congrArg (Submodule.span K) Set.image_singleton)

/-- The `0`-th subspace of every flag is `0`. -/
theorem subspace_zero {n : ℕ} (F : FlagVariety n K) : F.subspace 0 = ⊥ :=
  QuotientGroup.induction_on F fun g => by
    have h0 : {j : Fin (n + 1) | (j : ℕ) < 0} = ∅ :=
      Set.ext fun j => iff_false_intro (Nat.not_lt_zero j)
    rw [subspace_mk, h0]
    exact (congrArg (Submodule.span K) (Set.image_empty _)).trans Submodule.span_empty

/-- `π` agrees with the subspace description: the point of `F` is its line `F.subspace 1`. -/
theorem point_submodule {n : ℕ} (F : FlagVariety n K) : F.point.submodule = F.subspace 1 :=
  QuotientGroup.induction_on F fun g => by
    rw [subspace_one_mk]
    exact Projectivization.submodule_mk _ _

/-- A flag whose line is `K ∙ v` has point `[v]`. -/
theorem point_eq_of_subspace_one {n : ℕ} {F : FlagVariety n K} {v : Fin (n + 1) → K}
    (hv : v ≠ 0) (h : F.subspace 1 = K ∙ v) : F.point = Projectivization.mk K v hv :=
  Projectivization.submodule_injective (by rw [point_submodule, h, Projectivization.submodule_mk])

/-- `ofSubspaces W` realises `W` whenever some flag does. -/
theorem subspace_ofSubspaces {n : ℕ} {W : ℕ → Submodule K (Fin (n + 1) → K)}
    (h : ∃ F : FlagVariety n K, ∀ k ≤ n, F.subspace k = W k) {k : ℕ} (hk : k ≤ n) :
    (ofSubspaces W).subspace k = W k := by
  rw [ofSubspaces, dif_pos h]
  exact h.choose_spec k hk

/-- `ofSubspaces` recovers the subspaces of any flag. -/
theorem subspace_ofSubspaces_subspace {n : ℕ} (F : FlagVariety n K) {k : ℕ} (hk : k ≤ n) :
    (ofSubspaces F.subspace).subspace k = F.subspace k :=
  subspace_ofSubspaces ⟨F, fun _ _ => rfl⟩ hk

/-- In `RP¹`, `ofSubspaces W` with `W 0 = 0`, `W 1 = K ∙ gᵀ₀` has point `[gᵀ₀]`. -/
theorem point_ofSubspaces_one (g : SL(1 + 1, K)) {W : ℕ → Submodule K (Fin (1 + 1) → K)}
    {v : Fin (1 + 1) → K} (hv : v ≠ 0) (hg : (g : Matrix (Fin (1 + 1)) (Fin (1 + 1)) K)ᵀ 0 = v)
    (h0 : W 0 = ⊥) (h1 : W 1 = K ∙ v) : (ofSubspaces W).point = Projectivization.mk K v hv := by
  have hW : ∀ k ≤ 1, subspace (QuotientGroup.mk g : FlagVariety 1 K) k = W k := by
    intro k hk
    interval_cases k
    · rw [subspace_zero, h0]
    · rw [subspace_one_mk, hg, h1]
  exact point_eq_of_subspace_one hv ((subspace_ofSubspaces ⟨_, hW⟩ le_rfl).trans h1)

/-- The lower unipotent `[[1, 0], [t, 1]] ∈ SL₂`. -/
def lowerT (t : K) : SL(1 + 1, K) := ⟨!![1, 0; t, 1], by rw [det_fin_two_of]; ring⟩

/-- The rotation `[[0, -1], [1, 0]] ∈ SL₂`. -/
def rot (K : Type*) [Field K] : SL(1 + 1, K) := ⟨!![0, -1; 1, 0], by rw [det_fin_two_of]; ring⟩

/-- `g ∈ SL₃` with columns `e₂, e₁, -e₀`. -/
def swapFrame (K : Type*) [Field K] : SL(1 + 1 + 1, K) :=
  ⟨!![0, 0, -1; 0, 1, 0; 1, 0, 0], by simp [det_fin_three]⟩

/-- First column of `lowerT t`. -/
theorem lowerT_col (t : K) : ((lowerT t : SL(1 + 1, K)) : Matrix (Fin (1 + 1)) (Fin (1 + 1)) K)ᵀ 0 =
    ![(1 : K), t] := by
  funext i; fin_cases i <;> simp [lowerT]

/-- First column of `rot`. -/
theorem rot_col :
    ((rot K : SL(1 + 1, K)) : Matrix (Fin (1 + 1)) (Fin (1 + 1)) K)ᵀ 0 = ![(0 : K), 1] := by
  funext i; fin_cases i <;> simp [rot]

/-- `(M *ᵥ gᵀ l) i = (M * g) i l`. -/
theorem mulVec_transpose_apply {m : ℕ} (M g : Matrix (Fin m) (Fin m) K) (i l : Fin m) :
    (M *ᵥ gᵀ l) i = (M * g) i l := rfl

/-- The columns of `1 ∈ SL` are the standard basis vectors. -/
theorem one_transpose {m : ℕ} (l : Fin (m + 1)) :
    ((1 : SL(m + 1, K)) : Matrix (Fin (m + 1)) (Fin (m + 1)) K)ᵀ l = Pi.single l 1 := by
  funext i
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

/-- A flag is determined by its subspaces `0, …, n`. -/
theorem eq_of_subspace_eq {n : ℕ} {F G : FlagVariety n K}
    (h : ∀ k ≤ n, F.subspace k = G.subspace k) : F = G := by
  revert h
  refine QuotientGroup.induction_on F fun a => QuotientGroup.induction_on G fun b => fun h => ?_
  refine QuotientGroup.eq.2 ?_
  show ((a⁻¹ * b : SL(n + 1, K)) : Matrix (Fin (n + 1)) (Fin (n + 1)) K).BlockTriangular id
  intro i j hij
  have hij' : (j : ℕ) < i := hij
  have hb : (b : Matrix (Fin (n + 1)) (Fin (n + 1)) K)ᵀ j ∈
      subspace (QuotientGroup.mk a : FlagVariety n K) (j + 1) := by
    rw [h _ (by omega), subspace_mk]
    exact Submodule.subset_span ⟨j, Nat.lt_succ_self _, rfl⟩
  rw [subspace_mk] at hb
  have hle : Submodule.span K ((a : Matrix (Fin (n + 1)) (Fin (n + 1)) K)ᵀ '' {l | (l : ℕ) < j + 1})
      ≤ LinearMap.ker ((LinearMap.proj i).comp
        (Matrix.toLin' ((a⁻¹ : SL(n + 1, K)) : Matrix (Fin (n + 1)) (Fin (n + 1)) K))) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨l, hl, rfl⟩
    have hl' : (l : ℕ) < j + 1 := hl
    show (((a⁻¹ : SL(n + 1, K)) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *ᵥ
      (a : Matrix (Fin (n + 1)) (Fin (n + 1)) K)ᵀ l) i = 0
    rw [mulVec_transpose_apply, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
      SpecialLinearGroup.coe_one, Matrix.one_apply_ne fun e => by subst e; omega]
  have hz := hle hb
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Matrix.toLin'_apply, LinearMap.proj_apply,
    mulVec_transpose_apply] at hz
  rwa [SpecialLinearGroup.coe_mul]

/-- `ofSubspaces W` is the flag realising `W`, when there is one. -/
theorem ofSubspaces_eq {n : ℕ} {W : ℕ → Submodule K (Fin (n + 1) → K)} {F : FlagVariety n K}
    (h : ∀ k ≤ n, F.subspace k = W k) : ofSubspaces W = F :=
  eq_of_subspace_eq fun k hk => (subspace_ofSubspaces ⟨F, h⟩ hk).trans (h k hk).symm

/-- The `k`-th subspace of a flag has dimension `k` (`k ≤ n + 1`). -/
theorem finrank_subspace {n : ℕ} (F : FlagVariety n K) {k : ℕ} (hk : k ≤ n + 1) :
    Module.finrank K (F.subspace k) = k := by
  refine QuotientGroup.induction_on F fun g => ?_
  have hdet : IsUnit ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) K)ᵀ).det := by
    rw [Matrix.det_transpose]
    simp
  have hli : LinearIndependent K fun j => (g : Matrix (Fin (n + 1)) (Fin (n + 1)) K)ᵀ j :=
    Matrix.linearIndependent_rows_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hdet)
  have e : (g : Matrix (Fin (n + 1)) (Fin (n + 1)) K)ᵀ '' {j | (j : ℕ) < k} =
      Set.range fun j : Fin k => (g : Matrix (Fin (n + 1)) (Fin (n + 1)) K)ᵀ (Fin.castLE hk j) := by
    ext v
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, hj⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨_, j.2, rfl⟩
  rw [subspace_mk, e]
  exact (finrank_span_eq_card (hli.comp _ (Fin.castLE_injective hk))).trans (Fintype.card_fin k)

/-- Junk value: if some `W k` has the wrong dimension, `ofSubspaces W = B⁺`. -/
theorem ofSubspaces_of_finrank_ne {n : ℕ} {W : ℕ → Submodule K (Fin (n + 1) → K)} {k : ℕ}
    (hk : k ≤ n) (h : Module.finrank K (W k) ≠ k) : ofSubspaces W = flagPlus n K := by
  rw [ofSubspaces, dif_neg]
  rintro ⟨F, hF⟩
  exact h (by rw [← hF k hk, finrank_subspace F (by omega)])

/-- The representatives of the `[vᵢ]` span what the `vᵢ` span. -/
theorem span_rep_image {m : ℕ} {ι : Type*} (v : ι → Fin m → K) (hv : ∀ i, v i ≠ 0)
    (s : Set ι) : Submodule.span K ((fun i => (Projectivization.mk K (v i) (hv i)).rep) '' s) =
      Submodule.span K (v '' s) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨i, hi, rfl⟩
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K (v i) (hv i)
    show (Projectivization.mk K (v i) (hv i)).rep ∈ _
    rw [← ha]
    exact Submodule.smul_of_tower_mem _ a (Submodule.subset_span ⟨i, hi, rfl⟩)
  · rintro _ ⟨i, hi, rfl⟩
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K (v i) (hv i)
    have e : v i = a⁻¹ • (Projectivization.mk K (v i) (hv i)).rep := by rw [← ha, inv_smul_smul]
    rw [SetLike.mem_coe, e]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)

/-- `F_X` computed from lifts of the points. -/
theorem ofPoints_mk {n : ℕ} (v : Fin n → Fin (n + 1) → K) (hv : ∀ i, v i ≠ 0) :
    ofPoints (fun i => Projectivization.mk K (v i) (hv i)) =
      ofSubspaces fun k => Submodule.span K (v '' {i | (i : ℕ) < k}) := by
  unfold ofPoints
  congr 1
  funext k
  exact span_rep_image v hv _

/-- `gB⁺` has `k`-th subspace `span (v₀, …, v_{k-1})` when `g` has columns `v₀, …`. -/
theorem subspace_mk_eq_span {n : ℕ} (g : SL(n + 1, K)) (v : Fin n → Fin (n + 1) → K)
    (hg : ∀ i : Fin n, (g : Matrix (Fin (n + 1)) (Fin (n + 1)) K)ᵀ i.castSucc = v i) {k : ℕ}
    (hk : k ≤ n) : subspace (QuotientGroup.mk g : FlagVariety n K) k =
      Submodule.span K (v '' {i | (i : ℕ) < k}) := by
  rw [subspace_mk]
  congr 1
  ext w
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj' : (j : ℕ) < k := hj
    exact ⟨⟨j, by omega⟩, hj', (hg _).symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.castSucc, hi, hg i⟩

/-- `F_X = gB⁺` when the first `n` columns of `g` lift the points of `X`. -/
theorem ofPoints_mk_eq_mk {n : ℕ} (g : SL(n + 1, K)) (v : Fin n → Fin (n + 1) → K)
    (hv : ∀ i, v i ≠ 0)
    (hg : ∀ i : Fin n, (g : Matrix (Fin (n + 1)) (Fin (n + 1)) K)ᵀ i.castSucc = v i) :
    ofPoints (fun i => Projectivization.mk K (v i) (hv i)) = QuotientGroup.mk g := by
  rw [ofPoints_mk]
  exact ofSubspaces_eq fun k hk => subspace_mk_eq_span g v hg hk

/-- `g ∈ SL₃` with columns `e₁, e₀, -e₂`. -/
def swapFrame01 (K : Type*) [Field K] : SL(1 + 1 + 1, K) :=
  ⟨!![0, 1, 0; 1, 0, 0; 0, 0, -1], by simp [det_fin_three]⟩

end Helpers

section Flags
variable {K : Type*} [Field K]

/-- The line of the standard flag of `K²` is `K e₀`. -/
theorem subspace_flagPlus_one : (flagPlus 1 K).subspace 1 = K ∙ ![(1 : K), 0] :=
  (subspace_one_mk (1 : SL(1 + 1, K))).trans (by
    rw [show ((1 : SL(1 + 1, K)) : Matrix (Fin (1 + 1)) (Fin (1 + 1)) K)ᵀ 0 = ![(1 : K), 0] from
      funext fun i => by fin_cases i <;> simp])

/-- The line of the flag `[[1, 0], [1, 1]]B⁺` is spanned by its first column `(1, 1)`, not by its
first row `(1, 0)`. -/
theorem subspace_lowerT_one :
    subspace (QuotientGroup.mk (lowerT (1 : K)) : FlagVariety 1 K) 1 = K ∙ ![(1 : K), 1] := by
  rw [subspace_one_mk, lowerT_col]

/-- `π([[1, 0], [1, 1]]B⁺) = [1 : 1]`. -/
theorem point_lowerT : point (QuotientGroup.mk (lowerT (1 : K)) : FlagVariety 1 K) =
    Projectivization.mk K ![(1 : K), 1] (vec_ne_zero _ 0 (by simp)) :=
  point_eq_of_subspace_one _ subspace_lowerT_one

/-- In `KP¹` the hyperplane of a flag is its point. -/
theorem hyperplane_eq_point_of_one (F : FlagVariety 1 K) : F.hyperplane = F.point.submodule :=
  (point_submodule F).symm

/-- Incidence: the point of a flag lies on its hyperplane (`n ≥ 1`). -/
theorem point_le_hyperplane {n : ℕ} (hn : 1 ≤ n) (F : FlagVariety n K) :
    F.point.submodule ≤ F.hyperplane := by
  rw [point_submodule]
  refine QuotientGroup.induction_on F fun g => ?_
  exact Submodule.span_mono (Set.image_mono fun j (hj : (j : ℕ) < 1) => show (j : ℕ) < n by omega)

/-- `F_X` for the single point `[0 : 1]` of `KP¹` is the flag with that point. -/
theorem point_ofPoints_rot :
    (ofPoints (n := 1) ![Projectivization.mk K ![(0 : K), 1] (vec_ne_zero _ 1 (by simp))]).point =
      Projectivization.mk K ![(0 : K), 1] (vec_ne_zero _ 1 (by simp)) := by
  unfold ofPoints
  refine point_ofSubspaces_one (rot K) _ rot_col ?_ ?_
  · simp only [Nat.not_lt_zero, Set.ofPred_false, Set.image_empty, Submodule.span_empty]
  · simp only [setOf_lt_one, Set.image_singleton, Matrix.cons_val_zero]
    rw [← Projectivization.submodule_eq, Projectivization.submodule_mk]

/-- `F_X` for the single point `[1 : 1]` of `KP¹` is the flag with that point. -/
theorem point_ofPoints_lowerT :
    (ofPoints (n := 1) ![Projectivization.mk K ![(1 : K), 1] (vec_ne_zero _ 0 (by simp))]).point =
      Projectivization.mk K ![(1 : K), 1] (vec_ne_zero _ 0 (by simp)) := by
  unfold ofPoints
  refine point_ofSubspaces_one (lowerT 1) _ (lowerT_col 1) ?_ ?_
  · simp only [Nat.not_lt_zero, Set.ofPred_false, Set.image_empty, Submodule.span_empty]
  · simp only [setOf_lt_one, Set.image_singleton, Matrix.cons_val_zero]
    rw [← Projectivization.submodule_eq, Projectivization.submodule_mk]

/-- Projecting the flag `(e₂, [e₂e₁])` of `KP²` from `[e₀]` (not on its hyperplane) gives the
point `[0 : 1]` of `KP¹` (the image of `e₂`). -/
theorem point_projectFlag_swapFrame :
    (projectFlag (n := 1) (QuotientGroup.mk (swapFrame K))).point =
      Projectivization.mk K ![(0 : K), 1] (vec_ne_zero _ 1 (by simp)) := by
  have hs : ((swapFrame K : SL(1 + 1 + 1, K)) :
      Matrix (Fin (1 + 1 + 1)) (Fin (1 + 1 + 1)) K)ᵀ 0 = ![(0 : K), 0, 1] := by
    funext i; fin_cases i <;> simp [swapFrame]
  have hnot : (Pi.single 0 1 : Fin (1 + 1 + 1) → K) ∉
      subspace (QuotientGroup.mk (swapFrame K) : FlagVariety (1 + 1) K) 1 := by
    rw [subspace_one_mk, hs, Submodule.mem_span_singleton]
    rintro ⟨a, ha⟩
    have := congrFun ha 0
    simp at this
  unfold projectFlag
  refine point_ofSubspaces_one (rot K) _ rot_col ?_ ?_
  · simp only [if_neg hnot, add_zero, subspace_zero, Submodule.map_bot]
  · simp only [if_neg hnot, add_zero, subspace_one_mk, hs, Submodule.map_span, Set.image_singleton]
    rw [show (LinearMap.funLeft K K Fin.succ) ![(0 : K), 0, 1] = ![0, 1] from
      funext fun i => by fin_cases i <;> rfl]

/-- The hyperplane (in `KP¹`, the point) of that projected flag. -/
theorem hyperplane_projectFlag_swapFrame :
    (projectFlag (n := 1) (QuotientGroup.mk (swapFrame K))).hyperplane = K ∙ ![(0 : K), 1] := by
  rw [hyperplane_eq_point_of_one, point_projectFlag_swapFrame, Projectivization.submodule_mk]

/-- Frame change: projecting `g·F` in the frame `g` is projecting `F` in the standard frame. -/
theorem projectFrom_smul {n m : ℕ} (g : SL(n + 1 + 1, K)) (F : Fin m → FlagVariety (n + 1) K) :
    projectFrom g (fun i => g • F i) = configurationSpace.mk fun i => (F i).projectFlag := by
  unfold projectFrom
  simp only [inv_smul_smul]

/-- In the standard frame the projection is flagwise. -/
theorem projectFrom_one {n m : ℕ} (F : Fin m → FlagVariety (n + 1) K) :
    projectFrom 1 F = configurationSpace.mk fun i => (F i).projectFlag := by
  unfold projectFrom
  simp only [inv_one, one_smul]

/-- `π̂` and the hyperplane: the kernel of (a representative of) `π̂ F` is `F.subspace n`. -/
theorem ker_dualPoint_rep {n : ℕ} (F : FlagVariety n K) :
    LinearMap.ker F.dualPoint.rep = F.subspace n := by
  refine QuotientGroup.induction_on F fun g => ?_
  have h0 : ((LinearMap.proj (Fin.last n)).comp (Matrix.toLin'
      ((g⁻¹ : SL(n + 1, K)) : Matrix (Fin (n + 1)) (Fin (n + 1)) K)) :
        Module.Dual K (Fin (n + 1) → K)) ≠ 0 := fun h0 => by
    have h := LinearMap.congr_fun h0 ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) K)ᵀ (Fin.last n))
    rw [LinearMap.comp_apply, Matrix.toLin'_apply, LinearMap.proj_apply, LinearMap.zero_apply,
      mulVec_transpose_apply, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
      SpecialLinearGroup.coe_one, Matrix.one_apply_eq] at h
    exact one_ne_zero h
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K _ h0
  show LinearMap.ker (Projectivization.mk K _ h0).rep = _
  rw [← ha, Units.smul_def, LinearMap.ker_smul _ _ a.ne_zero, subspace_mk]
  refine le_antisymm (fun v hv => ?_) (Submodule.span_le.2 ?_)
  · rw [LinearMap.mem_ker] at hv
    have hv' : (((g⁻¹ : SL(n + 1, K)) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *ᵥ v)
        (Fin.last n) = 0 := hv
    have e : v = ∑ j, (((g⁻¹ : SL(n + 1, K)) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *ᵥ v) j •
        (g : Matrix (Fin (n + 1)) (Fin (n + 1)) K)ᵀ j := by
      have e1 : v = (g : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *ᵥ
          (((g⁻¹ : SL(n + 1, K)) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *ᵥ v) := by
        rw [Matrix.mulVec_mulVec, ← SpecialLinearGroup.coe_mul, mul_inv_cancel,
          SpecialLinearGroup.coe_one, Matrix.one_mulVec]
      conv_lhs => rw [e1]
      funext i
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [e]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : (j : ℕ) < n
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    · rw [show j = Fin.last n from Fin.ext (by have := j.2; simp only [Fin.val_last]; omega), hv',
        zero_smul]
      exact Submodule.zero_mem _
  · rintro _ ⟨l, hl, rfl⟩
    have hl' : (l : ℕ) < n := hl
    show (((g⁻¹ : SL(n + 1, K)) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *ᵥ
      (g : Matrix (Fin (n + 1)) (Fin (n + 1)) K)ᵀ l) (Fin.last n) = 0
    rw [mulVec_transpose_apply, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
      SpecialLinearGroup.coe_one, Matrix.one_apply_ne fun e => by
        rw [← e, Fin.val_last] at hl'; omega]

/-- `F_X` for `X = ([e₁], [e₀])` in `KP²` is the flag `[e₁] ⊂ ⟨e₁, e₀⟩` (prefix order). -/
theorem ofPoints_e₁_e₀ :
    ofPoints ![Projectivization.mk K ![(0 : K), 1, 0] (vec_ne_zero _ 1 (by simp)),
      Projectivization.mk K ![(1 : K), 0, 0] (vec_ne_zero _ 0 (by simp))] =
      QuotientGroup.mk (swapFrame01 K) := by
  have hv : ∀ i, (![![(0 : K), 1, 0], ![1, 0, 0]] : Fin 2 → Fin (1 + 1 + 1) → K) i ≠ 0 := by
    intro i
    fin_cases i
    exacts [vec_ne_zero _ 1 (by simp), vec_ne_zero _ 0 (by simp)]
  have e : ![Projectivization.mk K ![(0 : K), 1, 0] (vec_ne_zero _ 1 (by simp)),
      Projectivization.mk K ![(1 : K), 0, 0] (vec_ne_zero _ 0 (by simp))] =
      fun i => Projectivization.mk K _ (hv i) := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  refine ofPoints_mk_eq_mk _ _ hv fun i => ?_
  funext j
  fin_cases i <;> fin_cases j <;> simp [swapFrame01]

/-- `π(F_X) = [e₁]` for `X = ([e₁], [e₀])`: the first point, not the last. -/
theorem point_ofPoints_e₁_e₀ :
    (ofPoints ![Projectivization.mk K ![(0 : K), 1, 0] (vec_ne_zero _ 1 (by simp)),
      Projectivization.mk K ![(1 : K), 0, 0] (vec_ne_zero _ 0 (by simp))]).point =
      Projectivization.mk K ![(0 : K), 1, 0] (vec_ne_zero _ 1 (by simp)) := by
  rw [ofPoints_e₁_e₀]
  refine point_eq_of_subspace_one _ ?_
  rw [subspace_one_mk]
  congr 2
  funext j
  fin_cases j <;> simp [swapFrame01]

/-- The plane of `F_X` for `X = ([e₁], [e₀])` is `⟨e₀, e₁⟩`. -/
theorem subspace_two_ofPoints_e₁_e₀ :
    (ofPoints ![Projectivization.mk K ![(0 : K), 1, 0] (vec_ne_zero _ 1 (by simp)),
      Projectivization.mk K ![(1 : K), 0, 0] (vec_ne_zero _ 0 (by simp))]).subspace 2 =
      Submodule.span K {![(1 : K), 0, 0], ![0, 1, 0]} := by
  rw [ofPoints_e₁_e₀, subspace_mk]
  congr 1
  have f01 : {j : Fin (1 + 1 + 1) | (j : ℕ) < 2} = {0, 1} := by
    ext j
    fin_cases j <;> simp
  rw [f01]
  erw [Set.image_pair]
  rw [Set.pair_comm]
  congr 1
  · funext j
    fin_cases j <;> simp [swapFrame01]
  · congr 1
    funext j
    fin_cases j <;> simp [swapFrame01]

/-- Junk value: a repeated point (not in general position) gives `F_X = B⁺`. -/
theorem ofPoints_repeat (p : ℙ K (Fin (1 + 1 + 1) → K)) : ofPoints ![p, p] = flagPlus 2 K := by
  refine ofSubspaces_of_finrank_ne (k := 2) le_rfl (ne_of_lt (lt_of_le_of_lt
    (Submodule.finrank_mono (t := K ∙ p.rep) (Submodule.span_le.2 ?_)) ?_))
  · rintro _ ⟨i, -, rfl⟩
    fin_cases i <;> exact Submodule.mem_span_singleton_self _
  · rw [finrank_span_singleton p.rep_nonzero]
    norm_num

/-- The shifted branch: projecting the standard flag of `KPⁿ⁺¹` from its own point `[e₀]` gives
the standard flag of `KPⁿ`. -/
theorem projectFlag_flagPlus (n : ℕ) : projectFlag (flagPlus (n + 1) K) = flagPlus n K := by
  have he : (Pi.single 0 1 : Fin (n + 1 + 1) → K) ∈ (flagPlus (n + 1) K).subspace 1 := by
    rw [flagPlus, subspace_one_mk, one_transpose]
    exact Submodule.mem_span_singleton_self _
  have hsucc : ∀ m : Fin (n + 1), LinearMap.funLeft K K Fin.succ
      (Pi.single m.succ 1 : Fin (n + 1 + 1) → K) = Pi.single m 1 := fun m => by
    funext i
    simp [LinearMap.funLeft_apply, Pi.single_apply, Fin.succ_inj]
  have hzero : LinearMap.funLeft K K Fin.succ (Pi.single 0 1 : Fin (n + 1 + 1) → K) = 0 := by
    funext i
    simp [LinearMap.funLeft_apply, Fin.succ_ne_zero]
  unfold projectFlag
  simp only [if_pos he]
  refine ofSubspaces_eq fun j hj => ?_
  rw [flagPlus, flagPlus, subspace_mk, subspace_mk, Submodule.map_span]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨m, hm, rfl⟩
    have hm' : (m : ℕ) < j := hm
    refine Submodule.subset_span ⟨_, ⟨m.succ, ?_, rfl⟩, ?_⟩
    · show ((m.succ : Fin (n + 1 + 1)) : ℕ) < j + 1
      rw [Fin.val_succ]
      omega
    · rw [one_transpose, one_transpose, hsucc]
  · rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    have hl' : (l : ℕ) < j + 1 := hl
    cases l using Fin.cases with
    | zero =>
      rw [SetLike.mem_coe, one_transpose, hzero]
      exact Submodule.zero_mem _
    | succ m =>
      rw [SetLike.mem_coe, one_transpose, hsucc, ← one_transpose]
      refine Submodule.subset_span ⟨m, ?_, rfl⟩
      show (m : ℕ) < j
      rw [Fin.val_succ] at hl'
      omega

end Flags

section Weyl
variable {K : Type*} [Field K]

/-- `(1 + c E_{ab}) v = v + c v_b e_a`. -/
theorem transvection_mulVec {N : ℕ} (a b : Fin N) (c : K) (v : Fin N → K) :
    Matrix.transvection a b c *ᵥ v = v + Pi.single a (c * v b) := by
  rw [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec]
  rfl

/-- The matrix of `s_i = y_i(1) x_i(-1) y_i(1)`. -/
theorem coe_simpleReflectionLift {m : ℕ} (i : Fin m) :
    ((simpleReflectionLift i : SL(m + 1, K)) : Matrix (Fin (m + 1)) (Fin (m + 1)) K) =
      Matrix.transvection i.succ i.castSucc 1 * Matrix.transvection i.castSucc i.succ (-1) *
        Matrix.transvection i.succ i.castSucc 1 := rfl

/-- The lift `s_i` sends `e_i` to `e_{i+1}`. -/
theorem simpleReflectionLift_mulVec_castSucc {m : ℕ} (i : Fin m) :
    ((simpleReflectionLift i : SL(m + 1, K)) : Matrix (Fin (m + 1)) (Fin (m + 1)) K) *ᵥ
      Pi.single i.castSucc 1 = Pi.single i.succ 1 := by
  have h : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  rw [coe_simpleReflectionLift, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    transvection_mulVec, transvection_mulVec, transvection_mulVec]
  funext x
  by_cases h1 : x = i.castSucc
  · subst h1; simp [h, h.symm]
  · by_cases h2 : x = i.succ
    · subst h2; simp [h, h.symm]
    · simp [h, h.symm, h1, h2]

/-- `s_i` fixes `e_j` for `j ∉ {i, i+1}`. -/
theorem simpleReflectionLift_mulVec_of_ne {m : ℕ} (i : Fin m) (j : Fin (m + 1))
    (h1 : j ≠ i.castSucc) (h2 : j ≠ i.succ) :
    ((simpleReflectionLift i : SL(m + 1, K)) : Matrix (Fin (m + 1)) (Fin (m + 1)) K) *ᵥ
      Pi.single j 1 = Pi.single j 1 := by
  have h : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  rw [coe_simpleReflectionLift, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    transvection_mulVec, transvection_mulVec, transvection_mulVec]
  simp [h1.symm, h2.symm]

/-- A word in the `s_i` avoiding `i ∈ {j - 1, j}` fixes `e_j`. -/
theorem prod_simpleReflectionLift_mulVec_of_forall {m : ℕ} (l : List (Fin m)) (j : Fin (m + 1))
    (hl : ∀ i ∈ l, j ≠ i.castSucc ∧ j ≠ i.succ) :
    (((l.map simpleReflectionLift).prod : SL(m + 1, K)) : Matrix (Fin (m + 1)) (Fin (m + 1)) K) *ᵥ
      Pi.single j 1 = Pi.single j 1 := by
  induction l with
  | nil => rw [List.map_nil, List.prod_nil, SpecialLinearGroup.coe_one, Matrix.one_mulVec]
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec,
      ih fun i hi => hl i (List.mem_cons_of_mem _ hi)]
    exact simpleReflectionLift_mulVec_of_ne a j (hl a List.mem_cons_self).1
      (hl a List.mem_cons_self).2

/-- `s_k ⋯ s_1 s_0` sends `e_0` to `e_{k+1}`. -/
theorem block_mulVec_zero {m : ℕ} (k : ℕ) (hk : k < m) :
    (((((List.finRange (k + 1)).map (Fin.castLE hk)).reverse.map simpleReflectionLift).prod :
      SL(m + 1, K)) : Matrix (Fin (m + 1)) (Fin (m + 1)) K) *ᵥ Pi.single 0 1 =
      Pi.single ⟨k + 1, by omega⟩ 1 := by
  induction k with
  | zero =>
    have e := simpleReflectionLift_mulVec_castSucc (K := K) (Fin.castLE hk (0 : Fin 1))
    rw [show (Fin.castLE hk (0 : Fin 1)).castSucc = 0 from Fin.ext rfl,
      show (Fin.castLE hk (0 : Fin 1)).succ = ⟨0 + 1, by omega⟩ from Fin.ext rfl] at e
    simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil,
      mul_one]
    exact e
  | succ k ih =>
    rw [List.finRange_succ_last, List.map_append, List.reverse_append, List.map_append,
      List.prod_append, SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, List.map_map]
    have e1 : Fin.castLE hk ∘ Fin.castSucc = Fin.castLE (show k + 1 ≤ m by omega) :=
      funext fun _ => rfl
    rw [e1, ih]
    have e2 := simpleReflectionLift_mulVec_castSucc (K := K) (Fin.castLE hk (Fin.last (k + 1)))
    rw [show (Fin.castLE hk (Fin.last (k + 1))).castSucc = ⟨k + 1, by omega⟩ from Fin.ext rfl,
      show (Fin.castLE hk (Fin.last (k + 1))).succ = ⟨k + 1 + 1, by omega⟩ from Fin.ext rfl] at e2
    simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.prod_cons, List.prod_nil, mul_one]
    exact e2

/-- `w̄₀ e₀ = e_m`: the first column of the lift of the longest element is the last basis vector. -/
theorem longestWord_prod_mulVec_zero (m : ℕ) :
    ((((longestWord (m + 1)).map simpleReflectionLift).prod : SL(m + 1 + 1, K)) :
      Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) K) *ᵥ Pi.single 0 1 =
      Pi.single (Fin.last (m + 1)) 1 := by
  rw [longestWord, List.finRange_succ_last, List.flatMap_append, List.map_append,
    List.prod_append, SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [block_mulVec_zero (K := K) (m := m + 1) (Fin.last m : ℕ) (Fin.last m).isLt,
    show (⟨(Fin.last m : ℕ) + 1, by simp⟩ : Fin (m + 1 + 1)) = Fin.last (m + 1) from
      Fin.ext (by simp)]
  refine prod_simpleReflectionLift_mulVec_of_forall _ _ fun i hi => ?_
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, List.mem_reverse] at hi
  obtain ⟨_, ⟨k, -, rfl⟩, j, -, rfl⟩ := hi
  have hj : (j : ℕ) < k + 1 := j.isLt
  have hk := k.isLt
  have hv : ((Fin.castLE (Fin.castSucc k).isLt j : Fin (m + 1)) : ℕ) = j := rfl
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> have := congrArg Fin.val h <;>
    simp only [Fin.val_last, Fin.val_castSucc, Fin.val_succ, hv] at this <;> omega

end Weyl

section Projection
variable {K : Type*} [Field K]

/-- The columns of `u * s` are the images of those of `s`. -/
theorem transpose_mul_apply {N : ℕ} (u s : SL(N + 1, K)) (l : Fin (N + 1)) :
    ((u * s : SL(N + 1, K)) : Matrix (Fin (N + 1)) (Fin (N + 1)) K)ᵀ l =
      (u : Matrix (Fin (N + 1)) (Fin (N + 1)) K) *ᵥ (s : Matrix (Fin (N + 1)) (Fin (N + 1)) K)ᵀ l :=
  funext fun i => by rw [mulVec_transpose_apply, SpecialLinearGroup.coe_mul]; rfl

/-- The subspaces of `u • F` are the images under `u` of those of `F`. -/
theorem subspace_smul {N : ℕ} (u : SL(N + 1, K)) (F : FlagVariety N K) (j : ℕ) :
    (u • F).subspace j = (F.subspace j).map
      (Matrix.toLin' (u : Matrix (Fin (N + 1)) (Fin (N + 1)) K)) :=
  QuotientGroup.induction_on F fun s => by
    show subspace (QuotientGroup.mk (u * s) : FlagVariety N K) j = _
    rw [subspace_mk, subspace_mk, Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact ⟨_, ⟨l, hl, rfl⟩, (Matrix.toLin'_apply _ _).trans (transpose_mul_apply u s l).symm⟩
    · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
      exact ⟨l, hl, (transpose_mul_apply u s l).trans (Matrix.toLin'_apply _ _).symm⟩

/-- Rescaling the vectors by nonzero scalars does not change their span. -/
theorem span_image_smul {ι V : Type*} [AddCommGroup V] [Module K V] (c : ι → K)
    (hc : ∀ i, c i ≠ 0) (v : ι → V) (S : Set ι) :
    Submodule.span K ((fun i => c i • v i) '' S) = Submodule.span K (v '' S) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨i, hi, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · rintro _ ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe, show v i = (c i)⁻¹ • (c i • v i) by rw [inv_smul_smul₀ (hc i)]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)

/-- The flag `M • B⁺`, `M ∈ GL_{n+1}(K)`, has `j`-th subspace the span of the first `j` columns
of `M`. -/
theorem subspace_glSmul_flagPlus {N : ℕ} (M : GL (Fin (N + 1)) K) (j : ℕ) :
    (M • flagPlus N K).subspace j =
      Submodule.span K ((M : Matrix (Fin (N + 1)) (Fin (N + 1)) K)ᵀ '' {l | (l : ℕ) < j}) := by
  show subspace (QuotientGroup.mk (glMulRescale M 1) : FlagVariety N K) j = _
  rw [subspace_mk]
  have e : ((glMulRescale M 1 : SL(N + 1, K)) : Matrix (Fin (N + 1)) (Fin (N + 1)) K)ᵀ =
      fun l => Function.update (1 : Fin (N + 1) → K) 0
        ((GeneralLinearGroup.det M)⁻¹ : Kˣ).val l •
          (M : Matrix (Fin (N + 1)) (Fin (N + 1)) K)ᵀ l := by
    funext l i
    simp [glMulRescale, Matrix.mul_diagonal, mul_comm]
  rw [e]
  refine span_image_smul (fun l => Function.update (1 : Fin (N + 1) → K) 0
    ((GeneralLinearGroup.det M)⁻¹ : Kˣ).val l) (fun l => ?_)
    (fun l => (M : Matrix (Fin (N + 1)) (Fin (N + 1)) K)ᵀ l) _
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨l, rfl⟩
  · simp [M.det_ne_zero]
  · simp [Fin.succ_ne_zero]

/-- If `v e₀ ∈ K e₀`, then `det v = v₀₀ · det v'`, `v'` the lower right block. -/
theorem det_eq_mul_det_submatrix {N : ℕ} (v : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) K)
    (hv : ∀ a : Fin (N + 1), v a.succ 0 = 0) :
    v.det = v 0 0 * (v.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [hv, Fin.succAbove_zero]

/-- The lower right block of `v ∈ SL_{n+2}(K)` fixing `[e₀]`, as an element of `GL_{n+1}(K)`. -/
def lowerBlock {N : ℕ} (v : SL(N + 1 + 1, K)) (hv : ∀ a : Fin (N + 1),
    (v : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) K) a.succ 0 = 0) : GL (Fin (N + 1)) K :=
  GeneralLinearGroup.mkOfDetNeZero ((v : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) K).submatrix
    Fin.succ Fin.succ) fun h0 => one_ne_zero ((v.2.symm.trans (det_eq_mul_det_submatrix _ hv)).trans
      (by rw [h0, mul_zero]))

/-- Dropping `e₀` intertwines `v` with its lower right block. -/
theorem funLeft_mulVec {N : ℕ} (v : SL(N + 1 + 1, K)) (hv : ∀ a : Fin (N + 1),
    (v : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) K) a.succ 0 = 0) (x : Fin (N + 1 + 1) → K) :
    LinearMap.funLeft K K Fin.succ ((v : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) K) *ᵥ x) =
      (lowerBlock v hv : Matrix (Fin (N + 1)) (Fin (N + 1)) K) *ᵥ
        LinearMap.funLeft K K Fin.succ x := by
  funext a
  simp [lowerBlock, LinearMap.funLeft_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hv]

/-- `v e₀ = v₀₀ e₀` for `v` fixing `[e₀]`. -/
theorem mulVec_single_zero {N : ℕ} (v : SL(N + 1 + 1, K)) (hv : ∀ a : Fin (N + 1),
    (v : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) K) a.succ 0 = 0) :
    (v : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) K) *ᵥ Pi.single 0 1 =
      (v : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) K) 0 0 • Pi.single 0 1 := by
  rw [Matrix.mulVec_single_one]
  funext a
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩
  · simp
  · simp [hv, Fin.succ_ne_zero]

/-- `e₀ ∈ v X ↔ e₀ ∈ X` for `v` fixing `[e₀]`. -/
theorem single_zero_mem_map_iff {N : ℕ} (v : SL(N + 1 + 1, K)) (hv : ∀ a : Fin (N + 1),
    (v : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) K) a.succ 0 = 0)
    (X : Submodule K (Fin (N + 1 + 1) → K)) :
    (Pi.single 0 1 : Fin (N + 1 + 1) → K) ∈
      X.map (Matrix.toLin' (v : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) K)) ↔
      (Pi.single 0 1 : Fin (N + 1 + 1) → K) ∈ X := by
  have h00 : (v : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) K) 0 0 ≠ 0 := fun h0 =>
    one_ne_zero ((v.2.symm.trans (det_eq_mul_det_submatrix _ hv)).trans (by rw [h0, zero_mul]))
  have hinj : ∀ x y : Fin (N + 1 + 1) → K,
      (v : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) K) *ᵥ x =
        (v : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) K) *ᵥ y → x = y := fun x y hxy => by
    have := congrArg (((v⁻¹ : SL(N + 1 + 1, K)) : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) K)
      *ᵥ ·) hxy
    simpa only [Matrix.mulVec_mulVec, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
      SpecialLinearGroup.coe_one, Matrix.one_mulVec] using this
  have himg : (v : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) K) *ᵥ
      ((v : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) K) 0 0)⁻¹ • Pi.single 0 1 =
        Pi.single 0 1 := by
    rw [Matrix.mulVec_smul, mulVec_single_zero v hv, smul_smul, inv_mul_cancel₀ h00, one_smul]
  constructor
  · rintro ⟨x, hx, hxe⟩
    rw [Matrix.toLin'_apply] at hxe
    have := hinj _ _ (hxe.trans himg.symm)
    rw [this] at hx
    simpa [smul_smul, mul_inv_cancel₀ h00] using X.smul_mem
      ((v : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) K) 0 0) hx
  · exact fun h => ⟨_, X.smul_mem _ h, (Matrix.toLin'_apply _ _).trans himg⟩

open Classical in
/-- Projecting `v • F` from `[e₀]` is projecting `F` and applying the lower right block of
`v`, whenever the projection of `F` is realised by a flag `M • B⁺`. -/
theorem projectFlag_smul_of_eq {N : ℕ} (v : SL(N + 1 + 1, K)) (hv : ∀ a : Fin (N + 1),
    (v : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) K) a.succ 0 = 0)
    (F : FlagVariety (N + 1) K) (M : GL (Fin (N + 1)) K)
    (hM : ∀ j ≤ N, (F.subspace (j + if (Pi.single 0 1 : Fin (N + 1 + 1) → K) ∈ F.subspace 1
      then 1 else 0)).map (LinearMap.funLeft K K Fin.succ) =
        Submodule.span K ((M : Matrix (Fin (N + 1)) (Fin (N + 1)) K)ᵀ '' {l | (l : ℕ) < j})) :
    projectFlag F = M • flagPlus N K ∧
      projectFlag (v • F) = (lowerBlock v hv * M) • flagPlus N K := by
  have hb : (Pi.single 0 1 : Fin (N + 1 + 1) → K) ∈ (v • F).subspace 1 ↔
      (Pi.single 0 1 : Fin (N + 1 + 1) → K) ∈ F.subspace 1 := by
    rw [subspace_smul]
    exact single_zero_mem_map_iff v hv _
  refine ⟨ofSubspaces_eq fun j hj => (subspace_glSmul_flagPlus M j).trans (hM j hj).symm,
    ofSubspaces_eq fun j hj => ?_⟩
  simp only [hb]
  rw [subspace_glSmul_flagPlus, subspace_smul]
  rw [← Submodule.map_comp, show (LinearMap.funLeft K K Fin.succ).comp
      (Matrix.toLin' (v : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) K)) =
      (Matrix.toLin' (lowerBlock v hv : Matrix (Fin (N + 1)) (Fin (N + 1)) K)).comp
        (LinearMap.funLeft K K Fin.succ) from LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Matrix.toLin'_apply, Matrix.toLin'_apply,
        funLeft_mulVec v hv],
    Submodule.map_comp, hM j hj, Submodule.map_span]
  have hcol : ∀ l, ((lowerBlock v hv * M : GL (Fin (N + 1)) K) :
      Matrix (Fin (N + 1)) (Fin (N + 1)) K)ᵀ l = Matrix.toLin'
        (lowerBlock v hv : Matrix (Fin (N + 1)) (Fin (N + 1)) K) ((M : Matrix _ _ K)ᵀ l) :=
    fun l => by
      rw [Matrix.toLin'_apply]
      funext i
      rw [mulVec_transpose_apply, Units.val_mul]
      rfl
  congr 1
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨_, ⟨l, hl, rfl⟩, (hcol l).symm⟩
  · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    exact ⟨l, hl, hcol l⟩

/-- The `k`-th subspaces of a flag increase with `k`. -/
theorem subspace_mono {N : ℕ} (F : FlagVariety N K) {j k : ℕ} (hjk : j ≤ k) :
    F.subspace j ≤ F.subspace k :=
  QuotientGroup.induction_on F fun s => by
    rw [subspace_mk, subspace_mk]
    exact Submodule.span_mono (Set.image_mono fun l (hl : (l : ℕ) < j) =>
      show (l : ℕ) < k by omega)

/-- A flag opposite to `y` has hyperplane missing the line of `y`. -/
theorem not_mem_hyperplane_of_isOpposite {N : ℕ} {x y : FlagVariety (N + 1) K}
    (hxy : x.IsOpposite y) {e : Fin (N + 1 + 1) → K} (he : e ∈ y.subspace 1) (he0 : e ≠ 0) :
    e ∉ x.subspace (N + 1) := by
  obtain ⟨w, rfl, rfl⟩ := hxy
  rw [flagMinus, MulAction.Quotient.smul_mk, smul_eq_mul, subspace_one_mk,
    transpose_mul_apply] at he
  have hcol : ((((longestWord (N + 1)).map simpleReflectionLift).prod : SL(N + 1 + 1, K)) :
      Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) K)ᵀ 0 = Pi.single (Fin.last (N + 1)) 1 :=
    by rw [← longestWord_prod_mulVec_zero N, Matrix.mulVec_single_one]; rfl
  rw [hcol] at he
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 he
  intro hmem
  rw [flagPlus, MulAction.Quotient.smul_mk, smul_eq_mul, subspace_mk] at hmem
  have hle : Submodule.span K (((w * 1 : SL(N + 1 + 1, K)) :
      Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) K)ᵀ '' {l | (l : ℕ) < N + 1}) ≤
      LinearMap.ker ((LinearMap.proj (Fin.last (N + 1))).comp (Matrix.toLin'
        ((w⁻¹ : SL(N + 1 + 1, K)) : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) K))) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨l, hl, rfl⟩
    have hl' : (l : ℕ) < N + 1 := hl
    show (((w⁻¹ : SL(N + 1 + 1, K)) : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) K) *ᵥ
      ((w * 1 : SL(N + 1 + 1, K)) : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) K)ᵀ l)
        (Fin.last (N + 1)) = 0
    rw [mulVec_transpose_apply, ← SpecialLinearGroup.coe_mul, inv_mul_cancel_left,
      SpecialLinearGroup.coe_one, Matrix.one_apply_ne fun h => by
        rw [← h, Fin.val_last] at hl'; omega]
  have hz := hle hmem
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Matrix.toLin'_apply, LinearMap.proj_apply,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
    SpecialLinearGroup.coe_one, Matrix.one_mulVec, Pi.smul_apply, Pi.single_eq_same,
    smul_eq_mul, mul_one] at hz
  exact he0 (by rw [hz, zero_smul])

open Classical in
/-- The projection from `[e₀]` of a flag whose line is `[e₀]` is realised by a flag. -/
theorem exists_realise_of_subspace_one_eq {N : ℕ} (F : FlagVariety (N + 1) K)
    (hF : F.subspace 1 = K ∙ (Pi.single 0 1 : Fin (N + 1 + 1) → K)) :
    ∃ M : GL (Fin (N + 1)) K, ∀ j ≤ N, (F.subspace (j + if (Pi.single 0 1 : Fin (N + 1 + 1) → K)
      ∈ F.subspace 1 then 1 else 0)).map (LinearMap.funLeft K K Fin.succ) =
        Submodule.span K ((M : Matrix (Fin (N + 1)) (Fin (N + 1)) K)ᵀ '' {l | (l : ℕ) < j}) := by
  rw [if_pos (hF ▸ Submodule.mem_span_singleton_self _)]
  revert hF
  refine QuotientGroup.induction_on F fun s hs => ?_
  rw [subspace_one_mk] at hs
  have hs0 : ∀ a : Fin (N + 1),
      (s : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) K) a.succ 0 = 0 := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      (hs ▸ Submodule.mem_span_singleton_self _ :
        (s : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) K)ᵀ 0 ∈ K ∙ Pi.single 0 1)
    intro a
    have := congrFun hc a.succ
    simp [Fin.succ_ne_zero] at this
    exact this.symm
  refine ⟨lowerBlock s hs0, fun j _ => ?_⟩
  rw [subspace_mk, Submodule.map_span]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    have hl' : (l : ℕ) < j + 1 := hl
    rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨l, rfl⟩
    · rw [SetLike.mem_coe, show LinearMap.funLeft K K Fin.succ
          ((s : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) K)ᵀ 0) = 0 from funext hs0]
      exact Submodule.zero_mem _
    · refine Submodule.subset_span ⟨l, show (l : ℕ) < j by simp at hl'; omega, ?_⟩
      funext a
      simp [lowerBlock, LinearMap.funLeft_apply]
  · rintro _ ⟨l, hl, rfl⟩
    have hl' : (l : ℕ) < j := hl
    refine Submodule.subset_span ⟨_, ⟨l.succ, show (l.succ : ℕ) < j + 1 by simp; omega, rfl⟩, ?_⟩
    funext a
    simp [lowerBlock, LinearMap.funLeft_apply]

open Classical in
/-- The projection from `[e₀]` of a flag whose hyperplane misses `e₀` is realised by a
flag. -/
theorem exists_realise_of_not_mem {N : ℕ} (F : FlagVariety (N + 1) K)
    (hF : (Pi.single 0 1 : Fin (N + 1 + 1) → K) ∉ F.subspace (N + 1)) :
    ∃ M : GL (Fin (N + 1)) K, ∀ j ≤ N, (F.subspace (j + if (Pi.single 0 1 : Fin (N + 1 + 1) → K)
      ∈ F.subspace 1 then 1 else 0)).map (LinearMap.funLeft K K Fin.succ) =
        Submodule.span K ((M : Matrix (Fin (N + 1)) (Fin (N + 1)) K)ᵀ '' {l | (l : ℕ) < j}) := by
  rw [if_neg fun h => hF (subspace_mono F (by omega) h)]
  revert hF
  refine QuotientGroup.induction_on F fun s hs => ?_
  rw [subspace_mk] at hs
  set S := (s : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) K)
  have hdet : IsUnit Sᵀ.det := by rw [Matrix.det_transpose]; simp [S]
  have hli : LinearIndependent K fun j => Sᵀ j :=
    Matrix.linearIndependent_rows_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hdet)
  let B : Matrix (Fin (N + 1)) (Fin (N + 1)) K := Matrix.of fun a b => S a.succ b.castSucc
  have hB : LinearIndependent K B.col := by
    refine Fintype.linearIndependent_iff.2 fun c hc b => ?_
    set x : Fin (N + 1 + 1) → K := ∑ b, c b • Sᵀ b.castSucc
    have hx : ∀ a : Fin (N + 1), x a.succ = 0 := fun a => by
      have := congrFun hc a
      simpa [x, B, Finset.sum_apply] using this
    have hxmem : x ∈ Submodule.span K (Sᵀ '' {l | (l : ℕ) < N + 1}) :=
      Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨b.castSucc, by have := b.isLt; simp; omega, rfl⟩)
    have hx0 : x 0 = 0 := by
      by_contra h0
      refine hs ?_
      have e : (Pi.single 0 1 : Fin (N + 1 + 1) → K) = (x 0)⁻¹ • x := by
        funext a
        rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩
        · simp [inv_mul_cancel₀ h0]
        · simp [hx a, Fin.succ_ne_zero]
      rw [e]
      exact Submodule.smul_mem _ _ hxmem
    have hx' : x = 0 := funext fun a => by
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩
      · exact hx0
      · exact hx a
    exact Fintype.linearIndependent_iff.1 (hli.comp _ (Fin.castSucc_injective _)) c hx' b
  have hU := Matrix.linearIndependent_cols_iff_isUnit.1 hB
  refine ⟨hU.unit, fun j hj => ?_⟩
  rw [IsUnit.unit_spec, subspace_mk, Submodule.map_span]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    have hl' : (l : ℕ) < j := hl
    refine Submodule.subset_span ⟨⟨l, by omega⟩, hl', ?_⟩
    funext a
    simp [B, S, LinearMap.funLeft_apply]
  · rintro _ ⟨l, hl, rfl⟩
    have hl' : (l : ℕ) < j := hl
    refine Submodule.subset_span ⟨_, ⟨l.castSucc, show (l.castSucc : ℕ) < j by simpa using hl',
      rfl⟩, ?_⟩
    funext a
    simp [B, S, LinearMap.funLeft_apply]

open Classical in
/-- Characterisation (frame independence): on a pairwise opposite configuration, projecting from
the point `x_k = π(F k)` depends only on that point, not on the frame `g` with `g[e₀] = x_k`. -/
theorem projectFrom_eq_of_point_eq {n m : ℕ} (g h : SL(n + 1 + 1, K)) (k : Fin m)
    (F : Fin m → FlagVariety (n + 1) K)
    (hg : (g⁻¹ • F k).point = (flagPlus (n + 1) K).point)
    (hh : (h⁻¹ • F k).point = (flagPlus (n + 1) K).point)
    (hF : Pairwise fun i j => (F i).IsOpposite (F j)) :
    projectFrom g F = projectFrom h F := by
  set v := h⁻¹ * g with hv_def
  have hsm : ∀ i, h⁻¹ • F i = v • (g⁻¹ • F i) := fun i => by
    rw [smul_smul, hv_def, mul_assoc, mul_inv_cancel, mul_one]
  have hline : ∀ G : FlagVariety (n + 1) K, G.point = (flagPlus (n + 1) K).point →
      G.subspace 1 = K ∙ (Pi.single 0 1 : Fin (n + 1 + 1) → K) := fun G hG => by
    rw [← point_submodule, hG, point_submodule, flagPlus, subspace_one_mk, one_transpose]
  have hGk := hline _ hg
  have hHk := hline _ hh
  rw [hsm, subspace_smul, hGk, Submodule.map_span, Set.image_singleton, Matrix.toLin'_apply] at hHk
  have hv : ∀ a : Fin (n + 1), (v : Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) K) a.succ 0 = 0 := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      (hHk ▸ Submodule.mem_span_singleton_self _ :
        (v : Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) K) *ᵥ Pi.single 0 1 ∈
          K ∙ (Pi.single 0 1 : Fin (n + 1 + 1) → K))
    intro a
    have := congrFun hc a.succ
    simp [Fin.succ_ne_zero] at this
    exact this.symm
  have hreal : ∀ i, ∃ M : GL (Fin (n + 1)) K, ∀ j ≤ n,
      ((g⁻¹ • F i).subspace (j + if (Pi.single 0 1 : Fin (n + 1 + 1) → K) ∈
        (g⁻¹ • F i).subspace 1 then 1 else 0)).map (LinearMap.funLeft K K Fin.succ) =
        Submodule.span K ((M : Matrix (Fin (n + 1)) (Fin (n + 1)) K)ᵀ '' {l | (l : ℕ) < j}) := by
    intro i
    by_cases hik : i = k
    · subst hik
      exact exists_realise_of_subspace_one_eq _ hGk
    · obtain ⟨w, hw1, hw2⟩ := hF hik
      refine exists_realise_of_not_mem _ (not_mem_hyperplane_of_isOpposite
        (y := g⁻¹ • F k) ⟨g⁻¹ * w, by rw [mul_smul, hw1], by rw [mul_smul, hw2]⟩
        (hGk ▸ Submodule.mem_span_singleton_self _) ?_)
      exact fun h0 => one_ne_zero (congrFun h0 0)
  choose M hM using hreal
  have key : ∀ i, projectFlag (h⁻¹ • F i) = lowerBlock v hv • projectFlag (g⁻¹ • F i) := fun i => by
    obtain ⟨h1, h2⟩ := projectFlag_smul_of_eq v hv _ (M i) (hM i)
    rw [hsm, h2, h1, mul_smul]
  unfold projectFrom configurationSpace.mk
  refine Quotient.sound ⟨(lowerBlock v hv)⁻¹, funext fun i => ?_⟩
  show (lowerBlock v hv)⁻¹ • projectFlag (h⁻¹ • F i) = projectFlag (g⁻¹ • F i)
  rw [key, inv_smul_smul]

end Projection

section Osculating

/-- For the curve `t ↦ [1 : t]` in `RP¹`, `π` of the osculating flag at `t` is `[1 : t]`. -/
theorem point_osculatingFlag_line (t : ℝ) :
    (osculatingFlag (n := 1) (fun s => ![1, s]) t).point =
      Projectivization.mk ℝ ![(1 : ℝ), t] (vec_ne_zero _ 0 (by simp)) := by
  unfold osculatingFlag
  refine point_ofSubspaces_one (lowerT t) _ (lowerT_col t) ?_ ?_
  · simp only [Nat.not_lt_zero, Set.ofPred_false, Set.image_empty, Submodule.span_empty]
  · simp only [Nat.lt_one_iff, Set.ofPred_eq_eq_singleton, Set.image_singleton, iteratedDeriv_zero]

/-- Its hyperplane (in `RP¹`, the point). -/
theorem hyperplane_osculatingFlag_line (t : ℝ) :
    (osculatingFlag (n := 1) (fun s => ![1, s]) t).hyperplane = ℝ ∙ ![(1 : ℝ), t] := by
  rw [hyperplane_eq_point_of_one, point_osculatingFlag_line, Projectivization.submodule_mk]

variable {C : Type*} [LinearOrder C] [TopologicalSpace C] [OrderTopology C]

/-- In `RP¹` the right osculating flag at `x` is the flag of the point `γ(x)`, for every `γ`. -/
theorem isRightOsculatingFlag_one (γ : C → ℙ ℝ (Fin (1 + 1) → ℝ)) (x : C) :
    IsRightOsculatingFlag γ x (ofPoints fun _ => γ x) := by
  have hT : {X : Fin 1 → C | (∀ i : Fin 1, (i : ℕ) = 0 → X i = x) ∧ StrictMono X} =
      {fun _ => x} := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, -⟩
      funext i
      exact h i (by rw [Subsingleton.elim i 0]; rfl)
    · rintro rfl
      exact ⟨fun _ _ => rfl, fun i j hij =>
        absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl j)⟩
  unfold IsRightOsculatingFlag
  rw [hT, nhdsWithin_singleton]
  exact tendsto_pure_nhds _ _

/-- In `RP¹` the left osculating flag at `x` is the flag of the point `γ(x)`, for every `γ`. -/
theorem isLeftOsculatingFlag_one (γ : C → ℙ ℝ (Fin (1 + 1) → ℝ)) (x : C) :
    IsLeftOsculatingFlag γ x (ofPoints fun _ => γ x) := by
  have hT : {X : Fin 1 → C | (∀ i : Fin 1, (i : ℕ) = 0 → X i = x) ∧ StrictAnti X} =
      {fun _ => x} := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, -⟩
      funext i
      exact h i (by rw [Subsingleton.elim i 0]; rfl)
    · rintro rfl
      exact ⟨fun _ _ => rfl, fun i j hij =>
        absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl j)⟩
  unfold IsLeftOsculatingFlag
  rw [hT, nhdsWithin_singleton]
  exact tendsto_pure_nhds _ _

/-- At the right end `0` of the arc `(-∞, 0]` no points follow `0`: the right osculating flag is
undetermined (every flag qualifies). -/
theorem isRightOsculatingFlag_of_right_end (γ : Set.Iic (0 : ℝ) → ℙ ℝ (Fin (2 + 1) → ℝ))
    (F : FlagVariety 2 ℝ) : IsRightOsculatingFlag γ ⟨0, Set.mem_Iic.2 le_rfl⟩ F := by
  have hT : {X : Fin 2 → Set.Iic (0 : ℝ) |
      (∀ i : Fin 2, (i : ℕ) = 0 → X i = ⟨0, Set.mem_Iic.2 le_rfl⟩) ∧ StrictMono X} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun X ⟨h0, hX⟩ => ?_
    have h01 : X 0 < X 1 := hX (by decide)
    rw [h0 0 rfl] at h01
    exact (not_le.2 h01) (X 1).2
  unfold IsRightOsculatingFlag
  rw [hT, nhdsWithin_empty]
  exact tendsto_bot

/-- At the left end `0` of the arc `[0, ∞)` no points precede `0`: the left osculating flag is
undetermined (every flag qualifies). -/
theorem isLeftOsculatingFlag_of_left_end (γ : Set.Ici (0 : ℝ) → ℙ ℝ (Fin (2 + 1) → ℝ))
    (F : FlagVariety 2 ℝ) : IsLeftOsculatingFlag γ ⟨0, Set.mem_Ici.2 le_rfl⟩ F := by
  have hT : {X : Fin 2 → Set.Ici (0 : ℝ) |
      (∀ i : Fin 2, (i : ℕ) = 0 → X i = ⟨0, Set.mem_Ici.2 le_rfl⟩) ∧ StrictAnti X} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun X ⟨h0, hX⟩ => ?_
    have h01 : X 1 < X 0 := hX (by decide)
    rw [h0 0 rfl] at h01
    exact (not_le.2 h01) (X 1).2
  unfold IsLeftOsculatingFlag
  rw [hT, nhdsWithin_empty]
  exact tendsto_bot

/-- `osculatingFlag` at `n = 2` (uses `v'`): the conic's osculating flag at `0` is `B⁺`. -/
theorem osculatingFlag_conic_zero :
    osculatingFlag (fun t => ![1, t, t ^ 2]) 0 = flagPlus 2 ℝ := by
  have hd : iteratedDeriv 1 (fun t : ℝ => (![1, t, t ^ 2] : Fin (2 + 1) → ℝ)) 0 =
      Pi.single 1 1 := by
    rw [iteratedDeriv_one]
    refine (hasDerivAt_pi.2 fun i => ?_).deriv
    fin_cases i
    · simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
    · simpa using hasDerivAt_id' (0 : ℝ)
    · simpa using hasDerivAt_pow 2 (0 : ℝ)
  have h0 : iteratedDeriv 0 (fun t : ℝ => (![1, t, t ^ 2] : Fin (2 + 1) → ℝ)) 0 =
      Pi.single 0 1 := by
    rw [iteratedDeriv_zero]
    funext i
    fin_cases i <;> simp
  unfold osculatingFlag
  refine ofSubspaces_eq fun k hk => ?_
  rw [flagPlus]
  interval_cases k
  · rw [subspace_zero]
    simp
  · rw [subspace_one_mk, one_transpose]
    have e : {j : ℕ | j < 1} = {0} := by
      ext j
      simp
    rw [e, Set.image_singleton, h0]
  · rw [subspace_mk]
    have f01 : {j : Fin (2 + 1) | (j : ℕ) < 2} = {0, 1} := by
      ext j
      fin_cases j <;> simp
    have n01 : {j : ℕ | j < 2} = {0, 1} := by
      ext j
      simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    rw [f01, n01]
    simp only [Set.image_insert_eq, Set.image_singleton]
    erw [Set.image_pair, one_transpose, one_transpose]
    rw [h0, hd]

/-- Degenerate case: a constant lift (`v' = 0`, spans not a flag) gives the junk value `B⁺`. -/
theorem osculatingFlag_const (t : ℝ) :
    osculatingFlag (fun _ => ![0, 0, 1]) t = flagPlus 2 ℝ := by
  refine ofSubspaces_of_finrank_ne (k := 2) le_rfl (ne_of_lt (lt_of_le_of_lt
    (Submodule.finrank_mono (t := ℝ ∙ (![0, 0, 1] : Fin (2 + 1) → ℝ))
      (Submodule.span_le.2 ?_)) ?_))
  · rintro _ ⟨j, -, rfl⟩
    show iteratedDeriv j (fun _ : ℝ => (![0, 0, 1] : Fin (2 + 1) → ℝ)) t ∈ _
    rw [iteratedDeriv_const]
    split_ifs
    · exact Submodule.mem_span_singleton_self _
    · exact Submodule.zero_mem _
  · rw [finrank_span_singleton (vec_ne_zero _ 2 (by simp))]
    norm_num

/-- The lift `t ↦ (1, t, t²)` of the conic. -/
def conicLift (t : ℝ) : Fin (2 + 1) → ℝ := ![1, t, t ^ 2]

/-- `conicLift t ≠ 0`. -/
theorem conicLift_ne_zero (t : ℝ) : conicLift t ≠ 0 := vec_ne_zero _ 0 (by simp [conicLift])

/-- The conic `t ↦ [1 : t : t²]` in `RP²`. -/
def conic (t : ℝ) : ℙ ℝ (Fin (2 + 1) → ℝ) :=
  Projectivization.mk ℝ (conicLift t) (conicLift_ne_zero t)

/-- The frame `[e₀ | e₁ + s e₂ | e₂]`. -/
def conicFrame (s : ℝ) : SL(2 + 1, ℝ) := ⟨!![1, 0, 0; 0, 1, 0; 0, s, 1], by simp [det_fin_three]⟩

/-- The frame depends continuously on `s`. -/
theorem continuous_conicFrame : Continuous conicFrame :=
  Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => by
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop) _

/-- `conicFrame 0 = 1`. -/
theorem conicFrame_zero : conicFrame 0 = 1 :=
  Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [conicFrame])

/-- `F_X = [e₀ | e₁ + s e₂ | e₂]B⁺` for `X = (0, s)` on the conic, `s ≠ 0`. -/
theorem ofPoints_conic {X : Fin 2 → ℝ} (h0 : X 0 = 0) (h1 : X 1 ≠ 0) :
    ofPoints (conic ∘ X) = QuotientGroup.mk (conicFrame (X 1)) := by
  refine (ofPoints_mk (fun i => conicLift (X i)) fun i => conicLift_ne_zero _).trans
    (ofSubspaces_eq fun k hk => ?_)
  have hc0 : ((conicFrame (X 1) : SL(2 + 1, ℝ)) : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ)ᵀ 0 =
      ![1, 0, 0] := by
    funext i
    fin_cases i <;> simp [conicFrame]
  have hc1 : ((conicFrame (X 1) : SL(2 + 1, ℝ)) : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ)ᵀ 1 =
      ![0, 1, X 1] := by
    funext i
    fin_cases i <;> simp [conicFrame]
  have hl0 : conicLift (X 0) = ![1, 0, 0] := by
    rw [h0]
    funext i
    fin_cases i <;> simp [conicLift]
  have hx : conicLift (X 1) = ![1, 0, 0] + X 1 • ![0, 1, X 1] := by
    funext i
    fin_cases i <;> simp [conicLift]
    ring
  interval_cases k
  · rw [subspace_zero]
    simp
  · have e : {i : Fin 2 | (i : ℕ) < 1} = {0} := by
      ext i
      fin_cases i <;> simp
    rw [subspace_one_mk, hc0, e, Set.image_singleton, hl0]
  · have e : {i : Fin 2 | (i : ℕ) < 2} = {0, 1} := by
      ext i
      fin_cases i <;> simp
    have f : {j : Fin (2 + 1) | (j : ℕ) < 2} = {0, 1} := by
      ext j
      fin_cases j <;> simp
    rw [subspace_mk, f, e]
    simp only [Set.image_insert_eq, Set.image_singleton]
    erw [Set.image_pair, hc0, hc1]
    rw [hl0]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ (rfl | rfl)
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · have e2 : ![(0 : ℝ), 1, X 1] = (X 1)⁻¹ • (conicLift (X 1) - ![1, 0, 0]) := by
          rw [hx, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ h1, one_smul]
        rw [SetLike.mem_coe, e2]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _
          (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)))
    · rintro _ (rfl | rfl)
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · rw [SetLike.mem_coe, hx]
        exact Submodule.add_mem _ (Submodule.subset_span (by simp))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- `F_{(0, X₁)} → B⁺` as `X → (0, 0)`. -/
theorem tendsto_conicFrame : Tendsto (fun X : Fin 2 → ℝ =>
    (QuotientGroup.mk (conicFrame (X 1)) : FlagVariety 2 ℝ)) (𝓝 fun _ => 0) (𝓝 (flagPlus 2 ℝ)) := by
  have := (((QuotientGroup.continuous_mk (N := upperBorel (n := Fin (2 + 1)) (R := ℝ))).comp
    continuous_conicFrame).comp
    (_root_.continuous_apply 1)).tendsto (fun _ : Fin 2 => (0 : ℝ))
  simpa only [Function.comp_def, conicFrame_zero, flagPlus] using this

/-- The flags whose point has nonzero last coordinate. -/
def offLine : Set (FlagVariety 2 ℝ) :=
  QuotientGroup.mk '' {g : SL(2 + 1, ℝ) | (g : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ) 2 0 ≠ 0}

/-- `offLine` is open. -/
theorem isOpen_offLine : IsOpen offLine :=
  QuotientGroup.isOpenMap_coe _ (isOpen_ne_fun
    (Continuous.matrix_elem continuous_subtype_val 2 0) continuous_const)

/-- The opposite flag `(e₂, [e₂e₁]) = swapFrame • B⁺` lies in `offLine`. -/
theorem swapFrame_mem_offLine : (QuotientGroup.mk (swapFrame ℝ) : FlagVariety 2 ℝ) ∈ offLine :=
  ⟨swapFrame ℝ, show ((swapFrame ℝ : SL(1 + 1 + 1, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) 2 0 ≠ 0 by
    simp [swapFrame], rfl⟩

/-- The flags `F_{(0, s)}` of the conic are not in `offLine`. -/
theorem mk_conicFrame_notMem_offLine (s : ℝ) :
    (QuotientGroup.mk (conicFrame s) : FlagVariety 2 ℝ) ∉ offLine := by
  rintro ⟨g, hg, he⟩
  have hp := congrArg point he
  change Projectivization.mk ℝ _ _ = Projectivization.mk ℝ _ _ at hp
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).1 hp
  have h2 := congrFun ha 2
  simp [conicFrame] at h2
  exact hg (by linarith)

/-- Points `(0, s)`, `s → 0⁺`, approach `(0, 0)` in the right approach set. -/
theorem neBot_right : (𝓝[{X : Fin 2 → ℝ | (∀ i : Fin 2, (i : ℕ) = 0 → X i = 0) ∧ StrictMono X}]
    fun _ => 0).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have hc : Continuous fun s : ℝ => (![0, s] : Fin 2 → ℝ) :=
    continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop
  have h00 : (![0, 0] : Fin 2 → ℝ) = fun _ => 0 := by
    funext i
    fin_cases i <;> rfl
  refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ)) (f := fun s : ℝ => ![0, s]) ?_
    (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) => ⟨fun i hi => ?_, ?_⟩)
  · simpa only [h00] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · rw [show i = 0 from Fin.ext hi]
    rfl
  · exact Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; simpa using hs

/-- Points `(0, s)`, `s → 0⁻`, approach `(0, 0)` in the left approach set. -/
theorem neBot_left : (𝓝[{X : Fin 2 → ℝ | (∀ i : Fin 2, (i : ℕ) = 0 → X i = 0) ∧ StrictAnti X}]
    fun _ => 0).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have hc : Continuous fun s : ℝ => (![0, s] : Fin 2 → ℝ) :=
    continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop
  have h00 : (![0, 0] : Fin 2 → ℝ) = fun _ => 0 := by
    funext i
    fin_cases i <;> rfl
  refine mem_closure_of_tendsto (b := 𝓝[<] (0 : ℝ)) (f := fun s : ℝ => ![0, s]) ?_
    (eventually_nhdsWithin_of_forall fun s (hs : s < 0) => ⟨fun i hi => ?_, ?_⟩)
  · simpa only [h00] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · rw [show i = 0 from Fin.ext hi]
    rfl
  · exact Fin.strictAnti_iff_succ_lt.2 fun i => by fin_cases i; simpa using hs

/-- Positive instance at an interior point, `n = 2`: the right osculating flag of the conic at
`0` is `B⁺`. -/
theorem isRightOsculatingFlag_conic : IsRightOsculatingFlag conic 0 (flagPlus 2 ℝ) := by
  unfold IsRightOsculatingFlag
  refine (tendsto_conicFrame.mono_left nhdsWithin_le_nhds).congr'
    (eventually_nhdsWithin_of_forall fun X hX => ?_)
  have h1 : X 0 < X 1 := hX.2 (show (0 : Fin 2) < 1 by decide)
  rw [hX.1 0 rfl] at h1
  exact (ofPoints_conic (hX.1 0 rfl) h1.ne').symm

/-- Positive instance at an interior point, `n = 2`: the left osculating flag of the conic at
`0` is `B⁺`. -/
theorem isLeftOsculatingFlag_conic : IsLeftOsculatingFlag conic 0 (flagPlus 2 ℝ) := by
  unfold IsLeftOsculatingFlag
  refine (tendsto_conicFrame.mono_left nhdsWithin_le_nhds).congr'
    (eventually_nhdsWithin_of_forall fun X hX => ?_)
  have h1 : X 1 < X 0 := hX.2 (show (0 : Fin 2) < 1 by decide)
  rw [hX.1 0 rfl] at h1
  exact (ofPoints_conic (hX.1 0 rfl) h1.ne).symm

/-- Non-instance at an interior point, `n = 2`: the opposite flag `(e₂, [e₂e₁])` is not the
right osculating flag of the conic at `0`. -/
theorem not_isRightOsculatingFlag_conic :
    ¬ IsRightOsculatingFlag conic 0 (QuotientGroup.mk (swapFrame ℝ) : FlagVariety 2 ℝ) := by
  intro hT
  obtain ⟨X, hXU, hX⟩ := @Filter.Eventually.exists _ _ _ neBot_right
    (Filter.Eventually.and (hT (isOpen_offLine.mem_nhds swapFrame_mem_offLine))
      self_mem_nhdsWithin)
  have h1 : X 0 < X 1 := hX.2 (show (0 : Fin 2) < 1 by decide)
  rw [hX.1 0 rfl] at h1
  have hXU' : ofPoints (conic ∘ X) ∈ offLine := hXU
  rw [ofPoints_conic (hX.1 0 rfl) h1.ne'] at hXU'
  exact mk_conicFrame_notMem_offLine _ hXU'

/-- Non-instance at an interior point, `n = 2`: the opposite flag `(e₂, [e₂e₁])` is not the
left osculating flag of the conic at `0`. -/
theorem not_isLeftOsculatingFlag_conic :
    ¬ IsLeftOsculatingFlag conic 0 (QuotientGroup.mk (swapFrame ℝ) : FlagVariety 2 ℝ) := by
  intro hT
  obtain ⟨X, hXU, hX⟩ := @Filter.Eventually.exists _ _ _ neBot_left
    (Filter.Eventually.and (hT (isOpen_offLine.mem_nhds swapFrame_mem_offLine))
      self_mem_nhdsWithin)
  have h1 : X 1 < X 0 := hX.2 (show (0 : Fin 2) < 1 by decide)
  rw [hX.1 0 rfl] at h1
  have hXU' : ofPoints (conic ∘ X) ∈ offLine := hXU
  rw [ofPoints_conic (hX.1 0 rfl) h1.ne] at hXU'
  exact mk_conicFrame_notMem_offLine _ hXU'

end Osculating

section Anosov

/-- `B(ℝ)` for `PGL₁` is a point. -/
theorem flagVariety_zero_eq (a b : FlagVariety 0 ℝ) : a = b :=
  QuotientGroup.induction_on a fun g => QuotientGroup.induction_on b fun h =>
    congrArg QuotientGroup.mk (Subtype.ext (Matrix.ext fun i j => by
      have hg : (g : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 1 := (det_fin_one _).symm.trans g.2
      have hh : (h : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 1 := (det_fin_one _).symm.trans h.2
      fin_cases i; fin_cases j
      exact hg.trans hh.symm))

/-- A cocompact `ρ₀` forces `π` to be infinite (`ℍ` is not compact). -/
theorem infinite_of_cocompact {π : Type*} [Group π] (ρ₀ : π →* GL (Fin 2) ℝ) {L : Set ℍ}
    (hL : IsCompact L) (h : ∀ z : ℍ, ∃ γ, ρ₀ γ • z ∈ L) : Infinite π := by
  by_contra hfin
  have : Finite π := not_infinite_iff_finite.1 hfin
  have hc : IsCompact (⋃ γ : π, (fun z : ℍ => (ρ₀ γ)⁻¹ • z) '' L) :=
    isCompact_iUnion fun γ => hL.image (continuous_const_smul _)
  have hU : (⋃ γ : π, (fun z : ℍ => (ρ₀ γ)⁻¹ • z) '' L) = Set.univ :=
    Set.eq_univ_of_forall fun z => by
      obtain ⟨γ, hγ⟩ := h z
      exact Set.mem_iUnion.2 ⟨γ, _, hγ, inv_smul_smul _ _⟩
  rw [hU] at hc
  obtain ⟨B, hB⟩ := (hc.image UpperHalfPlane.continuous_im).bddAbove
  have hz : (0 : ℝ) < ((|B| + 1 : ℝ) * Complex.I).im := by simp; positivity
  have := hB ⟨UpperHalfPlane.mk _ hz, Set.mem_univ _, rfl⟩
  simp at this
  linarith [le_abs_self B]

/-- Degenerate case `m = 1`: every representation into `PGL₁(ℝ) = 1` is Anosov. -/
theorem isAnosovRepresentation_zero {π : Type*} [Group π] (ρ₀ : π →* GL (Fin 2) ℝ)
    (hρ₀ : Function.Injective (ProjGenLinGroup.mk.comp ρ₀) ∧
      DiscreteTopology (ProjGenLinGroup.mk.comp ρ₀).range ∧
      ∃ L : Set ℍ, IsCompact L ∧ ∀ z : ℍ, ∃ γ, ρ₀ γ • z ∈ L)
    (ρ : π →* ProjGenLinGroup (Fin (0 + 1)) ℝ) : IsAnosovRepresentation ρ₀ hρ₀ ρ :=
  ⟨fun k hk => absurd hk (Nat.not_lt_zero k), fun _ => flagPlus 0 ℝ, continuous_const,
    fun _ _ => flagVariety_zero_eq _ _,
    fun _ _ _ => ⟨1, flagVariety_zero_eq _ _, flagVariety_zero_eq _ _⟩,
    fun _ _ _ => ⟨flagVariety_zero_eq _ _, Set.univ, Filter.univ_mem,
      fun _ _ => tendsto_const_nhds.congr fun _ => flagVariety_zero_eq _ _⟩⟩

/-- The singular values of the identity of `ℝ²` are `1, 1`. -/
theorem singularValues_one (i : ℕ) (hi : i < 2) :
    (toEuclideanLin (1 : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ)).singularValues i = 1 := by
  have hT : toEuclideanLin (1 : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ) = LinearMap.id :=
    LinearMap.ext fun v => by
      change WithLp.toLp 2 ((1 : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ) *ᵥ WithLp.ofLp v) = v
      rw [Matrix.one_mulVec, WithLp.toLp_ofLp]
  rw [hT]
  have hn : i < Module.finrank ℝ (EuclideanSpace ℝ (Fin (1 + 1))) := by
    simpa [finrank_euclideanSpace] using hi
  obtain ⟨v, hv⟩ := (LinearMap.hasEigenvalue_adjoint_comp_self_sq_singularValues
    (LinearMap.id : EuclideanSpace ℝ (Fin (1 + 1)) →ₗ[ℝ] _) hn).exists_hasEigenvector
  have h1 := hv.apply_eq_smul
  rw [LinearMap.adjoint_id, LinearMap.id_comp, LinearMap.id_apply] at h1
  have key : ∀ c : ℝ, v = c • v → c = 1 := fun c hc => by
    have h2 : (c - 1) • v = 0 := by rw [sub_smul, one_smul, ← hc, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right (Module.End.hasEigenvector_iff.1 hv).2)
  have h3 := key _ h1
  try simp only [RCLike.ofReal_real_eq_id, id_eq] at h3
  have h4 :=
    LinearMap.singularValues_nonneg (LinearMap.id : EuclideanSpace ℝ (Fin (1 + 1)) →ₗ[ℝ] _) i
  nlinarith

/-- Non-instance: for a cocompact Fuchsian `ρ₀`, the trivial representation into `PGL₂(ℝ)` is not
Anosov (no singular value gap; `π` is infinite). -/
theorem not_isAnosovRepresentation_trivial {π : Type*} [Group π] (ρ₀ : π →* GL (Fin 2) ℝ)
    (hρ₀ : Function.Injective (ProjGenLinGroup.mk.comp ρ₀) ∧
      DiscreteTopology (ProjGenLinGroup.mk.comp ρ₀).range ∧
      ∃ L : Set ℍ, IsCompact L ∧ ∀ z : ℍ, ∃ γ, ρ₀ γ • z ∈ L) :
    ¬ IsAnosovRepresentation (n := 1) ρ₀ hρ₀ 1 := by
  rintro ⟨hdiv, -⟩
  obtain ⟨L, hL, hcov⟩ := hρ₀.2.2
  have := infinite_of_cocompact ρ₀ hL hcov
  obtain ⟨γ, hγ⟩ := (hdiv 0 (by norm_num) 2).exists
  have := hγ 1 (by rw [map_one, MonoidHom.one_apply])
  rw [Units.val_one, singularValues_one 0 (by norm_num), singularValues_one 1 (by norm_num)]
    at this
  norm_num at this

/-- A flag is not opposite to itself (`B⁺ ≠ B⁻`). -/
theorem not_isOpposite_self (n : ℕ) {K : Type*} [Field K] (x : FlagVariety (n + 1) K) :
    ¬ x.IsOpposite x := by
  rintro ⟨w, h1, h2⟩
  have h := h1.trans h2.symm
  rw [smul_left_cancel_iff, flagPlus, flagMinus, QuotientGroup.eq] at h
  have e := congrFun (longestWord_prod_mulVec_zero (K := K) n) (Fin.last (n + 1))
  rw [Matrix.mulVec_single_one, Pi.single_eq_same] at e
  have := h (show (0 : Fin (n + 1 + 1)) < Fin.last (n + 1) from Fin.last_pos)
  simp only [inv_one, one_mul] at this
  exact one_ne_zero (e.symm.trans this)

/-- A matrix of `GL₂(ℝ)` fixing every point of `RP¹` is scalar, so trivial in `PGL₂`. -/
theorem mk_eq_one_of_forall_smul_eq (A : GL (Fin 2) ℝ) (h : ∀ b : OnePoint ℝ, A • b = b) :
    ProjGenLinGroup.mk A = 1 := by
  have h10 : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 :=
    OnePoint.smul_infty_eq_self_iff.1 (h OnePoint.infty)
  have hdet := A.det_ne_zero
  rw [det_fin_two, h10, mul_zero, sub_zero] at hdet
  have h11 : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ≠ 0 := right_ne_zero_of_mul hdet
  have h00 : (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≠ 0 := left_ne_zero_of_mul hdet
  have e0 := h (0 : ℝ)
  rw [OnePoint.smul_some_eq_ite, h10, zero_mul, zero_add, if_neg h11] at e0
  have e1 := h (1 : ℝ)
  rw [OnePoint.smul_some_eq_ite, h10, zero_mul, zero_add, if_neg h11] at e1
  have e0' := OnePoint.coe_injective e0
  have e1' := OnePoint.coe_injective e1
  rw [mul_zero, zero_add, div_eq_zero_iff, or_iff_left h11] at e0'
  rw [e0', add_zero, mul_one, div_eq_one_iff_eq h11] at e1'
  rw [ProjGenLinGroup.mk_eq_one, GeneralLinearGroup.center_eq_range_scalar]
  refine ⟨Units.mk0 _ h00, Units.ext ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h10, e0', e1']

/-- Non-instance of the boundary-map clause alone (`n = 1`): for a cocompact Fuchsian `ρ₀`, the
trivial representation admits no continuous, equivariant, transverse `ξ : RP¹ → B(ℝ)`. -/
theorem not_exists_boundaryMap_trivial {π : Type*} [Group π] (ρ₀ : π →* GL (Fin 2) ℝ)
    (hρ₀ : Function.Injective (ProjGenLinGroup.mk.comp ρ₀) ∧
      DiscreteTopology (ProjGenLinGroup.mk.comp ρ₀).range ∧
      ∃ L : Set ℍ, IsCompact L ∧ ∀ z : ℍ, ∃ γ, ρ₀ γ • z ∈ L) :
    ¬ ∃ ξ : OnePoint ℝ → FlagVariety 1 ℝ, Continuous ξ ∧
      (∀ γ b, ξ (ρ₀ γ • b) = (1 : π →* ProjGenLinGroup (Fin (1 + 1)) ℝ) γ • ξ b) ∧
      ∀ a b, a ≠ b → IsOpposite (ξ a) (ξ b) := by
  rintro ⟨ξ, -, hequiv, htrans⟩
  obtain ⟨L, hL, hcov⟩ := hρ₀.2.2
  have := infinite_of_cocompact ρ₀ hL hcov
  obtain ⟨γ, hγ⟩ := exists_ne (1 : π)
  have hne : ProjGenLinGroup.mk (ρ₀ γ) ≠ 1 := fun e =>
    hγ (hρ₀.1 (by simpa only [MonoidHom.comp_apply, map_one] using e))
  obtain ⟨b, hb⟩ : ∃ b : OnePoint ℝ, ρ₀ γ • b ≠ b := by
    by_contra hall
    push Not at hall
    exact hne (mk_eq_one_of_forall_smul_eq _ hall)
  have := htrans _ _ hb
  rw [hequiv, MonoidHom.one_apply, one_smul] at this
  exact not_isOpposite_self 0 _ this

/-- The boundary-map clause of `IsAnosovRepresentation` alone rules out the trivial representation
(`n = 1`), independently of the singular-value clause. -/
theorem not_isAnosovRepresentation_trivial_of_boundaryMap {π : Type*} [Group π]
    (ρ₀ : π →* GL (Fin 2) ℝ)
    (hρ₀ : Function.Injective (ProjGenLinGroup.mk.comp ρ₀) ∧
      DiscreteTopology (ProjGenLinGroup.mk.comp ρ₀).range ∧
      ∃ L : Set ℍ, IsCompact L ∧ ∀ z : ℍ, ∃ γ, ρ₀ γ • z ∈ L) :
    ¬ IsAnosovRepresentation (n := 1) ρ₀ hρ₀ 1 := by
  rintro ⟨-, ξ, hc, he, ht, -⟩
  exact not_exists_boundaryMap_trivial ρ₀ hρ₀ ⟨ξ, hc, he, ht⟩

end Anosov

end Matrix.SpecialLinearGroup.FlagVariety

namespace Projectivization
open Matrix.SpecialLinearGroup.FlagVariety (vec_ne_zero)
variable {K : Type*} [Field K]

/-- Any set of at most `n` points of `KPⁿ` is convex. -/
theorem isConvexCurve_of_encard_le {n : ℕ} {S : Set (ℙ K (Fin (n + 1) → K))} (hS : S.encard ≤ n) :
    IsConvexCurve S :=
  fun _ _ => (Set.encard_le_encard (Set.sep_subset _ _)).trans hS

/-- Test (Veronese curve, `n = 1`): in `KP¹` hyperplanes are points, so every curve, the
Veronese curve `RP¹ → RP¹` included, is convex. -/
theorem isConvexCurve_projectiveLine (S : Set (ℙ K (Fin (1 + 1) → K))) : IsConvexCurve S := by
  intro f hf
  rw [Nat.cast_one, Set.encard_le_one_iff]
  have hf' : ∀ v : Fin (1 + 1) → K, f v = v 0 * f ![1, 0] + v 1 * f ![0, 1] := fun v => by
    have hv : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by funext i; fin_cases i <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hab : f ![1, 0] ≠ 0 ∨ f ![0, 1] ≠ 0 := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    exact hf (LinearMap.ext fun v => by rw [hf' v, h.1, h.2, LinearMap.zero_apply]; ring)
  rintro p q ⟨-, hp⟩ ⟨-, hq⟩
  rw [← Projectivization.mk_rep p, ← Projectivization.mk_rep q, Projectivization.mk_eq_mk_iff']
  have hu := p.rep_nonzero
  have hw := q.rep_nonzero
  generalize p.rep = u at hp hu
  generalize q.rep = w at hq hw
  rw [hf'] at hp hq
  have hD : u 0 * w 1 - u 1 * w 0 = 0 := by
    rcases hab with h | h
    · exact (mul_eq_zero.1 (show f ![1, 0] * (u 0 * w 1 - u 1 * w 0) = 0 by
        linear_combination w 1 * hp - u 1 * hq)).resolve_left h
    · exact (mul_eq_zero.1 (show f ![0, 1] * (u 0 * w 1 - u 1 * w 0) = 0 by
        linear_combination u 0 * hq - w 0 * hp)).resolve_left h
  by_cases hw0 : w 0 = 0
  · have hw1 : w 1 ≠ 0 := fun h1 => hw (funext fun i => by fin_cases i <;> simp [hw0, h1])
    have hu0 : u 0 = 0 := by
      rw [hw0] at hD
      exact (mul_eq_zero.1 (show u 0 * w 1 = 0 by linear_combination hD)).resolve_right hw1
    refine ⟨u 1 / w 1, funext fun i => ?_⟩
    fin_cases i
    · show u 1 / w 1 * w 0 = u 0
      rw [hw0, hu0, mul_zero]
    · show u 1 / w 1 * w 1 = u 1
      exact div_mul_cancel₀ _ hw1
  · refine ⟨u 0 / w 0, funext fun i => ?_⟩
    fin_cases i
    · show u 0 / w 0 * w 0 = u 0
      exact div_mul_cancel₀ _ hw0
    · show u 0 / w 0 * w 1 = u 1
      rw [div_mul_eq_mul_div, div_eq_iff hw0]
      linear_combination hD

/-- The collinear points `[1:1:0], [1:0:0], [0:1:0]` of `KP²` (on the line `x₂ = 0`). -/
def collinearTriple (K : Type*) [Field K] : Set (ℙ K (Fin (2 + 1) → K)) :=
  {Projectivization.mk K ![(1 : K), 1, 0] (vec_ne_zero _ 0 (by simp)),
    Projectivization.mk K ![(1 : K), 0, 0] (vec_ne_zero _ 0 (by simp)),
    Projectivization.mk K ![(0 : K), 1, 0] (vec_ne_zero _ 1 (by simp))}

/-- Non-instance: three collinear points of `KP²` do not form a convex curve. -/
theorem not_isConvexCurve_collinear : ¬ IsConvexCurve (collinearTriple K) := by
  intro h
  have hf : (LinearMap.proj 2 : Module.Dual K (Fin (2 + 1) → K)) ≠ 0 := fun e => by
    have := LinearMap.congr_fun e ![(0 : K), 0, 1]
    simp at this
  have hz : ∀ (v : Fin (2 + 1) → K) (hv : v ≠ 0), v 2 = 0 →
      (LinearMap.proj 2 : Module.Dual K (Fin (2 + 1) → K))
        (Projectivization.mk K v hv).rep = 0 := by
    intro v hv h2
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
    rw [LinearMap.proj_apply, ← ha, Pi.smul_apply, h2, smul_zero]
  have hle : (collinearTriple K).encard ≤ _ := le_trans (Set.encard_le_encard
    (t := {p ∈ collinearTriple K | (LinearMap.proj 2 : Module.Dual K (Fin (2 + 1) → K)) p.rep = 0})
    fun p hp => ⟨hp, by
      simp only [collinearTriple, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl <;> exact hz _ _ (by simp)⟩) (h _ hf)
  have hne : ∀ (v w : Fin (2 + 1) → K) (hv : v ≠ 0) (hw : w ≠ 0) (i : Fin (2 + 1)), w i = 0 →
      v i ≠ 0 → Projectivization.mk K v hv ≠ Projectivization.mk K w hw := by
    intro v w hv hw i hwi hvi e
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).1 e
    exact hvi (by rw [← ha, Pi.smul_apply, hwi, smul_zero])
  have hA : ![(1 : K), 1, 0] ≠ 0 := vec_ne_zero _ 0 (by simp)
  have hB : ![(1 : K), 0, 0] ≠ 0 := vec_ne_zero _ 0 (by simp)
  have hC : ![(0 : K), 1, 0] ≠ 0 := vec_ne_zero _ 1 (by simp)
  have h3 : (collinearTriple K).encard = 3 := Set.encard_eq_three.2 ⟨_, _, _,
    hne _ _ hA hB 1 (by simp) (by simp), hne _ _ hA hC 0 (by simp) (by simp),
    hne _ _ hB hC 0 (by simp) (by simp), rfl⟩
  rw [h3] at hle
  exact absurd (ENat.natCast_le_natCast.1 (hle : ((3 : ℕ) : ℕ∞) ≤ ((2 : ℕ) : ℕ∞))) (by norm_num)

/-- A functional on `Kᵐ` in coordinates. -/
theorem dual_apply_eq_sum {m : ℕ} (f : Module.Dual K (Fin m → K)) (v : Fin m → K) :
    f v = ∑ i, v i * f (Pi.single i 1) := by
  rw [LinearMap.pi_apply_eq_sum_univ f v]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul]
  congr 2
  funext j
  simp [Pi.single_apply, eq_comm]

/-- The moment-curve lift `t ↦ (1, t, …, tⁿ)`. -/
def veroneseLift (n : ℕ) (t : K) : Fin (n + 1) → K := fun i => t ^ (i : ℕ)

/-- `veroneseLift n t ≠ 0`. -/
theorem veroneseLift_ne_zero (n : ℕ) (t : K) : veroneseLift n t ≠ 0 :=
  vec_ne_zero _ 0 (by simp [veroneseLift])

variable (K) in
/-- The point at infinity `[0 : ⋯ : 0 : 1]` of the Veronese curve. -/
def veroneseInf (n : ℕ) : ℙ K (Fin (n + 1) → K) :=
  Projectivization.mk K (Pi.single (Fin.last n) 1) (vec_ne_zero _ (Fin.last n) (by simp))

variable (K) in
/-- The Veronese curve `{[1 : t : ⋯ : tⁿ]} ∪ {[0 : ⋯ : 0 : 1]}` in `KPⁿ`. -/
def veroneseCurve (n : ℕ) : Set (ℙ K (Fin (n + 1) → K)) :=
  Set.range (fun t : K => Projectivization.mk K (veroneseLift n t) (veroneseLift_ne_zero n t)) ∪
    {veroneseInf K n}

/-- Test (Veronese curve, every `n`): a hyperplane `a₀ + a₁t + ⋯ + aₙtⁿ = 0` meets the
Veronese curve in at most `n` points (the roots, and the point at infinity when `aₙ = 0`). -/
theorem isConvexCurve_veronese (n : ℕ) : IsConvexCurve (veroneseCurve K n) := by
  classical
  intro f hf
  set P : Polynomial K :=
    ∑ i : Fin (n + 1), Polynomial.C (f (Pi.single i 1)) * Polynomial.X ^ (i : ℕ) with hPdef
  have hcoeff : ∀ i : Fin (n + 1), P.coeff i = f (Pi.single i 1) := fun i => by
    rw [hPdef, Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
    · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    · intro j _ hj
      rw [Polynomial.coeff_C_mul_X_pow, if_neg fun h => hj (Fin.ext h.symm)]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have heval : ∀ t, P.eval t = f (veroneseLift n t) := fun t => by
    rw [hPdef, Polynomial.eval_finsetSum, dual_apply_eq_sum f]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      veroneseLift, mul_comm]
  have hP : P ≠ 0 := fun h0 => hf (LinearMap.ext fun v => by
    rw [dual_apply_eq_sum, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← hcoeff i, h0, Polynomial.coeff_zero, mul_zero])
  have hdeg : P.natDegree ≤ n := Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 i.2)
  have hrep : ∀ (v : Fin (n + 1) → K) (hv : v ≠ 0),
      f (Projectivization.mk K v hv).rep = 0 → f v = 0 := by
    intro v hv h
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
    rw [← ha, Units.smul_def, map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left a.ne_zero
  set g := fun t : K => Projectivization.mk K (veroneseLift n t) (veroneseLift_ne_zero n t)
  have hsub : {p ∈ veroneseCurve K n | f p.rep = 0} ⊆
      insert (veroneseInf K n) (g '' (P.roots.toFinset : Set K)) := by
    rintro p ⟨hp | hp, hf0⟩
    · obtain ⟨t, rfl⟩ := hp
      refine Or.inr ⟨t, ?_, rfl⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot,
        heval]
      exact hrep _ _ hf0
    · exact Or.inl hp
  have hroots : (g '' (P.roots.toFinset : Set K)).encard ≤ P.natDegree :=
    (Set.encard_image_le _ _).trans (by
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
  by_cases hc : f (Pi.single (Fin.last n) 1) = 0
  · have hlt : P.natDegree < n := lt_of_le_of_ne hdeg fun h => hP
      (Polynomial.leadingCoeff_eq_zero.1 (by
        rw [Polynomial.leadingCoeff, h, ← hcoeff (Fin.last n), Fin.val_last] at *
        exact hc))
    calc {p ∈ veroneseCurve K n | f p.rep = 0}.encard
        ≤ (insert (veroneseInf K n) (g '' (P.roots.toFinset : Set K))).encard :=
          Set.encard_le_encard hsub
      _ ≤ (g '' (P.roots.toFinset : Set K)).encard + 1 := Set.encard_insert_le _ _
      _ ≤ P.natDegree + 1 := add_le_add_left hroots _
      _ ≤ n := by exact_mod_cast hlt
  · calc {p ∈ veroneseCurve K n | f p.rep = 0}.encard
        ≤ (g '' (P.roots.toFinset : Set K)).encard := Set.encard_le_encard fun p hp =>
          (Set.mem_insert_iff.1 (hsub hp)).resolve_left fun h =>
            hc (hrep _ _ (h ▸ hp.2))
      _ ≤ P.natDegree := hroots
      _ ≤ n := by exact_mod_cast hdeg

/-- At `n = 2`, the conic `{[1 : t : t²]} ∪ {[0 : 0 : 1]}` of `RP²` is convex. -/
theorem isConvexCurve_conic : IsConvexCurve (veroneseCurve ℝ 2) := isConvexCurve_veronese 2

end Projectivization
