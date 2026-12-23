import Canon.Other.Proofs.StableHomotopy.MadsenTillmann
import Canon.Other.Proofs.Lemmas.StableHomotopy.PlaneRotation

/-!
# Isometries of the auxiliary coordinates

A matrix with orthonormal columns acts on the auxiliary coordinates of frames and vectors, so on
the Thom spaces of a datum of Madsen–Tillmann spectra.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open OnePoint Topology Filter Matrix
open scoped unitInterval

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p q r : ℕ}

/-- A matrix acting on the auxiliary coordinates of a vector. -/
def auxVector (M : Matrix (Fin r) (Fin q) ℝ) (w : Ambient ι q) : Ambient ι r :=
  Sum.elim (w ∘ Sum.inl) (M *ᵥ (w ∘ Sum.inr))

omit [DecidableEq ι] in
theorem auxVector_dotProduct {M : Matrix (Fin r) (Fin q) ℝ} (h : Mᵀ * M = 1)
    (v w : Ambient ι q) : auxVector M v ⬝ᵥ auxVector M w = v ⬝ᵥ w := by
  have e : (M *ᵥ (v ∘ Sum.inr)) ⬝ᵥ (M *ᵥ (w ∘ Sum.inr)) = (v ∘ Sum.inr) ⬝ᵥ (w ∘ Sum.inr) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h, one_mulVec]
  simp only [dotProduct, Function.comp_apply] at e
  simp [auxVector, dotProduct, Fintype.sum_sum_type, e]

omit [Fintype ι] [DecidableEq ι] in
theorem auxVector_auxVector (M : Matrix (Fin r) (Fin q) ℝ) (N : Matrix (Fin q) (Fin p) ℝ)
    (w : Ambient ι p) : auxVector M (auxVector N w) = auxVector (M * N) w := by
  simp [auxVector, mulVec_mulVec]

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem auxVector_one (w : Ambient ι q) : auxVector 1 w = w := by
  ext (k | k) <;> simp [auxVector]

omit [Fintype ι] [DecidableEq ι] in
theorem auxVector_sum {κ : Type} [Fintype κ] (M : Matrix (Fin r) (Fin q) ℝ) (c : κ → ℝ)
    (v : κ → Ambient ι q) : auxVector M (∑ j, c j • v j) = ∑ j, c j • auxVector M (v j) := by
  ext (k | k)
  · simp [auxVector]
  · simp only [auxVector, Sum.elim_inr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Function.comp_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_auxVector :
    Continuous fun a : Matrix (Fin r) (Fin q) ℝ × Ambient ι q => auxVector a.1 a.2 := by
  refine continuous_pi fun k => ?_
  rcases k with i | j
  · simp only [auxVector, Sum.elim_inl, Function.comp_apply]
    exact (continuous_apply (Sum.inl i)).comp continuous_snd
  · simp only [auxVector, Sum.elim_inr, Matrix.mulVec, dotProduct, Function.comp_apply]
    exact continuous_finsetSum _ fun l _ => ((continuous_apply_apply j l).comp continuous_fst).mul
      ((continuous_apply (Sum.inr l)).comp continuous_snd)

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_auxVector_onePoint {M : Matrix (Fin r) (Fin q) ℝ} (h : Mᵀ * M = 1) :
    Continuous (OnePoint.map (auxVector M : Ambient ι q → Ambient ι r)) := by
  have hc : ∀ {a b : ℕ} (N : Matrix (Fin a) (Fin b) ℝ),
      Continuous (auxVector N : Ambient ι b → Ambient ι a) := fun N =>
    continuous_auxVector.comp (continuous_const.prodMk continuous_id)
  have he : IsClosedEmbedding (auxVector M : Ambient ι q → Ambient ι r) :=
    Function.LeftInverse.isClosedEmbedding (f := auxVector Mᵀ)
      (fun w => by rw [auxVector_auxVector, h, auxVector_one]) (hc _) (hc _)
  refine OnePoint.continuous_map (hc M) ?_
  rw [coclosedCompact_eq_cocompact, coclosedCompact_eq_cocompact]
  exact he.tendsto_cocompact

/-- A frame moved by an isometry of the auxiliary coordinates. -/
def auxFrame (M : Matrix (Fin r) (Fin q) ℝ) (h : Mᵀ * M = 1) (f : Frame ι q) : Frame ι r :=
  ⟨fun i => auxVector M (f.1 i), fun i j => (auxVector_dotProduct h _ _).trans (f.2 i j)⟩

theorem auxFrame_smul (M : Matrix (Fin r) (Fin q) ℝ) (h : Mᵀ * M = 1)
    (A : Matrix.orthogonalGroup ι ℝ) (f : Frame ι q) :
    auxFrame M h (A • f) = A • auxFrame M h f :=
  Subtype.ext (funext fun i => by
    change auxVector M ((A • f).1 i) = _
    rw [Frame.smul_coe, auxVector_sum]
    rfl)

/-- One new first coordinate, left fixed, beside a matrix. -/
def succMatrix (A : Matrix (Fin r) (Fin q) ℝ) : Matrix (Fin (r + 1)) (Fin (q + 1)) ℝ :=
  Matrix.of (Fin.cases (Fin.cases 1 0) fun i => Fin.cases 0 (A i))

theorem succMatrix_submatrix (A : Matrix (Fin r) (Fin q) ℝ) :
    (succMatrix A).submatrix Fin.succ Fin.succ = A := by
  ext i j
  simp [succMatrix]

theorem transpose_succMatrix_mul (A : Matrix (Fin r) (Fin q) ℝ) :
    (succMatrix A)ᵀ * succMatrix A = succMatrix (Aᵀ * A) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [succMatrix, Matrix.mul_apply, Fin.sum_univ_succ]

theorem succMatrix_one : succMatrix (1 : Matrix (Fin q) (Fin q) ℝ) = 1 := by
  refine Matrix.ext fun i j => ?_
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => simp [succMatrix]
    | succ j => simp [succMatrix, (Fin.succ_ne_zero j).symm]
  | succ i => cases j using Fin.cases <;> simp [succMatrix, Matrix.one_apply, Fin.succ_ne_zero]

omit [Fintype ι] [DecidableEq ι] in
theorem auxVector_splitFirst_symm (A : Matrix (Fin r) (Fin q) ℝ) (τ : ℝ) (v : Ambient ι q) :
    auxVector (succMatrix A) ((splitFirst q).symm (τ, v)) =
      (splitFirst r).symm (τ, auxVector A v) := by
  ext (k | k)
  · simp [auxVector, splitFirst]
  · cases k using Fin.cases <;>
      simp [auxVector, splitFirst, succMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem auxFrame_raise (A : Matrix (Fin r) (Fin q) ℝ) (h : Aᵀ * A = 1)
    (h' : (succMatrix A)ᵀ * succMatrix A = 1) (f : Frame ι q) :
    auxFrame (succMatrix A) h' f.raise = (auxFrame A h f).raise :=
  Subtype.ext (funext fun i => auxVector_splitFirst_symm A 0 (f.1 i))

omit [Fintype ι] [DecidableEq ι] in
/-- A map of vectors that leaves the new first coordinate alone commutes with the suspension. -/
theorem map_suspendVector {ι' : Type} {g : Ambient ι q → Ambient ι' r}
    {g' : Ambient ι (q + 1) → Ambient ι' (r + 1)}
    (h : ∀ τ v, g' ((splitFirst q).symm (τ, v)) = (splitFirst r).symm (τ, g v)) (t : I)
    (v : OnePoint (Ambient ι q)) :
    OnePoint.map g' (suspendVector q (t, v)) = suspendVector r (t, OnePoint.map g v) := by
  induction v using OnePoint.rec with
  | infty =>
    rw [suspendVector_collapse q t ∞ (.inr (.inr rfl)), OnePoint.map_infty, OnePoint.map_infty,
      suspendVector_collapse r t ∞ (.inr (.inr rfl))]
  | coe v =>
    rw [OnePoint.map_some]
    by_cases hτ : ∃ τ, intervalChart τ = t
    · obtain ⟨τ, rfl⟩ := hτ
      rw [show (intervalChart τ, (v : OnePoint (Ambient ι q))) =
          suspensionChart q ((splitFirst q).symm (τ, v)) by simp [suspensionChart],
        show (intervalChart τ, (g v : OnePoint (Ambient ι' r))) =
          suspensionChart r ((splitFirst r).symm (τ, g v)) by simp [suspensionChart]]
      simp only [suspendVector, collapseMap]
      rw [(isOpenEmbedding_suspensionChart q).injective.extend_apply,
        (isOpenEmbedding_suspensionChart r).injective.extend_apply, OnePoint.map_some, h]
    · have he : ∀ {κ : Type} (a : ℕ) (u : OnePoint (Ambient κ a)),
          suspendVector a (t, u) = ∞ := fun a u => by
        unfold suspendVector collapseMap
        refine (Function.extend_apply' _ _ _ ?_).trans rfl
        rintro ⟨w, hw⟩
        exact hτ ⟨_, congrArg Prod.fst hw⟩
      rw [he, he, OnePoint.map_infty]

omit [Fintype ι] [DecidableEq ι] in
theorem map_auxVector_suspendVector (A : Matrix (Fin r) (Fin q) ℝ) (t : I)
    (v : OnePoint (Ambient ι q)) :
    OnePoint.map (auxVector (succMatrix A)) (suspendVector q (t, v)) =
      suspendVector r (t, OnePoint.map (auxVector A) v) :=
  map_suspendVector (auxVector_splitFirst_symm A) t v

namespace ThomDatum

variable (D : ThomDatum ι)

/-- A point moved by an isometry of the auxiliary coordinates. -/
def auxPoint (M : Matrix (Fin r) (Fin q) ℝ) (h : Mᵀ * M = 1) (a : D.Point q) : D.Point r :=
  ⟨(a.1.1, auxFrame M h a.1.2.1, OnePoint.map (auxVector M) a.1.2.2), fun w hw i => by
    induction hv : a.1.2.2 using OnePoint.rec with
    | infty => simp [hv] at hw
    | coe v =>
      simp only [hv, OnePoint.map_some, OnePoint.coe_eq_coe] at hw
      subst hw
      exact (auxVector_dotProduct h _ _).trans (a.2 v hv i)⟩

/-- A class moved by an isometry of the auxiliary coordinates. -/
def auxClass (M : Matrix (Fin r) (Fin q) ℝ) (h : Mᵀ * M = 1) :
    C(D.ThomSpace q, D.ThomSpace r) :=
  ⟨Quotient.map (D.auxPoint M h) (fun a b hab => by
      rcases hab with ⟨ha, hb⟩ | ⟨g, hg, rfl⟩
      · exact Or.inl ⟨by simp [auxPoint, ha], by simp [auxPoint, hb]⟩
      · exact Or.inr ⟨g, hg, Subtype.ext (Prod.ext rfl
          (Prod.ext (auxFrame_smul M h _ _).symm rfl))⟩),
    (Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
      ((Continuous.subtype_mk (continuous_pi fun i => continuous_auxVector.comp
          (continuous_const.prodMk (continuous_pi fun k => (Frame.continuous_coord i k).comp
            (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))))) _).prodMk
        ((continuous_auxVector_onePoint h).comp
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))) _).quotient_map' _⟩

theorem auxClass_basePoint (M : Matrix (Fin r) (Fin q) ℝ) (h : Mᵀ * M = 1) :
    D.auxClass M h (D.basePoint q) = D.basePoint r :=
  Quotient.sound (Or.inl ⟨rfl, rfl⟩)

theorem auxClass_auxClass {M : Matrix (Fin r) (Fin q) ℝ} {N : Matrix (Fin q) (Fin p) ℝ}
    {L : Matrix (Fin r) (Fin p) ℝ} (hM : Mᵀ * M = 1) (hN : Nᵀ * N = 1) (hL : Lᵀ * L = 1)
    (e : M * N = L) (x : D.ThomSpace p) :
    D.auxClass M hM (D.auxClass N hN x) = D.auxClass L hL x := by
  induction x using Quotient.inductionOn with
  | _ a =>
    subst e
    refine congrArg (Quotient.mk _) (Subtype.ext (Prod.ext rfl (Prod.ext
      (Subtype.ext (funext fun i => auxVector_auxVector _ _ _)) ?_)))
    change OnePoint.map _ (OnePoint.map _ a.1.2.2) = OnePoint.map _ a.1.2.2
    induction a.1.2.2 using OnePoint.rec with
    | infty => rfl
    | coe v => exact congrArg _ (auxVector_auxVector _ _ _)

theorem auxClass_eq_self {M : Matrix (Fin q) (Fin q) ℝ} (hM : Mᵀ * M = 1) (e : M = 1)
    (x : D.ThomSpace q) : D.auxClass M hM x = x := by
  induction x using Quotient.inductionOn with
  | _ a =>
    subst e
    refine congrArg (Quotient.mk _) (Subtype.ext (Prod.ext rfl (Prod.ext
      (Subtype.ext (funext fun i => auxVector_one _)) ?_)))
    change OnePoint.map _ a.1.2.2 = a.1.2.2
    induction a.1.2.2 using OnePoint.rec with
    | infty => rfl
    | coe v => exact congrArg _ (auxVector_one _)

theorem suspendClass_auxClass (A : Matrix (Fin r) (Fin q) ℝ) (h : Aᵀ * A = 1)
    (h' : (succMatrix A)ᵀ * succMatrix A = 1) (t : I) (x : D.ThomSpace q) :
    D.suspendClass (t, D.auxClass A h x) = D.auxClass (succMatrix A) h' (D.suspendClass (t, x)) := by
  induction x using Quotient.inductionOn with
  | _ a =>
    exact congrArg (Quotient.mk _) (Subtype.ext (Prod.ext rfl (Prod.ext
      (auxFrame_raise A h h' a.1.2.1).symm (map_auxVector_suspendVector A t a.1.2.2).symm)))

/-- A continuous family of orthogonal matrices moves the classes continuously. -/
theorem continuous_auxClass {X : Type} [TopologicalSpace X] [LocallyCompactSpace X]
    {P : X → Matrix (Fin q) (Fin q) ℝ}
    (hP : Continuous P) (h : ∀ x, (P x)ᵀ * P x = 1) :
    Continuous fun a : X × D.ThomSpace q => D.auxClass (P a.1) (h a.1) a.2 := by
  refine isQuotientMap_quotient_mk'.continuous_lift_prod_right
    (g := fun a : X × D.ThomSpace q => D.auxClass (P a.1) (h a.1) a.2) ?_
  refine continuous_quotient_mk'.comp
    (f := fun a : X × D.Point q => D.auxPoint (P a.1) (h a.1) a.2) ?_
  have hv : Continuous fun a : X × Ambient ι q => auxVector (P a.1) a.2 :=
    continuous_auxVector.comp
      (f := fun a : X × Ambient ι q => (P a.1, a.2)) ((hP.comp continuous_fst).prodMk continuous_snd)
  refine Continuous.subtype_mk (((continuous_fst.comp continuous_subtype_val).comp
    continuous_snd).prodMk (Continuous.prodMk (Continuous.subtype_mk (continuous_pi fun i => ?_) _)
      ?_)) _
  · exact hv.comp (f := fun a : X × D.Point q => (a.1, a.2.1.2.1.1 i))
      (continuous_fst.prodMk (continuous_pi fun k => (Frame.continuous_coord i k).comp
        ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).comp continuous_snd)))
  · exact (continuous_onePointMap_of_dotProduct (F := fun x w => auxVector (P x) w) hv
      fun x w => auxVector_dotProduct (h x) w w).comp
        (f := fun a : X × D.Point q => (a.1, a.2.1.2.2))
      (continuous_fst.prodMk
        ((continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).comp continuous_snd))

end ThomDatum

end StableHomotopy

end Canon

end
