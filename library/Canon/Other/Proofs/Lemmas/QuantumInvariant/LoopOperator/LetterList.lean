import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.MeanField
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.SlotState
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer

/-!
# Products of letters between loop slots and sites

A letter is either a series of matrices in the loop slots alone, or the operator `Λ = 1 + O(h)` of
one loop slot and one site, out of a finite set. The compression of such a product by a product of
unit vectors at the sites has the leading part of the product of the means, once the number of
letters is linear and each site is visited boundedly often.
-/

noncomputable section

open Matrix PowerSeries Finset Filter
open scoped Matrix.Norms.L2Operator

namespace Canon.LoopOperator

/-- A matrix of series as a series of matrices. -/
def matrixSeries (ι : Type*) [Fintype ι] [DecidableEq ι] (R : Type*) [CommRing R] :
    Matrix ι ι R⟦X⟧ →+* (Matrix ι ι R)⟦X⟧ where
  toFun M := PowerSeries.mk fun d => M.map (coeff d)
  map_one' := PowerSeries.ext fun d => by
    ext i j
    by_cases h : i = j <;> by_cases hd : d = 0 <;> simp [h, hd, coeff_one]
  map_mul' M N := PowerSeries.ext fun d => by
    ext i j
    simp only [coeff_mk, coeff_mul, Matrix.map_apply, Matrix.mul_apply, map_sum,
      Matrix.sum_apply]
    exact Finset.sum_comm
  map_zero' := PowerSeries.ext fun d => by ext; simp
  map_add' M N := PowerSeries.ext fun d => by ext; simp

/-- The coefficients of a series of matrices. -/
theorem coeff_matrixSeries {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
    (M : Matrix ι ι R⟦X⟧) (d : ℕ) (i j : ι) :
    coeff d (matrixSeries ι R M) i j = coeff d (M i j) := by
  simp [matrixSeries]

variable {k : ℕ} {σ P : Type*} [Fintype σ] [DecidableEq σ]

/-- The labellings of `k` loop slots. -/
abbrev LoopState (k : ℕ) : Type := Fin k → Bool

/-- The block of a matrix of two letters at an entry of the second. -/
def siteBlock {R : Type*} (M : Matrix (Bool × Bool) (Bool × Bool) R) (p q : Bool) :
    Matrix Bool Bool R :=
  Matrix.of fun i j => M (i, p) (j, q)

/-- The operator of a matrix of two letters at a loop slot and a site. -/
def pairOperator (a : Fin k) (s : σ) (M : Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    Matrix (LoopState k × (σ → Bool)) (LoopState k × (σ → Bool)) ℂ :=
  ∑ p : Bool, ∑ q : Bool,
    constHom σ (slotHom a (siteBlock M p q)) * siteHom _ s (Matrix.single p q 1)

/-- The mean of a matrix of two letters in a vector at the second. -/
def pairMean (v : Bool → ℂ) (M : Matrix (Bool × Bool) (Bool × Bool) ℂ) : Matrix Bool Bool ℂ :=
  ∑ p : Bool, ∑ q : Bool, expectation v (Matrix.single p q 1) • siteBlock M p q

/-- A bound for the norm of the operator of a matrix of two letters. -/
def pairBound (M : Matrix (Bool × Bool) (Bool × Bool) ℂ) : ℝ :=
  ∑ p : Bool, ∑ q : Bool, ‖siteBlock M p q‖ * ‖(Matrix.single p q 1 : Matrix Bool Bool ℂ)‖

/-- The norm of the operator of a matrix of two letters is bounded independently of the sites. -/
theorem norm_pairOperator_le (a : Fin k) (s : σ) (M : Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    ‖pairOperator a s M‖ ≤ pairBound M :=
  (norm_sum_le _ _).trans (sum_le_sum fun _ _ => (norm_sum_le _ _).trans (sum_le_sum fun _ _ =>
    (norm_mul_le _ _).trans (mul_le_mul
      ((NonUnitalStarAlgHom.norm_apply_le _ _).trans (NonUnitalStarAlgHom.norm_apply_le _ _))
      (NonUnitalStarAlgHom.norm_apply_le _ _) (norm_nonneg _) (norm_nonneg _))))

/-- The operator of the unit is the unit. -/
theorem pairOperator_one (a : Fin k) (s : σ) : pairOperator a s 1 = 1 := by
  have h : ∀ p q : Bool, siteBlock (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) p q =
      if p = q then 1 else 0 := fun p q => by
    ext i j
    by_cases hp : p = q <;> by_cases hi : i = j <;>
      simp [siteBlock, hp, hi, Matrix.one_apply, Prod.ext_iff]
  simp only [pairOperator, h, apply_ite (slotHom a), apply_ite (constHom σ), map_one, map_zero,
    ite_mul, zero_mul, one_mul, Finset.sum_ite_eq, mem_univ, if_true, Fintype.sum_bool]
  rw [← map_add, ← map_one (siteHom (LoopState k) s)]
  congr 1
  ext i j
  cases i <;> cases j <;> simp [Matrix.single]

variable (Λ : P → Matrix (Bool × Bool) (Bool × Bool) ℂ⟦X⟧) (v : σ → Bool → ℂ)

/-- The letters: matrices in the loop slots, or operators at a slot and a site. -/
abbrev Letter (k : ℕ) (σ P : Type*) : Type _ :=
  Matrix (LoopState k) (LoopState k) ℂ⟦X⟧ ⊕ (Fin k × σ × P)

/-- The site of a letter. -/
def Letter.site : Letter k σ P → Option σ
  | .inl _ => none
  | .inr x => some x.2.1

/-- The series of a letter. -/
def letterSeries : Letter k σ P →
    (Matrix (LoopState k × (σ → Bool)) (LoopState k × (σ → Bool)) ℂ)⟦X⟧
  | .inl Q => PowerSeries.map (constHom σ).toAlgHom.toRingHom (matrixSeries _ ℂ Q)
  | .inr (a, s, x) => PowerSeries.mk fun d => pairOperator a s ((Λ x).map (coeff d))

/-- The mean of a letter. -/
def letterMean : Letter k σ P → (Matrix (LoopState k) (LoopState k) ℂ)⟦X⟧
  | .inl Q => matrixSeries _ ℂ Q
  | .inr (a, s, x) => PowerSeries.mk fun d => slotHom a (pairMean (v s) ((Λ x).map (coeff d)))

/-- The series whose coefficients commute with the operators of a site, or all series. -/
def awayFrom : Option σ → Submonoid
    (Matrix (LoopState k × (σ → Bool)) (LoopState k × (σ → Bool)) ℂ)⟦X⟧
  | none => ⊤
  | some s =>
    { carrier := {F | ∀ d E, Commute (siteHom (LoopState k) s E) (coeff d F)}
      one_mem' := fun d E => by
        rw [coeff_one]
        split
        · exact Commute.one_right _
        · exact Commute.zero_right _
      mul_mem' := fun {F G} hF hG d E => by
        rw [coeff_mul]
        exact Commute.sum_right _ _ _ fun p _ => (hF p.1 E).mul_right (hG p.2 E) }

variable {v} (hv : ∀ s, star (v s) ⬝ᵥ v s = 1)

include hv in
/-- The compression does not increase norms. -/
theorem norm_compress_le
    (x : Matrix (LoopState k × (σ → Bool)) (LoopState k × (σ → Bool)) ℂ) :
    ‖compress v x‖ ≤ ‖x‖ := by
  set V := appendState v (LoopState k)
  have h1 : ‖V‖ ≤ 1 := by
    have e := l2_opNorm_conjTranspose_mul_self V
    rw [conjTranspose_appendState_mul_self v hv, norm_one] at e
    nlinarith [norm_nonneg V]
  calc ‖compress v x‖ ≤ ‖Vᴴ * x‖ * ‖V‖ := l2_opNorm_mul _ _
    _ ≤ ‖Vᴴ * x‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ ≤ ‖Vᴴ‖ * ‖x‖ := by rw [mul_one]; exact l2_opNorm_mul _ _
    _ ≤ ‖x‖ := mul_le_of_le_one_left (norm_nonneg _) (by rwa [l2_opNorm_conjTranspose])

/-- The compression is linear over the reals. -/
def compressLinear : Matrix (LoopState k × (σ → Bool)) (LoopState k × (σ → Bool)) ℂ →ₗ[ℝ]
    Matrix (LoopState k) (LoopState k) ℂ where
  toFun := compress v
  map_add' x y := by simp [compress, Matrix.mul_add, Matrix.add_mul]
  map_smul' r x := by simp [compress]

include hv in
/-- The compression takes a letter out as its mean. -/
theorem compress_pairOperator_mul (a : Fin k) (s : σ) (M : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    {y : Matrix (LoopState k × (σ → Bool)) (LoopState k × (σ → Bool)) ℂ}
    (hy : ∀ E, Commute (siteHom (LoopState k) s E) y) :
    compress v (pairOperator a s M * y) = slotHom a (pairMean (v s) M) * compress v y := by
  simp only [pairOperator, Finset.sum_mul, pairMean, map_sum, map_smul]
  change (compressLinear (v := v)) _ = _
  simp only [map_sum]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ =>
    compress_const_mul_site_mul v hv _ s _ hy

/-- The coefficients of a site letter. -/
theorem coeff_letterSeries_inr (a : Fin k) (s : σ) (x : P) (d : ℕ) :
    coeff d (letterSeries Λ (.inr (a, s, x))) = pairOperator a s ((Λ x).map (coeff d)) := by
  simp [letterSeries]

/-- The coefficients of a letter in the loop slots. -/
theorem coeff_letterSeries_inl (Q : Matrix (LoopState k) (LoopState k) ℂ⟦X⟧) (d : ℕ) :
    coeff d (letterSeries (σ := σ) Λ (.inl Q)) =
      constHom σ (coeff d (matrixSeries _ ℂ Q)) := by
  simp [letterSeries]

/-- A letter away from a site commutes with its operators. -/
theorem letterSeries_mem_awayFrom (x y : Letter k σ P)
    (h : x.site = none ∨ x.site ≠ y.site) : letterSeries Λ y ∈ awayFrom (k := k) x.site := by
  rcases x with Q | ⟨a, s, p⟩
  · exact Submonoid.mem_top _
  intro d E
  rcases y with Q | ⟨b, t, q⟩
  · rw [coeff_letterSeries_inl]
    exact (commute_constHom_siteHom _ s E).symm
  · rw [coeff_letterSeries_inr, pairOperator]
    refine Commute.sum_right _ _ _ fun _ _ => Commute.sum_right _ _ _ fun _ _ => ?_
    refine (commute_constHom_siteHom _ s E).symm.mul_right (commute_siteHom ?_ E _)
    simpa [Letter.site] using h

include hv in
/-- The compression takes each coefficient of a letter out as its mean. -/
theorem compress_coeff_letterSeries_mul (x : Letter k σ P)
    (R : (Matrix (LoopState k × (σ → Bool)) (LoopState k × (σ → Bool)) ℂ)⟦X⟧)
    (hR : R ∈ awayFrom (k := k) x.site) (d e : ℕ) :
    compress v (coeff d (letterSeries Λ x) * coeff e R) =
      compress v (coeff d (letterSeries Λ x)) * compress v (coeff e R) := by
  rw [← mul_one (coeff d (letterSeries Λ x))]
  rcases x with Q | ⟨a, s, p⟩
  · rw [coeff_letterSeries_inl, compress_constHom_mul, mul_one, compress_constHom_mul,
      compress_one v hv, mul_one]
  · rw [coeff_letterSeries_inr, mul_one, compress_pairOperator_mul hv a s _ (hR e),
      ← mul_one (pairOperator a s _),
      compress_pairOperator_mul hv a s _ fun _ => Commute.one_right _, compress_one v hv, mul_one]

/-- The state and letters of a product of letters. -/
def letterSystem : Centred (Letter k σ P) σ (Matrix (LoopState k) (LoopState k) ℂ)
    (Matrix (LoopState k × (σ → Bool)) (LoopState k × (σ → Bool)) ℂ) where
  state := compressLinear (v := v)
  incl := (constHom σ).toAlgHom.toRingHom
  letter := letterSeries Λ
  site := Letter.site
  norm_state := norm_compress_le hv
  norm_incl a := NonUnitalStarAlgHom.norm_apply_le (constHom σ) a
  norm_one := norm_one.le
  state_one := compress_one v hv
  state_incl_mul a x := compress_constHom_mul v a x
  away := awayFrom
  letter_mem_away := letterSeries_mem_awayFrom Λ
  state_letter_mul := compress_coeff_letterSeries_mul Λ hv

/-- The means of the letters. -/
theorem letterSystem_mean (x : Letter k σ P) :
    (letterSystem Λ hv).mean x = letterMean Λ v x := by
  refine PowerSeries.ext fun d => ?_
  rw [Centred.mean, Centred.coeff_stateSeries]
  show compress v (coeff d (letterSeries Λ x)) = _
  rw [← mul_one (coeff d (letterSeries Λ x))]
  rcases x with Q | ⟨a, s, p⟩
  · rw [coeff_letterSeries_inl, compress_constHom_mul, compress_one v hv, mul_one]
    rfl
  · rw [coeff_letterSeries_inr, compress_pairOperator_mul hv a s _ fun _ => Commute.one_right _,
      compress_one v hv, mul_one, letterMean, coeff_mk]

variable [Fintype P] (hΛ : ∀ x, (Λ x).map constantCoeff = 1)

/-- The majorant of `Λ - 1`, divided by `h`. -/
def letterBound : ℝ⟦X⟧ :=
  PowerSeries.mk fun d => ∑ x : P, pairBound ((Λ x).map (coeff (d + 1)))

/-- The majorants of the letters. -/
def letterWeight : Letter k σ P → ℝ⟦X⟧
  | .inl Q => PowerSeries.mk fun d => ‖coeff d (matrixSeries _ ℂ Q)‖
  | .inr _ => 1 + PowerSeries.X * letterBound Λ

include hΛ in
/-- A site letter is `1 + O(h)`, uniformly. -/
theorem majorized_letterSeries_sub_one (a : Fin k) (s : σ) (x : P) :
    Majorized (letterSeries Λ (.inr (a, s, x)) - 1) (PowerSeries.X * letterBound Λ) := by
  intro d
  rw [map_sub, coeff_letterSeries_inr]
  rcases d with _ | d
  · have h0 : (Λ x).map (coeff 0) = 1 := by rw [coeff_zero_eq_constantCoeff]; exact hΛ x
    rw [h0, pairOperator_one, coeff_zero_eq_constantCoeff]
    simp
  · rw [coeff_one, if_neg (Nat.succ_ne_zero d), sub_zero, coeff_succ_X_mul, letterBound, coeff_mk]
    refine (norm_pairOperator_le a s _).trans (single_le_sum (f := fun y =>
      pairBound ((Λ y).map (coeff (d + 1)))) (fun y _ => ?_) (mem_univ x))
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

include hΛ in
/-- Each letter is majorized by its weight. -/
theorem majorized_letterSeries (x : Letter k σ P) :
    Majorized (letterSeries Λ x) (letterWeight Λ x) := by
  rcases x with Q | ⟨a, s, p⟩
  · intro d
    rw [coeff_letterSeries_inl, letterWeight, coeff_mk]
    exact NonUnitalStarAlgHom.norm_apply_le (constHom σ) _
  · simpa [letterWeight] using
      (Majorized.one norm_one.le).add (majorized_letterSeries_sub_one Λ hΛ a s p)

omit [Fintype σ] [DecidableEq σ] in
/-- The weight of a list depends on the loop letters and on the number of site letters. -/
theorem weight_letterWeight : ∀ l : List (Letter k σ P),
    weight (letterWeight Λ) l =
      weight (fun Q => PowerSeries.mk fun d => ‖coeff d (matrixSeries _ ℂ Q)‖)
        (l.filterMap Sum.getLeft?) *
      (1 + PowerSeries.X * letterBound Λ) ^ (l.countP fun y => (Letter.site y).isSome)
  | [] => by simp [weight]
  | x :: l => by
    have h := weight_letterWeight l
    simp only [weight] at h
    rcases x with Q | y
    · simp [weight, h, letterWeight, Letter.site, mul_assoc]
    · simp [weight, h, letterWeight, Letter.site, pow_succ, List.filterMap_cons]
      ring


/-- The compression of a product of letters has the leading part of the product of the means, if
the loop letters are fixed, the number of site letters is linear and each site is visited
boundedly often. -/
theorem hasTop_compress {k : ℕ} {P : Type*} [Fintype P] {σ : ℕ → Type*} [∀ m, Fintype (σ m)]
    [∀ m, DecidableEq (σ m)] (Λ : P → Matrix (Bool × Bool) (Bool × Bool) ℂ⟦X⟧)
    (hΛ : ∀ x, (Λ x).map constantCoeff = 1) (v : ∀ m, σ m → Bool → ℂ)
    (hv : ∀ m s, star (v m s) ⬝ᵥ v m s = 1) (l : ∀ m, List (Letter k (σ m) P))
    (loops : List (Matrix (LoopState k) (LoopState k) ℂ⟦X⟧))
    (hloops : ∀ m, (l m).filterMap Sum.getLeft? = loops) (c : ℕ)
    (hc : ∀ m s, ((l m).countP fun y => decide (Letter.site y = some s)) ≤ c)
    (hlen : ∀ m, ((l m).countP fun y => (Letter.site y).isSome) ≤ c * (m + 1))
    {G : (Matrix (LoopState k) (LoopState k) ℂ)⟦X⟧}
    (hG : HasTop (fun m => ((l m).map (letterMean Λ (v m))).prod) G) :
    HasTop (fun m => (letterSystem Λ (hv m)).stateSeries ((l m).map (letterSeries Λ)).prod) G := by
  refine Centred.hasTop_stateSeries (fun m => letterSystem Λ (hv m)) l
    (fun m => letterWeight Λ) (letterBound Λ)
    (weight (fun Q => PowerSeries.mk fun d => ‖coeff d (matrixSeries _ ℂ Q)‖) loops) c
    (fun m => majorized_letterSeries Λ hΛ) (fun m x hx => ?_) hc hlen
    (fun m => by rw [weight_letterWeight, hloops]; rfl) ?_
  · rcases x with Q | ⟨a, s, p⟩
    · exact absurd rfl hx
    · exact ⟨majorized_letterSeries_sub_one Λ hΛ a s p, rfl⟩
  · exact hG.congr' (Eventually.of_forall fun m => by
      rw [funext (letterSystem_mean Λ (hv m))])

end Canon.LoopOperator
