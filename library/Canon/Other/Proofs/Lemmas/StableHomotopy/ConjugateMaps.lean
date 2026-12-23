import Canon.Other.Proofs.Lemmas.StableHomotopy.AuxiliaryCoordinates
import Canon.Other.Proofs.Lemmas.StableHomotopy.MapEquiv

/-!
# Conjugate maps of data induce one map in stable homotopy

A map of data and its conjugate by an element whose matrix is joined to the identity differ by a
right translation of Milnor's space and a rotation of the coordinates, both homotopic to the
identity.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open OnePoint Topology Matrix CategoryTheory
open scoped unitInterval

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {q : ℕ}

/-- A matrix acting on the coordinates of a vector that are not auxiliary. -/
def coordVector (A : Matrix ι ι ℝ) (w : Ambient ι q) : Ambient ι q :=
  Sum.elim (A *ᵥ (w ∘ Sum.inl)) (w ∘ Sum.inr)

theorem coordVector_dotProduct {A : Matrix ι ι ℝ} (h : Aᵀ * A = 1) (v w : Ambient ι q) :
    coordVector A v ⬝ᵥ coordVector A w = v ⬝ᵥ w := by
  have e : (A *ᵥ (v ∘ Sum.inl)) ⬝ᵥ (A *ᵥ (w ∘ Sum.inl)) = (v ∘ Sum.inl) ⬝ᵥ (w ∘ Sum.inl) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h, one_mulVec]
  simp only [dotProduct, Function.comp_apply] at e
  simp [coordVector, dotProduct, Fintype.sum_sum_type, e]

@[simp]
theorem coordVector_one (w : Ambient ι q) : coordVector 1 w = w := by
  ext (k | k) <;> simp [coordVector]

omit [DecidableEq ι] in
theorem coordVector_sum {κ : Type} [Fintype κ] (A : Matrix ι ι ℝ) (c : κ → ℝ)
    (v : κ → Ambient ι q) : coordVector A (∑ j, c j • v j) = ∑ j, c j • coordVector A (v j) := by
  ext (k | k)
  · simp only [coordVector, Sum.elim_inl, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Function.comp_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  · simp [coordVector]

omit [DecidableEq ι] in
theorem coordVector_splitFirst_symm (A : Matrix ι ι ℝ) (τ : ℝ) (v : Ambient ι q) :
    coordVector A ((splitFirst q).symm (τ, v)) = (splitFirst q).symm (τ, coordVector A v) := by
  ext (k | k)
  · simp [coordVector, splitFirst, Function.comp_def]
  · cases k using Fin.cases <;> simp [coordVector, splitFirst]

omit [DecidableEq ι] in
theorem continuous_coordVector :
    Continuous fun a : Matrix ι ι ℝ × Ambient ι q => coordVector a.1 a.2 := by
  refine continuous_pi fun k => ?_
  rcases k with i | j
  · simp only [coordVector, Sum.elim_inl, Matrix.mulVec, dotProduct, Function.comp_apply]
    exact continuous_finsetSum _ fun l _ => ((continuous_apply_apply i l).comp continuous_fst).mul
      ((continuous_apply (Sum.inl l)).comp continuous_snd)
  · simp only [coordVector, Sum.elim_inr, Function.comp_apply]
    exact (continuous_apply (Sum.inr j)).comp continuous_snd

/-- A frame moved by an orthogonal matrix of the coordinates. -/
def coordFrame (A : Matrix ι ι ℝ) (h : Aᵀ * A = 1) (f : Frame ι q) : Frame ι q :=
  ⟨fun i => coordVector A (f.1 i), fun i j => (coordVector_dotProduct h _ _).trans (f.2 i j)⟩

theorem coordFrame_smul (A : Matrix ι ι ℝ) (h : Aᵀ * A = 1)
    (B : Matrix.orthogonalGroup ι ℝ) (f : Frame ι q) :
    coordFrame A h (B • f) = B • coordFrame A h f :=
  Subtype.ext (funext fun i => by
    change coordVector A ((B • f).1 i) = _
    rw [Frame.smul_coe, coordVector_sum]
    rfl)

/-- A matrix that carries the coordinates of one inclusion to those of another carries the vectors
of the one to those of the other. -/
theorem coordVector_pushVector {A : Matrix ι' ι' ℝ} {e e' : ι ↪ ι'}
    (h : ∀ i k, A k (e i) = if k = e' i then 1 else 0) (w : Ambient ι q) :
    coordVector A (pushVector e w) = pushVector e' w := by
  ext (k | k)
  · change ∑ c, A k c * Function.extend e (w ∘ Sum.inl) 0 c = Function.extend e' (w ∘ Sum.inl) 0 k
    rw [(Fintype.sum_of_injective e e.injective (fun i => A k (e i) * w (Sum.inl i)) _
      (fun c hc => by rw [Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hc ⟨i, hi⟩]; simp)
      fun i => by rw [e.injective.extend_apply]; rfl).symm]
    simp only [h, ite_mul, one_mul, zero_mul]
    by_cases hk : ∃ i, e' i = k
    · obtain ⟨i, rfl⟩ := hk
      simp [e'.injective.extend_apply, e'.injective.eq_iff]
    · rw [Function.extend_apply' _ _ _ hk]
      exact Finset.sum_eq_zero fun i _ => if_neg fun e => hk ⟨i, e.symm⟩
  · rfl

omit [Fintype ι] [DecidableEq ι] in
/-- An orthogonal matrix that carries the coordinates of one inclusion to those of another has the
corresponding rows. -/
theorem apply_row_of_column {A : Matrix ι' ι' ℝ} (hA : Aᵀ * A = 1) {e e' : ι ↪ ι'}
    (h : ∀ i k, A k (e i) = if k = e' i then 1 else 0) (i : ι) (c : ι') :
    A (e' i) c = if e i = c then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.transpose_apply, h, Matrix.one_apply] using
    congrFun (congrFun hA (e i)) c

omit [Fintype ι] [DecidableEq ι] in
/-- Conjugation by such a matrix carries the block of the one inclusion to that of the other. -/
theorem conj_apply_of_column {A : Matrix ι' ι' ℝ} (hA : Aᵀ * A = 1) {e e' : ι ↪ ι'}
    (h : ∀ i k, A k (e i) = if k = e' i then 1 else 0) (B : Matrix ι' ι' ℝ) (i j : ι) :
    (A * B * Aᵀ) (e' i) (e' j) = B (e i) (e j) := by
  simp [Matrix.mul_apply, apply_row_of_column hA h]

namespace ThomDatum

variable (D : ThomDatum ι)

/-- A point moved by a map of Milnor's space and a matrix of the coordinates. -/
def movePoint (T : C(UniversalSpace D.K, UniversalSpace D.K)) (A : Matrix ι ι ℝ)
    (h : Aᵀ * A = 1) (a : D.Point q) : D.Point q :=
  ⟨(T a.1.1, coordFrame A h a.1.2.1, OnePoint.map (coordVector A) a.1.2.2), fun w hw i => by
    induction hv : a.1.2.2 using OnePoint.rec with
    | infty => simp [hv] at hw
    | coe v =>
      simp only [hv, OnePoint.map_some, OnePoint.coe_eq_coe] at hw
      subst hw
      exact (coordVector_dotProduct h _ _).trans (a.2 v hv i)⟩

variable {T : C(UniversalSpace D.K, UniversalSpace D.K)}
  (hT : ∀ g ∈ D.N, ∀ x, T (g • x) = g • T x)

include hT in
theorem movePoint_rel (A : Matrix ι ι ℝ) (h : Aᵀ * A = 1) (a b : D.Point q)
    (hab : (D.thomSetoid q).r a b) :
    (D.thomSetoid q).r (D.movePoint T A h a) (D.movePoint T A h b) := by
  rcases hab with ⟨ha, hb⟩ | ⟨g, hg, rfl⟩
  · exact Or.inl ⟨by simp [movePoint, ha], by simp [movePoint, hb]⟩
  · exact Or.inr ⟨g, hg, Subtype.ext (Prod.ext (hT g hg _).symm
      (Prod.ext (coordFrame_smul A h _ _).symm rfl))⟩

/-- A continuous family of orthogonal matrices moves the classes continuously. -/
theorem continuous_moveClass {X : Type} [TopologicalSpace X] [LocallyCompactSpace X]
    {P : X → Matrix ι ι ℝ} (hP : Continuous P) (h : ∀ x, (P x)ᵀ * P x = 1) :
    Continuous fun a : X × D.ThomSpace q =>
      Quotient.map (D.movePoint T (P a.1) (h a.1)) (D.movePoint_rel hT (P a.1) (h a.1)) a.2 := by
  refine isQuotientMap_quotient_mk'.continuous_lift_prod_right
    (g := fun a : X × D.ThomSpace q =>
      Quotient.map (D.movePoint T (P a.1) (h a.1)) (D.movePoint_rel hT (P a.1) (h a.1)) a.2) ?_
  refine continuous_quotient_mk'.comp
    (f := fun a : X × D.Point q => D.movePoint T (P a.1) (h a.1) a.2) ?_
  have hv : Continuous fun a : X × Ambient ι q => coordVector (P a.1) a.2 :=
    continuous_coordVector.comp
      (f := fun a : X × Ambient ι q => (P a.1, a.2)) ((hP.comp continuous_fst).prodMk continuous_snd)
  refine Continuous.subtype_mk ((T.continuous.comp ((continuous_fst.comp continuous_subtype_val).comp
    continuous_snd)).prodMk (Continuous.prodMk (Continuous.subtype_mk (continuous_pi fun i => ?_) _)
      ?_)) _
  · exact hv.comp (f := fun a : X × D.Point q => (a.1, a.2.1.2.1.1 i))
      (continuous_fst.prodMk (continuous_pi fun k => (Frame.continuous_coord i k).comp
        ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).comp continuous_snd)))
  · exact (continuous_onePointMap_of_dotProduct (F := fun x w => coordVector (P x) w) hv
      fun x w => coordVector_dotProduct (h x) w w).comp
        (f := fun a : X × D.Point q => (a.1, a.2.1.2.2))
      (continuous_fst.prodMk
        ((continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).comp continuous_snd))

/-- The map of spectra moving the point of Milnor's space and the coordinates. -/
def moveHom (A : Matrix ι ι ℝ) (h : Aᵀ * A = 1) : D.madsenTillmann ⟶ D.madsenTillmann where
  app _ := ⟨Quotient.map (D.movePoint T A h) (D.movePoint_rel hT A h),
    (D.continuous_moveClass hT (X := Unit) continuous_const fun _ => h).comp
      ((continuous_const (y := ())).prodMk continuous_id)⟩
  map_base _ := Quotient.sound (Or.inl ⟨rfl, rfl⟩)
  comm q t x := by
    induction x using Quotient.inductionOn with
    | _ a =>
      exact congrArg (Quotient.mk _) (Subtype.ext (Prod.ext rfl (Prod.ext
        (Subtype.ext (funext fun i => coordVector_splitFirst_symm A 0 (a.1.2.1.1 i)))
        (map_suspendVector (coordVector_splitFirst_symm A) t a.1.2.2))))

/-- Moving by a matrix that is joined to the identity does not change stable homotopy. -/
theorem stableHomotopyMap_moveHom {P : I → Matrix ι ι ℝ} (hP : Continuous P)
    (h : ∀ r, (P r)ᵀ * P r = 1) (h0 : P 0 = 1) (k : ℤ) :
    Spectrum.stableHomotopyMap (D.moveHom hT (P 1) (h 1)) k = id := by
  refine Eq.trans (Spectrum.stableHomotopyMap_eq_of_homotopy
    (ψ := D.moveHom hT (P 0) (h 0)) (fun q => ⟨⟨fun a =>
      Quotient.map (D.movePoint T (P (σ a.1)) (h _)) (D.movePoint_rel hT _ (h _)) a.2,
      (D.continuous_moveClass hT (hP.comp unitInterval.continuous_symm) fun r => h (σ r))⟩,
      fun x => ?_, fun x => ?_, fun _ => Quotient.sound (Or.inl ⟨rfl, rfl⟩)⟩) k) ?_
  · induction x using Quotient.inductionOn with
    | _ a =>
      exact congrArg (Quotient.mk _) (by simp only [unitInterval.symm_zero])
  · induction x using Quotient.inductionOn with
    | _ a =>
      exact congrArg (Quotient.mk _) (by simp only [unitInterval.symm_one])
  have hid : ∀ q (a : D.Point q), (D.moveHom hT (P 0) (h 0)).app q (Quotient.mk _ a) =
      (Quotient.mk _ ⟨(T a.1.1, a.1.2.1, a.1.2.2), a.2⟩ : D.ThomSpace q) := fun q a => by
    refine congrArg (Quotient.mk (D.thomSetoid q))
      (Subtype.ext (Prod.ext rfl (Prod.ext (Subtype.ext (funext fun i => ?_)) ?_)))
    · change coordVector (P 0) (a.1.2.1.1 i) = _
      rw [h0, coordVector_one]
    · change OnePoint.map (coordVector (P 0)) a.1.2.2 = a.1.2.2
      rw [h0]
      induction a.1.2.2 using OnePoint.rec with
      | infty => rfl
      | coe v => exact congrArg _ (coordVector_one v)
  exact (Spectrum.stableHomotopyMap_eq_of_homotopy (φ := 𝟙 D.madsenTillmann)
    (D.exists_homotopy_of_universal _ T hT hid) k).symm.trans
    (Spectrum.stableHomotopyMap_id (E := D.madsenTillmann) k)

namespace Map

variable {D} {D' : ThomDatum ι'}

/-- Two maps of data conjugate by an element of the subgroup over a matrix joined to the identity,
which carries the coordinates of the one to those of the other, agree in stable homotopy. -/
theorem stableHomotopyMap_eq_of_conj (F G : D.Map D') (x : D'.K) (hx : x ∈ D'.N)
    (hG : ∀ g, G.hom g = x * F.hom g * x⁻¹)
    (hcol : ∀ i k, (D'.ρ x).1 k (F.coord i) = if k = G.coord i then 1 else 0)
    {P : I → Matrix ι' ι' ℝ} (hP : Continuous P) (hPo : ∀ r, (P r)ᵀ * P r = 1) (h0 : P 0 = 1)
    (h1 : P 1 = (D'.ρ x).1) (k : ℤ) :
    Spectrum.stableHomotopyMap G.spectrumMap k = Spectrum.stableHomotopyMap F.spectrumMap k := by
  let T : C(UniversalSpace D'.K, UniversalSpace D'.K) :=
    ⟨UniversalSpace.map (· * x⁻¹), UniversalSpace.continuous_map (continuous_id.mul continuous_const)⟩
  have hT : ∀ g ∈ D'.N, ∀ z, T (g • z) = g • T z := fun g _ z => Subtype.ext (funext fun l => by
    change Cone.map (· * x⁻¹) (Cone.map (g * ·) (z.1 l)) =
      Cone.map (g * ·) (Cone.map (· * x⁻¹) (z.1 l))
    induction z.1 l using Quotient.inductionOn with
    | _ b => exact congrArg (Quotient.mk _) (Prod.ext rfl (mul_assoc g b.2 x⁻¹)))
  have e : G.spectrumMap = F.spectrumMap ≫ D'.moveHom hT (P 1) (hPo 1) := by
    refine Spectrum.Hom.ext (funext fun q => ContinuousMap.ext fun c => ?_)
    induction c using Quotient.inductionOn with
    | _ p =>
      refine (Quotient.sound (Or.inr ⟨x, hx, Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))⟩)).symm
      · refine Subtype.ext (funext fun l => ?_)
        change Cone.map (x * ·) (Cone.map (· * x⁻¹) (Cone.map F.hom (p.1.1.1 l))) =
          Cone.map G.hom (p.1.1.1 l)
        induction p.1.1.1 l using Quotient.inductionOn with
        | _ b =>
          exact congrArg (Quotient.mk _) (Prod.ext rfl ((mul_assoc _ _ _).symm.trans (hG b.2).symm))
      · refine Subtype.ext (funext fun a => ?_)
        change ∑ c, (D'.ρ x).1 a c • coordVector (P 1) ((Frame.complete F.coord p.1.2.1).1 c) =
          (Frame.complete G.coord p.1.2.1).1 a
        rw [h1]
        set R := (D'.ρ x).1 with hR
        have hRR : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' ι' ℝ).1 (D'.ρ x).2
        by_cases ha : ∃ i, G.coord i = a
        · obtain ⟨i, rfl⟩ := ha
          simp only [apply_row_of_column hRR hcol i, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
            if_true, Frame.complete, F.coord.injective.extend_apply,
            G.coord.injective.extend_apply]
          exact coordVector_pushVector hcol _
        · have hRR' : R * Rᵀ = 1 := (Matrix.mem_orthogonalGroup_iff ι' ℝ).1 (D'.ρ x).2
          have hcolumn : ∀ c, R a c • coordVector R ((Frame.complete F.coord p.1.2.1).1 c) =
              R a c • (Sum.elim (fun b => R b c) 0 : Ambient ι' q) := fun c => by
            by_cases hc : ∃ i, F.coord i = c
            · obtain ⟨i, rfl⟩ := hc
              rw [hcol, if_neg fun e => ha ⟨i, e.symm⟩, zero_smul, zero_smul]
            · congr 1
              ext (b | b)
              · simp [coordVector, Frame.complete, Function.extend_apply' _ _ _ hc,
                  Matrix.mulVec, dotProduct]
              · simp [coordVector, Frame.complete, Function.extend_apply' _ _ _ hc]
          rw [Finset.sum_congr rfl fun c _ => hcolumn c]
          simp only [Frame.complete, Function.extend_apply' _ _ _ ha]
          ext (b | b)
          · have := congrFun (congrFun hRR' a) b
            simpa [Matrix.mul_apply, Matrix.one_apply] using this
          · simp
      · change OnePoint.map (coordVector (P 1)) (OnePoint.map (pushVector F.coord) p.1.2.2) =
          OnePoint.map (pushVector G.coord) p.1.2.2
        rw [h1]
        induction p.1.2.2 using OnePoint.rec with
        | infty => rfl
        | coe v => exact congrArg _ (coordVector_pushVector hcol v)
  rw [e, Spectrum.stableHomotopyMap_comp, D'.stableHomotopyMap_moveHom hT hP hPo h0]
  rfl

end Map

end ThomDatum

end StableHomotopy

end Canon

end
