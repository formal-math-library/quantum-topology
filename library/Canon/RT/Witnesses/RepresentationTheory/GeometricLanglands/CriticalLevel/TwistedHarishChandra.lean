import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.TwistedHarishChandra
import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
import Mathlib.Condensed.Light.Monoidal

noncomputable section

open CategoryTheory MonoidalCategory Matrix CochainComplex.HomComplex

attribute [local instance 100] LieRing.ofAssociativeRing

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.CriticalLevel.TwistedHarishChandra

/-- `2 × 2` complex matrices. -/
abbrev Mat : Type := Matrix (Fin 2) (Fin 2) ℂ

/-- The identity matrix, central in `𝔤𝔩₂(ℂ)`. -/
def one : LieAlgebra.center ℂ Mat :=
  ⟨1, (LieModule.mem_maxTrivSubmodule _ _ _ _).2 fun y ↦ by
    rw [Ring.lie_def, mul_one, one_mul, sub_self]⟩

/-- `O(2) ⊂ GL₂(ℂ)`. -/
def toMatrix : Matrix.orthogonalGroup (Fin 2) ℝ →* Mat :=
  (Complex.ofRealHom.mapMatrix : Matrix (Fin 2) (Fin 2) ℝ →+* _).toMonoidHom.comp
    (Submonoid.subtype _)

theorem toMatrix_inv_mul (κ : Matrix.orthogonalGroup (Fin 2) ℝ) :
    toMatrix κ⁻¹ * toMatrix κ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]

theorem toMatrix_mul_inv (κ : Matrix.orthogonalGroup (Fin 2) ℝ) :
    toMatrix κ * toMatrix κ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]

theorem toMatrix_inv (κ : Matrix.orthogonalGroup (Fin 2) ℝ) :
    toMatrix κ⁻¹ = (toMatrix κ)ᵀ := by
  simp only [toMatrix, ← Unitary.star_eq_inv, MonoidHom.coe_comp, Function.comp_apply,
    Submonoid.coe_subtype, Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, RingHom.toMonoidHom_eq_coe]
  rfl

/-- `J`, the generator of `𝔰𝔬₂`. -/
def J : Mat := !![0, -1; 1, 0]

theorem mul_J_mul_transpose (M : Mat) : M * J * Mᵀ = M.det • J := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

theorem conj_J (κ : Matrix.orthogonalGroup (Fin 2) ℝ) :
    toMatrix κ * (J * toMatrix κ⁻¹) = (toMatrix κ).det • J := by
  rw [toMatrix_inv, ← Matrix.mul_assoc, mul_J_mul_transpose]

theorem eq_smul_J {x : Mat} (hx : x ∈ LieAlgebra.Orthogonal.so (Fin 2) ℂ) : x = x 1 0 • J := by
  have e : ∀ i j, x j i = -x i j := fun i j => by
    simpa only [transpose_apply, Matrix.neg_apply] using
      congrFun (congrFun ((LieAlgebra.Orthogonal.mem_so _ _ x).1 hx) i) j
  have h00 : x 0 0 = 0 := by linear_combination e 0 0 / 2
  have h11 : x 1 1 = 0 := by linear_combination e 1 1 / 2
  ext i j; fin_cases i <;> fin_cases j <;> simp [J, h00, h11, e 1 0]

/-- The support `{-1, 0}` of the two-term complex, as subspaces of `Mat`. -/
def supp (n : ℤ) : Submodule ℂ Mat := if n = -1 ∨ n = 0 then ⊤ else ⊥

theorem mem_supp_of {n : ℤ} (h : n = -1 ∨ n = 0) (A : Mat) : A ∈ supp n := by
  simp [supp, h]

theorem eq_zero_of_mem_supp {n : ℤ} (h : ¬ (n = -1 ∨ n = 0)) {A : Mat} (hA : A ∈ supp n) :
    A = 0 := by
  simpa [supp, h] using hA

theorem mapsTo_supp (F : Mat →ₗ[ℂ] Mat) {p q : ℤ}
    (h : (p = -1 ∨ p = 0) → (q = -1 ∨ q = 0) ∨ F = 0) : ∀ A ∈ supp p, F A ∈ supp q := by
  intro A hA
  by_cases hp : p = -1 ∨ p = 0
  · rcases h hp with hq | hF
    · exact mem_supp_of hq _
    · rw [hF]; exact zero_mem _
  · rw [eq_zero_of_mem_supp hp hA, map_zero]; exact zero_mem _

/-- The term of degree `n`. -/
abbrev Xc (n : ℤ) : ModuleCat.{0} ℂ := ModuleCat.of ℂ (supp n)

/-- The restriction of a linear endomorphism of `Mat` to `Xc p ⟶ Xc q`. -/
def res (F : Mat →ₗ[ℂ] Mat) (p q : ℤ) (h : ∀ A ∈ supp p, F A ∈ supp q) : Xc p ⟶ Xc q :=
  ModuleCat.ofHom (F.restrict h)

@[simp] theorem res_apply (F : Mat →ₗ[ℂ] Mat) (p q : ℤ) (h : ∀ A ∈ supp p, F A ∈ supp q)
    (x : supp p) : ((res F p q h).hom x : Mat) = F x := rfl

theorem hom_ext' {p q : ℤ} {f g : Xc p ⟶ Xc q} (h : ∀ x : supp p, (f.hom x : Mat) = g.hom x) :
    f = g :=
  ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (h x))

/-- The differential: right multiplication by `Jᵀ`. -/
def dMap : Mat →ₗ[ℂ] Mat := LinearMap.mulRight ℂ Jᵀ

/-- The differential `Xc p ⟶ Xc q`, nonzero only from `-1` to `0`. -/
def D (p q : ℤ) : Mat →ₗ[ℂ] Mat := if p = -1 ∧ q = 0 then dMap else 0

theorem mapsTo_D (p q : ℤ) : ∀ A ∈ supp p, D p q A ∈ supp q :=
  mapsTo_supp _ fun _ => by
    unfold D; split_ifs with h
    · exact Or.inl (Or.inr h.2)
    · exact Or.inr rfl

/-- The two-term complex `Mat --(· Jᵀ)--> Mat` in degrees `-1, 0`. -/
def cx : CochainComplex (ModuleCat.{0} ℂ) ℤ where
  X := Xc
  d p q := res (D p q) p q (mapsTo_D p q)
  shape p q h := by
    have : D p q = 0 := if_neg fun h' => h (by simp [h'.1, h'.2])
    apply hom_ext'; intro x
    rw [res_apply, this]; rfl
  d_comp_d' p q r _ _ := by
    apply hom_ext'; intro x
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, res_apply, res_apply]
    simp only [D]
    split_ifs with h1 h2 <;> first | omega | simp

theorem hom_ext_cx {p q : ℤ} {f g : cx.X p ⟶ cx.X q}
    (h : ∀ x : cx.X p, Subtype.val (f.hom x) = Subtype.val (g.hom x)) : f = g :=
  hom_ext' h

@[simp] theorem val_add {p q : ℤ} (f g : cx.X p ⟶ cx.X q) (x : cx.X p) :
    Subtype.val ((f + g).hom x) = Subtype.val (f.hom x) + Subtype.val (g.hom x) := rfl

@[simp] theorem val_sub {p q : ℤ} (f g : cx.X p ⟶ cx.X q) (x : cx.X p) :
    Subtype.val ((f - g).hom x) = Subtype.val (f.hom x) - Subtype.val (g.hom x) := rfl

@[simp] theorem val_smul {p q : ℤ} (c : ℂ) (f : cx.X p ⟶ cx.X q) (x : cx.X p) :
    Subtype.val ((c • f).hom x) = c • Subtype.val (f.hom x) := rfl

@[simp] theorem val_zero {p q : ℤ} (x : cx.X p) :
    Subtype.val ((0 : cx.X p ⟶ cx.X q).hom x) = 0 := rfl

@[simp] theorem val_comp {p q r : ℤ} (f : cx.X p ⟶ cx.X q) (g : cx.X q ⟶ cx.X r) (x : cx.X p) :
    Subtype.val ((f ≫ g).hom x) = Subtype.val (g.hom (f.hom x)) := rfl

@[simp] theorem val_units_smul {p q : ℤ} (f : cx.X p ⟶ cx.X q) (x : cx.X p) (u : ℤˣ) :
    Subtype.val ((u • f).hom x) = (u : ℤ) • Subtype.val (f.hom x) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rfl

theorem val_eq_zero {p : ℤ} (hp : ¬ (p = -1 ∨ p = 0)) (x : cx.X p) : Subtype.val x = 0 :=
  eq_zero_of_mem_supp hp (show supp p from x).2

theorem cx_d (p q : ℤ) : cx.d p q = res (D p q) p q (mapsTo_D p q) := rfl

/-- An endomorphism of `cx` from a family of endomorphisms of `Mat` commuting with `d`. -/
def endo (F : ℤ → Mat →ₗ[ℂ] Mat) (hF : ∀ A, F 0 (dMap A) = dMap (F (-1) A)) : End cx :=
  HomologicalComplex.Hom.mk (fun p => res (F p) p p (mapsTo_supp _ fun h => Or.inl h))
  fun p q _ => by
    apply hom_ext'; intro x
    change D p q (F p x) = F q (D p q x)
    simp only [D]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; exact (hF x).symm
    · simp

theorem endo_f (F : ℤ → Mat →ₗ[ℂ] Mat) (hF) (p : ℤ) :
    (endo F hF).f p = res (F p) p p (mapsTo_supp _ fun h => Or.inl h) := rfl

theorem endo_ext {F G : ℤ → Mat →ₗ[ℂ] Mat} {hF hG} (h : ∀ p, ∀ A ∈ supp p, F p A = G p A) :
    endo F hF = endo G hG := by
  refine HomologicalComplex.hom_ext _ _ fun p => ?_
  apply hom_ext'; intro x
  exact h p x x.2

theorem endo_mul (F G : ℤ → Mat →ₗ[ℂ] Mat) (hF hG) :
    endo F hF * endo G hG =
      endo (fun p => F p ∘ₗ G p) (fun A => by simp only [LinearMap.comp_apply, hF, hG]) := by
  refine HomologicalComplex.hom_ext _ _ fun p => ?_
  rw [End.mul_def, HomologicalComplex.comp_f]
  apply hom_ext'; intro x; rfl

theorem endo_sub (F G : ℤ → Mat →ₗ[ℂ] Mat) (hF hG) :
    endo F hF - endo G hG =
      endo (fun p => F p - G p) (fun A => by simp only [LinearMap.sub_apply, hF, hG, map_sub]) := by
  refine HomologicalComplex.hom_ext _ _ fun p => ?_
  apply hom_ext'; intro x; rfl

theorem endo_add (F G : ℤ → Mat →ₗ[ℂ] Mat) (hF hG) :
    endo F hF + endo G hG =
      endo (fun p => F p + G p) (fun A => by simp only [LinearMap.add_apply, hF, hG, map_add]) := by
  refine HomologicalComplex.hom_ext _ _ fun p => ?_
  apply hom_ext'; intro x; rfl

theorem endo_smul (c : ℂ) (F : ℤ → Mat →ₗ[ℂ] Mat) (hF) :
    c • endo F hF =
      endo (fun p => c • F p) (fun A => by simp only [LinearMap.smul_apply, hF, map_smul]) := by
  refine HomologicalComplex.hom_ext _ _ fun p => ?_
  apply hom_ext'; intro x; rfl

theorem endo_id : endo (fun _ => LinearMap.id) (fun _ => rfl) = 1 := by
  refine HomologicalComplex.hom_ext _ _ fun p => ?_
  rw [End.one_def, HomologicalComplex.id_f]
  apply hom_ext'; intro x; rfl

@[simp] theorem toMatrix_transpose_mul_cancel (κ : Matrix.orthogonalGroup (Fin 2) ℝ) (B : Mat) :
    (toMatrix κ)ᵀ * (toMatrix κ * B) = B := by
  rw [← toMatrix_inv, ← Matrix.mul_assoc, toMatrix_inv_mul, Matrix.one_mul]

theorem mulLeft_comm (x A : Mat) :
    LinearMap.mulLeft ℂ x (dMap A) = dMap (LinearMap.mulLeft ℂ x A) := by
  simp only [dMap, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Matrix.mul_assoc]

theorem mulRight_comm (ξ : LieAlgebra.Orthogonal.so (Fin 2) ℂ) (A : Mat) :
    LinearMap.mulRight ℂ (ξ : Mat)ᵀ (dMap A) = dMap (LinearMap.mulRight ℂ (ξ : Mat)ᵀ A) := by
  have h := eq_smul_J (show (ξ : Mat) ∈ LieAlgebra.Orthogonal.so (Fin 2) ℂ from ξ.2)
  simp only [dMap, LinearMap.mulRight_apply, Matrix.mul_assoc]
  rw [h]; simp [Matrix.transpose_smul]

/-- `𝔤𝔩₂` acting by left multiplication in both degrees. -/
def act : Mat →ₗ⁅ℂ⁆ (End cx) where
  toFun x := endo (fun _ => LinearMap.mulLeft ℂ x) (mulLeft_comm x)
  map_add' x y := by
    refine Eq.trans ?_ (endo_add _ _ _ _).symm
    exact endo_ext fun p A _ => by simp [Matrix.add_mul]
  map_smul' c x := by
    refine Eq.trans ?_ (endo_smul _ _ _).symm
    exact endo_ext fun p A _ => by simp
  map_lie' {x y} := by
    rw [Ring.lie_def, Ring.lie_def]
    refine Eq.trans ?_ ((congrArg₂ _ (endo_mul _ _ _ _) (endo_mul _ _ _ _)).trans
      (endo_sub _ _ _ _)).symm
    exact endo_ext fun p A _ => by simp [Matrix.sub_mul, Matrix.mul_assoc]

/-- `𝔰𝔬₂ = kΩ⁰` acting by right multiplication by `ξᵀ` in both degrees. -/
def kAct : LieAlgebra.Orthogonal.so (Fin 2) ℂ →ₗ⁅ℂ⁆ (End cx) where
  toFun ξ := endo (fun _ => LinearMap.mulRight ℂ (ξ : Mat)ᵀ) (mulRight_comm ξ)
  map_add' x y := by
    refine Eq.trans ?_ (endo_add _ _ _ _).symm
    exact endo_ext fun p A _ => by simp [Matrix.mul_add]
  map_smul' c x := by
    refine Eq.trans ?_ (endo_smul _ _ _).symm
    exact endo_ext fun p A _ => by simp
  map_lie' {x y} := by
    rw [Ring.lie_def]
    refine Eq.trans ?_ ((congrArg₂ _ (endo_mul _ _ _ _) (endo_mul _ _ _ _)).trans
      (endo_sub _ _ _ _)).symm
    exact endo_ext fun p A _ => by
      simp [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_sub, Matrix.mul_assoc]

theorem act_apply (x : Mat) : act x = endo (fun _ => LinearMap.mulLeft ℂ x) (mulLeft_comm x) :=
  rfl

theorem kAct_apply (ξ : LieAlgebra.Orthogonal.so (Fin 2) ℂ) :
    kAct ξ = endo (fun _ => LinearMap.mulRight ℂ (ξ : Mat)ᵀ) (mulRight_comm ξ) := rfl

@[simp] theorem endo_f_apply (F : ℤ → Mat →ₗ[ℂ] Mat) (hF) (p : ℤ) (x : cx.X p) :
    Subtype.val (((endo F hF).f p).hom x) = F p (Subtype.val x) := rfl

@[simp] theorem cx_d_apply (p q : ℤ) (x : cx.X p) :
    Subtype.val ((cx.d p q).hom x) = D p q (Subtype.val x) := rfl

@[simp] theorem toMatrix_inv_mul_cancel_left (κ : Matrix.orthogonalGroup (Fin 2) ℝ) (B : Mat) :
    toMatrix κ⁻¹ * (toMatrix κ * B) = B := by
  rw [← Matrix.mul_assoc, toMatrix_inv_mul, Matrix.one_mul]

theorem conj_Jt (κ : Matrix.orthogonalGroup (Fin 2) ℝ) :
    toMatrix κ * (Jᵀ * toMatrix κ⁻¹) = (toMatrix κ).det • Jᵀ := by
  have h : Jᵀ = -J := by ext i j; fin_cases i <;> fin_cases j <;> simp [J]
  rw [h, Matrix.neg_mul, Matrix.mul_neg, conj_J, smul_neg]

/-- Conjugation `A ↦ κ A κ⁻¹`. -/
def conjL (κ : Matrix.orthogonalGroup (Fin 2) ℝ) : Mat →ₗ[ℂ] Mat :=
  LinearMap.mulLeft ℂ (toMatrix κ) ∘ₗ LinearMap.mulRight ℂ (toMatrix κ⁻¹)

@[simp] theorem conjL_apply (κ : Matrix.orthogonalGroup (Fin 2) ℝ) (A : Mat) :
    conjL κ A = toMatrix κ * (A * toMatrix κ⁻¹) := rfl

/-- The action of `κ ∈ O(2)`: conjugation, twisted by `det κ` in degree `-1` (where the term is
`𝔰𝔬₂ ⊗ Mat`, `O(2)` acting on `𝔰𝔬₂` by `det`). -/
def repF (κ : Matrix.orthogonalGroup (Fin 2) ℝ) (p : ℤ) : Mat →ₗ[ℂ] Mat :=
  if p = -1 then (toMatrix κ).det • conjL κ else conjL κ

theorem repF_comm (κ : Matrix.orthogonalGroup (Fin 2) ℝ) (A : Mat) :
    repF κ 0 (dMap A) = dMap (repF κ (-1) A) := by
  simp only [repF, show (0 : ℤ) ≠ -1 by norm_num, if_false, if_true, dMap,
    LinearMap.smul_apply, conjL_apply, LinearMap.mulRight_apply]
  calc toMatrix κ * (A * Jᵀ * toMatrix κ⁻¹)
      = toMatrix κ * (A * toMatrix κ⁻¹) * (toMatrix κ * (Jᵀ * toMatrix κ⁻¹)) := by
        simp only [Matrix.mul_assoc, toMatrix_inv_mul_cancel_left]
    _ = _ := by rw [conj_Jt, Matrix.mul_smul, Matrix.smul_mul]

/-- `O(2)` acting on the complex. -/
def rep : Matrix.orthogonalGroup (Fin 2) ℝ →* End cx where
  toFun κ := endo (repF κ) (repF_comm κ)
  map_one' := by
    refine Eq.trans ?_ endo_id
    exact endo_ext fun p A _ => by unfold repF; split_ifs <;> simp
  map_mul' κ κ' := by
    refine Eq.trans ?_ (endo_mul _ _ _ _).symm
    exact endo_ext fun p A _ => by
      unfold repF; split_ifs <;>
        simp [Matrix.det_mul, Matrix.mul_assoc, smul_smul]

theorem rep_apply (κ : Matrix.orthogonalGroup (Fin 2) ℝ) :
    rep κ = endo (repF κ) (repF_comm κ) := rfl

/-- The coefficient `ξ ↦ ξ₁₀` of `ξ = ξ₁₀ J ∈ 𝔰𝔬₂`. -/
def coeff : LieAlgebra.Orthogonal.so (Fin 2) ℂ →ₗ[ℂ] ℂ where
  toFun ξ := (ξ : Mat) 1 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coeff_apply (ξ : LieAlgebra.Orthogonal.so (Fin 2) ℂ) :
    coeff ξ = (ξ : Mat) 1 0 := rfl

theorem coeff_bracket (ξ η : LieAlgebra.Orthogonal.so (Fin 2) ℂ) :
    coeff ⁅ξ, η⁆ = 0 := by
  have hξ := eq_smul_J (show (ξ : Mat) ∈ LieAlgebra.Orthogonal.so (Fin 2) ℂ from ξ.2)
  have hη := eq_smul_J (show (η : Mat) ∈ LieAlgebra.Orthogonal.so (Fin 2) ℂ from η.2)
  have : ((⁅ξ, η⁆ : LieAlgebra.Orthogonal.so (Fin 2) ℂ) : Mat) = 0 := by
    rw [LieSubalgebra.coe_bracket, Ring.lie_def, hξ, hη]
    simp [smul_smul, mul_comm]
  rw [coeff_apply, this]; rfl

theorem coeff_Ad (κ : Matrix.orthogonalGroup (Fin 2) ℝ)
    (ξ : LieAlgebra.Orthogonal.so (Fin 2) ℂ) :
    (toMatrix κ * ((ξ : Mat) * toMatrix κ⁻¹)) 1 0 = (toMatrix κ).det * coeff ξ := by
  have hξ := eq_smul_J (show (ξ : Mat) ∈ LieAlgebra.Orthogonal.so (Fin 2) ℂ from ξ.2)
  calc (toMatrix κ * ((ξ : Mat) * toMatrix κ⁻¹)) 1 0
      = (toMatrix κ * (((ξ : Mat) 1 0 • J) * toMatrix κ⁻¹)) 1 0 := by rw [← hξ]
    _ = _ := by
      rw [Matrix.smul_mul, Matrix.mul_smul, conj_J]
      simp [J, coeff_apply, mul_comm]

/-- The contraction component, `id` from degree `0` to degree `-1`. -/
def I0 (p q : ℤ) : Mat →ₗ[ℂ] Mat := if p = 0 ∧ q = -1 then LinearMap.id else 0

/-- The cochain `a • i` of degree `-1`. -/
def ctr (a : ℂ) : Cochain cx cx (-1) :=
  Cochain.mk fun p q _ => res (a • I0 p q) p q (mapsTo_supp _ fun _ => by
    unfold I0; split_ifs with h
    · exact Or.inl (Or.inl h.2)
    · exact Or.inr (smul_zero a))

@[simp] theorem ctr_v_apply (a : ℂ) (p q : ℤ) (h : p + -1 = q) (x : cx.X p) :
    Subtype.val (((ctr a).v p q h).hom x) = a • I0 p q (Subtype.val x) := rfl

theorem eq_zero_of_not_supp {p : ℤ} (hp : ¬ (p = -1 ∨ p = 0)) (x : supp p) : (x : Mat) = 0 :=
  eq_zero_of_mem_supp hp x.2

/-- The contractions `i_ξ = ξ₁₀ · id : Mat⁰ → Mat⁻¹`. -/
def contraction : LieAlgebra.Orthogonal.so (Fin 2) ℂ →ₗ[ℂ] Cochain cx cx (-1) where
  toFun ξ := ctr (coeff ξ)
  map_add' ξ η := Cochain.ext _ _ fun p q h => hom_ext_cx fun x => by
    simp only [Cochain.add_v, val_add, ctr_v_apply, map_add, add_smul]
  map_smul' c ξ := Cochain.ext _ _ fun p q h => hom_ext_cx fun x => by
    simp only [Cochain.smul_v, val_smul, ctr_v_apply, map_smul, smul_smul, RingHom.id_apply,
      smul_eq_mul]

theorem contraction_apply (ξ : LieAlgebra.Orthogonal.so (Fin 2) ℂ) :
    contraction ξ = ctr (coeff ξ) := rfl

theorem transpose_coe (ξ : LieAlgebra.Orthogonal.so (Fin 2) ℂ) :
    (ξ : Mat)ᵀ = coeff ξ • Jᵀ := by
  conv_lhs => rw [eq_smul_J (show (ξ : Mat) ∈ LieAlgebra.Orthogonal.so (Fin 2) ℂ from ξ.2)]
  rw [Matrix.transpose_smul, coeff_apply]

theorem Ad_transpose (κ : Matrix.orthogonalGroup (Fin 2) ℝ)
    (ξ : LieAlgebra.Orthogonal.so (Fin 2) ℂ) :
    (toMatrix κ * ((ξ : Mat) * toMatrix κ⁻¹))ᵀ =
      ((toMatrix κ).det * coeff ξ) • Jᵀ := by
  have hξ : (ξ : Mat) = coeff ξ • J := by
    rw [coeff_apply]
    exact eq_smul_J ξ.2
  rw [hξ, Matrix.smul_mul, Matrix.mul_smul, conj_J, smul_smul, Matrix.transpose_smul,
    mul_comm (coeff ξ)]

theorem conj_mul_Jt (κ : Matrix.orthogonalGroup (Fin 2) ℝ) (A : Mat) :
    toMatrix κ * (A * (Jᵀ * toMatrix κ⁻¹)) =
      (toMatrix κ).det • (toMatrix κ * (A * (toMatrix κ⁻¹ * Jᵀ))) := by
  calc toMatrix κ * (A * (Jᵀ * toMatrix κ⁻¹))
      = toMatrix κ * (A * toMatrix κ⁻¹) * (toMatrix κ * (Jᵀ * toMatrix κ⁻¹)) := by
        simp only [Matrix.mul_assoc, toMatrix_inv_mul_cancel_left]
    _ = _ := by rw [conj_Jt, Matrix.mul_smul]; simp only [Matrix.mul_assoc]

/-- Presheaves of abelian groups on light profinite sets, with the pointwise tensor product. -/
abbrev PreAb : Type 1 := LightProfinite.{0}ᵒᵖ ⥤ ModuleCat.{0} ℤ

/-- Light condensed abelian groups, with the sheafified tensor product. -/
abbrev CondAb : Type 1 := Sheaf (coherentTopology LightProfinite.{0}) (ModuleCat.{0} ℤ)

/-- Sheafification `PreAb ⥤ CondAb`, a localization at the local isomorphisms. -/
abbrev sheafify : PreAb ⥤ CondAb :=
  presheafToSheaf (coherentTopology LightProfinite.{0}) (ModuleCat.{0} ℤ)

/-- The comparison `L F ⊗ L G ≅ L (F ⊗ G)` (the monoidal structure of sheafification). -/
def tensorIso : sheafify.prod sheafify ⋙ Functor.uncurry.obj
      (MonoidalLeftAction.curriedAction CondAb CondAb) ≅
    Functor.uncurry.obj (MonoidalLeftAction.curriedAction PreAb PreAb) ⋙ sheafify :=
  NatIso.ofComponents (fun X => Functor.Monoidal.μIso sheafify X.1 X.2) (by
    rintro ⟨X₁, X₂⟩ ⟨Y₁, Y₂⟩ ⟨f₁, f₂⟩
    change (sheafify.map f₁ ▷ _ ≫ _ ◁ sheafify.map f₂) ≫ _ = _ ≫ sheafify.map (f₁ ▷ _ ≫ _ ◁ f₂)
    rw [← tensorHom_def, ← tensorHom_def]
    exact Functor.LaxMonoidal.μ_natural sheafify f₁ f₂)

/-- The tensor product of light condensed abelian groups as the derived action of the tensor
product of presheaves: `H = D = CondAb`, `H_c = C = PreAb`, `L_H = L_C` sheafification,
`W_H = W_C` the local isomorphisms of the coherent topology, comparison
`L(F ⊗ V) ≅ L F ⊗ L V`. -/
def dTensor : MonoidalCategory.MonoidalLeftAction.DerivedAction sheafify sheafify
    (coherentTopology LightProfinite.{0}).W (coherentTopology LightProfinite.{0}).W where
  comparison := tensorIso.inv
  isRightDerived := Functor.isRightDerivedFunctor_of_inverts _ _ tensorIso
  comparison_assoc F₁ F₂ V := by
    change sheafify.map (α_ F₁ F₂ V).hom ≫ Functor.OplaxMonoidal.δ sheafify F₁ (F₂ ⊗ V) ≫
        sheafify.obj F₁ ◁ Functor.OplaxMonoidal.δ sheafify F₂ V =
      Functor.OplaxMonoidal.δ sheafify (F₁ ⊗ F₂) V ≫
        Functor.OplaxMonoidal.δ sheafify F₁ F₂ ▷ sheafify.obj V ≫
          (α_ (sheafify.obj F₁) (sheafify.obj F₂) (sheafify.obj V)).hom
    exact (Functor.OplaxMonoidal.associativity sheafify F₁ F₂ V).symm
  comparison_unit V := by
    change sheafify.map (λ_ V).hom = Functor.OplaxMonoidal.δ sheafify (𝟙_ PreAb) V ≫
        Functor.OplaxMonoidal.η sheafify ▷ sheafify.obj V ≫ (λ_ (sheafify.obj V)).hom
    exact (Functor.OplaxMonoidal.left_unitality_hom sheafify V).symm

end RT.Witnesses.RepresentationTheory.GeometricLanglands.CriticalLevel.TwistedHarishChandra
