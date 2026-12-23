import Canon.Lemmas.KLR.TwoColours
import Canon.RepresentationTheory.Categorification.KLR.QuiverFlag

noncomputable section

open CategoryTheory MvPolynomial

namespace KLR.QuiverFlagSanity

/-- `Gr(3, 2) = ∅`, so its equivariant cohomology is the zero ring.
Catalogue: qt-def-equivariant-cohomology-of-the-grassmannian. -/
theorem equivariantCohomology_subsingleton :
    Subsingleton (Grassmannian.EquivariantCohomology ℚ 3 2) :=
  Ideal.Quotient.subsingleton_iff.2 (if_neg (by norm_num))

/-- `x_0 = 1`.
Catalogue: qt-def-equivariant-cohomology-of-the-grassmannian. -/
theorem tautChern_zero (m q : ℕ) : Grassmannian.tautChern ℚ m q 0 = 1 := by
  simp [Grassmannian.tautChern]

/-- In `H*_{GL_2}(Gr(1, 2); ℚ)` the classes `x_1 = c_1(T)` and `y_1 = c_1(ℂ²/T)` differ.
Catalogue: qt-def-equivariant-cohomology-of-the-grassmannian. -/
theorem tautChern_one_ne_quotChern_one :
    Grassmannian.tautChern ℚ 1 2 1 ≠ Grassmannian.quotChern ℚ 1 2 1 := by
  unfold Grassmannian.tautChern Grassmannian.quotChern
  rw [dif_neg one_ne_zero, dif_neg one_ne_zero, dif_pos le_rfl,
    dif_pos (show 1 ≤ 2 - 1 by norm_num)]
  intro h
  rw [Ideal.Quotient.eq, if_pos (show 1 ≤ 2 by norm_num), Ideal.mem_bot, sub_eq_zero] at h
  exact Sum.inl_ne_inr (X_injective h)

/-- `w_0 = c_0(ℂ^q) = 1`.
Catalogue: qt-def-whitney-sum-formula-for-chern-classes. -/
theorem whitneyChern_zero (m q : ℕ) : Grassmannian.whitneyChern ℚ m q 0 = 1 := by
  simp [Grassmannian.whitneyChern, Grassmannian.tautChern, Grassmannian.quotChern]

/-- `w_N = 0` for `N > q`, over any coefficient ring.
Catalogue: qt-def-whitney-sum-formula-for-chern-classes. -/
theorem whitneyChern_eq_zero_of_lt (k : Type) [CommRing k] (m q N : ℕ) (hN : q < N) :
    Grassmannian.whitneyChern k m q N = 0 := by
  by_cases hmq : m ≤ q
  · refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    by_cases hjm : j ≤ m
    · have : Grassmannian.quotChern k m q (N - j) = 0 := by
        unfold Grassmannian.quotChern
        rw [dif_neg (show ¬N - j = 0 by omega), dif_neg (show ¬N - j ≤ q - m by omega)]
      rw [this, mul_zero]
    · have : Grassmannian.tautChern k m q j = 0 := by
        unfold Grassmannian.tautChern
        rw [dif_neg (show ¬j = 0 by omega), dif_neg hjm]
      rw [this, zero_mul]
  · have : Subsingleton (Grassmannian.EquivariantCohomology k m q) :=
      Ideal.Quotient.subsingleton_iff.2 (if_neg hmq)
    exact Subsingleton.elim _ _

/-- The top class `w_2 = c_2(ℂ²) = x_1 y_1` of `H*_{GL_2}(Gr(1, 2); ℚ)` is nonzero.
Catalogue: qt-def-whitney-sum-formula-for-chern-classes. -/
theorem whitneyChern_two_ne_zero : Grassmannian.whitneyChern ℚ 1 2 2 ≠ 0 := by
  intro h
  norm_num [Grassmannian.whitneyChern, Finset.sum_range_succ, Grassmannian.tautChern,
    Grassmannian.quotChern] at h
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at h
  simp at h

/-- The pullback sends `w_1` to `x_1 + y_1` on `Gr(1, 2)`.
Catalogue: qt-def-whitney-sum-formula-for-chern-classes. -/
theorem whitneyHom_X_zero : Grassmannian.whitneyHom ℚ 1 2 (X 0) =
    Grassmannian.tautChern ℚ 1 2 1 + Grassmannian.quotChern ℚ 1 2 1 := by
  simp [Grassmannian.whitneyHom, Grassmannian.whitneyChern, Finset.sum_range_succ,
    Grassmannian.tautChern, Grassmannian.quotChern]
  exact add_comm _ _

/-- The pullback sends `w_2` to `x_1 y_1` on `Gr(1, 2)`.
Catalogue: qt-def-whitney-sum-formula-for-chern-classes. -/
theorem whitneyHom_X_one : Grassmannian.whitneyHom ℚ 1 2 (X 1) =
    Grassmannian.tautChern ℚ 1 2 1 * Grassmannian.quotChern ℚ 1 2 1 := by
  simp [Grassmannian.whitneyHom, Grassmannian.whitneyChern, Finset.sum_range_succ,
    Grassmannian.tautChern, Grassmannian.quotChern]

/-- The Cartan matrix of type `A₁`. -/
def cartanA₁ : Matrix (Fin 1) (Fin 1) ℤ := !![2]

/-- Multiplication `ℤ × ℤ → ℤ` is a perfect pairing. -/
theorem isPerfPair_mulInt : (LinearMap.mul ℤ ℤ).IsPerfPair where
  bijective_left := ⟨fun a b h => by
      simpa only [LinearMap.mul_apply_apply, mul_one] using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply_apply, mul_one])⟩⟩
  bijective_right := ⟨fun a b h => by
      simpa only [LinearMap.flip_apply, LinearMap.mul_apply_apply, one_mul]
        using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.flip_mul, LinearMap.mul_apply_apply,
        mul_one])⟩⟩

/-- The root datum of `SL₂`: `X = Y = ℤ`, `α = 2`, `α^∨ = 1`. -/
def rootDatumSL₂ : cartanA₁.RootDatum ℤ ℤ where
  isGeneralizedCartan := ⟨fun i => by rw [Subsingleton.elim i 0]; rfl,
    fun i j h => absurd (Subsingleton.elim i j) h,
    fun i j => by rw [Subsingleton.elim i j]⟩
  free_X := inferInstance
  finite_X := inferInstance
  free_Y := inferInstance
  finite_Y := inferInstance
  pairing := LinearMap.mul ℤ ℤ
  isPerfPair := isPerfPair_mulInt
  simpleRoot _ := 2
  simpleCoroot _ := 1
  injective_simpleRoot := Function.injective_of_subsingleton _
  injective_simpleCoroot := Function.injective_of_subsingleton _
  pairing_simpleCoroot_simpleRoot i j := by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp only [LinearMap.mul_apply_apply,
        one_mul, cartanA₁, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]

/-- The symmetrized form `⟨x, y⟩ = x y / 2` of `SL₂`. -/
def formSL₂ : rootDatumSL₂.SymmetrizedForm where
  form := LinearMap.mk₂ ℤ (fun x y : ℤ => (x * y : ℚ) / 2)
    (fun _ _ _ => by push_cast; ring) (fun c _ _ => by
      simp only [smul_eq_mul, zsmul_eq_mul, Int.cast_mul]; ring)
    (fun _ _ _ => by push_cast; ring) (fun c _ _ => by
      simp only [smul_eq_mul, zsmul_eq_mul, Int.cast_mul]; ring)
  symm _ _ := by simp only [LinearMap.mk₂_apply, mul_comm]
  form_simpleRoot _ _ := by simp only [rootDatumSL₂, LinearMap.mk₂_apply, Int.cast_ofNat, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, mul_div_cancel_left₀,
      div_self, LinearMap.mul_apply_apply, one_mul]
  exists_form_simpleRoot_self _ := ⟨1, one_pos, by simp only [rootDatumSL₂, Fin.isValue,
      LinearMap.mk₂_apply, Int.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      mul_div_cancel_right₀, Nat.cast_one, mul_one]⟩

/-- The parameters `Q = 0` at `SL₂` (there is no pair `i ≠ j`). -/
def qParams : QParameters formSL₂ ℚ where
  Q _ _ := 0
  Q_self _ := rfl
  Q_swap _ _ := (map_zero _).symm
  isHomogeneous _ _ _ hm := by simp at hm
  isUnit_leading a b hab := (hab (Subsingleton.elim a b)).elim

instance : IsEmpty {j : Fin 1 // (0 : Fin 1) ≠ j} := ⟨fun j => j.2 (Subsingleton.elim _ _)⟩

/-- At `SL₂`, `µ_i + m_i = ⟨α^∨, λ - m α⟩ + m = λ - m`. -/
theorem bound_eq (lam : ℤ) (m : Fin 1 → ℕ) :
    rootDatumSL₂.pairing (rootDatumSL₂.simpleCoroot 0)
      (lam - ∑ j, m j • rootDatumSL₂.simpleRoot j) + (m 0 : ℤ) = lam - m 0 := by
  simp [rootDatumSL₂]
  ring

/-- `p_{0,1}` as an element of `Λ̃` for the alphabet of size `1`. -/
def pOne : alphabetAlgebra ℚ (fun _ : Fin 1 => 1) (fun _ => 1) :=
  ⟨X (0, 0), Algebra.mem_inf.2 ⟨by
      rw [supported_eq_adjoin_X]; exact Algebra.subset_adjoin ⟨(0, 0), by simp, rfl⟩,
    Algebra.mem_iInf.2 fun π => Algebra.mem_iInf.2 fun hπ => by
      have h0 : π 0 0 = 0 := by
        by_contra hne
        exact hne ((π 0).injective (hπ 0 _ (Nat.one_le_iff_ne_zero.2 hne)))
      simp only [AlgHom.mem_equalizer, rename_X, AlgHom.id_apply, h0]⟩⟩

/-- `p_{0,1}` is not in `Λ̃` of the empty alphabet: `Λ̃` sees only its alphabets.
Catalogue: qt-def-the-algebra-quiver-flag-category. -/
theorem X_not_mem_alphabetAlgebra_zero :
    (X (0, 0) : MvPolynomial (Fin 1 × ℕ) ℚ) ∉ alphabetAlgebra ℚ (fun _ => 0) (fun _ => 0) := by
  intro h
  have h1 := (Algebra.mem_inf.1 h).1
  rw [X_mem_supported] at h1
  simp at h1

/-- `p_{0,1}` alone is not symmetric in the alphabet `p_{0,1}, p_{0,2}`.
Catalogue: qt-def-the-algebra-quiver-flag-category. -/
theorem X_not_mem_alphabetAlgebra_two :
    (X (0, 0) : MvPolynomial (Fin 1 × ℕ) ℚ) ∉ alphabetAlgebra ℚ (fun _ => 2) (fun _ => 2) := by
  intro h
  have h2 := Algebra.mem_iInf.1 (Algebra.mem_iInf.1 (Algebra.mem_inf.1 h).2
    (fun _ => Equiv.swap 0 1)) (fun j a ha => Equiv.swap_apply_of_ne_of_ne
      (by have : 2 ≤ a := ha; omega) (by have : 2 ≤ a := ha; omega))
  rw [AlgHom.mem_equalizer, rename_X, AlgHom.id_apply] at h2
  have h3 := X_injective h2
  simp at h3

/-- `Θ` is a polynomial in `u` of degree at most `-c_ij` (the substitution is `v = -u⁻¹`).
Catalogue: qt-def-the-algebra-quiver-flag-category. -/
theorem coeff_thetaFactor_eq_zero {I : Type} [Fintype I] [DecidableEq I] {X Y : Type*}
    [AddCommGroup X] [AddCommGroup Y] {C : Matrix I I ℤ} {D : C.RootDatum X Y}
    {S : D.SymmetrizedForm} {k : Type} [CommRing k] (P : QParameters S k) {i j : I} (h : i ≠ j)
    {A : Type*} [CommRing A] [Algebra k A] (a : A) (g : ℕ) (hg : (-C i j).toNat < g) :
    PowerSeries.coeff g (thetaFactor P h a) = 0 := by
  simp only [thetaFactor, map_sum, PowerSeries.coeff_C_mul_X_pow]
  exact Finset.sum_eq_zero fun n _ => if_neg (by omega)

/-- The constant term of `Ξ_µ` is `1`.
Catalogue: qt-def-the-algebra-quiver-flag-category. -/
theorem coeff_zero_xiSeries (m : Fin 1 → ℕ) :
    PowerSeries.coeff 0 (xiSeries qParams 0 m) = 1 := by
  simp [xiSeries, hsymm_zero]

/-- The `u`-coefficient of `Ξ_µ` for one letter `p` is `-h_1(p) = -p` (the sign of `(-u)^g`).
Catalogue: qt-def-the-algebra-quiver-flag-category. -/
theorem coeff_one_xiSeries :
    PowerSeries.coeff 1 (xiSeries qParams 0 (fun _ => 1)) = -X (0, 0) := by
  simp [xiSeries, hsymm_one]

/-- At `λ = 0`, `m = 0` there are no relations. -/
theorem quiverFlagIdeal_top_eq_bot : quiverFlagIdeal qParams (0 : ℤ) 0 (fun _ => 0) = ⊥ := by
  refine Ideal.span_eq_bot.2 ?_
  rintro f ⟨g, hg, rfl⟩
  rw [bound_eq] at hg
  obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by simp at hg; omega⟩
  simp [xiSeries, hsymm, Finset.univ_eq_empty]

/-- `Λ_λ = k`, at `λ_i = 0`: `k → Λ_λ` is bijective.
Catalogue: qt-def-the-algebra-quiver-flag-category. -/
theorem algebraMap_quiverFlagAlgebra_bijective :
    Function.Bijective (algebraMap ℚ (QuiverFlagAlgebra qParams (0 : ℤ) 0 (fun _ => 0))) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun x => ?_⟩
  · have h := Ideal.Quotient.eq_zero_iff_mem.1
      (show Ideal.Quotient.mk _ (algebraMap ℚ _ c) = 0 from hc)
    rw [Ideal.mem_comap, quiverFlagIdeal_top_eq_bot, Ideal.mem_bot] at h
    simpa using h
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have ha := (Algebra.mem_inf.1 a.2).1
    have hempty : {x : Fin 1 × ℕ | x.2 < (fun _ => 0 : Fin 1 → ℕ) x.1} = ∅ := by ext; simp
    rw [hempty, supported_empty, Algebra.mem_bot] at ha
    obtain ⟨c, hc⟩ := ha
    exact ⟨c, congrArg (Ideal.Quotient.mk _) (Subtype.ext hc)⟩

/-- `Λ_µ = 0` when `µ_i + m_i < 0` (here `λ = 0`, `m = 1`: `Gr(1, 0) = ∅`).
Catalogue: qt-def-the-algebra-quiver-flag-category. -/
theorem quiverFlagAlgebra_subsingleton :
    Subsingleton (QuiverFlagAlgebra qParams (0 : ℤ) 0 (fun _ => 1)) := by
  refine Ideal.Quotient.subsingleton_iff.2 ((Ideal.eq_top_iff_one _).2 ?_)
  rw [Ideal.mem_comap, map_one]
  exact Ideal.subset_span ⟨0, by rw [bound_eq]; simp, (coeff_zero_xiSeries _).symm⟩

/-- At `λ = 1`, `m = 1` (`Gr(1, 1)` a point) the letter `p` vanishes in `Λ_µ`.
Catalogue: qt-def-the-algebra-quiver-flag-category. -/
theorem mk_pOne_eq_zero :
    (Ideal.Quotient.mk _ pOne : QuiverFlagAlgebra qParams (1 : ℤ) 0 (fun _ => 1)) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap]
  have h : (X (0, 0) : MvPolynomial (Fin 1 × ℕ) ℚ) =
      -PowerSeries.coeff 1 (xiSeries qParams 0 (fun _ => 1)) := by
    rw [coeff_one_xiSeries, neg_neg]
  show (X (0, 0) : MvPolynomial (Fin 1 × ℕ) ℚ) ∈ _
  rw [h]
  exact neg_mem (Ideal.subset_span ⟨1, by rw [bound_eq]; simp, rfl⟩)

/-- (3.14) in degree 1 at `λ = 2`, `m = 1` (`Θ = 1`): `γ_µ(x_1) + γ_µ(y_1) = 0`, i.e.
`e_1(p) + [u^1] Ξ_µ = p - p = 0`.
Catalogue: qt-def-the-algebra-quiver-flag-category. -/
theorem gamma_X_inl_add_gamma_X_inr :
    QuiverFlagAlgebra.gamma qParams (2 : ℤ) 0 (fun _ => 1) (X (Sum.inl 0)) +
      QuiverFlagAlgebra.gamma qParams (2 : ℤ) 0 (fun _ => 1)
        (X (Sum.inr ⟨0, by rw [bound_eq]; norm_num⟩)) = 0 := by
  rw [← map_add]
  simp only [QuiverFlagAlgebra.gamma, AlgHom.comp_apply, map_add, aeval_X, Sum.elim_inl,
    Sum.elim_inr]
  rw [← map_add, Ideal.Quotient.mkₐ_eq_mk]
  refine (congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_)).trans (map_zero _)
  simp only [Subalgebra.coe_add, Subalgebra.coe_zero, Fin.val_zero, zero_add, coeff_one_xiSeries]
  simp [esymm, Finset.powersetCard_one]

/-- Every object of `Λ_µ-mod` is zero when `Λ_µ = 0`.
Catalogue: qt-def-the-algebra-quiver-flag-category. -/
theorem subsingleton_of_quiverFlagCategory
    (M : QuiverFlagCategory qParams (0 : ℤ) 0 (fun _ => 1)) : Subsingleton M := by
  have := quiverFlagAlgebra_subsingleton
  exact Module.subsingleton (QuiverFlagAlgebra qParams (0 : ℤ) 0 (fun _ => 1)) M

/-- `Λ_λ-mod` has a nonzero object.
Catalogue: qt-def-the-algebra-quiver-flag-category. -/
theorem exists_nontrivial_quiverFlagCategory :
    ∃ M : QuiverFlagCategory qParams (0 : ℤ) 0 (fun _ => 0), Nontrivial M :=
  ⟨ModuleCat.of _ (QuiverFlagAlgebra qParams (0 : ℤ) 0 (fun _ => 0)),
    ⟨⟨algebraMap ℚ _ 0, algebraMap ℚ _ 1,
      fun h => zero_ne_one (algebraMap_quiverFlagAlgebra_bijective.1 h)⟩⟩⟩

/-- The bimodule of `F_i` out of `λ = 0` is zero (`F_i` kills the lowest weight).
Catalogue: qt-def-bimodules-defining-the-1-morphism-action-of-g. -/
theorem quiverFlagBimodule_subsingleton :
    Subsingleton (QuiverFlagBimodule qParams (0 : ℤ) 0 (fun _ => 0) (fun _ => 1)) := by
  refine Ideal.Quotient.subsingleton_iff.2 ((Ideal.eq_top_iff_one _).2 ?_)
  rw [Ideal.mem_comap, map_one]
  exact Ideal.mem_sup_right
    (Ideal.subset_span ⟨0, by rw [bound_eq]; simp, (coeff_zero_xiSeries _).symm⟩)

/-- `F_i` out of `λ = 0` sends every module to zero.
Catalogue: qt-def-bimodules-defining-the-1-morphism-action-of-g. -/
theorem subsingleton_quiverFlagFunctor_obj
    (M : QuiverFlagCategory qParams (0 : ℤ) 0 (fun _ => 0)) :
    Subsingleton ((quiverFlagFunctor qParams (0 : ℤ) 0 (fun _ => 0) (fun _ => 1)).obj M) := by
  have := quiverFlagAlgebra_subsingleton
  exact Module.subsingleton (QuiverFlagAlgebra qParams (0 : ℤ) 0 (fun _ => 1)) _

/-- `F_i` is tensoring with a bimodule, hence a left adjoint.
Catalogue: qt-def-bimodules-defining-the-1-morphism-action-of-g. -/
theorem quiverFlagFunctor_isLeftAdjoint :
    (quiverFlagFunctor qParams (2 : ℤ) 0 (fun _ => 0) (fun _ => 1)).IsLeftAdjoint := by
  dsimp only [quiverFlagFunctor]
  infer_instance

/-- On `F_i : λ = 2 → 0` the dot is the right action of `e_1(p') = p'` (3.17).
Catalogue: qt-def-action-of-2-morphisms-under-g. -/
theorem actionHom_pOne_eq_quiverFlagDot :
    QuiverFlagBimodule.actionHom qParams (2 : ℤ) 0 (m₀ := fun _ => 1) (m := fun _ => 0)
      (m' := fun _ => 1) le_sup_right inf_le_right le_sup_right (Ideal.Quotient.mk _ pOne) =
      quiverFlagDot qParams (2 : ℤ) 0 0 (fun _ => 0) (fun _ => 1) 0 (by simp) (by simp) :=
  rfl

/-- On `F_i : λ = 1 → -1` (`Gr(1, 1)` a point) the dot is zero.
Catalogue: qt-def-action-of-2-morphisms-under-g. -/
theorem quiverFlagDot_eq_zero :
    quiverFlagDot qParams (1 : ℤ) 0 0 (fun _ => 0) (fun _ => 1) 0 (by simp) (by simp) = 0 := by
  unfold quiverFlagDot
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap]
  refine Ideal.mem_sup_right ?_
  have h : (X (0, 0) : MvPolynomial (Fin 1 × ℕ) ℚ) =
      -PowerSeries.coeff 1 (xiSeries qParams 0 (fun _ => 1)) := by
    rw [coeff_one_xiSeries, neg_neg]
  show (X (0, 0) : MvPolynomial (Fin 1 × ℕ) ℚ) ∈ _
  rw [h]
  exact neg_mem (Ideal.subset_span ⟨1, by rw [bound_eq]; simp, rfl⟩)

section General

variable {I : Type} [Fintype I] [DecidableEq I] {Xw Yw : Type} [AddCommGroup Xw]
  [AddCommGroup Yw] {C : Matrix I I ℤ} {D : C.RootDatum Xw Yw} {S : D.SymmetrizedForm}
  {k : Type} [CommRing k] (P : QParameters S k) (lam : Xw) (i : I)

omit [Fintype I] [DecidableEq I] in
/-- Each factor of `Θ` has constant term `1`: by homogeneity only the monomial `v^{-c_ij}` of
`Q_ji` contributes to `u^0`, and its coefficient is `t_ij`, cancelled by `t_ij⁻¹`.
Catalogue: qt-def-the-algebra-quiver-flag-category. -/
theorem constantCoeff_thetaFactor {j : I} (hij : i ≠ j) {A : Type} [CommRing A] [Algebra k A]
    (a : A) : PowerSeries.constantCoeff (thetaFactor P hij a) = 1 := by
  have hc : C i j ≤ 0 := D.isGeneralizedCartan.nonpos i j hij
  have key : ∀ n ∈ (P.Q j i).support, (-C i j).toNat - n 1 = 0 →
      n = Finsupp.single 1 (-C i j).toNat := by
    intro n hn h0
    obtain ⟨c, hcdef⟩ : ∃ c, (-C i j).toNat = c := ⟨_, rfl⟩
    rw [hcdef] at h0 ⊢
    have hom := P.isHomogeneous j i n hn
    have hi := S.two_le i
    have hj := S.two_le j
    have hji : S.form (D.simpleRoot j) (D.simpleRoot i) =
        S.form (D.simpleRoot i) (D.simpleRoot i) / 2 * C i j := by
      rw [S.symm, S.form_simpleRoot, D.pairing_simpleCoroot_simpleRoot]
    rw [hji] at hom
    have hcq : ((c : ℤ) : ℚ) = -(C i j : ℚ) := by
      rw [← hcdef, Int.toNat_of_nonneg (by omega)]; push_cast; ring
    push_cast at hcq
    have h1 : (n 1 : ℚ) ≥ c := by exact_mod_cast (show c ≤ n 1 by omega)
    have hn0 : (n 0 : ℚ) ≥ 0 := by positivity
    set fi := S.form (D.simpleRoot i) (D.simpleRoot i)
    set fj := S.form (D.simpleRoot j) (D.simpleRoot j)
    have hA := mul_nonneg (show (0:ℚ) ≤ fi by linarith) (sub_nonneg.2 h1)
    have e0 : (n 0 : ℚ) = 0 := by nlinarith
    have e1 : (n 1 : ℚ) = c := by
      rw [e0, mul_zero, zero_add] at hom
      have : fi * ((n 1 : ℚ) - c) = 0 := by rw [hcq]; linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    ext x; fin_cases x
    · simp; exact_mod_cast e0
    · simp; exact_mod_cast e1
  have ht : (P.Q j i).coeff (Finsupp.single 1 (-C i j).toNat) =
      (P.Q i j).coeff (Finsupp.single 0 (-C i j).toNat) := by
    rw [P.Q_swap i j, ← coeff_rename_mapDomain _ (Equiv.swap (0 : Fin 2) 1).injective]
    simp [Finsupp.mapDomain_single]
  unfold thetaFactor
  rw [map_sum, Finset.sum_eq_single (Finsupp.single 1 (-C i j).toNat)]
  · simp only [map_mul, map_pow, PowerSeries.constantCoeff_C,
      Finsupp.single_eq_same, Nat.sub_self, pow_zero, mul_one, ht]
    rw [← map_mul, IsUnit.val_inv_mul, map_one]
    simp
  · intro n hn hne
    have : (-C i j).toNat - n 1 ≠ 0 := fun h => hne (key n hn h)
    simp [this]
  · intro h
    rw [MvPolynomial.notMem_support_iff] at h
    simp only [h, mul_zero, map_zero, zero_mul]

/-- `h_g` of the empty alphabet vanishes for `g > 0`. -/
theorem hsymm_fin_eq_zero {R : Type} [CommRing R] {n g : ℕ} (hn : n = 0) (hg : 0 < g) :
    hsymm (Fin n) R g = 0 := by
  subst hn
  refine Finset.sum_eq_zero fun s _ => ?_
  obtain ⟨a, -⟩ := Multiset.card_pos_iff_exists_mem.mp
    (show 0 < Multiset.card (s : Multiset (Fin 0)) by rw [Sym.card_coe]; exact hg)
  exact a.elim0

/-- `h_g(p) = p^g` for a one-letter alphabet. -/
theorem hsymm_fin_one {R : Type} [CommRing R] {n : ℕ} (hn : n = 1) (g : ℕ) :
    hsymm (Fin n) R g = X ⟨0, by omega⟩ ^ g := by
  subst hn
  unfold hsymm
  rw [Fintype.sum_unique,
    show (default : Sym (Fin 1) g) = Sym.replicate g 0 from Subsingleton.elim _ _]
  simp [Sym.coe_replicate]

/-- With all alphabets empty, `Ξ = 1`. -/
theorem xiSeries_zero : xiSeries P i 0 = 1 := by
  unfold xiSeries
  rw [← one_mul (1 : PowerSeries (MvPolynomial (I × ℕ) k))]
  congr 1
  · refine PowerSeries.ext fun g => ?_
    rw [PowerSeries.coeff_mk]
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp [hsymm_zero]
    · simp only [Pi.zero_apply]
      rw [hsymm_fin_eq_zero (R := k) (n := 0) rfl hg]
      simp [Nat.pos_iff_ne_zero.mp hg]
  · exact Finset.prod_eq_one fun j _ => by simp

/-- For the one-letter `i`-alphabet alone, `Ξ = ∑_g (-p_{i,1} u)^g`. -/
theorem xiSeries_single_self :
    xiSeries P i (Pi.single i 1) = PowerSeries.mk fun g => (-1) ^ g * X (i, 0) ^ g := by
  unfold xiSeries
  rw [← mul_one (PowerSeries.mk fun g => (-1) ^ g * X (i, 0) ^ g)]
  congr 1
  · refine PowerSeries.ext fun g => ?_
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, hsymm_fin_one (by simp)]
    simp
  · refine Finset.prod_eq_one fun j _ => Finset.prod_eq_one fun a ha => ?_
    exfalso
    obtain ⟨j, hj⟩ := j
    rw [Finset.mem_range, Pi.single_apply, if_neg (Ne.symm hj)] at ha
    omega

/-- For `j ≠ i` and the one-letter `j`-alphabet alone, `Ξ` is the single factor `θ(p_{j,1})`
of `Θ` (no `h_g(p_i)` term, which is `1` for the empty `i`-alphabet).
Catalogue: qt-def-the-algebra-quiver-flag-category. -/
theorem xiSeries_single_ne {j : I} (hij : i ≠ j) :
    xiSeries P i (Pi.single j 1) =
      thetaFactor P hij (X (j, 0) : MvPolynomial (I × ℕ) k) := by
  unfold xiSeries
  rw [← one_mul (thetaFactor P hij (X (j, 0) : MvPolynomial (I × ℕ) k))]
  congr 1
  · refine PowerSeries.ext fun g => ?_
    rw [PowerSeries.coeff_mk]
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp [hsymm_zero]
    · rw [hsymm_fin_eq_zero (R := k)
        (show (Pi.single j 1 : I → ℕ) i = 0 from Pi.single_eq_of_ne hij 1) hg]
      simp [Nat.pos_iff_ne_zero.mp hg]
  · rw [Finset.prod_eq_single ⟨j, fun h => hij (by subst h; rfl)⟩]
    · simp
    · rintro ⟨b, hb⟩ _ hne
      have : b ≠ j := fun h => hne (by subst h; rfl)
      simp [this]
    · simp

/-- `⟨α_i^∨, λ - α_j⟩ = λ_i - c_ij`. -/
theorem pairing_single (j : I) :
    D.pairing (D.simpleCoroot i)
        (lam - ∑ j', (Pi.single j 1 : I → ℕ) j' • D.simpleRoot j') =
      D.pairing (D.simpleCoroot i) lam - C i j := by
  simp [Pi.single_apply, ite_smul, D.pairing_simpleCoroot_simpleRoot]

omit [DecidableEq I] in
/-- `⟨α_i^∨, λ - 0⟩ = λ_i`. -/
theorem pairing_zero :
    D.pairing (D.simpleCoroot i) (lam - ∑ j', (0 : I → ℕ) j' • D.simpleRoot j') =
      D.pairing (D.simpleCoroot i) lam := by
  simp

/-- At `m = 0` with `λ_i ≥ 0` there are no relations. -/
theorem quiverFlagIdeal_zero_of_nonneg (h : 0 ≤ D.pairing (D.simpleCoroot i) lam) :
    quiverFlagIdeal P lam i 0 = ⊥ := by
  unfold quiverFlagIdeal
  rw [Ideal.span_eq_bot]
  rintro f ⟨g, hg, rfl⟩
  rw [pairing_zero] at hg
  simp [xiSeries_zero]
  omega

/-- `Λ_λ = k` at `m = 0` for every root datum and every `λ` with `λ_i ≥ 0`: the
structure map `k → Λ_λ` is bijective.
Catalogue: qt-def-the-algebra-quiver-flag-category. -/
theorem algebraMap_bijective_of_nonneg (h : 0 ≤ D.pairing (D.simpleCoroot i) lam) :
    Function.Bijective (algebraMap k (QuiverFlagAlgebra P lam i 0)) := by
  unfold QuiverFlagAlgebra
  rw [quiverFlagIdeal_zero_of_nonneg P lam i h]
  constructor
  · intro a b hab
    rw [← Ideal.Quotient.mk_algebraMap, ← Ideal.Quotient.mk_algebraMap,
      Ideal.Quotient.eq, Ideal.mem_comap] at hab
    simpa [sub_eq_zero, MvPolynomial.algebraMap_eq] using hab
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hx0 : (x : MvPolynomial (I × ℕ) k) ∈ alphabetAlgebra k 0 0 := x.2
    unfold alphabetAlgebra at hx0
    have hx : (x : MvPolynomial (I × ℕ) k) ∈
        (⊥ : Subalgebra k (MvPolynomial (I × ℕ) k)) := by
      have := (Algebra.mem_inf.mp hx0).1
      simpa [MvPolynomial.supported_empty] using this
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hx
    refine ⟨c, ?_⟩
    rw [← Ideal.Quotient.mk_algebraMap]
    congr 1
    exact Subtype.ext (by rw [← hc]; rfl)

/-- `⟨α_i^∨, λ - α_i⟩ = λ_i - 2`. -/
theorem pairing_single_self :
    D.pairing (D.simpleCoroot i)
        (lam - ∑ j', (Pi.single i 1 : I → ℕ) j' • D.simpleRoot j') =
      D.pairing (D.simpleCoroot i) lam - 2 := by
  rw [pairing_single, D.isGeneralizedCartan.diag]

/-- For `j ≠ i` and `λ_i ≥ 0`, the ideal of the target `(0, δ_j)` of `F_j` out of `Λ_λ` is `⊥`:
`F_j` imposes no relation, so its bimodule is `k[p_{j,1}]`.
Catalogue: qt-def-bimodules-defining-the-1-morphism-action-of-g. -/
theorem quiverFlagIdeal_single_ne {j : I} (hij : i ≠ j)
    (h : 0 ≤ D.pairing (D.simpleCoroot i) lam) :
    quiverFlagIdeal P lam i (Pi.single j 1) = ⊥ := by
  unfold quiverFlagIdeal
  rw [Ideal.span_eq_bot]
  rintro f ⟨g, hg, rfl⟩
  rw [xiSeries_single_ne P i hij]
  apply coeff_thetaFactor_eq_zero
  rw [pairing_single, Pi.single_eq_of_ne hij] at hg
  have hc := D.isGeneralizedCartan.nonpos i j hij
  push_cast at hg
  omega

/-- `p_{i,1}^n ∈ J_{δ_i}` once `λ_i ≤ n`. -/
theorem X_pow_mem_quiverFlagIdeal_single_self {n : ℕ}
    (hn : D.pairing (D.simpleCoroot i) lam ≤ n) :
    (X (i, 0) : MvPolynomial (I × ℕ) k) ^ n ∈ quiverFlagIdeal P lam i (Pi.single i 1) := by
  have hmem : PowerSeries.coeff n (xiSeries P i (Pi.single i 1)) ∈
      quiverFlagIdeal P lam i (Pi.single i 1) := by
    unfold quiverFlagIdeal
    refine Ideal.subset_span ⟨n, ?_, rfl⟩
    rw [pairing_single_self]
    simp only [Pi.single_eq_same, Nat.cast_one]
    omega
  rw [xiSeries_single_self, PowerSeries.coeff_mk] at hmem
  have := Ideal.mul_mem_left _ ((-1) ^ n) hmem
  rwa [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at this

/-- At `λ_i = 2`, `J_{δ_i} ⊆ (p_{i,1}^2)`. -/
theorem quiverFlagIdeal_single_self_le (hn : D.pairing (D.simpleCoroot i) lam = 2) :
    quiverFlagIdeal P lam i (Pi.single i 1) ≤
      Ideal.span {(X (i, 0) : MvPolynomial (I × ℕ) k) ^ 2} := by
  unfold quiverFlagIdeal
  rw [Ideal.span_le]
  rintro f ⟨g, hg, rfl⟩
  rw [pairing_single_self, hn] at hg
  simp only [Pi.single_eq_same, Nat.cast_one] at hg
  rw [xiSeries_single_self, PowerSeries.coeff_mk, SetLike.mem_coe, Ideal.mem_span_singleton]
  exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _

/-- (3.17) on `F_i(Λ_λ) = H*(ℙ^{λ_i - 1})`: the dot `y = p_{i,1}` satisfies `y^{λ_i} = 0`.
Catalogue: qt-def-action-of-2-morphisms-under-g. -/
theorem quiverFlagDot_pow_eq_zero (n : ℕ) (hn : D.pairing (D.simpleCoroot i) lam = n) :
    quiverFlagDot P lam i i 0 (Pi.single i 1) 0 (by simp) (by simp) ^ n = 0 := by
  unfold quiverFlagDot
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap]
  exact Ideal.mem_sup_right (by simpa using X_pow_mem_quiverFlagIdeal_single_self P lam i hn.le)

/-- At `λ_i = 2` the dot on `F_i(Λ_λ) = k[y]/(y^2)` is not zero.
Catalogue: qt-def-action-of-2-morphisms-under-g. -/
theorem quiverFlagDot_ne_zero [Nontrivial k] (hn : D.pairing (D.simpleCoroot i) lam = 2) :
    quiverFlagDot P lam i i 0 (Pi.single i 1) 0 (by simp) (by simp) ≠ 0 := by
  unfold quiverFlagDot
  rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap,
    quiverFlagIdeal_zero_of_nonneg P lam i (by rw [hn]; norm_num), bot_sup_eq]
  intro hX
  have hX' := quiverFlagIdeal_single_self_le P lam i hn hX
  change (X (i, 0) : MvPolynomial (I × ℕ) k) ∈ _ at hX'
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hX'
  have := congrArg (MvPolynomial.coeff (Finsupp.single (i, 0) 1)) hq
  rw [show q * X (i, 0) ^ 2 = X (i, 0) * (X (i, 0) * q) by ring, MvPolynomial.coeff_X_mul',
    MvPolynomial.coeff_X_mul'] at this
  simp at this

/-- Non-degenerate: at `λ_i = 2` the bimodule of `F_i` out of `Λ_λ` (`k[y]/(y^2)`) is nonzero.
Catalogue: qt-def-bimodules-defining-the-1-morphism-action-of-g. -/
theorem nontrivial_quiverFlagBimoduleF_self [Nontrivial k]
    (hn : D.pairing (D.simpleCoroot i) lam = 2) :
    Nontrivial (QuiverFlagBimoduleF P lam i i 0) := by
  rw [QuiverFlagBimoduleF, zero_add]
  exact ⟨⟨_, 0, quiverFlagDot_ne_zero P lam i hn⟩⟩

/-- Non-degenerate: at `λ_i = 2` the left action `Λ_λ = k → F_i(Λ_λ) = k[y]/(y^2)` is injective.
Catalogue: qt-def-bimodules-defining-the-1-morphism-action-of-g. -/
theorem actionHom_injective [Nontrivial k] (hn : D.pairing (D.simpleCoroot i) lam = 2) :
    Function.Injective (QuiverFlagBimodule.actionHom P lam i (m₀ := 0) (m := 0)
      (m' := Pi.single i 1) le_sup_left inf_le_left le_sup_left) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨c, rfl⟩ := (algebraMap_bijective_of_nonneg P lam i (by rw [hn]; norm_num)).2 x
  rw [← Ideal.Quotient.mk_algebraMap] at hx
  have hx' := Ideal.Quotient.eq_zero_iff_mem.1 (show Ideal.Quotient.mk (Ideal.comap
    (alphabetAlgebra k (0 ⊔ Pi.single i 1) (0 ⊓ Pi.single i 1)).val
      (quiverFlagIdeal P lam i 0 ⊔ quiverFlagIdeal P lam i (Pi.single i 1)))
    (algebraMap k _ c) = 0 from hx)
  rw [Ideal.mem_comap] at hx'
  change (MvPolynomial.C c : MvPolynomial (I × ℕ) k) ∈ _ at hx'
  rw [quiverFlagIdeal_zero_of_nonneg P lam i (by rw [hn]; norm_num), bot_sup_eq] at hx'
  have hC := quiverFlagIdeal_single_self_le P lam i hn hx'
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hC
  have h0 := congrArg (MvPolynomial.coeff 0) hq
  rw [pow_two, ← mul_assoc, MvPolynomial.coeff_mul_X', MvPolynomial.coeff_C] at h0
  simp only [Finsupp.mem_support_iff, Finsupp.coe_zero, Pi.zero_apply, ne_eq, not_true_eq_false,
    if_false, if_true] at h0
  rw [← h0, map_zero]

/-! ### The dot of every colour -/

/-- `e_1(p_j)`, the sum of the variables of colour `j`, as an element of `Λ_µ`. -/
def eOne (j : I) (m : I → ℕ) : QuiverFlagAlgebra P lam i m :=
  Ideal.Quotient.mk _ ⟨∑ a ∈ Finset.range (m j), X (j, a), Algebra.mem_inf.2
    ⟨Subalgebra.sum_mem _ fun a ha => by
      rw [supported_eq_adjoin_X]
      exact Algebra.subset_adjoin ⟨(j, a), Finset.mem_range.1 ha, rfl⟩,
    Algebra.mem_iInf.2 fun π => Algebra.mem_iInf.2 fun hπ => by
      rw [AlgHom.mem_equalizer, AlgHom.id_apply, map_sum]
      simp only [rename_X]
      refine (π j).sum_comp (Finset.range (m j)) (fun a => (X (j, a) : MvPolynomial (I × ℕ) k))
        fun a ha => ?_
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra h
      exact ha (hπ j a (not_lt.1 h))⟩⟩

/-- Every functor `F_j` carries a dot, and the dot is the new variable of colour `j`: the two
actions of `e_1` of that colour on the bimodule of `F_j` differ by it, since
`e_1(p_j, p_{j,m_j+1}) = e_1(p_j) + p_{j,m_j+1}`. -/
theorem actionHom_eOne_eq_add_quiverFlagDot (j : I) (m : I → ℕ) :
    QuiverFlagBimodule.actionHom P lam i (m₀ := m + Pi.single j 1) (m := m)
        (m' := m + Pi.single j 1) le_sup_right inf_le_right le_sup_right
        (eOne P lam i j (m + Pi.single j 1)) =
      QuiverFlagBimodule.actionHom P lam i (m₀ := m) (m := m) (m' := m + Pi.single j 1)
        le_sup_left inf_le_left le_sup_left (eOne P lam i j m) +
      quiverFlagDot P lam i j m (m + Pi.single j 1) (m j) (by simp) (by simp) := by
  refine (congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_)).trans (map_add _ _ _)
  show ∑ a ∈ Finset.range ((m + Pi.single j 1 : I → ℕ) j), (X (j, a) : MvPolynomial (I × ℕ) k) =
    ∑ a ∈ Finset.range (m j), X (j, a) + X (j, m j)
  rw [Pi.add_apply, Pi.single_eq_same, Finset.sum_range_succ]

/-- For a colour `j ≠ i` the bimodule of `F_j` out of `Λ_λ` is the polynomial ring in the dot, so
no power of the dot vanishes. For `j = i` see `quiverFlagDot_pow_eq_zero`. -/
theorem quiverFlagDot_pow_ne_zero_of_ne [Nontrivial k] {j : I} (hij : i ≠ j)
    (h : 0 ≤ D.pairing (D.simpleCoroot i) lam) (n : ℕ) :
    quiverFlagDot P lam i j 0 (Pi.single j 1) 0 (by simp) (by simp) ^ n ≠ 0 := by
  unfold quiverFlagDot
  rw [← map_pow, Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap,
    quiverFlagIdeal_zero_of_nonneg P lam i h, quiverFlagIdeal_single_ne P lam i hij h, sup_bot_eq,
    Ideal.mem_bot]
  change (X (j, 0) : MvPolynomial (I × ℕ) k) ^ n ≠ 0
  rw [X_pow_eq_monomial, Ne, monomial_eq_zero]
  exact one_ne_zero

/-- For a colour `j ≠ i` the dot of `F_j` is not the zero 2-morphism: its component at the free
module `Λ_λ` sends `1 ⊗ 1` to `p_{j,1} ⊗ 1 ≠ 0`. -/
theorem quiverFlagDotNatTrans_app_ne_zero_of_ne [Nontrivial k] {j : I} (hij : i ≠ j)
    (h : 0 ≤ D.pairing (D.simpleCoroot i) lam) :
    (quiverFlagDotNatTrans P lam i j 0 (Pi.single j 1) 0 (by simp) (by simp)).app
      (ModuleCat.of (QuiverFlagAlgebra P lam i 0) (QuiverFlagAlgebra P lam i 0)) ≠ 0 := by
  intro h0
  let R := QuiverFlagAlgebra P lam i 0
  let B := QuiverFlagBimodule P lam i 0 (Pi.single j 1)
  let f : R →+* B := QuiverFlagBimodule.actionHom P lam i (m₀ := 0) (m := 0)
    (m' := Pi.single j 1) le_sup_left inf_le_left le_sup_left
  let _ : Module R B := Module.compHom B f
  let x : TensorProduct R B R := TensorProduct.tmul R (1 : B) (1 : R)
  have h2 : ((quiverFlagDotNatTrans P lam i j 0 (Pi.single j 1) 0 (by simp)
      (by simp)).app (ModuleCat.of R R)).hom x = (0 : TensorProduct R B R) := by
    rw [h0]; rfl
  have h3 : ((quiverFlagDotNatTrans P lam i j 0 (Pi.single j 1) 0 (by simp)
      (by simp)).app (ModuleCat.of R R)).hom x =
      TensorProduct.tmul R
        (quiverFlagDot P lam i j 0 (Pi.single j 1) 0 (by simp) (by simp) * 1 : B)
        (1 : R) := rfl
  have h4 := congrArg (TensorProduct.rid R B) (h3.symm.trans h2)
  rw [TensorProduct.rid_tmul, LinearEquiv.map_zero, one_smul, mul_one] at h4
  exact quiverFlagDot_pow_ne_zero_of_ne P lam i hij h 1 ((pow_one _).trans h4)

end General

/-- For `SL₂ × SL₂`, with the quiver flag category built at the first colour, the functor `F` of
the second colour has a dot, and it is not zero. -/
theorem twoColours_quiverFlagDot_ne_zero :
    quiverFlagDot TwoColours.parameters (0 : Fin 2 → ℤ) 0 1 0 (Pi.single 1 1) 0 (by simp)
      (by simp) ≠ 0 := fun h =>
  quiverFlagDot_pow_ne_zero_of_ne TwoColours.parameters (0 : Fin 2 → ℤ) 0 (j := 1) (by decide)
    (by simp) 1 ((pow_one _).trans h)

/-- For `SL₂ × SL₂`, with the quiver flag category built at the first colour, the dot of the
functor `F` of the second colour is not the zero 2-morphism. -/
theorem twoColours_quiverFlagDotNatTrans_app_ne_zero :
    (quiverFlagDotNatTrans TwoColours.parameters (0 : Fin 2 → ℤ) 0 1 0 (Pi.single 1 1) 0
      (by simp) (by simp)).app
      (ModuleCat.of (QuiverFlagAlgebra TwoColours.parameters (0 : Fin 2 → ℤ) 0 0)
        (QuiverFlagAlgebra TwoColours.parameters (0 : Fin 2 → ℤ) 0 0)) ≠ 0 :=
  quiverFlagDotNatTrans_app_ne_zero_of_ne TwoColours.parameters (0 : Fin 2 → ℤ) 0 (by decide)
    (by simp)

end KLR.QuiverFlagSanity

namespace KLR.QuiverFlagSanity

/-- At `SL₂`, `⟨α^∨, 2⟩ = 2`. -/
theorem pairing_two : rootDatumSL₂.pairing (rootDatumSL₂.simpleCoroot 0) (2 : ℤ) = 2 := by
  simp [rootDatumSL₂]

/-- At `λ = 2`, `m = 1`, `γ_µ(x_1) = e_1(p) = p`, and `p ≠ 0` in `Λ_µ = k[p]/(p^2)`: rules out the
zero value on the generator `x_1`.
Catalogue: qt-def-the-algebra-quiver-flag-category. -/
theorem gamma_X_inl_eq_and_ne_zero :
    QuiverFlagAlgebra.gamma qParams (2 : ℤ) 0 (fun _ => 1) (X (Sum.inl 0)) =
        Ideal.Quotient.mk _ pOne ∧
      QuiverFlagAlgebra.gamma qParams (2 : ℤ) 0 (fun _ => 1) (X (Sum.inl 0)) ≠ 0 := by
  have heq : QuiverFlagAlgebra.gamma qParams (2 : ℤ) 0 (fun _ => 1) (X (Sum.inl 0)) =
      Ideal.Quotient.mk _ pOne := by
    simp only [QuiverFlagAlgebra.gamma, AlgHom.comp_apply, aeval_X, Sum.elim_inl]
    rw [Ideal.Quotient.mkₐ_eq_mk]
    refine congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_)
    simp [pOne, esymm, Finset.powersetCard_one]
  refine ⟨heq, ?_⟩
  rw [heq, Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap]
  intro hX
  change (X (0, 0) : MvPolynomial (Fin 1 × ℕ) ℚ) ∈
    quiverFlagIdeal qParams (2 : ℤ) 0 (fun _ => 1) at hX
  rw [show (fun _ : Fin 1 => (1 : ℕ)) = Pi.single 0 1 from
    funext fun j => by fin_cases j; simp] at hX
  have hX' := quiverFlagIdeal_single_self_le qParams (2 : ℤ) 0 pairing_two hX
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hX'
  have := congrArg (MvPolynomial.coeff (Finsupp.single (0, 0) 1)) hq
  rw [show q * X (0, 0) ^ 2 = X (0, 0) * (X (0, 0) * q) by ring, MvPolynomial.coeff_X_mul',
    MvPolynomial.coeff_X_mul'] at this
  simp at this

/-- (3.17) on `E_i` into `Λ_λ`, `λ = 2`: the dot `p_{i,1}` on the bimodule `(δ_i, 0)` is nonzero.
Catalogue: qt-def-action-of-2-morphisms-under-g. -/
theorem quiverFlagDot_single_zero_ne_zero :
    quiverFlagDot qParams (2 : ℤ) 0 0 (Pi.single 0 1) 0 0 (by simp) (by simp) ≠ 0 := by
  unfold quiverFlagDot
  rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap,
    quiverFlagIdeal_zero_of_nonneg qParams (2 : ℤ) 0 (by rw [pairing_two]; norm_num),
    sup_bot_eq]
  intro hX
  have hX' := quiverFlagIdeal_single_self_le qParams (2 : ℤ) 0 pairing_two hX
  change (X (0, 0) : MvPolynomial (Fin 1 × ℕ) ℚ) ∈ _ at hX'
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hX'
  have := congrArg (MvPolynomial.coeff (Finsupp.single (0, 0) 1)) hq
  rw [show q * X (0, 0) ^ 2 = X (0, 0) * (X (0, 0) * q) by ring, MvPolynomial.coeff_X_mul',
    MvPolynomial.coeff_X_mul'] at this
  simp at this

/-- The bimodule `(δ_i, 0)` of `E_i` into `Λ_λ`, `λ = 2`, is nonzero. -/
theorem nontrivial_quiverFlagBimodule_single_zero :
    Nontrivial (QuiverFlagBimodule qParams (2 : ℤ) 0 (Pi.single 0 1) 0) :=
  ⟨⟨_, 0, quiverFlagDot_single_zero_ne_zero⟩⟩

/-- At `λ = 2` the bimodule `Λ̇_{µ+α_i;i}` of `E_i : Λ_{λ-α_i}-mod → Λ_λ-mod` is `k[y]/(y^2) ≠ 0`
(rules out the zero ring).
Catalogue: qt-def-bimodules-defining-the-1-morphism-action-of-g. -/
theorem nontrivial_quiverFlagBimoduleE : Nontrivial (QuiverFlagBimoduleE qParams (2 : ℤ) 0 0) := by
  unfold QuiverFlagBimoduleE
  rw [zero_add]
  exact nontrivial_quiverFlagBimodule_single_zero

/-- At `λ = 2`, `F_i` sends the free module `Λ_λ = k` to `k[y]/(y^2) ≠ 0`: the functor is not the
zero functor.
Catalogue: qt-def-bimodules-defining-the-1-morphism-action-of-g. -/
theorem nontrivial_quiverFlagFunctor_obj :
    Nontrivial ((quiverFlagFunctor qParams (2 : ℤ) 0 0 (Pi.single 0 1)).obj
      (ModuleCat.of (QuiverFlagAlgebra qParams (2 : ℤ) 0 0)
        (QuiverFlagAlgebra qParams (2 : ℤ) 0 0))) := by
  let R := QuiverFlagAlgebra qParams (2 : ℤ) 0 0
  let B := QuiverFlagBimodule qParams (2 : ℤ) 0 0 (Pi.single 0 1)
  let f : R →+* B := QuiverFlagBimodule.actionHom qParams (2 : ℤ) 0 (m₀ := 0) (m := 0)
    (m' := Pi.single 0 1) le_sup_left inf_le_left le_sup_left
  letI : Module R B := Module.compHom B f
  have : Nontrivial B := ⟨⟨_, 0, quiverFlagDot_ne_zero qParams (2 : ℤ) 0 pairing_two⟩⟩
  exact (TensorProduct.rid R B).toEquiv.nontrivial

/-- At `λ = 2`, `F_i = quiverFlagF` sends `Λ_λ = k` to `k[y]/(y^2) ≠ 0`: not the zero functor.
Catalogue: qt-def-bimodules-defining-the-1-morphism-action-of-g. -/
theorem nontrivial_quiverFlagF_obj :
    Nontrivial ((quiverFlagF qParams (2 : ℤ) 0 0 0).obj
      (ModuleCat.of (QuiverFlagAlgebra qParams (2 : ℤ) 0 0)
        (QuiverFlagAlgebra qParams (2 : ℤ) 0 0))) := by
  unfold quiverFlagF
  rw [zero_add]
  exact nontrivial_quiverFlagFunctor_obj

/-- At `λ = 2`, `E_i = quiverFlagE` sends the free module `Λ_{λ-α_i}` to the nonzero bimodule
`Λ̇_{λ;i} = k[y]/(y^2)`: not the zero functor.
Catalogue: qt-def-bimodules-defining-the-1-morphism-action-of-g. -/
theorem nontrivial_quiverFlagE_obj :
    Nontrivial ((quiverFlagE qParams (2 : ℤ) 0 0).obj
      (ModuleCat.of (QuiverFlagAlgebra qParams (2 : ℤ) 0 (0 + Pi.single 0 1))
        (QuiverFlagAlgebra qParams (2 : ℤ) 0 (0 + Pi.single 0 1)))) := by
  unfold quiverFlagE
  rw [zero_add]
  let R := QuiverFlagAlgebra qParams (2 : ℤ) 0 (Pi.single 0 1)
  let B := QuiverFlagBimodule qParams (2 : ℤ) 0 (Pi.single 0 1) 0
  let f : R →+* B := QuiverFlagBimodule.actionHom qParams (2 : ℤ) 0 (m₀ := Pi.single 0 1)
    (m := Pi.single 0 1) (m' := 0) le_sup_left inf_le_left le_sup_left
  letI : Module R B := Module.compHom B f
  have : Nontrivial B := nontrivial_quiverFlagBimodule_single_zero
  exact (TensorProduct.rid R B).toEquiv.nontrivial

/-- At `λ = 2` the dot on `F_i(Λ_λ) = k[y]/(y^2)` is not the zero 2-morphism: its component at
`Λ_λ` sends `1 ⊗ 1` to `y ⊗ 1 ≠ 0`.
Catalogue: qt-def-action-of-2-morphisms-under-g. -/
theorem quiverFlagDotNatTrans_app_ne_zero :
    (quiverFlagDotNatTrans qParams (2 : ℤ) 0 0 0 (Pi.single 0 1) 0 (by simp) (by simp)).app
      (ModuleCat.of (QuiverFlagAlgebra qParams (2 : ℤ) 0 0)
        (QuiverFlagAlgebra qParams (2 : ℤ) 0 0)) ≠ 0 := by
  intro h
  let R := QuiverFlagAlgebra qParams (2 : ℤ) 0 0
  let B := QuiverFlagBimodule qParams (2 : ℤ) 0 0 (Pi.single 0 1)
  let f : R →+* B := QuiverFlagBimodule.actionHom qParams (2 : ℤ) 0 (m₀ := 0) (m := 0)
    (m' := Pi.single 0 1) le_sup_left inf_le_left le_sup_left
  letI : Module R B := Module.compHom B f
  let x : TensorProduct R B R := TensorProduct.tmul R (1 : B) (1 : R)
  have h2 : ((quiverFlagDotNatTrans qParams (2 : ℤ) 0 0 0 (Pi.single 0 1) 0 (by simp)
      (by simp)).app (ModuleCat.of R R)).hom x = (0 : TensorProduct R B R) := by
    rw [h]; rfl
  have h3 : ((quiverFlagDotNatTrans qParams (2 : ℤ) 0 0 0 (Pi.single 0 1) 0 (by simp)
      (by simp)).app (ModuleCat.of R R)).hom x =
      TensorProduct.tmul R
        (quiverFlagDot qParams (2 : ℤ) 0 0 0 (Pi.single 0 1) 0 (by simp) (by simp) * 1 : B)
        (1 : R) := rfl
  have h4 := congrArg (TensorProduct.rid R B) (h3.symm.trans h2)
  rw [TensorProduct.rid_tmul, LinearEquiv.map_zero, one_smul, mul_one] at h4
  exact quiverFlagDot_ne_zero qParams (2 : ℤ) 0 pairing_two h4

end KLR.QuiverFlagSanity

namespace QParametersSanity

namespace NonSymmetric

open MvPolynomial

noncomputable section

theorem cartan_diag (i : Fin 2) : (!![2, -1; -2, 2] : Matrix (Fin 2) (Fin 2) ℤ) i i = 2 := by
  fin_cases i <;> simp

theorem cartan_nonpos (i j : Fin 2) (hij : i ≠ j) :
    (!![2, -1; -2, 2] : Matrix (Fin 2) (Fin 2) ℤ) i j ≤ 0 := by
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

theorem cartan_eq_zero_iff (i j : Fin 2) :
    (!![2, -1; -2, 2] : Matrix (Fin 2) (Fin 2) ℤ) i j = 0 ↔
      (!![2, -1; -2, 2] : Matrix (Fin 2) (Fin 2) ℤ) j i = 0 := by
  fin_cases i <;> fin_cases j <;> simp

theorem cartan : (!![2, -1; -2, 2] : Matrix (Fin 2) (Fin 2) ℤ).IsGeneralizedCartan :=
  ⟨cartan_diag, cartan_nonpos, cartan_eq_zero_iff⟩

/-- The simple roots: the columns of the Cartan matrix, `α₀ = (2, -2)` and `α₁ = (-1, 2)`. -/
def simpleRoot : Fin 2 → (Fin 2 → ℤ) := ![![2, -2], ![-1, 2]]

/-- The simple coroots: the coordinate functionals. -/
def simpleCoroot : Fin 2 → Module.Dual ℤ (Fin 2 → ℤ) := fun i => LinearMap.proj i

theorem simpleRoot_0_0 : simpleRoot 0 0 = 2 := rfl
theorem simpleRoot_0_1 : simpleRoot 0 1 = -2 := rfl
theorem simpleRoot_1_0 : simpleRoot 1 0 = -1 := rfl
theorem simpleRoot_1_1 : simpleRoot 1 1 = 2 := rfl

theorem injective_simpleRoot : Function.Injective simpleRoot := by
  intro i j h
  have h0 := congrFun h 0
  fin_cases i <;> fin_cases j <;> simp [simpleRoot] at h0 ⊢

theorem injective_simpleCoroot : Function.Injective simpleCoroot := by
  intro i j h
  have h0 := LinearMap.congr_fun h ![1, 0]
  fin_cases i <;> fin_cases j <;> simp [simpleCoroot] at h0 ⊢

theorem pairing_simpleCoroot_simpleRoot (i j : Fin 2) :
    (LinearMap.id : Module.Dual ℤ (Fin 2 → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin 2 → ℤ))
      (simpleCoroot i) (simpleRoot j) = (!![2, -1; -2, 2] : Matrix (Fin 2) (Fin 2) ℤ) i j := by
  fin_cases i <;> fin_cases j <;> simp [simpleRoot, simpleCoroot]

/-- The root datum: `X = ℤ²`, `Y` its dual, with the evaluation pairing. -/
def D : (!![2, -1; -2, 2] : Matrix (Fin 2) (Fin 2) ℤ).RootDatum (Fin 2 → ℤ)
    (Module.Dual ℤ (Fin 2 → ℤ)) where
  isGeneralizedCartan := cartan
  free_X := inferInstance
  finite_X := inferInstance
  free_Y := inferInstance
  finite_Y := inferInstance
  pairing := LinearMap.id
  isPerfPair := inferInstance
  simpleRoot := simpleRoot
  simpleCoroot := simpleCoroot
  injective_simpleRoot := injective_simpleRoot
  injective_simpleCoroot := injective_simpleCoroot
  pairing_simpleCoroot_simpleRoot := pairing_simpleCoroot_simpleRoot

/-- The symmetrized form, with Gram matrix `[[2, 1], [1, 1]]` in the standard basis of `ℤ²`. -/
def form : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) →ₗ[ℤ] ℚ :=
  LinearMap.mk₂ ℤ (fun μ ν => (2 * μ 0 * ν 0 + μ 0 * ν 1 + μ 1 * ν 0 + μ 1 * ν 1 : ℚ))
    (by intro a b c; simp only [Pi.add_apply, Int.cast_add]; ring)
    (by intro a b c; simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, zsmul_eq_mul]; ring)
    (by intro a b c; simp only [Pi.add_apply, Int.cast_add]; ring)
    (by intro a b c; simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, zsmul_eq_mul]; ring)

theorem form_apply (μ ν : Fin 2 → ℤ) :
    form μ ν = (2 * μ 0 * ν 0 + μ 0 * ν 1 + μ 1 * ν 0 + μ 1 * ν 1 : ℚ) := rfl

/-- `⟨α₀, μ⟩ = 2 μ₀`. -/
theorem form_root0 (μ : Fin 2 → ℤ) : form (simpleRoot 0) μ = 2 * (μ 0 : ℚ) := by
  rw [form_apply, simpleRoot_0_0, simpleRoot_0_1]
  push_cast
  ring

/-- `⟨α₁, μ⟩ = μ₁`. -/
theorem form_root1 (μ : Fin 2 → ℤ) : form (simpleRoot 1) μ = (μ 1 : ℚ) := by
  rw [form_apply, simpleRoot_1_0, simpleRoot_1_1]
  push_cast
  ring

theorem form_00 : form (simpleRoot 0) (simpleRoot 0) = 4 := by
  rw [form_root0, simpleRoot_0_0]
  norm_num

theorem form_01 : form (simpleRoot 0) (simpleRoot 1) = -2 := by
  rw [form_root0, simpleRoot_1_0]
  norm_num

theorem form_10 : form (simpleRoot 1) (simpleRoot 0) = -2 := by
  rw [form_root1, simpleRoot_0_1]
  norm_num

theorem form_11 : form (simpleRoot 1) (simpleRoot 1) = 2 := by
  rw [form_root1, simpleRoot_1_1]
  norm_num

theorem form_symm (μ ν : Fin 2 → ℤ) : form μ ν = form ν μ := by
  rw [form_apply, form_apply]
  ring

theorem form_simpleRoot (i : Fin 2) (μ : Fin 2 → ℤ) :
    form (D.simpleRoot i) μ =
      form (D.simpleRoot i) (D.simpleRoot i) / 2 * D.pairing (D.simpleCoroot i) μ := by
  fin_cases i
  · change form (simpleRoot 0) μ = form (simpleRoot 0) (simpleRoot 0) / 2 * ((μ 0 : ℤ) : ℚ)
    rw [form_00, form_root0]
    norm_num
  · change form (simpleRoot 1) μ = form (simpleRoot 1) (simpleRoot 1) / 2 * ((μ 1 : ℤ) : ℚ)
    rw [form_11, form_root1]
    norm_num

theorem exists_form_simpleRoot_self (i : Fin 2) :
    ∃ d : ℕ, 0 < d ∧ form (D.simpleRoot i) (D.simpleRoot i) = 2 * d := by
  fin_cases i
  · refine ⟨2, two_pos, ?_⟩
    change form (simpleRoot 0) (simpleRoot 0) = 2 * ((2 : ℕ) : ℚ)
    rw [form_00]
    norm_num
  · refine ⟨1, one_pos, ?_⟩
    change form (simpleRoot 1) (simpleRoot 1) = 2 * ((1 : ℕ) : ℚ)
    rw [form_11]
    norm_num

/-- The symmetrized form of `D`, with `d₀ = 2` and `d₁ = 1`. -/
def S : D.SymmetrizedForm where
  form := form
  symm := form_symm
  form_simpleRoot := form_simpleRoot
  exists_form_simpleRoot_self := exists_form_simpleRoot_self

/-- The parameter polynomials `Q₀₁ = -u + v²`, `Q₁₀ = -v + u²`, `Q₀₀ = Q₁₁ = 0`. -/
def Q : Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℤ :=
  ![![0, C (-1) * X 0 + X 1 ^ 2], ![C (-1) * X 1 + X 0 ^ 2, 0]]

theorem Q_01 : Q 0 1 = C (-1) * X 0 + X 1 ^ 2 := rfl

theorem Q_self (i : Fin 2) : Q i i = 0 := by
  fin_cases i <;> rfl

theorem Q_swap (i j : Fin 2) : Q i j = rename (Equiv.swap (0 : Fin 2) 1) (Q j i) := by
  fin_cases i <;> fin_cases j <;> simp [Q]

/-- The only monomials of `-u + v²` are `u` and `v²`. -/
theorem mem_support_01 {m : Fin 2 →₀ ℕ}
    (hm : m ∈ (C (-1) * X 0 + X 1 ^ 2 : MvPolynomial (Fin 2) ℤ).support) :
    m = Finsupp.single 0 1 ∨ m = Finsupp.single 1 2 := by
  rw [mem_support_iff] at hm
  by_contra h
  rw [not_or] at h
  apply hm
  rw [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, if_neg (Ne.symm h.1), if_neg (Ne.symm h.2)]
  norm_num

/-- The only monomials of `-v + u²` are `v` and `u²`. -/
theorem mem_support_10 {m : Fin 2 →₀ ℕ}
    (hm : m ∈ (C (-1) * X 1 + X 0 ^ 2 : MvPolynomial (Fin 2) ℤ).support) :
    m = Finsupp.single 1 1 ∨ m = Finsupp.single 0 2 := by
  rw [mem_support_iff] at hm
  by_contra h
  rw [not_or] at h
  apply hm
  rw [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, if_neg (Ne.symm h.1), if_neg (Ne.symm h.2)]
  norm_num

theorem isHomogeneous (i j : Fin 2) (m : Fin 2 →₀ ℕ) (hm : m ∈ (Q i j).support) :
    S.form (D.simpleRoot i) (D.simpleRoot i) * m 0 +
      S.form (D.simpleRoot j) (D.simpleRoot j) * m 1 =
      -2 * S.form (D.simpleRoot i) (D.simpleRoot j) := by
  fin_cases i <;> fin_cases j
  · change m ∈ (0 : MvPolynomial (Fin 2) ℤ).support at hm
    rw [support_zero] at hm
    exact absurd hm (Finset.notMem_empty m)
  · change form (simpleRoot 0) (simpleRoot 0) * (m 0 : ℚ) +
      form (simpleRoot 1) (simpleRoot 1) * (m 1 : ℚ) = -2 * form (simpleRoot 0) (simpleRoot 1)
    rw [form_00, form_11, form_01]
    rcases mem_support_01 hm with rfl | rfl
    · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide)]
      norm_num
    · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide)]
      norm_num
  · change form (simpleRoot 1) (simpleRoot 1) * (m 0 : ℚ) +
      form (simpleRoot 0) (simpleRoot 0) * (m 1 : ℚ) = -2 * form (simpleRoot 1) (simpleRoot 0)
    rw [form_00, form_11, form_10]
    rcases mem_support_10 hm with rfl | rfl
    · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide)]
      norm_num
    · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide)]
      norm_num
  · change m ∈ (0 : MvPolynomial (Fin 2) ℤ).support at hm
    rw [support_zero] at hm
    exact absurd hm (Finset.notMem_empty m)

theorem isUnit_leading (i j : Fin 2) (hij : i ≠ j) :
    IsUnit ((Q i j).coeff (Finsupp.single 0
      (-(!![2, -1; -2, 2] : Matrix (Fin 2) (Fin 2) ℤ) i j).toNat)) := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · have h : (-(!![2, -1; -2, 2] : Matrix (Fin 2) (Fin 2) ℤ) 0 1).toNat = 1 := by decide
    change IsUnit ((C (-1) * X 0 + X 1 ^ 2 : MvPolynomial (Fin 2) ℤ).coeff (Finsupp.single 0
      (-(!![2, -1; -2, 2] : Matrix (Fin 2) (Fin 2) ℤ) 0 1).toNat))
    rw [h, coeff_add, coeff_C_mul, coeff_X, coeff_X_pow]
    simp [Finsupp.single_eq_single_iff]
  · have h : (-(!![2, -1; -2, 2] : Matrix (Fin 2) (Fin 2) ℤ) 1 0).toNat = 2 := by decide
    change IsUnit ((C (-1) * X 1 + X 0 ^ 2 : MvPolynomial (Fin 2) ℤ).coeff (Finsupp.single 0
      (-(!![2, -1; -2, 2] : Matrix (Fin 2) (Fin 2) ℤ) 1 0).toNat))
    rw [h, coeff_add, coeff_C_mul, coeff_X, coeff_X_pow]
    simp [Finsupp.single_eq_single_iff]
  · exact absurd rfl hij

/-- The admitted parameters. -/
def P : KLR.QParameters S ℤ where
  Q := Q
  Q_self := Q_self
  Q_swap := Q_swap
  isHomogeneous := isHomogeneous
  isUnit_leading := isUnit_leading

theorem refused (P : KLR.QParameters S ℤ) :
    P.Q 0 1 ≠ C 2 * X 0 + C 3 * X 1 ^ 2 := by
  intro hP
  have h := P.isUnit_leading 0 1 (by decide)
  have h1 : (-(!![2, -1; -2, 2] : Matrix (Fin 2) (Fin 2) ℤ) 0 1).toNat = 1 := by decide
  rw [hP, h1, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X_pow] at h
  simp [Finsupp.single_eq_single_iff] at h
  rw [Int.isUnit_iff] at h
  omega

end

end NonSymmetric

/-- Over `ℤ`, at the non-symmetric Cartan matrix `!![2, -1; -2, 2]`, there are a root datum and a
symmetrized form with a `KLR.QParameters` whose `Q 0 1` is `-u + v²`, and no `KLR.QParameters`
over them has `Q 0 1 = 2 u + 3 v²` (the coefficient `2` of `u` is not a unit of `ℤ`). One datum,
one admitted member, the refusal by the unit clause alone. -/
theorem exists_qParameters_nonSymmetric_and_refused :
    ∃ (X Y : Type) (_ : AddCommGroup X) (_ : AddCommGroup Y)
      (D : (!![2, -1; -2, 2] : Matrix (Fin 2) (Fin 2) ℤ).RootDatum X Y) (S : D.SymmetrizedForm),
      (∃ P : KLR.QParameters S ℤ,
          P.Q 0 1 = MvPolynomial.C (-1) * MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2) ∧
        ¬ ∃ P : KLR.QParameters S ℤ,
          P.Q 0 1 = MvPolynomial.C 2 * MvPolynomial.X 0 + MvPolynomial.C 3 * MvPolynomial.X 1 ^ 2 :=
  ⟨Fin 2 → ℤ, Module.Dual ℤ (Fin 2 → ℤ), inferInstance, inferInstance, NonSymmetric.D,
    NonSymmetric.S, ⟨NonSymmetric.P, NonSymmetric.Q_01⟩,
    fun ⟨P, hP⟩ => NonSymmetric.refused P hP⟩

end QParametersSanity
