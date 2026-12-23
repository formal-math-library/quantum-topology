/-
Tests for the published formula for Hitchin's connection.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Assembly.QuantumModuli
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.Coordinates
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.Existence
import Canon.Lemmas.FurtherNotions.HitchinOperator.RicciExists
import Canon.Lemmas.FurtherNotions.HitchinOperator.RicciPotential
import Canon.Lemmas.FurtherNotions.ThetaIdentification.GenusTwo
import Canon.Lemmas.QuantumRep.SUnCoprime
import Canon.Lemmas.StatementNotions.Manifold.PrequantumDisc.Potentials
import Canon.Lemmas.StatementNotions.PublishedOperators
import Canon.Lemmas.StatementNotions.PublishedPotentials
import Canon.QuantumRep.SUn.Prequantum.Sanity
import Canon.QuantumRep.SUn.Representation.Sanity
import Canon.StatementNotions.PublishedConnection
import Canon.Lemmas.Manifold.FrameCommutator
import Canon.Lemmas.FurtherNotions.HitchinOperator.Volume
import Canon.Lemmas.StatementNotions.Manifold.CircleBundleConnection
import Canon.QuantumRep.SUn.HitchinConnection.Sanity
import Canon.QuantumRep.SUn.Moduli.Sanity

/-!
# Tests for the published formula for Hitchin's connection

The unit disc with its area form has a trivial prequantum line bundle, a path of complex structures
and their Ricci potentials, and the operator of the formula is computed there on a section.  In
every prequantum line bundle sections are constant along the fibres, and the commutator of covariant
derivatives is `-√-1 kω`.

On the moduli space of flat `SU(n)`-connections the curvature form is the multiple
`4πn / gcd(n, d)` of the form of Atiyah and Bott.  The Ricci potentials have the constant
`gcd(n, d)` and no other.  The operators exist for coprime `n` and `d`, and in genus two the
formula determines them.
-/

noncomputable section

open FurtherTheory.Faithful FlatConnection Manifold MeasureTheory FurtherNotions.HitchinOperator
open FurtherNotions.ThetaIdentification QuantumRep.SUn QuantumRep.SUn.Prequantum.Sanity
open StatementNotions.PrequantumDisc
open scoped Manifold ContDiff MatrixGroups Real

namespace StatementNotions.PublishedConnection.Sanity

/-- The value of the formula for functions on the line, two vectors and a tensor that is not
symmetric. -/
theorem publishedFormulaValue_line :
    publishedFormulaValue (fun (s : ℝ → ℂ) p (v : ℝ) => (v : ℂ) * deriv s p) 2 3
      (fun (i j : Fin 2) q => if i = 0 ∧ j = 1 then (q : ℂ) else 0)
      (fun (i : Fin 2) (_ : ℝ) => if i = 0 then (1 : ℝ) else 3) ![5, 7] 11 (fun q => (q : ℂ)) 2 =
      19 / 10 := by
  have hd : deriv (fun q : ℝ => (q : ℂ)) = fun _ => 1 := by
    funext q
    exact (Complex.ofRealCLM.hasDerivAt (x := q)).deriv.trans (by simp)
  have h3 : deriv (fun q : ℝ => (q : ℂ) * 3) 2 = 3 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (2 : ℝ))).mul_const (3 : ℂ)).deriv
  simp [publishedFormulaValue, Fin.sum_univ_two, hd, h3]
  norm_num

/-! ### The unit disc -/

/-- The trivial prequantum line bundle of the unit disc with the area form. -/
def discBundle : PrequantumCircleBundle (𝓡 2) disc (𝓡 3) total where
  form := form
  free := free
  contMDiff_rotation := contMDiff_rotation
  proj := proj
  surjective_proj := surjective_proj
  proj_eq_iff := proj_eq_iff
  contMDiff_proj := contMDiff_proj
  surjective_mfderiv_proj := surjective_mfderiv_proj
  θ := oneForm coef
  contMDiff_θ := fun _ hX => contMDiff_oneForm hX contDiffOn_coef
  θ_vertical := form_vertical
  θ_invariant := form_invariant
  curvature := fun _ _ hX hY p => (curvature hX hY p).trans <|
    (neg_mul (2 * π) _).trans (congrArg Neg.neg (mul_div_cancel₀ _ Real.two_pi_pos.ne')) |>.symm

theorem isSmoothSection_disc (k : ℕ+) : discBundle.IsSmoothSection k (unitSection k) :=
  ⟨contMDiff_unitSection k, unitSection_smul k⟩

theorem dproj_lift (p : total) (i : Fin 2) :
    discBundle.dproj p (lift i p.1) = EuclideanSpace.single i 1 :=
  (congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) => T (lift i p.1))
    (mfderiv_proj p)).trans (fderiv_projMap_lift p.2 i)

/-- The complex structures `J t` of the disc have the Ricci potentials `potential n t`. -/
theorem arePublishedPotentials_disc (n : ℕ) :
    ArePublishedPotentials discBundle.form n (fun t _ => J t) (potential n) :=
  exists_isRicciPotential n

/-- A Hamiltonian decomposition of Hitchin's tensor on the disc. -/
theorem isHamiltonianDecomposition_disc
    {G : disc → LinearMap.BilinForm ℂ (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)}
    (hG : ∀ m, IsContractedBivector (J 0) shear (complexCovector area.flip) (G m)) (p : total) :
    discBundle.IsHamiltonianDecomposition G p (fun i j _ => -tensorCoef i j) hamiltonian
      fun i q => lift i q.1 := by
  refine ⟨fun i j => contMDiff_const, contMDiff_hamiltonian, .of_forall fun q i => ?_,
    .of_forall fun q => ?_⟩
  · rw [dproj_lift]
    exact area_single (proj q) i
  · simp only [dproj_lift]
    exact isBivectorDecomposition_neg (isBivectorDecomposition
      ((isContractedBivector_flip_iff fun v w => by
        simp only [PrequantumDisc.area_apply]
        ring).1 (hG _)))

/-- **The operator on the disc** exists, and it is computed on the section of constant length: at
the point with the coordinates `a` and `b` it multiplies the section by the number on the right. -/
theorem exists_isPublishedFormula_disc (n : ℕ) (k : ℕ+) : ∃ u,
    IsPublishedFormula discBundle n k (fun t _ => J t) (potential n) id 0 u ∧
      ∀ p : total, letI a : ℝ := (proj p).1 0
        letI b : ℝ := (proj p).1 1
        u (unitSection k) p = k * (1 - k * a ^ 2 + 2 * n * a * (a - Complex.I * b) -
          n * (a ^ 2 - b ^ 2)) / (2 * (k + n)) * unitSection k p := by
  obtain ⟨u, hu⟩ := discBundle.exists_isPublishedFormula k (arePublishedPotentials_disc n)
    (c := id) (t := 0) (J' := fun _ => shear) (F' := fun m => -n * (m.1 0 ^ 2 - m.1 1 ^ 2))
    (fun _ => hasDerivAt_J) (hasDerivAt_potential n)
  refine ⟨u, hu, fun p => ?_⟩
  obtain ⟨-, J', F', G, hJ, hF, hG, h⟩ := hu
  obtain rfl : J' = fun _ => shear := funext₂ fun m Y =>
    HasDerivAt.unique (F := EuclideanSpace ℝ (Fin 2)) (hJ m Y) (hasDerivAt_J Y)
  have hF' : ∀ m, F' m = -n * (m.1 0 ^ 2 - m.1 1 ^ 2) := fun m =>
    (hF m).unique (hasDerivAt_potential n m)
  have h1 : discBundle.cov k = covDeriv (𝓡 3) (oneForm coef) k := rfl
  have h2 : ∀ i : Fin 2, (mvfderiv (𝓡 2) (potential n (id 0)) (discBundle.proj p) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (discBundle.dproj p (lift i p.1)) = -n * (proj p).1 i :=
    fun i => (congrArg _ (dproj_lift p i)).trans (mvfderiv_potential n _ i)
  have h3 := h _ (isSmoothSection_disc k) p 2 _ _ _ (isHamiltonianDecomposition_disc hG p)
  rw [hF', h1, publishedFormulaValue] at h3
  simp only [covDeriv_covDeriv_unitSection] at h3
  simp only [covDeriv_unitSection, h2] at h3
  rw [h3]
  have h4 : ∀ i, projMap p.1 i = (proj p).1 i := fun _ => rfl
  have h5 : discBundle.proj p = proj p := rfl
  simp only [Fin.sum_univ_two, tensorCoef, potentialForm, h4, h5, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination ((-k + k ^ 2 * ((proj p).1 0 : ℂ) ^ 2 - 2 * n * k * ((proj p).1 0 : ℂ) ^ 2) *
    unitSection k p / (2 * (k + n))) * Complex.I_mul_I

/-! ### Prequantum line bundles -/

section PrequantumCircleBundle

variable {E H E' H' : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {P : Type} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' ∞ P]
  (L : PrequantumCircleBundle I M I' P) {k : ℕ+} {s : P → ℂ}

/-- A section has no derivative along the fibres. -/
theorem cov_fibre (hs : L.IsSmoothSection k s) (p : P) : letI := L.action
    L.cov k s p (mfderiv 𝓘(ℝ) I' (fun t : ℝ => Circle.exp t • p) 0 (1 : ℝ)) = 0 := by
  let := L.action
  have h0 : Circle.exp (0 : ℝ) • p = p := by rw [Circle.exp_zero, one_smul]
  have hp : HasMFDerivAt 𝓘(ℝ) I' (fun t : ℝ => Circle.exp t • p) 0
      (mfderiv 𝓘(ℝ) I' (fun t : ℝ => Circle.exp t • p) 0) :=
    ((L.contMDiff_rotation.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have hsp : HasMFDerivAt I' 𝓘(ℝ, ℂ) s (Circle.exp (0 : ℝ) • p) (mfderiv I' 𝓘(ℝ, ℂ) s p) := by
    rw [h0]
    exact (hs.1.mdifferentiableAt (by simp)).hasMFDerivAt
  have h1 : HasFDerivAt (𝕜 := ℝ) (E := ℝ) (F := ℂ) (s ∘ fun t : ℝ => Circle.exp t • p) _ 0 :=
    (hsp.comp (0 : ℝ) hp).hasFDerivAt
  have h2 : (s ∘ fun t : ℝ => Circle.exp t • p) =
      fun t : ℝ => Complex.exp (-((k : ℕ) * Complex.I) * t) * s p := funext fun t => by
    have h3 := hs.2 (Circle.exp t) p
    rw [Circle.coe_exp, ← Complex.exp_nat_mul] at h3
    rw [Function.comp_apply, ← h3, mul_left_comm, ← Complex.exp_add,
      show -((k : ℕ) * Complex.I) * t + (k : ℕ) * (t * Complex.I) = 0 by ring, Complex.exp_zero,
      mul_one]
  have h4 : HasDerivAt (fun t : ℝ => Complex.exp (-((k : ℕ) * Complex.I) * t) * s p)
      (-((k : ℕ) * Complex.I) * s p) 0 := by
    refine (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul
      (-((k : ℕ) * Complex.I))).cexp.mul_const (s p)).congr_deriv ?_
    simp
  rw [h2] at h1
  have h5 : (id (mfderiv I' 𝓘(ℝ, ℂ) s p
      (mfderiv 𝓘(ℝ) I' (fun t : ℝ => Circle.exp t • p) 0 (1 : ℝ))) : ℂ) =
      -((k : ℕ) * Complex.I) * s p := h1.hasDerivAt.unique h4
  have h6 := L.θ_vertical p
  refine (congrArg₂ (fun (x : ℂ) (y : ℝ) => x + ((k : ℕ) * y : ℝ) * Complex.I * s p) h5 h6).trans ?_
  push_cast
  ring

/-- **The curvature** of the connection on `L ^ k` is `-√-1 kω`. -/
theorem cov_curvature [FiniteDimensional ℝ E'] [BoundarylessManifold I' P]
    (hs : L.IsSmoothSection k s) {X Y : Π p : P, TangentSpace I' p}
    (hX : ContMDiff I' I'.tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle I' P)))
    (hY : ContMDiff I' I'.tangent ∞ (fun p => (⟨p, Y p⟩ : TangentBundle I' P))) (p : P) :
    L.cov k (fun q => L.cov k s q (Y q)) p (X p) - L.cov k (fun q => L.cov k s q (X q)) p (Y p) -
        L.cov k s p (VectorField.mlieBracket I' X Y p) =
      -Complex.I * (k * L.form (L.proj p) (L.dproj p (X p)) (L.dproj p (Y p))) * s p := by
  refine (covDeriv_commutator L.contMDiff_θ L.curvature k hs.1 hX hY p).trans ?_
  have h1 : ∀ x : ℝ, -((2 * π * (k : ℕ) * (x / (2 * π)) : ℝ) : ℂ) * Complex.I * s p =
      -Complex.I * (k * x) * s p := fun x => by
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp
  exact h1 _

end PrequantumCircleBundle

/-! ### Ricci potentials -/

/-- **The average of a Ricci potential is zero**: no constant other than zero can be added. -/
theorem eq_zero_of_arePublishedPotentials_add {E H : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
    [TopologicalSpace M] [LindelofSpace M] [Nonempty M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] {𝒯 : Type} [Nonempty 𝒯] {n : ℕ}
    {Ω : Π m : M, TangentSpace I m →L[ℝ] TangentSpace I m →L[ℝ] ℝ}
    {J : 𝒯 → Π m : M, TangentSpace I m →L[ℝ] TangentSpace I m} {F : 𝒯 → M → ℝ} {a : ℝ}
    (hF : ArePublishedPotentials Ω n J F)
    (hF' : ArePublishedPotentials Ω n J fun σ m => F σ m + a) : a = 0 := by
  obtain ⟨σ⟩ := ‹Nonempty 𝒯›
  obtain ⟨K, vol, _, -, hi, hp⟩ := hF σ
  obtain ⟨_, vol', _, -, hi', hp'⟩ := hF' σ
  have h0 := hp'.integral_eq_zero
  rw [liouvilleMeasure_eq vol' vol] at hi' h0
  have h1 : Integrable (fun _ : M => a) vol.μ :=
    (hi'.sub hi).congr (.of_forall fun m => add_sub_cancel_left (F σ m) a)
  rw [integral_add hi h1, hp.integral_eq_zero, zero_add, integral_const, smul_eq_mul] at h0
  by_contra ha
  have := (integrable_const_iff.1 h1).resolve_left ha
  exact measure_univ_ne_zero_of_symplecticForm K.symplecticForm_apply vol
    ((measureReal_eq_zero_iff).1 ((mul_eq_zero.1 h0).resolve_right ha))

/-! ### The moduli space -/

section Moduli

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)

/-- The symplectic form of Atiyah and Bott on the moduli space. -/
def atiyahBottForm (m : irreducibleModuli g n d) : letI := Q.charted
    TangentSpace (𝓡 (moduliDim g n)) m →L[ℝ] TangentSpace (𝓡 (moduliDim g n)) m →L[ℝ] ℝ :=
  letI := Q.charted
  (2 * ampleMultiple n d : ℝ)⁻¹ • Q.symplecticForm m

/-- Its values on the velocities of curves of representations. -/
theorem atiyahBottForm_eq (γ γ' : ℝ → IrreducibleRep g n d) (hγ : IsSmoothRepCurve γ)
    (hγ' : IsSmoothRepCurve γ') (h : γ 0 = γ' 0) : letI := Q.charted
    atiyahBottForm Q (γ 0).toModuli
        (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0 (1 : ℝ))
        (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ' t).toModuli) 0 (1 : ℝ) :
          EuclideanSpace ℝ (Fin (moduliDim g n))) =
      atiyahBottPairing (hγ.velocityCocycle rfl) (hγ'.velocityCocycle h.symm) := by
  have h1 : (2 * ampleMultiple n d : ℝ) ≠ 0 := by
    have := ampleMultiple_pos (d := d) Q.rank_pos
    positivity
  exact (congrArg ((2 * ampleMultiple n d : ℝ)⁻¹ * ·) (Q.symplecticForm_eq γ γ' hγ hγ' h)).trans
    (inv_mul_cancel_left₀ h1 _)

/-- **The curvature form of `L`** is `4πn / gcd(n, d)` times the form of Atiyah and Bott. -/
theorem form_prequantumCircleBundle : letI := Q.charted
    (prequantumCircleBundle Q).form = (4 * π * ampleMultiple n d : ℝ) • atiyahBottForm Q := by
  let := Q.charted
  have h1 : (ampleMultiple n d : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (ampleMultiple_pos (d := d) Q.rank_pos).ne'
  funext m
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  change 2 * π * Q.form m v w =
    4 * π * ampleMultiple n d * ((2 * ampleMultiple n d : ℝ)⁻¹ * Q.form m v w)
  field_simp
  ring

/-- No other multiple is. -/
theorem form_prequantumCircleBundle_eq_iff (hn : 2 ≤ n) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) (ρ : IrreducibleRep g n d) (c : ℝ) : letI := Q.charted
    (prequantumCircleBundle Q).form = c • atiyahBottForm Q ↔ c = 4 * π * (n / n.gcd d.val : ℕ) := by
  let := Q.charted
  rw [form_prequantumCircleBundle]
  refine ⟨fun h1 => ?_, fun h1 => h1 ▸ rfl⟩
  have h2 : 0 < moduliDim g n := by
    have h3 : 0 < n ^ 2 - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow two_ne_zero hn)
    have h4 := Nat.sub_pos_of_lt (Nat.lt_of_succ_le Q.two_le_genus)
    unfold moduliDim
    positivity
  have h3 : (EuclideanSpace.single ⟨0, h2⟩ 1 : EuclideanSpace ℝ (Fin (moduliDim g n))) ≠ 0 := by
    simp
  have h4 := omega_positive Q h hh ρ.toModuli h3
  have h5 : (2 * ampleMultiple n d : ℝ)⁻¹ ≠ 0 := by
    have := ampleMultiple_pos (d := d) Q.rank_pos
    positivity
  have h6 := congrArg (fun F : Π m : irreducibleModuli g n d, EuclideanSpace ℝ (Fin (moduliDim g n))
    →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ => F ρ.toModuli
      (EuclideanSpace.single ⟨0, h2⟩ 1) (Q.J h hh ρ.toModuli (EuclideanSpace.single ⟨0, h2⟩ 1))) h1
  exact (mul_right_cancel₀ (mul_ne_zero h5 h4.ne') h6).symm

/-- For `(2, 2, 0)` the factor is `4π`. -/
theorem form_prequantumCircleBundle_genusTwo (Q : QuantumModuli 2 2 0) (c : ℝ) : letI := Q.charted
    (prequantumCircleBundle Q).form = c • atiyahBottForm Q ↔ c = 4 * π := by
  obtain ⟨ρ⟩ := nonempty_irreducibleRep
  refine (form_prequantumCircleBundle_eq_iff Q le_rfl isTeichmullerPoint_extensionRep ρ c).trans ?_
  simp

/-- The sections of the powers of `L` and their derivatives are those of the moduli space. -/
theorem isSmoothSection_iff_and_cov_eq (k : ℕ+) : letI := Q.charted
    (∀ s, (prequantumCircleBundle Q).IsSmoothSection k s ↔ s ∈ Q.smoothSections k) ∧
      (prequantumCircleBundle Q).cov k = Q.cov k :=
  ⟨fun _ => isSmoothSection_iff, rfl⟩

/-- The function `1` is no section of a power of `L`. -/
theorem not_isSmoothSection_one (k : ℕ+) (p : IrrTotal Q) : letI := Q.charted
    ¬ (prequantumCircleBundle Q).IsSmoothSection k fun _ => 1 := fun h =>
  Representation.Sanity.const_notMem_smoothSections Q k p (isSmoothSection_iff.1 h)

/-- The functions `F` are the published potentials for the constant `l` on the moduli space. -/
def ArePotentials (l : ℕ)
    (F : (SurfaceGroupExtension g →* SL(2, ℝ)) → irreducibleModuli g n d → ℝ) : Prop :=
  letI := Q.charted
  letI := Q.isManifold
  letI : MeasurableSpace (irreducibleModuli g n d) := borel _
  haveI : BorelSpace (irreducibleModuli g n d) := ⟨rfl⟩
  ArePublishedPotentials (I := 𝓡 (moduliDim g n)) (prequantumForm Q) l
    (fun σ : {h // IsTeichmullerPoint h} => Q.J σ.1 σ.2) fun σ => F σ.1

/-- **The constant of the potentials** for coprime rank and degree is one. -/
theorem exists_arePotentials_iff (hn : 2 ≤ n) (hd : Nat.Coprime d.val n) (l : ℕ) :
    (∃ F, ArePotentials Q l F) ↔ l = 1 := by
  have : NeZero n := ⟨by omega⟩
  have hirr := irreducibleModuli_eq_univ (g := g) hd
  constructor
  · rintro ⟨F, hF⟩
    have hh := (exists_isTeichmullerPoint Q.two_le_genus).choose_spec
    exact (eq_gcd_of_hasRicciPotential Q hirr hh hn (hF ⟨_, hh⟩)).trans hd.symm.gcd_eq_one
  · rintro rfl
    obtain ⟨N, ⟨C⟩⟩ := exists_teichmullerCoordinates Q.two_le_genus
    obtain ⟨F, hF⟩ := exists_areRicciPotentials Q C hirr rfl
    have h1 : ricciConstant n d = 1 := hd.symm.gcd_eq_one
    exact ⟨F, fun σ => h1 ▸ hF σ.1 σ.2⟩

/-- **The operators exist** for coprime rank and degree. -/
theorem exists_hasPublishedFormula_coprime (hd : Nat.Coprime d.val n) (k : ℕ+) :
    ∃ u, HasPublishedFormula Q k u := by
  have : NeZero n := ⟨Q.rank_pos.ne'⟩
  let := Q.charted
  have hirr := irreducibleModuli_eq_univ (g := g) hd
  obtain ⟨N, ⟨C⟩⟩ := exists_teichmullerCoordinates Q.two_le_genus
  obtain ⟨F, hF⟩ := exists_areRicciPotentials Q C hirr rfl
  obtain ⟨φ, hφ, -, hFφ⟩ := exists_isDensityFamily_two_mul C hirr rfl hF
  have h1 : ∀ m, ContDiff ℝ ∞ fun y => φ y m := fun m => contMDiff_iff_contDiff.1
    (hφ.contMDiff.comp (contMDiff_id.prodMk (contMDiff_const (c := m))))
  exact exists_hasPublishedFormula C k (fun σ => hF σ.1 σ.2)
    (D := fun h V m => 2⁻¹ * ∑ a, C.dcoord h V a *
      deriv (fun τ : ℝ => φ (C.coord h + τ • EuclideanSpace.single a 1) m) 0)
    fun c hc t m => ((hasDerivAt_comp_coord C (h1 m) hc t).const_mul 2⁻¹).congr_of_eventuallyEq
      (.of_forall fun τ => by simp only [← hFφ _ (hc.1 τ) m, inv_mul_cancel_left₀ (two_ne_zero' ℝ)])

/-- **In genus two the formula determines the operators**: it fails for those with the identity
added. -/
theorem not_hasPublishedFormula_add_id {Q : QuantumModuli 2 2 0} {k : ℕ+}
    {u : (SurfaceGroupExtension 2 →* SL(2, ℝ)) → (Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)} (hu : HasPublishedFormula Q k u) :
    ¬ HasPublishedFormula Q k fun h V => u h V + LinearMap.id := fun hu' => by
  obtain ⟨N, ⟨C⟩⟩ := exists_teichmullerCoordinates (g := 2) le_rfl
  have h1 := two_le_finrank_verlindeFibre Q k isTeichmullerPoint_extensionRep
  have := Module.nontrivial_of_finrank_pos (two_pos.trans_le h1)
  obtain ⟨⟨s, hs⟩, hs0⟩ := exists_ne (0 : Q.verlindeFibre k _ isTeichmullerPoint_extensionRep)
  exact hs0 (Subtype.ext (left_eq_add.1 (eq_of_hasPublishedFormula C hu hu'
    (c := fun _ => _) ⟨fun _ => isTeichmullerPoint_extensionRep, fun _ _ _ => contDiff_const⟩ 0
    hs.1)))

end Moduli

end StatementNotions.PublishedConnection.Sanity

end
