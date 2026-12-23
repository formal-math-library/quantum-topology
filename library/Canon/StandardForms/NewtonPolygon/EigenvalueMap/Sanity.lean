/-
Tests for the eigenvalue map and for images of points of smooth projective models.
-/
import Canon.APolynomial
import Canon.Lemmas.CharacterVariety.CyclicLift
import Canon.StandardForms.NewtonPolygon.EigenvalueMap
import Canon.StandardForms.NewtonPolygon.Sanity

/-!
# Tests for the eigenvalue map

The values are the eigenvalues, in the order of the two elements, and every representation with a
common eigenvector of the two images is conjugate to one where the map is defined.  For the
diagonal representations of the infinite cyclic group with generator `t`, the pair `(t, 1)` maps
their curve dominantly to the line `m = 1` and the pairs `(1, t)` and `(1, 1)` do not; the point
`u = ∞` goes to an ideal point, where `l` has a pole, and `u = a ≠ 0` goes to a point that is not
ideal.  The image of a point is unique, it is ideal exactly when the eigenvalues are not both
units, and it has the same dominant monomials; every dominant map has exactly one pull-back of
rational functions.
-/

namespace StandardForms.NewtonPolygon.EigenvalueMap.Sanity

open AlgebraicSet CharacterVariety Matrix
open StandardForms.NewtonPolygon
open scoped Topology

variable {G : Type*} [Group G] {ℓ μ : G}

/-- The values are eigenvalues on the vector `(1, 0)`. -/
theorem eigenvalueMap_mulVec (ρ : eigenLineSet ℓ μ) :
    (ρ.1 ℓ).1 *ᵥ ![1, 0] = (eigenvalueMap ℓ μ ρ 0 : ℂ) • ![1, 0] ∧
      (ρ.1 μ).1 *ᵥ ![1, 0] = (eigenvalueMap ℓ μ ρ 1 : ℂ) • ![1, 0] := by
  constructor
  · funext i
    fin_cases i <;> simp [eigenvalueMap, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ρ.2.1]
  · funext i
    fin_cases i <;> simp [eigenvalueMap, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ρ.2.2]

/-- A representation with a common eigenvector of the images of `ℓ` and `μ` is conjugate to one
on which the map is defined, with the two eigenvalues as value. -/
theorem exists_conj_eigenvalueMap (ρ : G →* SpecialLinearGroup (Fin 2) ℂ) {v : Fin 2 → ℂ}
    (hv : v ≠ 0) {a b : ℂ} (hl : (ρ ℓ).1 *ᵥ v = a • v) (hm : (ρ μ).1 *ᵥ v = b • v) :
    ∃ (P : SpecialLinearGroup (Fin 2) ℂ) (ρ' : eigenLineSet ℓ μ),
      (∀ g, ρ'.1 g = P⁻¹ * ρ g * P) ∧
        (eigenvalueMap ℓ μ ρ' 0 : ℂ) = a ∧ (eigenvalueMap ℓ μ ρ' 1 : ℂ) = b := by
  obtain ⟨P, hP0, hP1⟩ : ∃ P : SpecialLinearGroup (Fin 2) ℂ, P.1 0 0 = v 0 ∧ P.1 1 0 = v 1 := by
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun h1 => hv (funext (Fin.forall_fin_two.2 ⟨h0, h1⟩))
      exact ⟨⟨!![v 0, -(v 1)⁻¹; v 1, 0], by simp [Matrix.det_fin_two, h1]⟩, rfl, rfl⟩
    · exact ⟨⟨!![v 0, 0; v 1, (v 0)⁻¹], by simp [Matrix.det_fin_two, h0]⟩, rfl, rfl⟩
  have key : ∀ (M : SpecialLinearGroup (Fin 2) ℂ) (c : ℂ), M.1 *ᵥ v = c • v →
      (P⁻¹ * M * P).1 0 0 = c ∧ (P⁻¹ * M * P).1 1 0 = 0 := fun M c h => by
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have hdet := P.2
    rw [Matrix.det_fin_two] at hdet
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h0 h1
    simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hP0, hP1] at hdet ⊢
    constructor
    · linear_combination P.1 1 1 * h0 - P.1 0 1 * h1 + c * hdet
    · linear_combination v 0 * h1 - v 1 * h0
  refine ⟨P, ⟨(MulAut.conj P⁻¹).toMonoidHom.comp ρ, ?_, ?_⟩, fun g => by simp, ?_, ?_⟩
  · simpa using (key _ a hl).2
  · simpa using (key _ b hm).2
  · simpa [eigenvalueMap] using (key _ a hl).1
  · simpa [eigenvalueMap] using (key _ b hm).1

/-- The values of the map are the eigenvalue set of the A-polynomial. -/
theorem range_eigenvalueMap (ℓ μ : G) :
    (Set.range fun ρ i => (eigenvalueMap ℓ μ ρ i : ℂ)) = APolynomial.eigenvalueSet G ℓ μ := by
  ext z
  constructor
  · rintro ⟨ρ, rfl⟩
    exact ⟨ρ.1, ρ.2.1, ρ.2.2, rfl, rfl⟩
  · rintro ⟨ρ, h1, h2, h3, h4⟩
    exact ⟨⟨ρ, h1, h2⟩, funext (Fin.forall_fin_two.2 ⟨h3, h4⟩)⟩

/-- The generator of the infinite cyclic group. -/
abbrev gen : Multiplicative ℤ := Multiplicative.ofAdd 1

theorem diagSet_subset_eigenLineSet :
    Cyclic.diagSet ⊆ eigenLineSet gen (1 : Multiplicative ℤ) := by
  rintro _ ⟨u, rfl⟩
  exact ⟨by simp [Cyclic.diag_ofAdd_one, Cyclic.coe_unitsDiag], by simp⟩

theorem diagSet_subset_eigenLineSet_swap :
    Cyclic.diagSet ⊆ eigenLineSet (1 : Multiplicative ℤ) gen := fun _ h =>
  (diagSet_subset_eigenLineSet h).symm

/-- On `diag u` the pair `(t, 1)` has the value `(u, 1)`, and `(1, t)` the value `(1, u)`. -/
theorem eigenvalueMap_diag (u : ℂˣ) :
    eigenvalueMap gen 1 ⟨Cyclic.diag u, diagSet_subset_eigenLineSet ⟨u, rfl⟩⟩ = ![u, 1] ∧
      eigenvalueMap 1 gen ⟨Cyclic.diag u, diagSet_subset_eigenLineSet_swap ⟨u, rfl⟩⟩ =
        ![1, u] := by
  constructor <;>
  · funext i
    fin_cases i <;> ext <;> simp [eigenvalueMap, Cyclic.diag_ofAdd_one, Cyclic.coe_unitsDiag]

/-- The rotation by a right angle. -/
noncomputable abbrev rotation : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

/-- The rotation by a right angle does not fix the line of `(1, 0)`. -/
theorem rotation_notMem :
    zpowersHom _ rotation ∉ eigenLineSet gen (1 : Multiplicative ℤ) := fun h => by
  have h1 := h.1
  rw [zpowersHom_apply, toAdd_ofAdd, zpow_one] at h1
  exact one_ne_zero h1

variable {A : MvPolynomial (Fin 2) ℤ} {D : Curve (coordinateRing G)}
  {L : Curve (torusZeroLocus A).regularFunctions}

/-- A regular function vanishes on the curve onto which `D` maps dominantly exactly when it
vanishes at all values of the map on `D`. -/
theorem forall_mem_eq_zero_iff (h : MapsDominantlyOnto ℓ μ D L)
    (g : (torusZeroLocus A).regularFunctions) :
    (∀ z ∈ L.carrier, g.1 z = 0) ↔
      ∀ (ρ : eigenLineSet ℓ μ), ρ.1 ∈ D.carrier →
        ∀ z, z.1 = eigenvalueMap ℓ μ ρ → g.1 z = 0 := by
  obtain ⟨hD, hmem, hcl⟩ := h
  constructor
  · intro hg ρ hρ z hz
    obtain ⟨z', hz', hz''⟩ := hmem ⟨ρ.1, hρ⟩
    rw [show z = z' from Subtype.ext (hz.trans hz''.symm)]
    exact hg z' hz'
  · intro hg z hz
    rw [← hcl] at hz
    let _ := zariskiTopology (torusZeroLocus A).regularFunctions
    refine closure_minimal (t := zeroLocus (torusZeroLocus A).regularFunctions {g}) ?_
      ((isClosed_iff _ _).2 ⟨_, rfl⟩) hz g rfl
    rintro w ⟨ρ, hw⟩ _ rfl
    exact hg ⟨ρ.1, hD ρ.2⟩ ρ.2 w hw

open NewtonPolygon.Sanity (point_ext snd_eq_one exists_point exists_polynomial)

variable {L₁ : Curve (torusZeroLocus lineEq).regularFunctions}

/-- The pair `(t, 1)` maps the diagonal representations dominantly to the line `m = 1`. -/
theorem mapsDominantlyOnto_diag (hL : L₁.carrier = Set.univ) :
    MapsDominantlyOnto gen 1 Cyclic.diagCurve L₁ := by
  refine ⟨diagSet_subset_eigenLineSet, ?_, ?_⟩
  · rintro ⟨_, u, rfl⟩
    refine ⟨⟨![u, 1], by simp [lineEq]⟩, hL.symm ▸ Set.mem_univ _, ?_⟩
    exact (eigenvalueMap_diag u).1.symm
  · rw [hL]
    let _ := zariskiTopology (torusZeroLocus lineEq).regularFunctions
    refine Set.univ_subset_iff.1 fun z _ => subset_closure ⟨⟨_, z.1 0, rfl⟩, ?_⟩
    refine Eq.trans ?_ (eigenvalueMap_diag (z.1 0)).1.symm
    exact funext (Fin.forall_fin_two.2 ⟨rfl, Units.ext (snd_eq_one z)⟩)

/-- The pair `(1, t)` does not map the diagonal representations to the line `m = 1`. -/
theorem not_mapsDominantlyOnto_diag_swap :
    ¬ MapsDominantlyOnto 1 gen Cyclic.diagCurve L₁ := by
  rintro ⟨h, hmem, -⟩
  obtain ⟨z, -, hz⟩ := hmem ⟨_, Units.mk0 (2 : ℂ) two_ne_zero, rfl⟩
  have h1 := snd_eq_one z
  rw [hz, (eigenvalueMap_diag _).2] at h1
  norm_num at h1

/-- A constant map to the line `m = 1` is not dominant. -/
theorem not_mapsDominantlyOnto_one (hL : L₁.carrier = Set.univ) :
    ¬ MapsDominantlyOnto 1 1 Cyclic.diagCurve L₁ := by
  intro h
  obtain ⟨z, hz⟩ := exists_point (two_ne_zero (α := ℂ))
  have h2 := (forall_mem_eq_zero_iff h (torusZeroLocus.coord lineEq 0 - 1)).2
    (fun ρ _ w hw => ?_) z (hL.symm ▸ Set.mem_univ _)
  · change (z.1 0 : ℂ) - 1 = 0 at h2
    rw [hz] at h2
    norm_num at h2
  · change (w.1 0 : ℂ) - 1 = 0
    rw [hw]
    simp [eigenvalueMap]

/-- A generator of the regular functions on a zero locus in the torus. -/
abbrev regGenerator (A : MvPolynomial (Fin 2) ℤ) (s : Fin 2 ⊕ Fin 2) :
    (torusZeroLocus A).regularFunctions :=
  ⟨torusGenerator A s, Algebra.subset_adjoin (R := ℂ) (A := TorusZeros A → ℂ)
    (s := Set.range (torusGenerator A)) ⟨s, rfl⟩⟩

/-- Every regular function is a polynomial in the coordinates and their inverses. -/
theorem exists_eq_aeval_generator (g : (torusZeroLocus A).regularFunctions) :
    ∃ p : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ, g = MvPolynomial.aeval (regGenerator A) p := by
  obtain ⟨g, hg⟩ := g
  have hg' : g ∈ (MvPolynomial.aeval (torusGenerator A) :
      MvPolynomial (Fin 2 ⊕ Fin 2) ℂ →ₐ[ℂ] _).range := by
    rwa [← Algebra.adjoin_range_eq_range_aeval]
  obtain ⟨p, rfl⟩ := hg'
  exact ⟨p, Subtype.ext (MvPolynomial.comp_aeval_apply (regGenerator A)
    (torusZeroLocus A).regularFunctions.val p).symm⟩

/-- On a curve in the torus the inverse coordinates restrict to the inverses of the coordinates. -/
theorem restrict_generator_inr (L : Curve (torusZeroLocus A).regularFunctions) (i : Fin 2) :
    L.restrict (regGenerator A (.inr i)) = (L.restrict (torusZeroLocus.coord A i))⁻¹ :=
  eq_inv_of_mul_eq_one_right (((map_mul _ _ _).symm.trans
    (congrArg _ (Subtype.ext (funext fun z => (z.1 i).mul_inv)))).trans (map_one _))

/-- Algebra maps out of the function field of a curve in the torus that agree on the two
coordinates are equal. -/
theorem algHom_ext_coord {K : Type*} [Field K] [Algebra ℂ K]
    {φ ψ : L.functionField →ₐ[ℂ] K}
    (h : ∀ i, φ (L.restrict (torusZeroLocus.coord A i)) =
      ψ (L.restrict (torusZeroLocus.coord A i))) : φ = ψ := by
  let r : (torusZeroLocus A).regularFunctions →ₐ[ℂ] L.functionField :=
    IsScalarTower.toAlgHom ℂ _ _
  have hR : ∀ g, φ (L.restrict g) = ψ (L.restrict g) := fun g => by
    obtain ⟨p, rfl⟩ := exists_eq_aeval_generator g
    have key : (φ.comp r).comp (MvPolynomial.aeval (regGenerator A)) =
        (ψ.comp r).comp (MvPolynomial.aeval (regGenerator A)) := by
      refine MvPolynomial.algHom_ext fun s => ?_
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
      rcases s with i | i
      · exact h i
      · show φ (L.restrict (regGenerator A (.inr i))) = ψ (L.restrict (regGenerator A (.inr i)))
        rw [restrict_generator_inr, map_inv₀, map_inv₀, h]
    exact DFunLike.congr_fun key p
  refine AlgHom.ext fun z => ?_
  obtain ⟨f, g, -, rfl⟩ := L.exists_eq_algebraMap_div z
  simp only [map_div₀, hR]

/-- A dominant eigenvalue map has one pull-back of rational functions: an embedding of function
fields that takes the two coordinates to the upper left entries. -/
theorem existsUnique_pullback (h : MapsDominantlyOnto ℓ μ D L) :
    ∃! φ : L.functionField →ₐ[ℂ] D.functionField,
      ∀ i, φ (L.restrict (torusZeroLocus.coord A i)) =
        (curveTautologicalRep D (![ℓ, μ] i)).1 0 0 := by
  obtain ⟨hD, hmem, -⟩ := id h
  let e : Fin 2 ⊕ Fin 2 → coordinateRing G :=
    Sum.elim (fun i => entryFunction (![ℓ, μ] i) (0 : Fin 2) (0 : Fin 2))
      fun i => entryFunction (![ℓ, μ] i) (1 : Fin 2) (1 : Fin 2)
  have hval : ∀ (p : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ) (ρ : D.carrier)
      (z : (torusZeroLocus A).Point), z.1 = eigenvalueMap ℓ μ ⟨ρ.1, hD ρ.2⟩ →
      (MvPolynomial.aeval e p).1 ρ.1 = (MvPolynomial.aeval (regGenerator A) p).1 z := by
    intro p ρ z hz
    have key : ((Pi.evalAlgHom ℂ (fun _ => ℂ) ρ.1).comp (coordinateRing G).val).comp
        (MvPolynomial.aeval e) =
        ((Pi.evalAlgHom ℂ (fun _ => ℂ) z).comp (torusZeroLocus A).regularFunctions.val).comp
          (MvPolynomial.aeval (regGenerator A)) := by
      refine MvPolynomial.algHom_ext fun s => ?_
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
      rcases s with i | i
      · show (ρ.1 (![ℓ, μ] i)).1 0 0 = (z.1 i : ℂ)
        rw [hz]
        fin_cases i <;> rfl
      · show (ρ.1 (![ℓ, μ] i)).1 1 1 = (((z.1 i)⁻¹ : ℂˣ) : ℂ)
        have htri : (ρ.1 (![ℓ, μ] i)).1 1 0 = 0 := by
          fin_cases i
          exacts [(hD ρ.2).1, (hD ρ.2).2]
        have hdet := (ρ.1 (![ℓ, μ] i)).2
        rw [Matrix.det_fin_two, htri, mul_zero, sub_zero] at hdet
        rw [hz, Units.val_inv_eq_inv_val]
        refine (eq_inv_of_mul_eq_one_right hdet).trans (congrArg (·⁻¹) ?_)
        fin_cases i <;> rfl
    exact DFunLike.congr_fun key p
  let ψ₀ : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ →ₐ[ℂ] D.functionField :=
    (IsScalarTower.toAlgHom ℂ _ _).comp (MvPolynomial.aeval e)
  have hker : ∀ p, ψ₀ p = 0 ↔
      ∀ z ∈ L.carrier, (MvPolynomial.aeval (regGenerator A) p).1 z = 0 := fun p => by
    refine Ideal.algebraMap_residueField_eq_zero.trans (Iff.trans ⟨?_, ?_⟩
      (forall_mem_eq_zero_iff h _).symm)
    · intro hp ρ hρ z hz
      exact (hval p ⟨ρ.1, hρ⟩ z hz).symm.trans (hp ρ.1 hρ)
    · intro hp ρ hρ
      obtain ⟨z, -, hz⟩ := hmem ⟨ρ, hρ⟩
      exact (hval p ⟨ρ, hρ⟩ z hz).trans (hp ⟨ρ, hD hρ⟩ hρ z hz)
  have hgen : Function.Surjective (MvPolynomial.aeval (regGenerator A) :
      MvPolynomial (Fin 2 ⊕ Fin 2) ℂ →ₐ[ℂ] (torusZeroLocus A).regularFunctions) := fun g =>
    (exists_eq_aeval_generator g).imp fun _ hp => hp.symm
  have hle : ∀ p, MvPolynomial.aeval (regGenerator A) p = 0 → ψ₀ p = 0 :=
    fun p hp => (hker p).2 fun z _ => by rw [hp]; rfl
  let ψ : (torusZeroLocus A).regularFunctions →ₐ[ℂ] D.functionField :=
    AlgHom.liftOfSurjective _ hgen ψ₀ fun p hp => hle p hp
  have hψ : ∀ p, ψ (MvPolynomial.aeval (regGenerator A) p) = ψ₀ p :=
    AlgHom.liftOfSurjective_apply _ hgen ψ₀ fun p hp => hle p hp
  have hψ0 : ∀ g, ψ g = 0 ↔ g ∈ AlgebraicSet.vanishingIdeal _ L.carrier := fun g => by
    obtain ⟨p, rfl⟩ := hgen g
    rw [hψ]
    exact hker p
  let φ : L.functionField →ₐ[ℂ] D.functionField :=
    Ideal.ResidueField.liftₐ _ ψ (fun g hg => (hψ0 g).2 hg) fun g hg =>
      (isUnit_iff_ne_zero.2 fun h0 => hg ((hψ0 g).1 h0) : IsUnit (ψ g))
  have hφ : ∀ i, φ (L.restrict (torusZeroLocus.coord A i)) =
      (curveTautologicalRep D (![ℓ, μ] i)).1 0 0 := fun i => by
    refine (Ideal.ResidueField.liftₐ_algebraMap _ _ _ _ _).trans ?_
    have := hψ (MvPolynomial.X (Sum.inl i))
    simp only [ψ₀, AlgHom.comp_apply, MvPolynomial.aeval_X] at this
    exact this
  exact ⟨φ, hφ, fun φ' h' => algHom_ext_coord fun i => (h' i).trans (hφ i).symm⟩

variable {y : Place ℂ D.functionField} {x x' : Place ℂ L.functionField}

/-- A point has at most one image. -/
theorem isImagePlace_unique (h : IsImagePlace ℓ μ D y L x) (h' : IsImagePlace ℓ μ D y L x') :
    x.ring = x'.ring := by
  obtain ⟨-, φ, hl, hm, hx⟩ := h
  obtain ⟨-, φ', hl', hm', hx'⟩ := h'
  rw [hx, hx', algHom_ext_coord (φ := φ) (ψ := φ')
    (Fin.forall_fin_two.2 ⟨hl.trans hl'.symm, hm.trans hm'.symm⟩)]

/-- The image has the dominant monomials of the point. -/
theorem isDominantExponent_iff_of_isImagePlace (h : IsImagePlace ℓ μ D y L x)
    (hl0 : (curveTautologicalRep D ℓ).1 0 0 ≠ 0) (hm0 : (curveTautologicalRep D μ).1 0 0 ≠ 0)
    (B : MvPolynomial (Fin 2) ℤ) (e : Fin 2 →₀ ℕ) :
    IsDominantExponent x.ring B (L.restrict (torusZeroLocus.coord A 0))
        (L.restrict (torusZeroLocus.coord A 1)) e ↔
      IsDominantExponent y.ring B ((curveTautologicalRep D ℓ).1 0 0)
        ((curveTautologicalRep D μ).1 0 0) e := by
  obtain ⟨-, φ, hl, hm, hx⟩ := h
  have := charZero_of_injective_algebraMap (algebraMap ℂ D.functionField).injective
  have := charZero_of_injective_algebraMap (algebraMap ℂ L.functionField).injective
  rw [NewtonPolygon.Sanity.isDominantExponent_iff_div_mem hl0 hm0,
    NewtonPolygon.Sanity.isDominantExponent_iff_div_mem (fun h0 => hl0 (by rw [← hl, h0, map_zero]))
      (fun h0 => hm0 (by rw [← hm, h0, map_zero]))]
  simp only [hx, ValuationSubring.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_div₀,
    map_mul, map_pow, map_intCast, hl, hm]

/-- The image is an ideal point exactly when an eigenvalue or its inverse has a pole. -/
theorem isIdealPoint_iff_of_isImagePlace (h : IsImagePlace ℓ μ D y L x) :
    L.IsIdealPoint x ↔
      ¬ ((curveTautologicalRep D ℓ).1 0 0 ∈ y.ring ∧
        ((curveTautologicalRep D ℓ).1 0 0)⁻¹ ∈ y.ring ∧
        (curveTautologicalRep D μ).1 0 0 ∈ y.ring ∧
        ((curveTautologicalRep D μ).1 0 0)⁻¹ ∈ y.ring) := by
  obtain ⟨-, φ, hl, hm, hx⟩ := h
  have hmem : ∀ g, L.restrict g ∈ x.ring ↔ φ (L.restrict g) ∈ y.ring := fun g => by
    rw [hx]; rfl
  have hco : ∀ i, φ (L.restrict (torusZeroLocus.coord A i)) =
      (curveTautologicalRep D (![ℓ, μ] i)).1 0 0 := Fin.forall_fin_two.2 ⟨hl, hm⟩
  have hinv : ∀ i, φ (L.restrict (regGenerator A (.inr i))) =
      ((curveTautologicalRep D (![ℓ, μ] i)).1 0 0)⁻¹ := fun i => by
    rw [restrict_generator_inr, map_inv₀, hco]
  constructor
  · rintro ⟨g, hg⟩ ⟨h1, h2, h3, h4⟩
    refine hg ?_
    obtain ⟨p, rfl⟩ := exists_eq_aeval_generator g
    have hgen : ∀ s, L.restrict (regGenerator A s) ∈ x.ring := by
      rintro (i | i) <;> refine (hmem _).2 ?_
      · refine (hco i).symm ▸ ?_
        fin_cases i
        exacts [h1, h3]
      · refine (hinv i).symm ▸ ?_
        fin_cases i
        exacts [h2, h4]
    clear hg
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C, Curve.restrict, ← IsScalarTower.algebraMap_apply]
      exact x.algebraMap_mem c
    | add p q hp hq => simpa only [map_add] using add_mem hp hq
    | mul_X p s hp =>
      simpa only [map_mul, MvPolynomial.aeval_X] using mul_mem hp (hgen s)
  · intro hne
    by_contra hno
    have hall : ∀ g, φ (L.restrict g) ∈ y.ring := fun g =>
      (hmem g).1 (by_contra fun hg => hno ⟨g, hg⟩)
    exact hne ⟨hco 0 ▸ hall _, hinv 0 ▸ hall _, hco 1 ▸ hall _, hinv 1 ▸ hall _⟩

/-- The points of the line `m = 1` are images of the points of the diagonal representations with
the same coordinate: each place of the rational functions in `u` gives both. -/
theorem exists_isImagePlace_diag (hL : L₁.carrier = Set.univ) (P : Place ℂ (RatFunc ℂ)) :
    ∃ x : Place ℂ L₁.functionField,
      IsImagePlace gen 1 Cyclic.diagCurve (Cyclic.diagPlace P) L₁ x ∧
      (L₁.restrict (torusZeroLocus.coord lineEq 0) ∈ x.ring ↔ RatFunc.X ∈ P.ring) := by
  let R := (torusZeroLocus lineEq).regularFunctions
  let c : Polynomial ℂ →ₐ[ℂ] R := Polynomial.aeval (torusZeroLocus.coord lineEq 0)
  have hc : ∀ p z, (c p).1 z = p.eval (z.1 0 : ℂ) := fun p z => by
    refine (Polynomial.aeval_algHom_apply
      ((Pi.evalAlgHom ℂ (fun _ => ℂ) z).comp R.val) (torusZeroLocus.coord lineEq 0) p).symm.trans ?_
    exact congrFun (Polynomial.coe_aeval_eq_eval _) p
  have hinj : ∀ p, (∀ z ∈ L₁.carrier, (c p).1 z = 0) → p = 0 := fun p hp =>
    Polynomial.eq_zero_of_infinite_isRoot p <|
      (Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun t ht => by
        obtain ⟨z, hz⟩ := exists_point ht
        exact (congrArg p.eval hz).symm.trans ((hc p z).symm.trans (hp z (hL.symm ▸ Set.mem_univ _)))
  have hsurj : ∀ f : R, ∃ p q : Polynomial ℂ, q ≠ 0 ∧
      ∀ z ∈ L₁.carrier, (c q).1 z * f.1 z = (c p).1 z := fun f => by
    obtain ⟨p, n, hp⟩ := exists_polynomial f
    exact ⟨p, Polynomial.X ^ n, pow_ne_zero _ Polynomial.X_ne_zero, fun z _ => by
      rw [hc, hc, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
      exact hp z⟩
  let eL := L₁.ratFuncEquiv c hinj hsurj
  have hX : eL RatFunc.X = L₁.restrict (torusZeroLocus.coord lineEq 0) := by
    rw [← RatFunc.algebraMap_X]
    refine (L₁.ratFuncEquiv_algebraMap c hinj hsurj Polynomial.X).trans ?_
    exact congrArg _ (Polynomial.aeval_X _)
  refine ⟨L₁.placeOfRatFunc c hinj hsurj P, ⟨mapsDominantlyOnto_diag hL,
    (eL.symm.trans Cyclic.ratFuncEquivDiag).toAlgHom, ?_, ?_, ?_⟩, ?_⟩
  · show Cyclic.ratFuncEquivDiag (eL.symm (L₁.restrict (torusZeroLocus.coord lineEq 0))) = _
    rw [← hX, AlgEquiv.symm_apply_apply, Cyclic.ratFuncEquivDiag_X]
    rfl
  · have h1 : L₁.restrict (torusZeroLocus.coord lineEq 1) = 1 := by
      refine Eq.trans ?_ (map_one (algebraMap R L₁.functionField))
      rw [L₁.restrict_eq_restrict_iff]
      exact fun z _ => snd_eq_one z
    rw [h1, map_one, map_one]
    rfl
  · ext z
    rw [ValuationSubring.mem_comap]
    show eL.symm z ∈ P.ring ↔ Cyclic.ratFuncEquivDiag (eL.symm z) ∈ (Cyclic.diagPlace P).ring
    rw [Cyclic.ratFuncEquivDiag_mem_diagPlace_iff]
  · rw [← hX]
    exact L₁.ratFuncEquiv_mem_placeOfRatFunc_iff c hinj hsurj P _

/-- The line `m = 1` has a curve on all its points; there the image of `u = ∞` is an ideal point
with a pole of `l`, the image of `u = a ≠ 0` is no ideal point and is not the image of `u = ∞`,
and the constant map of the pair `(1, 1)` is not dominant. -/
theorem exists_isImagePlace_infty {a : ℂ} (ha : a ≠ 0) :
    ∃ (L₀ : Curve (torusZeroLocus lineEq).regularFunctions)
      (x xa : Place ℂ L₀.functionField),
      IsImagePlace gen 1 Cyclic.diagCurve (Cyclic.diagPlace (placeInfty ℂ)) L₀ x ∧
      L₀.IsIdealPoint x ∧
      L₀.restrict (torusZeroLocus.coord lineEq 0) ∉ x.ring ∧
      IsImagePlace gen 1 Cyclic.diagCurve (Cyclic.diagPlace (placeAt a)) L₀ xa ∧
      ¬ L₀.IsIdealPoint xa ∧
      ¬ IsImagePlace gen 1 Cyclic.diagCurve (Cyclic.diagPlace (placeInfty ℂ)) L₀ xa ∧
      ¬ MapsDominantlyOnto 1 1 Cyclic.diagCurve L₀ := by
  obtain ⟨L₀, -, hL, -⟩ := NewtonPolygon.Sanity.exists_curve_isIdealPoint
  obtain ⟨x, hx, hxl⟩ := exists_isImagePlace_diag hL (placeInfty ℂ)
  obtain ⟨xa, hxa, hxal⟩ := exists_isImagePlace_diag hL (placeAt a)
  have hl : L₀.restrict (torusZeroLocus.coord lineEq 0) ∉ x.ring :=
    fun h => RatFunc.X_notMem_ringAtInfty (hxl.1 h)
  have hla : L₀.restrict (torusZeroLocus.coord lineEq 0) ∈ xa.ring :=
    hxal.2 (RatFunc.algebraMap_X (K := ℂ) ▸ RatFunc.algebraMap_mem_ringAt a Polynomial.X)
  refine ⟨L₀, x, xa, hx, ⟨_, hl⟩, hl, hxa, ?_, fun h =>
    hl (isImagePlace_unique hx h ▸ hla), not_mapsDominantlyOnto_one hL⟩
  rw [isIdealPoint_iff_of_isImagePlace hxa, not_not]
  have hmem : ∀ g : Multiplicative ℤ, ∀ i j, (curveTautologicalRep Cyclic.diagCurve g).1 i j ∈
      (Cyclic.diagPlace (placeAt a)).ring := fun g i j =>
    Cyclic.algebraMap_mem_diag_ring_at ha _
  refine ⟨hmem _ _ _, ?_, hmem _ _ _, ?_⟩
  · refine Cyclic.algebraMap_entry_one_one_generator ▸ ?_
    exact Cyclic.algebraMap_mem_diag_ring_at ha _
  · rw [map_one]
    simp

end StandardForms.NewtonPolygon.EigenvalueMap.Sanity
