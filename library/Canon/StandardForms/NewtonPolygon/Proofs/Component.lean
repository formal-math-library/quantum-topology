/-
The component of the zero locus of the A-polynomial in the torus under a curve of representations.
-/
import Canon.Lemmas.AlgebraicSet.Nullstellensatz
import Canon.Lemmas.AlgebraicSet.PlaneCurve
import Canon.Lemmas.RingTheory.FibrePrime
import Canon.StandardForms.NewtonPolygon.EigenvalueMap
import Canon.StandardForms.NewtonPolygon.Proofs.Side

/-!
# The component of the zero locus under a curve of representations

An irreducible factor `f` of a polynomial `A` gives a curve of the zero locus of `A` in the torus,
which is an irreducible component of it.  When the pairs of eigenvalues of a curve of
representations are dense in `f = 0`, their map has that component as the closure of its image,
and a point of the smooth projective model of the curve at which the eigenvalues are not both
units goes to an ideal point of the component.

## Main result

* `StandardForms.NewtonPolygon.exists_torusComponent`.
* `StandardForms.NewtonPolygon.exists_imagePlace_of_isNewtonSide`.
-/

noncomputable section

open MvPolynomial
open scoped Topology

namespace StandardForms.NewtonPolygon

variable {A : MvPolynomial (Fin 2) ℤ}

open torusZeroLocus in
/-- The inverse of a coordinate, as a regular function on the zero locus in the torus. -/
theorem exists_coord_mul_eq_one (A : MvPolynomial (Fin 2) ℤ) (i : Fin 2) :
    ∃ g : (torusZeroLocus A).regularFunctions,
      (∀ z, g.1 z = ((z.1 i)⁻¹ : ℂˣ)) ∧ coord A i * g = 1 :=
  ⟨⟨torusGenerator A (.inr i), Algebra.subset_adjoin (R := ℂ) (A := TorusZeros A → ℂ)
      (s := Set.range (torusGenerator A)) ⟨.inr i, rfl⟩⟩, fun _ => rfl,
    Subtype.ext (funext fun z => (z.1 i).mul_inv)⟩

/-- The product of the two coordinates is a unit among the regular functions. -/
theorem isUnit_coord_mul (A : MvPolynomial (Fin 2) ℤ) :
    IsUnit (torusZeroLocus.coord A 0 * torusZeroLocus.coord A 1) := by
  refine IsUnit.mul ?_ ?_
  all_goals obtain ⟨g, -, hg⟩ := exists_coord_mul_eq_one A _; exact IsUnit.of_mul_eq_one _ hg

/-- A regular function on the zero locus in the torus is a polynomial up to a monomial. -/
theorem exists_mul_eq_aeval (g : (torusZeroLocus A).regularFunctions) :
    ∃ (N : ℕ) (h : MvPolynomial (Fin 2) ℂ),
      (torusZeroLocus.coord A 0 * torusZeroLocus.coord A 1) ^ N * g =
        aeval (torusZeroLocus.coord A) h := by
  obtain ⟨g, hg⟩ := g
  induction hg using Algebra.adjoin_induction with
  | mem g hm =>
    obtain ⟨i | i, rfl⟩ := hm
    · exact ⟨0, X i, by rw [pow_zero, one_mul, aeval_X]; rfl⟩
    · refine ⟨1, X (1 - i), ?_⟩
      rw [pow_one, aeval_X]
      refine Subtype.ext (funext fun z => ?_)
      show (z.1 0 : ℂ) * (z.1 1 : ℂ) * (((z.1 i)⁻¹ : ℂˣ) : ℂ) = (z.1 (1 - i) : ℂ)
      fin_cases i <;> simp
      all_goals field_simp
  | algebraMap c => exact ⟨0, C c, by rw [pow_zero, one_mul, aeval_C]; rfl⟩
  | add a b ha hb iha ihb =>
    obtain ⟨M, p, hp⟩ := iha
    obtain ⟨N, q, hq⟩ := ihb
    refine ⟨M + N, (X 0 * X 1) ^ N * p + (X 0 * X 1) ^ M * q, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, map_mul, aeval_X, aeval_X, ← hp, ← hq]
    change _ * ((⟨a, ha⟩ : (torusZeroLocus A).regularFunctions) + ⟨b, hb⟩) = _
    ring
  | mul a b ha hb iha ihb =>
    obtain ⟨M, p, hp⟩ := iha
    obtain ⟨N, q, hq⟩ := ihb
    refine ⟨M + N, p * q, ?_⟩
    rw [map_mul, ← hp, ← hq]
    change _ * ((⟨a, ha⟩ : (torusZeroLocus A).regularFunctions) * ⟨b, hb⟩) = _
    ring

/-- A polynomial in the coordinates takes the values of the polynomial. -/
theorem aeval_coord_apply (h : MvPolynomial (Fin 2) ℂ) (z : (torusZeroLocus A).Point) :
    (aeval (torusZeroLocus.coord A) h).1 z = eval (fun i => (z.1 i : ℂ)) h := by
  have : ((Pi.evalAlgHom ℂ (fun _ : (torusZeroLocus A).Point => ℂ) z).comp
      (torusZeroLocus A).regularFunctions.val).comp (aeval (torusZeroLocus.coord A)) =
      aeval fun i => (z.1 i : ℂ) := MvPolynomial.algHom_ext fun i => by
    simp only [AlgHom.comp_apply, aeval_X]
    rfl
  exact DFunLike.congr_fun this h

/-- The regular functions separate the points. -/
theorem torusZeroLocus_separates (A : MvPolynomial (Fin 2) ℤ) (z w : (torusZeroLocus A).Point)
    (h : ∀ g : (torusZeroLocus A).regularFunctions, g.1 z = g.1 w) : z = w :=
  (torusZeroLocus A).bijective_eval.1 (AlgHom.ext h)

/-- Every character of the regular functions is the evaluation at a point. -/
theorem torusZeroLocus_exists_eq_apply (A : MvPolynomial (Fin 2) ℤ)
    (χ : (torusZeroLocus A).regularFunctions →ₐ[ℂ] ℂ) :
    ∃ z, ∀ g : (torusZeroLocus A).regularFunctions, χ g = g.1 z :=
  ((torusZeroLocus A).bijective_eval.2 χ).imp fun _ hz g => (DFunLike.congr_fun hz g).symm

variable {G : Type*} [Group G] {ℓ μ : G}

/-- On a curve of representations upper triangular on `ℓ` and `μ` whose eigenvalues are dense in
`f = 0`, the eigenvalues give a map to the zero locus of a multiple `A` of `f` in the torus and a
map of its regular functions to the rational functions of the curve, which sends a function to
zero exactly when it vanishes on the image. -/
theorem exists_torusMap (D : AlgebraicSet.Curve (CharacterVariety.coordinateRing G))
    (htri : ∀ ρ ∈ D.carrier, (ρ ℓ).1 1 0 = 0 ∧ (ρ μ).1 1 0 = 0) {f : MvPolynomial (Fin 2) ℂ}
    (hfA : f ∣ map (Int.castRingHom ℂ) A)
    (hid : MvPolynomial.vanishingIdeal ℂ
      ((fun ρ => (![(ρ ℓ).1 0 0, (ρ μ).1 0 0] : Fin 2 → ℂ)) '' D.carrier) = Ideal.span {f}) :
    ∃ (π : D.carrier → (torusZeroLocus A).Point)
      (ψ : (torusZeroLocus A).regularFunctions →ₐ[ℂ] D.functionField),
      (∀ ρ i, (torusZeroLocus.coord A i).1 (π ρ) = (ρ.1 (![ℓ, μ] i)).1 0 0) ∧
      (∀ i, ψ (torusZeroLocus.coord A i) = eigenFunction D (![ℓ, μ] i)) ∧
      (∀ g, ψ g = 0 ↔ ∀ ρ, g.1 (π ρ) = 0) ∧
      ∀ h, ψ (aeval (torusZeroLocus.coord A) h) = 0 ↔ h ∈ Ideal.span {f} := by
  let R := (torusZeroLocus A).regularFunctions
  have hdiag : ∀ (ρ : D.carrier) (i : Fin 2),
      (ρ.1 (![ℓ, μ] i)).1 0 0 * (ρ.1 (![ℓ, μ] i)).1 1 1 = 1 := fun ρ i => by
    refine SL2Triangular.apply_zero_zero_mul_apply_one_one ?_
    fin_cases i
    · exact (htri ρ ρ.2).1
    · exact (htri ρ ρ.2).2
  let z : D.carrier → Fin 2 → ℂˣ := fun ρ i => Units.mkOfMulEqOne _ _ (hdiag ρ i)
  have hvec : ∀ ρ : D.carrier, (fun i => (z ρ i : ℂ)) = ![(ρ.1 ℓ).1 0 0, (ρ.1 μ).1 0 0] :=
    fun ρ => funext fun i => by fin_cases i <;> rfl
  have hmemA : map (Int.castRingHom ℂ) A ∈ Ideal.span {f} := Ideal.mem_span_singleton.2 hfA
  have hzero : ∀ ρ, aeval (fun i => (z ρ i : ℂ)) A = 0 := fun ρ => by
    rw [← hid] at hmemA
    have h : aeval (![(ρ.1 ℓ).1 0 0, (ρ.1 μ).1 0 0] : Fin 2 → ℂ)
        (map (algebraMap ℤ ℂ) A) = 0 := hmemA _ ⟨ρ.1, ρ.2, rfl⟩
    rwa [← hvec ρ, aeval_map_algebraMap] at h
  let π : D.carrier → (torusZeroLocus A).Point := fun ρ => ⟨z ρ, hzero ρ⟩
  let e : Fin 2 ⊕ Fin 2 → CharacterVariety.coordinateRing G :=
    Sum.elim (fun i => CharacterVariety.entryFunction (![ℓ, μ] i) (0 : Fin 2) (0 : Fin 2))
      fun i => CharacterVariety.entryFunction (![ℓ, μ] i) (1 : Fin 2) (1 : Fin 2)
  let gen : Fin 2 ⊕ Fin 2 → R := fun s => ⟨torusGenerator A s,
    Algebra.subset_adjoin (R := ℂ) (A := TorusZeros A → ℂ) (s := Set.range (torusGenerator A))
      ⟨s, rfl⟩⟩
  have hgen : Function.Surjective (aeval gen : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ →ₐ[ℂ] R) := by
    rintro ⟨g, hg⟩
    have hg' : g ∈ (aeval (torusGenerator A) : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ →ₐ[ℂ] _).range := by
      rwa [← Algebra.adjoin_range_eq_range_aeval]
    obtain ⟨p, rfl⟩ := hg'
    exact ⟨p, Subtype.ext (MvPolynomial.comp_aeval_apply gen R.val p)⟩
  have hval : ∀ (p : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ) (ρ : D.carrier),
      (aeval e p).1 ρ.1 = (aeval gen p).1 (π ρ) := fun p ρ => by
    have : ((Pi.evalAlgHom ℂ (fun _ => ℂ) ρ.1).comp (CharacterVariety.coordinateRing G).val).comp
        (aeval e) = ((Pi.evalAlgHom ℂ (fun _ => ℂ) (π ρ)).comp R.val).comp (aeval gen) := by
      refine MvPolynomial.algHom_ext fun s => ?_
      simp only [AlgHom.comp_apply, aeval_X]
      rcases s with i | i <;> rfl
    exact DFunLike.congr_fun this p
  let ψ₀ : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ →ₐ[ℂ] D.functionField :=
    (IsScalarTower.toAlgHom ℂ _ _).comp (aeval e)
  have hker : ∀ p, ψ₀ p = 0 ↔ ∀ ρ, (aeval gen p).1 (π ρ) = 0 := fun p =>
    Ideal.algebraMap_residueField_eq_zero.trans
      ⟨fun h ρ => (hval p ρ).symm.trans (h ρ.1 ρ.2),
        fun h ρ hρ => (hval p ⟨ρ, hρ⟩).trans (h ⟨ρ, hρ⟩)⟩
  have hle : ∀ p, aeval gen p = 0 → ψ₀ p = 0 := fun p hp => (hker p).2 fun ρ => by rw [hp]; rfl
  let ψ : R →ₐ[ℂ] D.functionField := AlgHom.liftOfSurjective _ hgen ψ₀ fun p hp => hle p hp
  have hψ : ∀ p, ψ (aeval gen p) = ψ₀ p :=
    AlgHom.liftOfSurjective_apply _ hgen ψ₀ fun p hp => hle p hp
  have hψ0 : ∀ g, ψ g = 0 ↔ ∀ ρ, g.1 (π ρ) = 0 := fun g => by
    obtain ⟨p, rfl⟩ := hgen g
    rw [hψ]
    exact hker p
  refine ⟨π, ψ, fun ρ i => rfl, fun i => ?_, hψ0, fun h => (hψ0 _).trans ?_⟩
  · have := hψ (X (Sum.inl i))
    simp only [ψ₀, AlgHom.comp_apply, aeval_X] at this
    exact this
  · rw [← hid]
    constructor
    · rintro hh _ ⟨ρ, hρ, rfl⟩
      show aeval (![(ρ ℓ).1 0 0, (ρ μ).1 0 0] : Fin 2 → ℂ) h = 0
      rw [← hvec ⟨ρ, hρ⟩]
      exact (aeval_coord_apply h (π ⟨ρ, hρ⟩)).symm.trans (hh ⟨ρ, hρ⟩)
    · intro hh ρ
      have h0 : aeval (![(ρ.1 ℓ).1 0 0, (ρ.1 μ).1 0 0] : Fin 2 → ℂ) h = 0 :=
        hh _ ⟨ρ.1, ρ.2, rfl⟩
      rw [← hvec ρ] at h0
      exact (aeval_coord_apply h (π ρ)).trans h0

/-- A map of the regular functions on the zero locus of `A` in the torus to a field, whose kernel
is given by an irreducible polynomial `f` and which sends some regular function to a pole of a
valuation subring over `ℂ`, factors through the rational functions of the irreducible component
`f = 0`, on which the valuation subring cuts out an ideal point. -/
theorem exists_curve_of_torusHom {K : Type*} [Field K] [Algebra ℂ K]
    (ψ : (torusZeroLocus A).regularFunctions →ₐ[ℂ] K) (hA : A ≠ 0) {f : MvPolynomial (Fin 2) ℂ}
    (hf : Irreducible f)
    (hψ : ∀ h, ψ (aeval (torusZeroLocus.coord A) h) = 0 ↔ h ∈ Ideal.span {f})
    (O : ValuationSubring K) (hO : ∀ z : ℂ, algebraMap ℂ K z ∈ O) (hg : ∃ g, ψ g ∉ O) :
    ∃ (L₀ : AlgebraicSet.Curve (torusZeroLocus A).regularFunctions)
      (φ : L₀.functionField →ₐ[ℂ] K) (x : AlgebraicSet.Place ℂ L₀.functionField),
      L₀.carrier = AlgebraicSet.zeroLocus (torusZeroLocus A).regularFunctions
        (RingHom.ker ψ : Set (torusZeroLocus A).regularFunctions) ∧
      L₀.carrier ∈ AlgebraicSet.irreducibleComponents (torusZeroLocus A).regularFunctions ∧
      (∀ g, φ (L₀.restrict g) = ψ g) ∧ x.ring = O.comap φ.toRingHom ∧ L₀.IsIdealPoint x := by
  let R := (torusZeroLocus A).regularFunctions
  have : Algebra.FiniteType ℂ R := (Subalgebra.fg_iff_finiteType _).1 (torusZeroLocus A).fg
  let c : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] R := aeval (torusZeroLocus.coord A)
  let Q : Ideal R := RingHom.ker ψ
  have hQp : Q.IsPrime := RingHom.ker_isPrime ψ
  have hcu := isUnit_coord_mul A
  have hnotmax : ¬ Q.IsMaximal := fun hmax => by
    obtain ⟨z, hz⟩ := AlgebraicSet.exists_vanishingIdeal_singleton_eq R
      (torusZeroLocus_exists_eq_apply A) Q
    have hconst : ∀ g : R, ψ g ∈ O := fun g => by
      have hsub : g - algebraMap ℂ R (g.1 z) ∈ Q := by
        rw [← hz]
        intro w hw
        rw [Set.mem_singleton_iff] at hw
        subst hw
        exact sub_self _
      rw [RingHom.mem_ker, map_sub, sub_eq_zero, AlgHom.commutes] at hsub
      exact hsub ▸ hO _
    exact hg.elim fun g hgO => hgO (hconst g)
  have hfp : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).2 hf.prime
  have hQmax : ∀ Q' : Ideal R, Q'.IsPrime → Q < Q' → Q'.IsMaximal := by
    intro Q' hQ' hlt
    have hle : Ideal.span {f} ≤ Q'.comap c := fun h hh =>
      Ideal.mem_comap.2 (hlt.le ((hψ h).2 hh))
    have hne : Ideal.span {f} ≠ Q'.comap c := fun heq => hlt.not_ge fun g hg => by
      obtain ⟨N, h, hh⟩ := exists_mul_eq_aeval g
      have hmem : h ∈ Ideal.span {f} := by
        rw [heq, Ideal.mem_comap, show c h = aeval _ h from rfl, ← hh]
        exact Q'.mul_mem_left _ hg
      have := (hψ h).2 hmem
      rw [← hh, map_mul, mul_eq_zero] at this
      exact this.resolve_left ((hcu.pow N).map ψ).ne_zero
    have : Ring.KrullDimLE 1 (MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {f}) :=
      Ring.krullDimLE_iff.2 (ringKrullDim_quotient_span_singleton_of_prime hf.prime).le
    have hP' : (Q'.comap c : Ideal (MvPolynomial (Fin 2) ℂ)).IsPrime := Ideal.comap_isPrime _ _
    have hmaxP : (Q'.comap c : Ideal (MvPolynomial (Fin 2) ℂ)).IsMaximal :=
      Ideal.isMaximal_of_lt_of_krullDimLE_one_quotient _ (lt_of_le_of_ne hle hne)
    have hfield := (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1 hmaxP
    refine Ideal.Quotient.maximal_of_isField _ ?_
    have hsurj : Function.Surjective ((Ideal.Quotient.mk Q').comp c.toRingHom) := by
      intro b
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
      obtain ⟨N, h, hh⟩ := exists_mul_eq_aeval g
      have hu : (X 0 * X 1 : MvPolynomial (Fin 2) ℂ) ^ N ∉ Q'.comap c := fun hm => by
        simp only [Ideal.mem_comap, c, map_pow, map_mul, aeval_X] at hm
        exact hQ'.ne_top (Ideal.eq_top_of_isUnit_mem _ hm (hcu.pow N))
      obtain ⟨w, hw⟩ := hfield.mul_inv_cancel (a := Ideal.Quotient.mk _ ((X 0 * X 1) ^ N))
        (fun h0 => hu (Ideal.Quotient.eq_zero_iff_mem.1 h0))
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
      rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, Ideal.mem_comap] at hw
      refine ⟨h * w, Ideal.Quotient.eq.2 ?_⟩
      have : c.toRingHom (h * w) - g = c ((X 0 * X 1) ^ N * w - 1) * g := by
        simp only [c, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_sub, map_one, map_pow,
          aeval_X, ← hh]
        ring
      rw [this]
      exact Q'.mul_mem_right _ hw
    exact MulEquiv.isField hfield
      ((RingHom.quotientKerEquivOfSurjective hsurj).symm.trans
        (Ideal.quotEquivOfEq (by rw [← RingHom.comap_ker, Ideal.mk_ker]; rfl))).toMulEquiv
  obtain ⟨L₀, hcar, hI⟩ := AlgebraicSet.exists_curve_of_isPrime R
    (torusZeroLocus_exists_eq_apply A) (torusZeroLocus_separates A) Q hnotmax hQmax
  -- the points of the curve are the zeros of `f`
  have hmem : ∀ z, z ∈ L₀.carrier ↔ eval (fun i => (z.1 i : ℂ)) f = 0 := fun z => by
    rw [hcar]
    refine ⟨fun hz => (aeval_coord_apply f z).symm.trans
      (hz _ ((hψ f).2 (Ideal.mem_span_singleton_self f))), fun hz g hgQ => ?_⟩
    obtain ⟨N, h, hh⟩ := exists_mul_eq_aeval g
    have hspan : h ∈ Ideal.span {f} :=
      (hψ h).1 (by rw [← hh, map_mul, RingHom.mem_ker.1 hgQ, mul_zero])
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.1 hspan
    have h0 := aeval_coord_apply (A := A) (f * w) z
    rw [← hh, map_mul, hz, zero_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left
      (pow_ne_zero _ (mul_ne_zero (z.1 0).ne_zero (z.1 1).ne_zero))
  have hcomp : L₀.carrier ∈ AlgebraicSet.irreducibleComponents R := by
    let _ := AlgebraicSet.zariskiTopology R
    refine ⟨L₀.isIrreducible, fun W hW hsub => ?_⟩
    obtain ⟨n, g, hgf, hfg⟩ := WfDvdMonoid.max_power_factor
      (fun h0 => hA (map_injective (Int.castRingHom ℂ) (RingHom.injective_int _)
        (h0.trans (map_zero _).symm))) hf
    let Zg : Set (torusZeroLocus A).Point := {z | eval (fun i => (z.1 i : ℂ)) g = 0}
    have hcl : ∀ h : MvPolynomial (Fin 2) ℂ,
        IsClosed {z : (torusZeroLocus A).Point | eval (fun i => (z.1 i : ℂ)) h = 0} := fun h => by
      refine (AlgebraicSet.isClosed_iff R _).2 ⟨{c h}, Set.ext fun z => ?_⟩
      simp only [AlgebraicSet.zeroLocus, Set.mem_singleton_iff, forall_eq, Set.mem_ofPred_eq, c]
      exact (Eq.congr_left (aeval_coord_apply h z)).symm
    have hcover : W ⊆ L₀.carrier ∪ Zg := fun z _ => by
      have h0 : eval (fun i => (z.1 i : ℂ)) (map (algebraMap ℤ ℂ) A) = 0 :=
        (aeval_map_algebraMap ℂ (fun i => (z.1 i : ℂ)) A).trans z.2
      rw [show map (algebraMap ℤ ℂ) A = map (Int.castRingHom ℂ) A from rfl, hfg, map_mul,
        map_pow, mul_eq_zero] at h0
      exact h0.imp (fun h1 => (hmem z).2 (pow_eq_zero_iff'.1 h1).1) id
    refine (isPreirreducible_iff_isClosed_union_isClosed.1 hW.2 _ _ L₀.isClosed (hcl g)
      hcover).resolve_right fun hWg => hgf (Ideal.mem_span_singleton.1 ((hψ g).1 ?_))
    refine RingHom.mem_ker.1 (hI.le fun z hz => ?_)
    exact (aeval_coord_apply g z).trans (hWg (hsub hz))
  let φ : L₀.functionField →ₐ[ℂ] K :=
    Ideal.ResidueField.liftₐ _ ψ hI.le fun z hz =>
      (isUnit_iff_ne_zero.2 fun h0 => hz (hI.ge h0) : IsUnit (ψ z))
  have hφ : ∀ g, φ (L₀.restrict g) = ψ g := fun g =>
    Ideal.ResidueField.liftₐ_algebraMap _ _ _ _ g
  have hpole : ∃ g : R, L₀.restrict g ∉ O.comap φ.toRingHom :=
    hg.imp fun g hgO hm => hgO (hφ g ▸ hm)
  have hC : ∀ z : ℂ, algebraMap ℂ L₀.functionField z ∈ O.comap φ.toRingHom := fun z => by
    show φ (algebraMap ℂ _ z) ∈ O
    rw [φ.commutes]
    exact hO z
  have hdvr : IsDiscreteValuationRing (O.comap φ.toRingHom) :=
    Canon.CharacterVariety.IsSmoothModelPoint.isDiscreteValuationRing
      (P := AlgebraicSet.vanishingIdeal R L₀.carrier)
      ⟨⟨inferInstance, L₀.finiteType,
        L₀.ringKrullDim_quotient _ (torusZeroLocus_separates A)⟩, hC,
        fun htop => hpole.elim fun g hg => hg (htop.symm ▸ trivial)⟩
  exact ⟨L₀, φ, ⟨_, hC, hdvr⟩, hcar, hcomp, hφ, rfl, hpole⟩

/-- The component of the zero locus of `A` in the torus onto which the eigenvalue map of a curve
of representations is dominant, and the image on it of a point of the smooth projective model of
the curve at which the eigenvalues are not both units: an ideal point. -/
theorem exists_torusComponent (D : AlgebraicSet.Curve (CharacterVariety.coordinateRing G))
    (htri : ∀ ρ ∈ D.carrier, (ρ ℓ).1 1 0 = 0 ∧ (ρ μ).1 1 0 = 0) (hA : A ≠ 0)
    {f : MvPolynomial (Fin 2) ℂ} (hf : Irreducible f) (hfA : f ∣ map (Int.castRingHom ℂ) A)
    (hid : MvPolynomial.vanishingIdeal ℂ
      ((fun ρ => (![(ρ ℓ).1 0 0, (ρ μ).1 0 0] : Fin 2 → ℂ)) '' D.carrier) = Ideal.span {f})
    (y : AlgebraicSet.Place ℂ D.functionField)
    (hne : ¬ (eigenFunction D ℓ ∈ y.ring ∧ (eigenFunction D ℓ)⁻¹ ∈ y.ring ∧
      eigenFunction D μ ∈ y.ring ∧ (eigenFunction D μ)⁻¹ ∈ y.ring)) :
    ∃ (L₀ : AlgebraicSet.Curve (torusZeroLocus A).regularFunctions)
      (φ : L₀.functionField →ₐ[ℂ] D.functionField),
      (L₀.carrier ∈ AlgebraicSet.irreducibleComponents (torusZeroLocus A).regularFunctions ∧
        ∃ π : D.carrier → (torusZeroLocus A).Point,
          (∀ ρ : D.carrier, (torusZeroLocus.coord A 0).1 (π ρ) = (ρ.1 ℓ).1 0 0 ∧
            (torusZeroLocus.coord A 1).1 (π ρ) = (ρ.1 μ).1 0 0) ∧
          closure[AlgebraicSet.zariskiTopology (torusZeroLocus A).regularFunctions]
            (Set.range π) = L₀.carrier) ∧
      (φ (L₀.restrict (torusZeroLocus.coord A 0)) = eigenFunction D ℓ ∧
        φ (L₀.restrict (torusZeroLocus.coord A 1)) = eigenFunction D μ) ∧
      ∃ x : AlgebraicSet.Place ℂ L₀.functionField,
        x.ring = y.ring.comap φ.toRingHom ∧ L₀.IsIdealPoint x := by
  obtain ⟨π, ψ, hπ, hψc, hψ0, hψ⟩ := exists_torusMap D htri hfA hid
  have hg : ∃ g, ψ g ∉ y.ring := by
    by_contra! hall
    have hinv : ∀ i, (eigenFunction D (![ℓ, μ] i))⁻¹ ∈ y.ring := fun i => by
      obtain ⟨g, -, hg⟩ := exists_coord_mul_eq_one A i
      rw [inv_eq_of_mul_eq_one_right (b := ψ g) (by rw [← hψc, ← map_mul, hg, map_one])]
      exact hall g
    exact hne ⟨hψc 0 ▸ hall _, hinv 0, hψc 1 ▸ hall _, hinv 1⟩
  obtain ⟨L₀, φ, x, hcar, hcomp, hφ, hx⟩ :=
    exists_curve_of_torusHom ψ hA hf hψ y.ring y.algebraMap_mem hg
  refine ⟨L₀, φ, ⟨hcomp, π, fun ρ => ⟨hπ ρ 0, hπ ρ 1⟩, ?_⟩,
    ⟨(hφ _).trans (hψc 0), (hφ _).trans (hψc 1)⟩, x, hx⟩
  let R := (torusZeroLocus A).regularFunctions
  let _ := AlgebraicSet.zariskiTopology R
  refine subset_antisymm (closure_minimal ?_ L₀.isClosed) ?_
  · rintro _ ⟨ρ, rfl⟩
    rw [hcar]
    exact fun g hg => (hψ0 g).1 hg ρ
  · obtain ⟨S, hS⟩ := (AlgebraicSet.isClosed_iff R _).1 (isClosed_closure (s := Set.range π))
    rw [hS, hcar]
    exact fun z hz g hg => hz g ((hψ0 g).2 fun ρ => hS.le (subset_closure ⟨ρ, rfl⟩) g hg)

/-- A side of the Newton polygon of a factor `A` of an A-polynomial gives a component of the zero
locus of `A` in the torus, a curve of representations that the eigenvalue map takes dominantly to
it, and an ideal point going to an ideal point of the component at which the dominant monomials are
those of the side, which is the only side with all of them. -/
theorem exists_imagePlace_of_isNewtonSide [Group.FG G] {B : MvPolynomial (Fin 2) ℤ}
    (hB : IsAPolynomial G ℓ μ B) (hAB : A ∣ B) {u v : ℤ × ℤ} (h : A.IsNewtonSide u v) :
    ∃ (D : AlgebraicSet.Curve (CharacterVariety.coordinateRing G))
      (L₀ : AlgebraicSet.Curve (torusZeroLocus A).regularFunctions)
      (y : AlgebraicSet.Place ℂ D.functionField) (x : AlgebraicSet.Place ℂ L₀.functionField)
      (p q : ℤ),
      (L₀.carrier ∈ AlgebraicSet.irreducibleComponents (torusZeroLocus A).regularFunctions ∧
        MapsDominantlyOnto ℓ μ D L₀) ∧
      (D.IsIdealPoint y ∧ IsImagePlace ℓ μ D y L₀ x ∧ L₀.IsIdealPoint x) ∧
      (let l := (CharacterVariety.curveTautologicalRep D ℓ).1 0 0
        let m := (CharacterVariety.curveTautologicalRep D μ).1 0 0
        let plane := fun e : Fin 2 →₀ ℕ => (((e 0 : ℝ), (e 1 : ℝ)) : ℝ × ℝ)
        let side := fun u v : ℤ × ℤ =>
          segment ℝ (((u.1 : ℝ), (u.2 : ℝ)) : ℝ × ℝ) (((v.1 : ℝ), (v.2 : ℝ)) : ℝ × ℝ)
        (∀ e, IsDominantExponent y.ring A l m e ↔ e ∈ A.support ∧ plane e ∈ side u v) ∧
          ∀ u' v' : ℤ × ℤ, A.IsNewtonSide u' v' →
            (∀ e, IsDominantExponent y.ring A l m e → plane e ∈ side u' v') →
              side u' v' = side u v) ∧
      IsCoprime p q ∧ Slope.ofSegment (0, 0) (q, p) = Slope.ofSegment u v ∧
      ∀ i j : ℤ, (CharacterVariety.curveTautologicalRep D (ℓ ^ i * μ ^ j)).1.trace ∈ y.ring ↔
        i * p = j * q := by
  obtain ⟨D, f, y, p, q, ⟨htri, hf, hfA, hid⟩, ⟨hyi, hl, hm, hne, hdom, huniq⟩, hpq, hslope, hreg⟩ :=
    exists_idealPoint_of_isNewtonSide hB hAB h
  have hA0 : A ≠ 0 := fun h0 => by
    obtain ⟨e, he, -⟩ := exists_support_eq_of_isNewtonSide h
    simp [h0] at he
  obtain ⟨L₀, φ, ⟨hcomp, π, hπ, hcl⟩, hφ, x, hx, hxi⟩ :=
    exists_torusComponent D htri hA0 hf hfA hid y hne
  have hval : ∀ (ρ : D.carrier) (z : (torusZeroLocus A).Point),
      z.1 = eigenvalueMap ℓ μ ⟨ρ.1, htri ρ.1 ρ.2⟩ ↔ π ρ = z := fun ρ z => by
    have h0 : (π ρ).1 = eigenvalueMap ℓ μ ⟨ρ.1, htri ρ.1 ρ.2⟩ :=
      funext (Fin.forall_fin_two.2 ⟨Units.ext (hπ ρ).1, Units.ext (hπ ρ).2⟩)
    rw [← h0]
    exact ⟨fun h => (Subtype.ext h).symm, fun h => by rw [h]⟩
  have hmaps : MapsDominantlyOnto ℓ μ D L₀ := by
    refine ⟨htri, fun ρ => ⟨π ρ, ?_, (hval ρ _).2 rfl⟩, ?_⟩
    · rw [← hcl]
      exact @subset_closure _ (AlgebraicSet.zariskiTopology (torusZeroLocus A).regularFunctions) _ _
        (Set.mem_range_self ρ)
    · rw [← hcl]
      exact congrArg _ (Set.ext fun z => exists_congr fun ρ => hval ρ z)
  exact ⟨D, L₀, y, x, p, q, ⟨hcomp, hmaps⟩, ⟨hyi, ⟨hmaps, φ, hφ.1, hφ.2, hx⟩, hxi⟩,
    ⟨fun e => ⟨fun hd => ⟨hd.1, (hdom e hd.1).1 hd⟩, fun hs => (hdom e hs.1).2 hs.2⟩, huniq⟩,
    hpq, hslope, hreg⟩

end StandardForms.NewtonPolygon
