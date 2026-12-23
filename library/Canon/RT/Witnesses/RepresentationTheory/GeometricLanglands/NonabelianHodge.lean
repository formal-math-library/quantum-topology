import Canon.Lemmas.Topology.FiberBundle.UniversalPrincipalBundle
import Canon.RepresentationTheory.GeometricLanglands.NonabelianHodge
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.CategoryTheory.Preadditive.SingleObj
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.FiberBundle.Constructions
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle


noncomputable section

open CategoryTheory CategoryTheory.DGCategory Bundle Topology

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.NonabelianHodge


instance linearSingleObj {R : Type} [Ring R] [Algebra ℚ R] : Linear ℚ (SingleObj R) where
  homModule _ _ := inferInstanceAs (Module ℚ R)
  smul_comp _ _ _ r f g := mul_smul_comm r g f
  comp_smul _ _ _ f r g := smul_mul_assoc r g f

abbrev Pol := AddMonoidAlgebra ℚ ℕ

def kd : Pol →ₗ[ℚ] Pol :=
  Finsupp.linearCombination ℚ (fun n : ℕ => if Odd n then AddMonoidAlgebra.single (n + 1) (1 : ℚ)
    else 0) ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

theorem kd_single (n : ℕ) (c : ℚ) :
    kd (AddMonoidAlgebra.single n c) = if Odd n then AddMonoidAlgebra.single (n + 1) c else 0 := by
  split_ifs with h <;>
    simp [kd, AddMonoidAlgebra.coeff_single, Finsupp.linearCombination_single, h]

theorem mem_grade_single {i : ℕ} {f : Pol} (hf : f ∈ AddMonoidAlgebra.grade ℚ i) :
    ∃ c : ℚ, f = AddMonoidAlgebra.single i c := by
  obtain ⟨c, rfl⟩ := (AddMonoidAlgebra.mem_grade_iff' (R := ℚ) (m := i) (a := f)).1 hf
  exact ⟨c, rfl⟩

theorem kd_mul {i : ℕ} (f : Pol) {g : Pol} (hg : g ∈ AddMonoidAlgebra.grade ℚ i) :
    kd (g * f) = kd g * f + (-1 : ℚ) ^ i • (g * kd f) := by
  obtain ⟨c, rfl⟩ := mem_grade_single hg
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂, smul_add]; abel
  | single j e =>
    have e1 : i + 1 + j = i + j + 1 := by omega
    have e2 : i + (j + 1) = i + j + 1 := by omega
    rcases Nat.even_or_odd i with hi | hi <;> rcases Nat.even_or_odd j with hj | hj <;>
      simp [AddMonoidAlgebra.single_mul_single, kd_single, e1, e2, Nat.odd_add, hi, hj,
        Nat.not_odd_iff_even.2, Odd.neg_one_pow]

instance koszulDG : DGCategory ℚ (SingleObj Pol) where
  homDeg _ _ i := AddMonoidAlgebra.grade ℚ i
  isInternal _ _ := AddMonoidAlgebra.grade.isInternal
  id_mem _ := by
    change AddMonoidAlgebra.single 0 (1 : ℚ) ∈ _
    exact AddMonoidAlgebra.single_mem_grade _ _
  comp_mem := by
    intro X Y Z i j f g hf hg
    obtain ⟨c, rfl⟩ := mem_grade_single hf
    obtain ⟨e, rfl⟩ := mem_grade_single hg
    change AddMonoidAlgebra.single j e * AddMonoidAlgebra.single i c ∈ AddMonoidAlgebra.grade ℚ _
    rw [AddMonoidAlgebra.single_mul_single, add_comm]
    exact AddMonoidAlgebra.single_mem_grade _ _
  d _ _ := kd
  d_mem := by
    intro X Y i f hf
    obtain ⟨c, rfl⟩ := mem_grade_single hf
    change kd _ ∈ _
    rw [kd_single]; split_ifs
    · exact AddMonoidAlgebra.single_mem_grade _ _
    · exact Submodule.zero_mem _
  d_d f := by
    change kd (kd f) = 0
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f₁ f₂ h₁ h₂ => simp [h₁, h₂]
    | single n c =>
      rw [kd_single]; split_ifs with h
      · rw [kd_single, if_neg (by simpa [Nat.odd_add_one] using h)]
      · simp
  d_id _ := by
    change kd (AddMonoidAlgebra.single 0 1) = 0
    simp [kd_single]
  d_comp f _ hg := kd_mul f hg

def twoIso : SingleObj.star Pol ≅ SingleObj.star Pol where
  hom := (AddMonoidAlgebra.single 0 (2 : ℚ) : Pol)
  inv := (AddMonoidAlgebra.single 0 (1 / 2 : ℚ) : Pol)
  hom_inv_id := by
    change (AddMonoidAlgebra.single 0 (1 / 2 : ℚ) * AddMonoidAlgebra.single 0 (2 : ℚ) : Pol) = 1
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]; norm_num
  inv_hom_id := by
    change (AddMonoidAlgebra.single 0 (2 : ℚ) * AddMonoidAlgebra.single 0 (1 / 2 : ℚ) : Pol) = 1
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]; norm_num

theorem const_mem_and_closed (c : ℚ) :
    (AddMonoidAlgebra.single 0 c : Pol) ∈ homDeg (SingleObj.star Pol) (SingleObj.star Pol) 0 ∧
      d (SingleObj.star Pol) (SingleObj.star Pol) (AddMonoidAlgebra.single 0 c : Pol) = 0 :=
  ⟨AddMonoidAlgebra.single_mem_grade _ _, by change kd _ = 0; simp [kd_single]⟩

def koszulTwoDGIso : DGIso (SingleObj.star Pol) (SingleObj.star Pol) where
  toIso := twoIso
  hom_mem := (const_mem_and_closed 2).1
  inv_mem := (const_mem_and_closed (1 / 2)).1
  d_hom := (const_mem_and_closed 2).2
  d_inv := (const_mem_and_closed (1 / 2)).2


def signRepObj : RepresentationGroupoid (Multiplicative ℤ) ℂˣ := ⟨zpowersHom ℂˣ (-1)⟩


abbrev Zm := Multiplicative ℤ

instance deckAction : MulAction Zm ℝ where
  smul n x := x + ((Multiplicative.toAdd n : ℤ) : ℝ)
  one_smul x := by change x + ((0 : ℤ) : ℝ) = x; simp
  mul_smul a b x := by
    change x + ((Multiplicative.toAdd a + Multiplicative.toAdd b : ℤ) : ℝ) =
      x + ((Multiplicative.toAdd b : ℤ) : ℝ) + ((Multiplicative.toAdd a : ℤ) : ℝ)
    push_cast; ring

theorem deck_smul (n : Zm) (x : ℝ) : n • x = x + ((Multiplicative.toAdd n : ℤ) : ℝ) := rfl

instance : ContinuousSMul Zm ℝ :=
  ⟨continuous_snd.add (continuous_of_discreteTopology.comp continuous_fst)⟩

instance : IsCancelSMul Zm ℝ where
  left_cancel' a b c h := by simpa [deck_smul] using h
  right_cancel' a b c h := by
    simp only [deck_smul, add_right_inj, Int.cast_inj] at h
    exact Multiplicative.toAdd.injective h

instance : ProperlyDiscontinuousSMul Zm ℝ where
  finite_disjoint_inter_image {K L} hK hL := by
    obtain ⟨a, ha⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨b, hb⟩ := hL.isBounded.subset_closedBall 0
    refine ((Set.finite_Icc (-⌈a + b⌉) ⌈a + b⌉).image Multiplicative.ofAdd).subset ?_
    rintro n ⟨_, ⟨x, hx, rfl⟩, hy⟩
    refine ⟨Multiplicative.toAdd n, ?_, rfl⟩
    have h1 := ha hx
    have h2 := hb hy
    simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, deck_smul] at h1 h2
    have h3 : |((Multiplicative.toAdd n : ℤ) : ℝ)| ≤ a + b := by
      have := abs_sub (x + ((Multiplicative.toAdd n : ℤ) : ℝ)) x
      simp only [add_sub_cancel_left] at this
      linarith
    have h4 : |Multiplicative.toAdd n| ≤ ⌈a + b⌉ := by
      have : ((|Multiplicative.toAdd n| : ℤ) : ℝ) ≤ a + b := by push_cast; exact h3
      exact_mod_cast this.trans (Int.le_ceil _)
    exact abs_le.1 h4

abbrev BZ := Quotient (MulAction.orbitRel Zm ℝ)

theorem covering_BZ : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel Zm ℝ)) Zm :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

theorem orbit_eq_iff {x y : ℝ} :
    (Quotient.mk (MulAction.orbitRel Zm ℝ) x = Quotient.mk _ y) ↔ ∃ n : ℤ, x = y + n := by
  rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨n, rfl⟩; exact ⟨Multiplicative.toAdd n, rfl⟩
  · rintro ⟨n, rfl⟩; exact ⟨Multiplicative.ofAdd n, rfl⟩

/-- The orbit space `ℝ / ℤ` is compact: it is the image of the unit interval. -/
theorem compactSpace_quotient : CompactSpace (Quotient (MulAction.orbitRel (Zm) ℝ)) := by
  refine ⟨?_⟩
  have hsurj : Quotient.mk (MulAction.orbitRel (Zm) ℝ) '' Set.Icc 0 1 = Set.univ := by
    refine Set.eq_univ_of_forall fun b => ?_
    obtain ⟨x, rfl⟩ := Quotient.exists_rep b
    exact ⟨Int.fract x, ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, Quotient.sound
      ⟨Multiplicative.ofAdd (-⌊x⌋), by simp [deck_smul, Int.fract, sub_eq_add_neg]⟩⟩
  rw [← hsurj]
  exact isCompact_Icc.image continuous_quotient_mk'

/-- The orbit space `ℝ / ℤ` is Hausdorff. -/
theorem t2Space_quotient : T2Space (Quotient (MulAction.orbitRel (Zm) ℝ)) := by
  rw [t2Space_iff_of_isOpenQuotientMap MulAction.isOpenQuotientMap_quotientMk]
  have : {q : (ℝ × ℝ) | Quotient.mk (MulAction.orbitRel (Zm) ℝ) q.1 = Quotient.mk _ q.2} =
      (fun q : ℝ × ℝ => q.1 - q.2) ⁻¹' Set.range ((↑) : ℤ → ℝ) := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_range, Quotient.eq,
      MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨Multiplicative.toAdd g, by rw [← hg, deck_smul]; ring⟩
    · rintro ⟨n, hn⟩
      exact ⟨Multiplicative.ofAdd n, by rw [deck_smul, toAdd_ofAdd, hn]; ring⟩
  rw [this]
  exact Int.isClosedEmbedding_coe_real.isClosed_range.preimage (continuous_fst.sub continuous_snd)

/-- Integer translation of `ℝ` is free. -/
theorem free_translation (g : Zm) (x : ℝ) (h : g • x = x) : g = 1 := by
  rw [deck_smul, add_eq_left, Int.cast_eq_zero] at h
  exact Multiplicative.toAdd.injective h

/-- The orbit map of integer translation has local sections. -/
theorem exists_localSection_translation (b : Quotient (MulAction.orbitRel (Zm) ℝ)) :
    ∃ U : Set (Quotient (MulAction.orbitRel (Zm) ℝ)), IsOpen U ∧ b ∈ U ∧
      ∃ s : U → ℝ, Continuous s ∧ ∀ y, Quotient.mk _ (s y) = y.1 := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep b
  obtain ⟨e, hx, he⟩ := covering_BZ.isCoveringMap.isLocalHomeomorph x
  refine ⟨e.target, e.open_target, ?_, fun y => e.symm y, ?_, fun y => ?_⟩
  · rw [he]; exact e.map_source hx
  · exact e.continuousOn_symm.domRestrict
  · change Quotient.mk _ (e.symm y) = y.1
    rw [he]; exact e.right_inv y.2

/-- Integer translation has a continuous translation function. -/
theorem exists_translation_translation : ∃ τ : {p : ℝ × ℝ //
    Quotient.mk (MulAction.orbitRel (Zm) ℝ) p.1 = Quotient.mk _ p.2} → Zm,
      Continuous τ ∧ ∀ p, τ p • p.1.1 = p.1.2 := by
  let f : {p : ℝ × ℝ // Quotient.mk (MulAction.orbitRel Zm ℝ) p.1 = Quotient.mk _ p.2} → ℤ :=
    fun p => round (p.1.2 - p.1.1)
  have hf : ∀ p, (f p : ℝ) = p.1.2 - p.1.1 := by
    rintro ⟨⟨x, y⟩, h⟩
    obtain ⟨n, hn⟩ := orbit_eq_iff.1 h.symm
    change ((round (y - x) : ℤ) : ℝ) = y - x
    rw [show y - x = n by simp only at hn; rw [hn]; ring, round_intCast]
  refine ⟨fun p => Multiplicative.ofAdd (f p), ?_, fun p => ?_⟩
  · refine continuous_ofAdd.comp (Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 ?_)
    have : ((↑) : ℤ → ℝ) ∘ f = fun p => p.1.2 - p.1.1 := funext hf
    rw [this]
    fun_prop
  · change p.1.1 + (f p : ℝ) = p.1.2
    rw [hf]; ring

abbrev univZ : UniversalPrincipalBundle Zm where
  E := ℝ
  free := free_translation
  isNumerable :=
    haveI := t2Space_quotient
    haveI := compactSpace_quotient
    .of_paracompactSpace free_translation exists_localSection_translation
      exists_translation_translation

abbrev V1 := EuclideanSpace ℂ (Fin 1)

def signRep : Representation ℂ Zm V1 where
  toFun n := ((-1 : ℂ) ^ Multiplicative.toAdd n) • LinearMap.id
  map_one' := by ext v : 1; simp
  map_mul' a b := LinearMap.ext fun v => by
    change ((-1 : ℂ) ^ (Multiplicative.toAdd a + Multiplicative.toAdd b)) • v =
      ((-1 : ℂ) ^ Multiplicative.toAdd a) • ((-1 : ℂ) ^ Multiplicative.toAdd b) • v
    rw [zpow_add₀ (by norm_num), mul_smul]

theorem signRep_apply (n : Zm) (v : V1) :
    signRep n v = ((-1 : ℂ) ^ Multiplicative.toAdd n) • v := rfl

def phase (x : ℝ) : ℂ := Complex.exp (↑(Real.pi * x) * Complex.I)

theorem phase_ne_zero (x : ℝ) : phase x ≠ 0 := Complex.exp_ne_zero _

theorem continuous_phase : Continuous phase := by unfold phase; fun_prop

theorem phase_add_int (x : ℝ) (n : ℤ) : phase (x + n) = (-1 : ℂ) ^ n * phase x := by
  unfold phase
  rw [show (↑(Real.pi * (x + n)) * Complex.I : ℂ) =
    n * (Real.pi * Complex.I) + ↑(Real.pi * x) * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]

abbrev borelRel : ℝ × V1 → ℝ × V1 → Prop :=
  fun a b => ∃ h : Zm, b = (h • a.1, signRep h a.2)

def borelToProd : Quot borelRel → BZ × V1 :=
  Quot.lift (fun a : ℝ × V1 => (Quotient.mk _ a.1, (phase a.1)⁻¹ • a.2)) (by
    rintro ⟨x, v⟩ _ ⟨h, rfl⟩
    refine Prod.ext (orbit_eq_iff.2 ⟨Multiplicative.toAdd h, rfl⟩).symm ?_
    · have h1 : ((-1 : ℂ) ^ Multiplicative.toAdd h) ≠ 0 := zpow_ne_zero _ (by norm_num)
      change (phase x)⁻¹ • v =
        (phase (x + ((Multiplicative.toAdd h : ℤ) : ℝ)))⁻¹ • ((-1 : ℂ) ^ Multiplicative.toAdd h • v)
      rw [phase_add_int, smul_smul, mul_inv, mul_comm (((-1 : ℂ) ^ _)⁻¹), mul_assoc,
        inv_mul_cancel₀ h1, mul_one])

def prodToBorel : BZ × V1 → Quot borelRel := fun p =>
  Quotient.lift (fun x : ℝ => (Quot.mk borelRel (x, phase x • p.2))) (by
    intro x y hxy
    obtain ⟨n, rfl⟩ := orbit_eq_iff.1 (Quotient.sound hxy)
    refine (Quot.sound ⟨Multiplicative.ofAdd n, ?_⟩).symm
    refine Prod.ext rfl ?_
    change phase (y + n) • p.2 = (-1 : ℂ) ^ n • phase y • p.2
    rw [phase_add_int, mul_smul]) p.1

theorem continuous_prodToBorel : Continuous prodToBorel := by
  have hq : IsQuotientMap (Prod.map (Quotient.mk (MulAction.orbitRel Zm ℝ)) (id : V1 → V1)) :=
    (covering_BZ.isOpenQuotientMap.prodMap IsOpenQuotientMap.id).isQuotientMap
  rw [hq.continuous_iff]
  change Continuous fun a : ℝ × V1 => Quot.mk borelRel (a.1, phase a.1 • a.2)
  exact continuous_quot_mk.comp
    (continuous_fst.prodMk ((continuous_phase.comp continuous_fst).smul continuous_snd))

def borelHomeomorph : BZ × V1 ≃ₜ Quot borelRel where
  toFun := prodToBorel
  invFun := borelToProd
  left_inv := by
    rintro ⟨b, v⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep b
    change (Quotient.mk _ x, (phase x)⁻¹ • phase x • v) = _
    rw [smul_smul, inv_mul_cancel₀ (phase_ne_zero x), one_smul]
  right_inv := by
    rintro ⟨x, v⟩
    change Quot.mk borelRel (x, phase x • (phase x)⁻¹ • v) = _
    rw [smul_smul, mul_inv_cancel₀ (phase_ne_zero x), one_smul]
  continuous_toFun := continuous_prodToBorel
  continuous_invFun := continuous_quot_lift _ <| (continuous_quot_mk.comp continuous_fst).prodMk
    (((continuous_phase.comp continuous_fst).inv₀ fun a => phase_ne_zero a.1).smul
      continuous_snd)

def moebiusBorelBundle : signRep.BorelVectorBundle univZ 1 where
  continuous_action := by
    change Continuous fun p : Zm × V1 => ((-1 : ℂ) ^ Multiplicative.toAdd p.1) • p.2
    exact ((continuous_of_discreteTopology
      (f := fun n : Zm => (-1 : ℂ) ^ Multiplicative.toAdd n)).comp continuous_fst).smul
      continuous_snd
  fibre := Bundle.Trivial BZ V1
  toBorel := (Bundle.Trivial.homeomorphProd BZ V1).trans borelHomeomorph
  toBorel_mk x := ⟨LinearEquiv.smulOfUnit (Units.mk0 (phase x) (phase_ne_zero x)),
    fun _ => rfl⟩

end RT.Witnesses.RepresentationTheory.GeometricLanglands.NonabelianHodge
