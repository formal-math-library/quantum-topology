import Canon.AlgebraicGeometry.Perverse.HardLefschetz
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Maps

open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace RT.Witnesses.AlgebraicGeometry.Perverse.HardLefschetz

/-- The grading of `ℤ[x₀, x₁]` by degree. -/
abbrev 𝒜 : ℕ → Submodule ℤ (MvPolynomial (Fin 2) ℤ) := MvPolynomial.homogeneousSubmodule (Fin 2) ℤ

/-- The homogeneous coordinate `xᵢ`. -/
abbrev x (i : Fin 2) : MvPolynomial (Fin 2) ℤ := MvPolynomial.X i

theorem X_mem (i : Fin 2) : x i ∈ 𝒜 1 :=
  MvPolynomial.isHomogeneous_X ℤ i

/-- The coordinate `x_j / x_i` of the chart `D₊(xᵢ)`. -/
def ratio (i j : Fin 2) : HomogeneousLocalization.Away 𝒜 (x i) :=
  HomogeneousLocalization.Away.mk 𝒜 (X_mem i) 1 (x j) (by simpa using X_mem j)

/-- `ℤ[t] → (ℤ[x₀, x₁]_{xᵢ})₀`, `t ↦ x_j / x_i`. -/
def toAway (i j : Fin 2) :
    MvPolynomial (Fin 1) ℤ →+* HomogeneousLocalization.Away 𝒜 (x i) :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) fun _ => ratio i j

/-- Dehomogenisation `xᵢ ↦ 1`, `x_j ↦ t` on `ℤ[x₀, x₁]`. -/
def dehom (i : Fin 2) : MvPolynomial (Fin 2) ℤ →+* MvPolynomial (Fin 1) ℤ :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) fun k => if k = i then 1 else MvPolynomial.X 0

/-- `(ℤ[x₀, x₁]_{xᵢ})₀ → ℤ[t]`, dehomogenisation. -/
def ofAway (i : Fin 2) :
    HomogeneousLocalization.Away 𝒜 (x i) →+* MvPolynomial (Fin 1) ℤ :=
  (IsLocalization.Away.lift (x i) (g := dehom i) (by simp [dehom])).comp
    (algebraMap _ (Localization.Away (x i)))

theorem ofAway_mk (i : Fin 2) (n : ℕ) (a : MvPolynomial (Fin 2) ℤ) (ha) :
    ofAway i (HomogeneousLocalization.Away.mk 𝒜 (X_mem i) n a ha) = dehom i a := by
  simp only [ofAway, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    HomogeneousLocalization.Away.val_mk]
  rw [Localization.mk_eq_mk', IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
  simp [dehom]

theorem ofAway_toAway (i j : Fin 2) (hij : i ≠ j) (p : MvPolynomial (Fin 1) ℤ) :
    ofAway i (toAway i j p) = p := by
  have : (ofAway i).comp (toAway i j) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro k
      fin_cases k
      simp [toAway, ratio, ofAway_mk, dehom, hij.symm]
  exact congr($this p)

theorem eval₂_intCast {σ R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (g : σ → S)
    (n : ℤ) : (n : MvPolynomial σ R).eval₂ f g = n :=
  map_intCast (MvPolynomial.eval₂Hom f g) n

theorem val_toAway (i j : Fin 2) (q : MvPolynomial (Fin 1) ℤ) :
    (toAway i j q).val = MvPolynomial.eval₂ (Int.castRingHom _)
      (fun _ => (ratio i j).val) q := by
  have : (algebraMap (HomogeneousLocalization.Away 𝒜 (x i)) (Localization.Away (x i))).comp
      (toAway i j) = MvPolynomial.eval₂Hom (Int.castRingHom _) (fun _ => (ratio i j).val) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro k; simp [toAway]
  exact congr($this q)

theorem ratio_mul (i j : Fin 2) :
    (ratio i j).val * algebraMap _ (Localization.Away (x i)) (x i) =
      algebraMap _ (Localization.Away (x i)) (x j) := by
  rw [ratio, HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk']
  simpa using IsLocalization.mk'_spec (Localization.Away (x i)) (x j) ⟨x i ^ 1, 1, rfl⟩

theorem toAway_ofAway (i j : Fin 2) (hij : i ≠ j) (y : HomogeneousLocalization.Away 𝒜 (x i)) :
    toAway i j (ofAway i y) = y := by
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 (X_mem i) y
  rw [ofAway_mk]
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.Away.val_mk, val_toAway, Localization.mk_eq_mk', eq_comm,
    IsLocalization.mk'_eq_iff_eq_mul]
  have hh : a.IsHomogeneous n := by simpa using ha
  have hr := ratio_mul i j
  set r := (ratio i j).val
  set ι := algebraMap (MvPolynomial (Fin 2) ℤ) (Localization.Away (x i))
  change ι a = _ * ι (x i ^ n)
  conv_lhs => rw [a.as_sum]
  conv_rhs => rw [a.as_sum]
  rw [map_sum, map_sum, MvPolynomial.eval₂_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : m 0 + m 1 = n := by
    have := hh (MvPolynomial.mem_support_iff.1 hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  subst hdeg
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at *
  all_goals first
    | exact absurd rfl hij
    | simp only [dehom, MvPolynomial.monomial_eq, Finsupp.prod_fintype, Fin.prod_univ_two,
        ι, x, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
        MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, map_mul, map_pow, Fin.isValue,
        if_true, if_false, one_pow, mul_one, one_mul, eq_intCast, Int.cast_id,
        eval₂_intCast, zero_ne_one, one_ne_zero, pow_zero, implies_true, ↓reduceIte,
        map_intCast] at hr ⊢
      rw [← hr]
      ring

theorem ne_rev (i : Fin 2) : i ≠ i.rev := by fin_cases i <;> decide

/-- The chart ring `(ℤ[x₀, x₁]_{xᵢ})₀ ≅ ℤ[t]`. -/
def awayEquiv (i : Fin 2) :
    HomogeneousLocalization.Away 𝒜 (x i) ≃ₐ[ℤ] MvPolynomial (Fin 1) ℤ :=
  RingEquiv.toIntAlgEquiv (RingEquiv.ofRingHom (ofAway i) (toAway i i.rev)
    (RingHom.ext (ofAway_toAway i i.rev (ne_rev i)))
    (RingHom.ext (toAway_ofAway i i.rev (ne_rev i))))

instance : Algebra.Smooth ℤ (MvPolynomial (Fin 1) ℤ) := {}

theorem smooth_away (i : Fin 2) : Algebra.Smooth ℤ (HomogeneousLocalization.Away 𝒜 (x i)) :=
  Algebra.Smooth.of_equiv (awayEquiv i).symm

/-- `K ⊗ (ℤ[x₀, x₁]_{xᵢ})₀ ≅ K[t]` is a domain. -/
theorem isDomain_tensor (i : Fin 2) (K : Type) [Field K] :
    IsDomain (HomogeneousLocalization.Away 𝒜 (x i) ⊗[ℤ] K) := by
  let e : HomogeneousLocalization.Away 𝒜 (x i) ⊗[ℤ] K ≃+* MvPolynomial (Fin 1) K :=
    (Algebra.TensorProduct.congr (awayEquiv i) AlgEquiv.refl).toRingEquiv.trans
      ((Algebra.TensorProduct.comm ℤ _ K).toRingEquiv.trans
        (MvPolynomial.scalarRTensorAlgEquiv (R := ℤ) (N := K)).toRingEquiv)
  exact Function.Injective.isDomain e.toRingHom e.injective

/-- The projective line `ℙ¹_ℤ = Proj ℤ[x₀, x₁]`. -/
abbrev P1 : Scheme.{0} := Proj 𝒜

/-- The structure morphism `ℙ¹_ℤ → Spec ℤ`. -/
def toZ : P1 ⟶ Spec (.of ℤ) := specZIsTerminal.from _

/-- The chart `Spec (ℤ[x₀, x₁]_{xᵢ})₀ = D₊(xᵢ) ⊆ ℙ¹_ℤ`. -/
def chart (i : Fin 2) : Spec (.of (HomogeneousLocalization.Away 𝒜 (x i))) ⟶ P1 :=
  Proj.awayι 𝒜 (x i) (X_mem i) one_pos

instance (i : Fin 2) : IsOpenImmersion (chart i) := by unfold chart; infer_instance

theorem chart_toZ (i : Fin 2) :
    chart i ≫ toZ = Spec.map (CommRingCat.ofHom (algebraMap ℤ _)) :=
  specZIsTerminal.hom_ext _ _

theorem irrelevant_le : (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ Ideal.span (Set.range x) := by
  intro z hz
  rw [HomogeneousIdeal.mem_iff, HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply] at hz
  have h0 : MvPolynomial.coeff 0 z = 0 := by
    have hd : (↑(DirectSum.decompose 𝒜 z 0) : MvPolynomial (Fin 2) ℤ) =
        MvPolynomial.homogeneousComponent 0 z := MvPolynomial.decomposition.decompose'_apply z 0
    rw [hd, MvPolynomial.homogeneousComponent_zero] at hz
    exact MvPolynomial.C_eq_zero.1 hz
  rw [show Set.range x = MvPolynomial.X '' Set.univ by ext; simp [x],
    MvPolynomial.mem_ideal_span_X_image]
  intro m hm
  have : m ≠ 0 := fun h => by subst h; exact (MvPolynomial.mem_support_iff.1 hm) h0
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 this
  exact ⟨i, trivial, hi⟩

theorem mem_range_chart (p : P1) : ∃ i, p ∈ Set.range (chart i) := by
  have h := Proj.iSup_basicOpen_eq_top 𝒜 x irrelevant_le
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 (h.ge (Set.mem_univ p))
  refine ⟨i, ?_⟩
  have : (chart i).opensRange = Proj.basicOpen 𝒜 (x i) := Proj.opensRange_awayι _ _ _ _
  rw [← this] at hi
  exact hi

theorem smooth_chart_toZ (i : Fin 2) : Smooth (chart i ≫ toZ) := by
  rw [chart_toZ, HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom,
    RingHom.smooth_algebraMap]
  exact smooth_away i

theorem smooth_toZ : Smooth toZ := by
  have : IsZariskiLocalAtSource @Smooth.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth) (Q := RingHom.Smooth)
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth)
    (Proj.affineOpenCoverOfIrrelevantLESpan 𝒜 x (fun i => X_mem i) (fun _ => one_pos)
      irrelevant_le).openCover]
  exact fun i => smooth_chart_toZ i

/-- The point `[1 : 1]` of `ℙ¹_ℤ`, in `D₊(x₀x₁)`. -/
def ev11 : HomogeneousLocalization.Away 𝒜 (x 0 * x 1) →+* ℤ :=
  (IsLocalization.Away.lift (x 0 * x 1) (g := MvPolynomial.eval fun _ => (1 : ℤ))
    (by simp [x])).comp (algebraMap _ (Localization.Away (x 0 * x 1)))

theorem X01_mem : x 0 * x 1 ∈ 𝒜 2 := SetLike.mul_mem_graded (X_mem 0) (X_mem 1)

/-- The point `[1 : 1] : Spec ℤ → ℙ¹_ℤ`. -/
def pt11 : Spec (.of ℤ) ⟶ P1 :=
  Spec.map (CommRingCat.ofHom ev11) ≫ Proj.awayι 𝒜 (x 0 * x 1) X01_mem two_pos

theorem pt11_mem (q : Spec (.of ℤ)) (i : Fin 2) : pt11 q ∈ Set.range (chart i) := by
  have h1 : pt11 q ∈ Proj.basicOpen 𝒜 (x 0 * x 1) := by
    rw [← Proj.opensRange_awayι _ _ X01_mem two_pos]
    exact ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩
  rw [Proj.basicOpen_mul] at h1
  have : (chart i).opensRange = Proj.basicOpen 𝒜 (x i) := Proj.opensRange_awayι _ _ _ _
  change pt11 q ∈ (chart i).opensRange
  rw [this]
  fin_cases i
  · exact h1.1
  · exact h1.2

theorem geometricallyConnected_toZ : GeometricallyConnected toZ := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ y => ?_⟩
  have hy : y = Spec.map (CommRingCat.ofHom (algebraMap ℤ K)) := specZIsTerminal.hom_ext _ _
  have key : ∀ i : Fin 2,
      _root_.IsPreconnected (Set.range (pullback.snd (chart i) (pullback.fst toZ y))) := by
    intro i
    have := isDomain_tensor i K
    let e : pullback (chart i) (pullback.fst toZ y) ≅
        Spec (.of (HomogeneousLocalization.Away 𝒜 (x i) ⊗[ℤ] K)) :=
      pullbackRightPullbackFstIso toZ y (chart i) ≪≫ pullback.congrHom (chart_toZ i) hy ≪≫
        pullbackSpecIso ℤ _ K
    have hs : Function.Surjective e.inv := e.inv.homeomorph.surjective
    have hr : Set.range (e.inv ≫ pullback.snd (chart i) (pullback.fst toZ y)) =
        Set.range (pullback.snd (chart i) (pullback.fst toZ y)) := by
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, hs.range_comp]
    rw [← hr, ← Set.image_univ]
    exact (IsIrreducible.isConnected (IrreducibleSpace.isIrreducible_univ _)).isPreconnected.image _
      (Scheme.Hom.continuous _).continuousOn
  have hcov : ∀ z, z ∈ Set.range (pullback.snd (chart 0) (pullback.fst toZ y)) ∪
      Set.range (pullback.snd (chart 1) (pullback.fst toZ y)) := by
    intro z
    rw [AlgebraicGeometry.Scheme.Pullback.range_snd, AlgebraicGeometry.Scheme.Pullback.range_snd]
    obtain ⟨i, hi⟩ := mem_range_chart (pullback.fst toZ y z)
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  let s : Spec (.of K) ⟶ pullback toZ y :=
    pullback.lift (y ≫ pt11) (𝟙 _) (specZIsTerminal.hom_ext _ _)
  obtain ⟨p0⟩ : Nonempty (Spec (.of K)) := inferInstance
  have hq : ∀ i : Fin 2, s p0 ∈ Set.range (pullback.snd (chart i) (pullback.fst toZ y)) := by
    intro i
    rw [AlgebraicGeometry.Scheme.Pullback.range_snd]
    change pullback.fst toZ y (s p0) ∈ Set.range (chart i)
    rw [← Scheme.Hom.comp_apply, pullback.lift_fst, Scheme.Hom.comp_apply]
    exact pt11_mem _ i
  refine connectedSpace_iff_univ.2 ⟨⟨s p0, trivial⟩, ?_⟩
  have hu : (Set.univ : Set ↥(pullback toZ y)) =
      Set.range (pullback.snd (chart 0) (pullback.fst toZ y)) ∪
        Set.range (pullback.snd (chart 1) (pullback.fst toZ y)) :=
    Set.eq_univ_of_forall hcov |>.symm
  rw [hu]
  exact (key 0).union (s p0) (hq 0) (hq 1) (key 1)

theorem coe_grade0 (n : ℤ) :
    ((algebraMap ℤ (𝒜 0) n : 𝒜 0) : MvPolynomial (Fin 2) ℤ) = MvPolynomial.C n := by
  rw [eq_intCast, SetLike.GradeZero.coe_intCast, eq_intCast]

theorem grade0_bijective : Function.Bijective (algebraMap ℤ (𝒜 0)) := by
  constructor
  · intro a b h
    have := congrArg (fun q : 𝒜 0 => MvPolynomial.coeff 0 (q : MvPolynomial (Fin 2) ℤ)) h
    simpa only [coe_grade0, MvPolynomial.coeff_zero_C] using this
  · rintro ⟨z, hz⟩
    refine ⟨MvPolynomial.coeff 0 z, Subtype.ext ?_⟩
    have hz' : z.IsHomogeneous 0 := hz
    have hC : z = MvPolynomial.C (MvPolynomial.coeff 0 z) := by
      by_cases h0 : z = 0
      · subst h0; simp
      · exact MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (hz'.totalDegree h0)
    rw [coe_grade0]
    exact hC.symm

instance : IsScalarTower ℤ (𝒜 0) (MvPolynomial (Fin 2) ℤ) :=
  ⟨fun n a b => by
    rw [Algebra.smul_def, Algebra.smul_def, zsmul_eq_mul]
    simp only [Algebra.smul_def, map_mul, map_intCast, eq_intCast, mul_assoc]⟩

instance : Algebra.FiniteType (𝒜 0) (MvPolynomial (Fin 2) ℤ) :=
  Algebra.FiniteType.of_restrictScalars_finiteType ℤ (𝒜 0) _

theorem isIso_grade0 : IsIso (specZIsTerminal.from (Spec (.of (𝒜 0)))) := by
  have h : specZIsTerminal.from (Spec (.of (𝒜 0))) =
      Spec.map (CommRingCat.ofHom (RingEquiv.ofBijective _ grade0_bijective).toRingHom) :=
    specZIsTerminal.hom_ext _ _
  rw [h]
  exact (Scheme.Spec.mapIso
    (RingEquiv.toCommRingCatIso (RingEquiv.ofBijective _ grade0_bijective)).op).isIso_hom

theorem isProper_toZ : IsProper toZ := by
  have := isIso_grade0
  have h : toZ = Proj.toSpecZero 𝒜 ≫ specZIsTerminal.from _ := specZIsTerminal.hom_ext _ _
  rw [h]
  infer_instance

/-- `ℙ¹_ℚ = Spec ℚ × ℙ¹_ℤ`. -/
abbrev P1Q : Scheme.{0} := Spec (.of ℚ) ⨯ P1

theorem isPullback_prod :
    IsPullback (prod.fst : P1Q ⟶ _) prod.snd (specZIsTerminal.from _) toZ :=
  IsPullback.of_is_product (limit.isLimit _) specZIsTerminal

/-- The grading of `(ULift ℤ)[x₀, x₁]` by degree: `ℙ¹` as the structure spells it. -/
abbrev ℬ : ℕ → Submodule (ULift.{0} ℤ) (MvPolynomial (Fin (1 + 1)) (ULift.{0} ℤ)) :=
  MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) (ULift.{0} ℤ)

/-- `ℤ[x₀, x₁] → (ULift ℤ)[x₀, x₁]`, coefficientwise. -/
def up : 𝒜 →+*ᵍ ℬ where
  toRingHom := MvPolynomial.map ULift.ringEquiv.symm.toRingHom
  map_mem hx := (MvPolynomial.mem_homogeneousSubmodule _ _).2
    (((MvPolynomial.mem_homogeneousSubmodule _ _).1 hx).map _)

/-- `(ULift ℤ)[x₀, x₁] → ℤ[x₀, x₁]`, coefficientwise. -/
def down : ℬ →+*ᵍ 𝒜 where
  toRingHom := MvPolynomial.map ULift.ringEquiv.toRingHom
  map_mem hx := (MvPolynomial.mem_homogeneousSubmodule _ _).2
    (((MvPolynomial.mem_homogeneousSubmodule _ _).1 hx).map _)

/-- The irrelevant ideal of `R[x₀, x₁]` lies in `(x₀, x₁)`. -/
theorem irrelevant_le_span (R : Type) [CommRing R] :
    (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin 2) R)).toIdeal ≤
      Ideal.span (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) R)) := by
  intro z hz
  rw [HomogeneousIdeal.mem_iff, HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply] at hz
  have h0 : MvPolynomial.coeff 0 z = 0 := by
    have hd : (↑(DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 2) R) z 0) :
        MvPolynomial (Fin 2) R) = MvPolynomial.homogeneousComponent 0 z :=
      MvPolynomial.decomposition.decompose'_apply z 0
    rw [hd, MvPolynomial.homogeneousComponent_zero] at hz
    exact MvPolynomial.C_eq_zero.1 hz
  rw [show Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) R) =
      MvPolynomial.X '' Set.univ by ext; simp, MvPolynomial.mem_ideal_span_X_image]
  intro m hm
  have : m ≠ 0 := fun h => by subst h; exact (MvPolynomial.mem_support_iff.1 hm) h0
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 this
  exact ⟨i, trivial, hi⟩

theorem irrelevant_le_up :
    HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map up := by
  rw [← _root_.toIdeal_le_toIdeal_iff, HomogeneousIdeal.toIdeal_map]
  refine (irrelevant_le_span (ULift.{0} ℤ)).trans ?_
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  have h : (MvPolynomial.X i : MvPolynomial (Fin 2) (ULift.{0} ℤ)) = up (x i) := by
    simp [up, x]
  rw [h]
  exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 one_pos (X_mem i))

theorem irrelevant_le_down :
    HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant ℬ).map down := by
  rw [← _root_.toIdeal_le_toIdeal_iff, HomogeneousIdeal.toIdeal_map]
  refine (irrelevant_le_span ℤ).trans ?_
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  have h : (MvPolynomial.X i : MvPolynomial (Fin 2) ℤ) =
      down (MvPolynomial.X i : MvPolynomial (Fin 2) (ULift.{0} ℤ)) := by
    simp [down]
  rw [h]
  exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem ℬ one_pos
    (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) i))

theorem down_comp_up : down.comp up = GradedRingHom.id 𝒜 :=
  GradedRingHom.ext fun p => by
    change MvPolynomial.map _ (MvPolynomial.map _ p) = p
    rw [MvPolynomial.map_map]
    convert MvPolynomial.map_id p
    ext n
    rfl

theorem up_comp_down : up.comp down = GradedRingHom.id ℬ :=
  GradedRingHom.ext fun p => by
    change MvPolynomial.map _ (MvPolynomial.map _ p) = p
    rw [MvPolynomial.map_map]
    convert MvPolynomial.map_id p
    ext n
    rfl

/-- `ℙ¹_ℤ ≅ Proj (ULift ℤ)[x₀, x₁]`. -/
def projIso : P1 ≅ Proj ℬ where
  hom := Proj.map down irrelevant_le_down
  inv := Proj.map up irrelevant_le_up
  hom_inv_id := by
    rw [← Proj.map_comp, ← Proj.map_id]
    congr 1
    exact down_comp_up
  inv_hom_id := by
    rw [← Proj.map_comp, ← Proj.map_id]
    congr 1
    exact up_comp_down

/-- The projective line `ℙ¹_ℚ → Spec ℚ`, embedded in `Spec ℚ × ℙ¹` by the isomorphism
`ℙ¹_ℚ ≅ Spec ℚ × Proj (ULift ℤ)[x₀, x₁]`, is a family of projective manifolds over `Spec ℚ`
(one smooth, proper, geometrically connected curve of genus 0).
Catalogue: rt-def-family-projective-manifolds. -/
theorem isFamily_projectiveLine :
    IsFamilyOfProjectiveManifolds (k := ℚ) (prod.fst : P1Q ⟶ Spec (.of ℚ)) (𝟙 _) where
  smooth_base := inferInstance
  smooth := MorphismProperty.of_isPullback isPullback_prod.flip smooth_toZ
  isProper := MorphismProperty.of_isPullback isPullback_prod.flip isProper_toZ
  geometricallyConnected :=
    MorphismProperty.of_isPullback isPullback_prod.flip geometricallyConnected_toZ
  exists_closedImmersion := ⟨1, prod.map (𝟙 _) projIso.hom, inferInstance, by simp⟩

end RT.Witnesses.AlgebraicGeometry.Perverse.HardLefschetz
