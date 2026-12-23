import Canon.Other.Proofs.Lemmas.Skein.QuarterTwist.Domain
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.CoreAction
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.ShadowTransport
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.Existence
import Canon.Other.Proofs.Skein.SkeinModule.Map

/-!
# Twisting the skeins of an open part by a sign of the fundamental group

For a homomorphism of the fundamental group of a manifold to `{1, -1}` the product of the signs of
the components of a link is the same for the three links of a crossing and is not changed by
trivial circles: at `A = -1` the trace map of the scalar representation takes the value `(-2)ⁿ`
times the product. So it twists the skein module of every open part, at every parameter.

## Main results

* `Canon.Skein.signTwist_o`
* `Canon.Skein.signTwist_threadBeside`
* `Canon.Skein.signTwist_map_coreUnion`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff MatrixGroups

namespace Canon.Skein

/-- A sign as a scalar matrix of determinant one. -/
def signScalar : ℤˣ →* SL(2, ℂ) where
  toFun n := if n = 1 then 1 else -1
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
      simp

lemma isLoopInvariant_id_intUnits : IsLoopInvariant (id : ℤˣ → ℤˣ) :=
  ⟨fun a b => mul_comm a b, fun a => Int.units_inv_eq_self a⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [PathConnectedSpace M] {x₀ : M} (σ : FundamentalGroup M x₀ →* ℤˣ)
  {o : ManifoldOrientation I M}

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The trace of a link in the scalar representation is `(-2)ⁿ` times the product of the signs. -/
lemma linkTrace_signScalar (L : FramedLink I M) :
    linkTrace (signScalar.comp σ) L =
      (-2) ^ L.numComponents * (((linkValue σ id L : ℤˣ) : ℤ) : ℂ) := by
  have h : ∀ i, -loopTrace (signScalar.comp σ) (curveMap L i) =
      -2 * (((loopValue σ id (curveMap L i) : ℤˣ) : ℤ) : ℂ) := fun i => by
    have e : transport (signScalar.comp σ) (curveMap L i) 0 1 =
        signScalar (transport σ (curveMap L i) 0 1) := by
      simp only [transport, pathValue, MonoidHom.comp_apply, map_inv]
    rw [loopTrace, e, loopValue, id_eq]
    rcases Int.units_eq_one_or (transport σ (curveMap L i) 0 1) with hs | hs <;> rw [hs] <;>
      simp [signScalar, slTrace]
  rw [linkTrace, Finset.prod_congr rfl fun i _ => h i, Finset.prod_mul_distrib, Finset.prod_const,
    linkValue]
  simp

omit [FiniteDimensional ℝ E] [T2Space M] in
lemma linkValue_one (L : FramedLink I M) : linkValue (1 : FundamentalGroup M x₀ →* ℤˣ) id L = 1 :=
  Finset.prod_eq_one fun i _ => by simp [loopValue, transport, pathValue]

/-- The links of a crossing have the same product of signs. -/
theorem linkValue_eq_of_isKauffmanTriple {L LA LB : FramedLink I M}
    (h : IsKauffmanTriple o L LA LB) :
    linkValue σ id LA = linkValue σ id L ∧ linkValue σ id LB = linkValue σ id L := by
  have h₁ := linkTrace_kauffmanTriple (signScalar.comp σ) h
  have h₂ := linkTrace_kauffmanTriple (signScalar.comp (1 : FundamentalGroup M x₀ →* ℤˣ)) h
  simp only [linkTrace_signScalar, linkValue_one, Units.val_one, Int.cast_one, mul_one] at h₁ h₂
  have hne : ∀ k : ℕ, ((-2 : ℂ) ^ k) ≠ 0 := fun k => pow_ne_zero k (by norm_num)
  rcases Int.units_eq_one_or (linkValue σ id L) with ha | ha <;>
    rcases Int.units_eq_one_or (linkValue σ id LA) with hb | hb <;>
    rcases Int.units_eq_one_or (linkValue σ id LB) with hc | hc <;>
    simp [ha, hb, hc] at h₁ ⊢ <;>
    first
      | exact hne L.numComponents (by linear_combination (h₂ - h₁) / 2)
      | exact hne L.numComponents (by linear_combination (h₂ + h₁) / 2)
      | exact hne LA.numComponents (by linear_combination (h₂ - h₁) / 2)
      | exact hne LA.numComponents (by linear_combination (h₂ + h₁) / 2)
      | exact hne LB.numComponents (by linear_combination (h₂ - h₁) / 2)
      | exact hne LB.numComponents (by linear_combination (h₂ + h₁) / 2)

/-- A trivial circle keeps the product of signs. -/
theorem linkValue_eq_of_isTrivialCircleExtension {L L' : FramedLink I M}
    (h : IsTrivialCircleExtension o L L') : linkValue σ id L' = linkValue σ id L := by
  have h₁ := linkTrace_trivialCircle (signScalar.comp σ) h
  have h₂ := linkTrace_trivialCircle (signScalar.comp (1 : FundamentalGroup M x₀ →* ℤˣ)) h
  simp only [linkTrace_signScalar, linkValue_one, Units.val_one, Int.cast_one, mul_one] at h₁ h₂
  rw [h₂, mul_assoc] at h₁
  exact Units.ext (Int.cast_injective (α := ℂ)
    (mul_left_cancel₀ (pow_ne_zero L.numComponents (by norm_num : (-2 : ℂ) ≠ 0))
      (mul_left_cancel₀ (by norm_num : (-2 : ℂ) ≠ 0) h₁)))

variable (o) (U : TopologicalSpace.Opens M)

/-- The product of the signs of the components of a link of an open part. -/
def linkSign (L : FramedLink I U) : ℤˣ :=
  linkValue σ id (L.map (contMDiff_subtype_val (n := ∞)) Subtype.val_injective
    (o.isOrientationPreserving_restrict U).injective_mfderiv)

variable (A : ℂˣ)

/-- The skeins of an open part with each link multiplied by the product of the signs of its
components. -/
def signTwist_o : SkeinModule (o.restrict U) ℂ A →ₗ[ℂ] SkeinModule (o.restrict U) ℂ A :=
  SkeinModule.lift (fun L => ((linkSign σ o U L : ℤ) : ℂ) • SkeinModule.mk _ ℂ A L)
    (fun L L' h => by
      have hs : linkSign σ o U L = linkSign σ o U L' := by
        have key : ∀ {K K' : FramedLink I M}, K.IsIsotopic K' →
            linkValue σ id K = linkValue σ id K' := fun hK => by
          induction hK with
          | rel _ _ hK => exact linkValue_of_isotopyStep isLoopInvariant_id_intUnits hK
          | refl _ => rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
        exact key (FramedLink.IsIsotopic.map (.rel _ _ h) _ _ _)
      rw [hs, SkeinModule.mk_eq_mk_of_isIsotopic (.rel _ _ h)])
    (fun L LA LB h => by
      let v := fun K : FramedLink I U => K.map (contMDiff_subtype_val (n := ∞))
        Subtype.val_injective (o.isOrientationPreserving_restrict U).injective_mfderiv
      obtain ⟨hA, hB⟩ := linkValue_eq_of_isKauffmanTriple σ (h.map_union
        (contMDiff_subtype_val (n := ∞)) Subtype.val_injective
        (o.isOrientationPreserving_restrict U) (C := ∅) (by simp)
        (L' := v L) (LA' := v LA) (LB' := v LB)
        (by rw [FramedLink.support_map, Set.union_empty])
        (by rw [FramedLink.support_map, Set.union_empty])
        (by rw [FramedLink.support_map, Set.union_empty]))
      rw [show linkSign σ o U LA = linkSign σ o U L from hA,
        show linkSign σ o U LB = linkSign σ o U L from hB,
        SkeinModule.mk_kauffmanTriple h, smul_add, smul_comm _ (A : ℂ), smul_comm _ (↑A⁻¹ : ℂ)])
    fun L L' h => by
      let v := fun K : FramedLink I U => K.map (contMDiff_subtype_val (n := ∞))
        Subtype.val_injective (o.isOrientationPreserving_restrict U).injective_mfderiv
      have hs := linkValue_eq_of_isTrivialCircleExtension σ (h.map_union
        (contMDiff_subtype_val (n := ∞)) Subtype.val_injective
        (o.isOrientationPreserving_restrict U) (C := ∅) (by simp)
        (L' := v L) (L₁' := v L')
        (by rw [FramedLink.support_map, Set.union_empty])
        (by rw [FramedLink.support_map, Set.union_empty]))
      rw [show linkSign σ o U L' = linkSign σ o U L from hs,
        SkeinModule.mk_trivialCircleExtension h,
        smul_comm]

lemma signTwist_mk (L : FramedLink I U) :
    signTwist_o σ o U A (SkeinModule.mk _ ℂ A L) =
      ((linkSign σ o U L : ℤ) : ℂ) • SkeinModule.mk _ ℂ A L :=
  SkeinModule.lift_mk ..

omit [T2Space M] in
/-- The sign of a union is the product of the signs. -/
lemma linkSign_union (L K : FramedLink I U) (hd : Disjoint L.image K.image) :
    linkSign σ o U (L.union K hd) = linkSign σ o U L * linkSign σ o U K := by
  refine (Fin.prod_univ_add (a := L.numComponents) (b := K.numComponents) _).trans ?_
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_)
    (Finset.prod_congr rfl fun i _ => ?_) <;>
    refine congrArg (loopValue σ id) (ContinuousMap.ext fun t => ?_)
  · show ((Fin.append L.band K.band (Fin.castAdd _ i) t).proj : M) = (L.band i t).proj
    rw [Fin.append_left]
  · show ((Fin.append L.band K.band (Fin.natAdd _ i) t).proj : M) = (K.band i t).proj
    rw [Fin.append_right]

omit [T2Space M] in
/-- A link of parallel copies has the signs of the components to the numbers of their copies. -/
lemma linkSign_of_isParallelCopies {K L : FramedLink I U} {i : Fin K.numComponents → ℕ}
    (h : K.IsParallelCopies i L) :
    linkSign σ o U L = ∏ c, loopValue σ id (curveMap (K.map (contMDiff_subtype_val (n := ∞))
      Subtype.val_injective (o.isOrientationPreserving_restrict U).injective_mfderiv) c) ^ i c := by
  obtain ⟨e, δ, he, -, hK, f, s, -, -, hL⟩ := h
  let v : Fin K.numComponents → ℤˣ := fun c => loopValue σ id (curveMap (K.map
    (contMDiff_subtype_val (n := ∞))
    Subtype.val_injective (o.isOrientationPreserving_restrict U).injective_mfderiv) c)
  have hv : ∏ j, v (f j).1 = ∏ c, v c ^ i c := by
    rw [Fintype.prod_equiv f (fun j => v (f j).1) (fun x => v x.1) fun j => rfl,
      Fintype.prod_sigma]
    exact Finset.prod_congr rfl fun c _ => by simp
  refine Eq.trans ?_ hv
  show ∏ j : Fin L.numComponents, loopValue σ id (curveMap (L.map (contMDiff_subtype_val (n := ∞))
    Subtype.val_injective (o.isOrientationPreserving_restrict U).injective_mfderiv) j) = _
  refine Finset.prod_congr rfl fun j _ => ?_
  let F : C(ℝ × ℝ, M) := ⟨fun p => (e (f j).1 (p.2, (1 - p.1) * s j) : U),
    continuous_subtype_val.comp ((he (f j).1).smooth.continuous.comp
      (continuous_snd.prodMk ((continuous_const.sub continuous_fst).mul continuous_const)))⟩
  refine isLoopInvariant_id_intUnits.loopValue_eq_of_homotopy F
    (fun r t => congrArg (Subtype.val : U → M) ((he (f j).1).periodic _ t)) (fun t => ?_)
    fun t => ?_
  · show (((L.band j t).proj : U) : M) = ((e (f j).1 (t, (1 - 0) * s j) : U) : M)
    rw [hL, sub_zero, one_mul]
    rfl
  · show (((K.band (f j).1 t).proj : U) : M) = ((e (f j).1 (t, (1 - 1) * s j) : U) : M)
    rw [hK, sub_self, zero_mul]
    rfl

variable [I.Boundaryless]

/-- Threading with polynomials of odd exponents keeps the sign of a link. -/
theorem signTwist_threadEach (K : FramedLink I U) (P : Fin K.numComponents → Polynomial ℂ)
    (hP : ∀ c k, (P c).coeff k ≠ 0 → Odd k) :
    signTwist_o σ o U A (SkeinModule.threadEach (o.restrict U) A K P) =
      ((linkSign σ o U K : ℤ) : ℂ) • SkeinModule.threadEach (o.restrict U) A K P := by
  rw [SkeinModule.threadEach, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_smul, signTwist_mk, smul_comm]
  congr 3
  rw [linkSign_of_isParallelCopies σ o U (K.isParallelCopies_parallel i)]
  exact Finset.prod_congr rfl fun c _ => Int.units_pow_eq_pow_mod_two _ _ |>.trans (by
    rw [Nat.odd_iff.1 (hP c _ (Polynomial.mem_support_iff.1 (Fintype.mem_piFinset.1 hi c))),
      pow_one])

/-- Only odd exponents occur in the Chebyshev polynomial `C` of odd degree. -/
lemma odd_of_coeff_chebyshevC_ne_zero {N : ℕ} (hN : Odd N) {k : ℕ}
    (hk : (Polynomial.Chebyshev.C ℂ (N : ℤ)).coeff k ≠ 0) : Odd k := by
  by_contra h
  refine hk ?_
  have e := congrArg (fun p => Polynomial.coeff p k) (chebyshevC_comp_neg_X ℂ N)
  simp only [hN.neg_one_pow, neg_mul, one_mul, Polynomial.coeff_neg] at e
  rw [show (-Polynomial.X : Polynomial ℂ) = Polynomial.C (-1) * Polynomial.X by simp,
    Polynomial.comp_C_mul_X_coeff, (Nat.not_odd_iff_even.1 h).neg_one_pow, mul_one] at e
  linear_combination e / 2

/-- The twist multiplies a knot threaded with an odd polynomial beside a link by both signs. -/
theorem signTwist_threadBeside {T : Polynomial ℂ} (hT : ∀ k, T.coeff k ≠ 0 → Odd k)
    (L K : FramedLink I U) (hd : Disjoint L.image K.image) :
    signTwist_o σ o U A (SkeinModule.threadBeside (o.restrict U) A T L K hd) =
      ((linkSign σ o U L * linkSign σ o U K : ℤˣ) : ℤ) •
        SkeinModule.threadBeside (o.restrict U) A T L K hd := by
  refine (signTwist_threadEach σ o U A (L.union K hd) _ fun c k hk => ?_).trans ?_
  swap
  · rw [linkSign_union, Int.cast_smul_eq_zsmul]
    rfl
  induction c using Fin.addCases with
  | left c =>
    rw [Fin.append_left, Polynomial.coeff_X] at hk
    obtain rfl : 1 = k := by_contra fun h => hk (if_neg h)
    exact odd_one
  | right c => exact hT k (by simpa using hk)

open SolidTorus (coreComplement coreUnion coreMove coreShift)

variable {W : TopologicalSpace.Opens M} {τ : Circle × ℂ → W}
  (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ τ) (hi : Injective τ)
  (ho : IsOrientationPreserving SolidTorus.orientation (o.restrict W) τ)
  (j : coreComplement τ → U) (hjv : ∀ x, (j x).1 = ((x : W) : M))
  (hjs : ContMDiff I I ∞ j) (hji : Injective j)
  (hjo : IsOrientationPreserving ((o.restrict W).restrict (coreComplement τ)) (o.restrict U) j)

include hjv in
/-- The twist takes a curve of the torus put next to a core to that curve next to the twist,
times the sign of the trace of the curve on the core. -/
theorem signTwist_map_coreUnion (γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) Torus)
    (x x' : SkeinModule ((o.restrict W).restrict (coreComplement τ)) ℂ A) (hs : Surjective j)
    (hx : SkeinModule.map ℂ A hjs hji hjo x' =
      signTwist_o σ o U A (SkeinModule.map ℂ A hjs hji hjo x)) :
    signTwist_o σ o U A (SkeinModule.map ℂ A hjs hji hjo (coreUnion hτ hi ho ℂ A
        (SkeinAlgebra.mk Torus.orientation ℂ A γ.flatLift) x)) =
      ((loopValue σ id ⟨fun t => ((τ ((γ t).1, 0) : W) : M), continuous_subtype_val.comp
        (hτ.continuous.comp ((continuous_fst.comp γ.contMDiff_toFun.continuous).prodMk
          continuous_const))⟩ : ℤˣ) : ℤ) •
        SkeinModule.map ℂ A hjs hji hjo (coreUnion hτ hi ho ℂ A
          (SkeinAlgebra.mk Torus.orientation ℂ A γ.flatLift) x') := by
  set s := loopValue σ id ⟨fun t => ((τ ((γ t).1, 0) : W) : M), continuous_subtype_val.comp
    (hτ.continuous.comp ((continuous_fst.comp γ.contMDiff_toFun.continuous).prodMk
      continuous_const))⟩
  set y := SkeinAlgebra.mk Torus.orientation ℂ A γ.flatLift
  let e := LinearEquiv.ofBijective _
    (SkeinModule.bijective_map_of_surjective (R := ℂ) (A := A) hjs hji hjo hs)
  obtain rfl : x' = e.symm (signTwist_o σ o U A (e x)) :=
    e.injective ((e.apply_symm_apply _).symm ▸ hx)
  suffices h : (signTwist_o σ o U A).comp ((e : _ →ₗ[ℂ] _).comp (coreUnion hτ hi ho ℂ A y)) =
      ((s : ℤ) : ℂ) • (e : _ →ₗ[ℂ] _).comp ((coreUnion hτ hi ho ℂ A y).comp
        ((e.symm : _ →ₗ[ℂ] _).comp ((signTwist_o σ o U A).comp (e : _ →ₗ[ℂ] _)))) by
    rw [← Int.cast_smul_eq_zsmul ℂ]
    exact LinearMap.congr_fun h x
  refine SkeinModule.hom_ext fun L => ?_
  obtain ⟨hd, he⟩ := SolidTorus.coreUnion_aeval_flatLift hτ hi ho A Polynomial.X γ L
  rw [Polynomial.aeval_X] at he
  set L' := L.map (SolidTorus.contMDiff_coreMove_member hτ hi ho 1)
    (SolidTorus.coreMove_injective hτ hi 1)
    (SolidTorus.isOrientationPreserving_coreMove hτ hi ho 1).injective_mfderiv
  set K := γ.flatLift.map (SolidTorus.contMDiff_coreShift hτ hi
    SolidTorus.isRadialProfile_tubeProfile) (SolidTorus.coreShift_injective hτ hi _)
    (SolidTorus.isOrientationPreserving_coreShift hτ hi ho _).injective_mfderiv
  have hd' : Disjoint (L'.map hjs hji hjo.injective_mfderiv).image
      (K.map hjs hji hjo.injective_mfderiv).image := by
    have him : ∀ N : FramedLink I (coreComplement τ),
        (N.map hjs hji hjo.injective_mfderiv).image = j '' N.image := fun N =>
      FramedLink.image_map _ _ _ _
    rw [him, him, disjoint_image_iff hji]
    exact hd
  -- the moved link keeps its sign and the curve has that of its trace on the core
  have hL : linkSign σ o U (L'.map hjs hji hjo.injective_mfderiv) =
      linkSign σ o U (L.map hjs hji hjo.injective_mfderiv) := by
    show (∏ i : Fin L.numComponents, loopValue σ id _) = ∏ i : Fin L.numComponents, loopValue σ id _
    refine Finset.prod_congr rfl fun i _ => Eq.symm ?_
    let F : C(ℝ × ℝ, M) := ⟨fun p => (j (coreMove hτ hi p.1 (L.curve i p.2))).1,
      continuous_subtype_val.comp (hjs.continuous.comp ((SolidTorus.contMDiff_coreMove hτ hi
        ho).continuous.comp (continuous_fst.prodMk
          ((L.contMDiff_curve i).continuous.comp continuous_snd))))⟩
    refine isLoopInvariant_id_intUnits.loopValue_eq_of_homotopy F
      (fun r t => congrArg (fun z => (j (coreMove hτ hi r z)).1) (L.periodic_curve i t))
      (fun t => ?_) fun t => rfl
    show (j (L.curve i t)).1 = (j (coreMove hτ hi 0 (L.curve i t))).1
    exact congrArg (fun z => (j z).1) (Subtype.ext (SolidTorus.radialMove_zero _)).symm
  have hK : linkSign σ o U (K.map hjs hji hjo.injective_mfderiv) = s := by
    show ∏ i : Fin 1, loopValue σ id _ = s
    refine (Fin.prod_univ_one _).trans ?_
    let z : ℝ → Circle × ℂ := fun t =>
      SolidTorus.radialShift SolidTorus.tubeProfile (SolidTorus.shell (γ t, middleHeight))
    have hz : Continuous z := by
      have hs : Continuous fun t => SolidTorus.shell (γ t, middleHeight) :=
        SolidTorus.contMDiff_shell.continuous.comp
          (γ.contMDiff_toFun.continuous.prodMk continuous_const)
      exact continuous_iff_continuousAt.2 fun t => ((SolidTorus.contMDiffAt_radialShift
        SolidTorus.isRadialProfile_tubeProfile (SolidTorus.shell_snd_ne_zero _)).continuousAt).comp
          (f := fun t => SolidTorus.shell (γ t, middleHeight)) hs.continuousAt
    let F : C(ℝ × ℝ, M) := ⟨fun p => (τ ((z p.2).1, ((1 - p.1 : ℝ) : ℂ) * (z p.2).2) : W),
      continuous_subtype_val.comp (hτ.continuous.comp (by fun_prop))⟩
    refine isLoopInvariant_id_intUnits.loopValue_eq_of_homotopy F
      (fun r t => by simp only [F, ContinuousMap.coe_mk, z]; rw [γ.periodic]) (fun t => ?_)
      fun t => ?_
    · show (j (coreShift hτ hi SolidTorus.isRadialProfile_tubeProfile (γ t, middleHeight))).1 = _
      rw [hjv]
      show ((τ (z t) : W) : M) = ((τ ((z t).1, ((1 - 0 : ℝ) : ℂ) * (z t).2) : W) : M)
      simp
    · show ((τ ((γ t).1, 0) : W) : M) = ((τ ((z t).1, ((1 - 1 : ℝ) : ℂ) * (z t).2) : W) : M)
      simp [z, SolidTorus.shell]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply]
  rw [show e (SkeinModule.mk _ ℂ A L) =
      SkeinModule.mk _ ℂ A (L.map hjs hji hjo.injective_mfderiv) from
        SkeinModule.map_mk hjs hji hjo L,
    signTwist_mk, map_smul, map_smul, map_smul,
    show e.symm (SkeinModule.mk _ ℂ A (L.map hjs hji hjo.injective_mfderiv)) =
      SkeinModule.mk _ ℂ A L from e.symm_apply_eq.2 (SkeinModule.map_mk hjs hji hjo L).symm,
    smul_smul,
    ← Int.cast_mul, ← Units.val_mul, he,
    show e (SkeinModule.threadBeside _ A Polynomial.X L' K hd) =
      SkeinModule.threadBeside (o.restrict U) A Polynomial.X
        (L'.map hjs hji hjo.injective_mfderiv) (K.map hjs hji hjo.injective_mfderiv) hd' from
      (SkeinModule.threadBeside_map Polynomial.X L' K hd hjs hji hjo hd').symm,
    signTwist_threadBeside σ o U A (fun k hk => ?_), hL, hK, mul_comm, Int.cast_smul_eq_zsmul]
  rw [Polynomial.coeff_X] at hk
  obtain rfl : 1 = k := by_contra fun h => hk (if_neg h)
  exact odd_one

end Canon.Skein

end
