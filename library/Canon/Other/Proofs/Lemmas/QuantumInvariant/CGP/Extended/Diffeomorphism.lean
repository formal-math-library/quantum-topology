import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.SplitDeformation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.DiffeomorphicTriples
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModificationReframe
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.LocalParameter
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Diffeomorphic triples have the same value

Modifications are carried along a diffeomorphism, so two triples on one manifold are compared, the
one carried onto the other by the identity. Between them is a triple with the framing of the first
at one point of a projective strand and of the second at another, and it shares the value of a
modification with each.

## Main results

* `Canon.ColouredTriple.IsDiffeomorphic.symm`
* `Canon.ColouredTriple.IsExtendedCGPInvariant.eq_of_isDiffeomorphic`
-/

noncomputable section

open CategoryTheory Set Filter Topology Function Real
open scoped Manifold ContDiff

namespace Canon.ColouredTriple

open UnrolledWeightModule EmbeddedRibbonGraph

variable {r : ℕ} [r.AtLeastTwo] {X Y : ColouredTriple r}

/-- Being diffeomorphic is symmetric. -/
theorem IsDiffeomorphic.symm (h : X.IsDiffeomorphic Y) : Y.IsDiffeomorphic X := by
  obtain ⟨φ, ho, hc, f, hf, hω⟩ := h
  let g : C(↥Y.graph.imageᶜ, ↥X.graph.imageᶜ) :=
    ⟨fun p => ⟨φ.symm p, fun hp => p.2 (hc.image_eq.subset ⟨_, hp, φ.apply_symm_apply _⟩)⟩,
      (φ.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨φ.symm, ho.symm_diffeomorph, hc.symm, g, fun _ => rfl, fun z => ?_⟩
  rw [← hω, ← singularHomologyMap_comp, show f.comp g = ContinuousMap.id _ from
    ContinuousMap.ext fun p => Subtype.ext ((hf _).trans (φ.apply_symm_apply _)),
    singularHomologyMap_id]

variable
  (hU : ∀ X : ColouredTriple r, ConnectedSpace X.manifold.carrier →
    ∀ x x' : ℂ, X.IsCGPInvariant x → X.IsCGPInvariant x' → x = x')
  (hmod : ∀ X : ColouredTriple r, ConnectedSpace X.manifold.carrier → ∀ G hG ω',
    X.IsLocalModification G ω' → ∀ x y : ℂ, X.IsCGPInvariant x →
      IsCGPInvariant ⟨X.manifold, G, hG, ω'⟩ y → x = y)
  (hval : ∀ X : ColouredTriple r, ConnectedSpace X.manifold.carrier → X.IsCompatible →
    (∃ γ : C(Circle, ↥X.graph.imageᶜ),
      ∀ m : ℤ, X.omega (loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ)) →
    ∃ x, X.IsCGPInvariant x)
  (hnon : ∀ (X : ColouredTriple r) G ω', X.IsLocalModification G ω' →
    ∃ γ : C(Circle, ↥G.imageᶜ), ∀ m : ℤ, ω' (loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ))
  (hin : ∀ X : ColouredTriple r, X.IsCompatible → ∀ P φ, X.IsModificationBox P φ →
    ∃ G ω', X.IsModificationIn φ G ω')
  (hdouble : ∀ X : ColouredTriple r, X.IsCompatible → ∀ φ₁ φ₂ G₁ hG₁ ω₁ G₂ hG₂ ω₂,
    X.IsModificationIn φ₁ G₁ ω₁ → X.IsModificationIn φ₂ G₂ ω₂ →
      Disjoint (φ₁ '' modificationBox) (φ₂ '' modificationBox) →
        ∃ G ω', IsLocalModification ⟨X.manifold, G₁, hG₁, ω₁⟩ G ω' ∧
          IsLocalModification ⟨X.manifold, G₂, hG₂, ω₂⟩ G ω')

/-- A weight on the parameters that is `0` about `1 / 4` and `1` about `3 / 4`. -/
private def weight (t : ℝ) : ℝ := smoothTransition (-2 * sin (2 * π * t))

private lemma weight_of_mem_left {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) : weight t = 0 := by
  refine smoothTransition.zero_of_nonpos ?_
  have : 0 ≤ sin (2 * π * t) :=
    sin_nonneg_of_nonneg_of_le_pi (by nlinarith [pi_pos, ht.1]) (by nlinarith [pi_pos, ht.2])
  linarith

private lemma weight_of_mem_right {t : ℝ} (ht : t ∈ Ioo (7 / 12 : ℝ) (11 / 12)) :
    weight t = 1 := by
  refine smoothTransition.one_of_one_le ?_
  have h : 1 / 2 ≤ sin (2 * π * t - π) := by
    have hcos : sin (2 * π * t - π) = cos (2 * π * t - π - π / 2) := by
      rw [cos_sub_pi_div_two]
    rw [hcos, ← cos_pi_div_three, ← cos_abs (2 * π * t - π - π / 2)]
    refine cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) ?_
    rw [abs_le]
    constructor <;> nlinarith [pi_pos, ht.1, ht.2]
  rw [sin_sub_pi] at h
  linarith

/-- About a point of a strand with parameter in an open interval, periodic weights take one of
their values on the interval. -/
private lemma exists_open_weight_eq (χ : X.graph.Strand → ℝ → ℝ)
    (hp : ∀ e, Periodic (χ e) 1) {e : X.graph.Strand} {t₀ c : ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (ht₀ : t₀ ∈ X.graph.domain e) (htJ : t₀ ∈ J) (hc : ∀ t ∈ J, χ e t = c) :
    ∃ V, IsOpen V ∧ X.graph.curve e t₀ ∈ V ∧
      ∀ e', ∀ t ∈ X.graph.domain e', X.graph.curve e' t ∈ V → χ e' t = c := by
  obtain ⟨L, N, hN, hmem, hL, hLev, hcl⟩ := X.graph.exists_localParameter e ht₀
  refine ⟨N ∩ L ⁻¹' J, hL.continuousOn.isOpen_inter_preimage hN hJ,
    ⟨hmem, show L _ ∈ J from (hLev.self_of_nhdsWithin ht₀).symm ▸ htJ⟩, fun e' t ht hV => ?_⟩
  obtain ⟨rfl, hd, hb⟩ := hcl e' t ht hV.1
  obtain ⟨-, k, hk, -, -⟩ := X.graph.exists_shift_of_curve_eq hd ht
    (congrArg (fun q => q.proj) hb)
  rw [hk, ← hc _ hV.2]
  simpa using (hp e').int_mul k _

include hmod hval hnon hin hdouble in
/-- Modifications of two triples on one manifold, the one carried onto the other by the identity,
have one value. -/
theorem IsLocalModification.value_eq_of_isCarriedBy_id
    (hc : ConnectedSpace X.manifold.carrier) (hX : X.IsCompatible)
    {S : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) X.manifold.carrier} {hS : S.numEnds = 0}
    {ωS : singularHomology 1 ↥S.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hcar : IsCarriedBy id X.graph S)
    (hω : ∀ k : C(↥X.graph.imageᶜ, ↥S.imageᶜ), (∀ p, (k p : X.manifold.carrier) = p) →
      ∀ z, ωS (singularHomologyMap 1 k z) = X.omega z)
    {G₁ hG₁ ω₁ G₂ hG₂ ω₂} (h₁ : X.IsLocalModification G₁ ω₁)
    (h₂ : IsLocalModification ⟨X.manifold, S, hS, ωS⟩ G₂ ω₂) {x y : ℂ}
    (hx : IsCGPInvariant ⟨X.manifold, G₁, hG₁, ω₁⟩ x)
    (hy : IsCGPInvariant ⟨X.manifold, G₂, hG₂, ω₂⟩ y) : x = y := by
  classical
  have himg : S.image = X.graph.image := ((image_id _).symm.trans hcar.image_eq).symm
  let fXY : C(↥X.graph.imageᶜ, ↥S.imageᶜ) :=
    ⟨fun p => ⟨p, fun hp => p.2 (himg.subset hp)⟩, continuous_subtype_val.subtype_mk _⟩
  have hdY : X.IsDiffeomorphic ⟨X.manifold, S, hS, ωS⟩ :=
    ⟨Diffeomorph.refl _ _ _, isOrientationPreserving_id _, hcar, fXY, fun _ => rfl,
      hω fXY fun _ => rfl⟩
  have hY : IsCompatible ⟨X.manifold, S, hS, ωS⟩ := hX.of_isDiffeomorphic hdY
  -- a projective strand and the weight on it
  obtain ⟨φ₁, h₁'⟩ := isLocalModification_iff.1 h₁
  obtain ⟨P₁, W₁, α₁, f₁, g₁, m₁⟩ := h₁'
  obtain ⟨e, hP, -, -, -⟩ := m₁.isModificationBox.exists_notMem
  set χ : X.graph.Strand → ℝ → ℝ := fun e' t => if e' = e then weight t else 1 with hχdef
  have hχ : ∀ e', ContDiff ℝ ∞ (χ e') := fun e' => by
    by_cases he : e' = e
    · simp only [hχdef, if_pos he]
      exact smoothTransition.contDiff.comp
        (contDiff_const.mul (contDiff_sin.comp (contDiff_const.mul contDiff_id)))
    · simp only [hχdef, if_neg he]
      exact contDiff_const
  have hχI : ∀ e' t, χ e' t ∈ Icc (0 : ℝ) 1 := fun e' t => by
    by_cases he : e' = e
    · simp only [hχdef, if_pos he]
      exact ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    · simp only [hχdef, if_neg he]
      exact ⟨zero_le_one, le_rfl⟩
  have hχp : ∀ e', Periodic (χ e') 1 := fun e' t => by
    simp only [hχdef, weight, mul_add, mul_one, sin_add_two_pi]
  obtain ⟨Ψ, Ψ', hΨ, hΨ', hrest, hrest', hend⟩ :=
    hcar.exists_splitDeformation χ hχ hχI fun i t => hχp _ t
  obtain ⟨R, hR, hRc⟩ := hcar.exists_couponParameters X.isClosed hS
  -- the triple between the two
  have hid : ∀ c, IsSquareDiffeo (range (X.graph.label c).portPoint) id := fun c =>
    { smooth := contDiff_id
      bijOn := bijOn_id _
      injective_fderiv := fun p _ => by rw [fderiv_id]; exact fun v w h => h
      fixed := fun _ _ => rfl
      mem_side := (X.graph.label c).mem_side_portPoint
      axis := fun p _ => ⟨1, one_pos, by rw [fderiv_id]; rfl⟩ }
  obtain ⟨Z, hZ, hcarZ, hstrZ, hcpZ⟩ := X.graph.exists_reframe X.isClosed Ψ hΨ.smooth
    hΨ.independent hΨ.zero hΨ.periodic hΨ.ends hid
  obtain ⟨ωZ, hdZ, hωZ⟩ := exists_isDiffeomorphic_of_isCarriedBy
    (Diffeomorph.refl (𝓡 3) X.manifold.carrier ∞) (isOrientationPreserving_id _) hZ
    (IsCarriedBy.symm (φ := Diffeomorph.refl (𝓡 3) X.manifold.carrier ∞) hcarZ)
  have hZc : IsCompatible ⟨X.manifold, Z, hZ, ωZ⟩ := hX.of_isDiffeomorphic hdZ
  have himgZ : Z.image = X.graph.image := (image_id _).symm.trans hcarZ.image_eq
  have hωX : ∀ k : C(↥Z.imageᶜ, ↥X.graph.imageᶜ), (∀ p, (k p : X.manifold.carrier) = p) →
      ∀ z, ωZ z = X.omega (singularHomologyMap 1 k z) := by
    intro k hk z
    let fXZ : C(↥X.graph.imageᶜ, ↥Z.imageᶜ) :=
      ⟨fun p => ⟨p, fun hp => p.2 (himgZ.subset hp)⟩, continuous_subtype_val.subtype_mk _⟩
    rw [← hωZ fXZ fun _ => rfl, ← singularHomologyMap_comp,
      show fXZ.comp k = ContinuousMap.id _ from
        ContinuousMap.ext fun p => Subtype.ext (hk p), singularHomologyMap_id]
  have hωS : ∀ k : C(↥Z.imageᶜ, ↥S.imageᶜ), (∀ p, (k p : X.manifold.carrier) = p) →
      ∀ z, ωZ z = ωS (singularHomologyMap 1 k z) := by
    intro k hk z
    let kX : C(↥Z.imageᶜ, ↥X.graph.imageᶜ) :=
      ⟨fun p => ⟨p, fun hp => p.2 (himgZ.symm.subset hp)⟩, continuous_subtype_val.subtype_mk _⟩
    rw [hωX kX fun _ => rfl, ← hω fXY fun _ => rfl, ← singularHomologyMap_comp,
      show fXY.comp kX = k from ContinuousMap.ext fun p => Subtype.ext (hk p).symm]
  -- a box on each side
  have hdom : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ X.graph.domain e := fun t ht => by
    rcases e with i | i
    exacts [trivial, ht]
  have hint : ∀ t ∈ Ioo (0 : ℝ) 1, t ∈ interior (X.graph.domain e) := fun t ht =>
    interior_mono hdom (interior_Icc.symm.subset ht)
  have hχe : χ e = weight := funext fun t => if_pos rfl
  obtain ⟨V₀, hV₀, hm₀, hc₀⟩ := exists_open_weight_eq χ hχp isOpen_Ioo
    (hdom (1 / 4) (by norm_num)) (show (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) by norm_num)
    fun t ht => hχe ▸ weight_of_mem_left ht
  obtain ⟨V₁, hV₁, hm₁, hc₁⟩ := exists_open_weight_eq χ hχp isOpen_Ioo
    (hdom (3 / 4) (by norm_num))
    (show (3 / 4 : ℝ) ∈ Ioo (7 / 12 : ℝ) (11 / 12) by norm_num)
    fun t ht => hχe ▸ weight_of_mem_right ht
  obtain ⟨ψ₀, hψ₀, hr₀, -⟩ :=
    X.exists_isModificationBox hP (hint (1 / 4) (by norm_num)) (hV₀.mem_nhds hm₀)
  obtain ⟨e', ρ, hρ, -, hρd, hcol, hcur⟩ := hcar.exists_strand e
  have hint' : ρ (3 / 4) ∈ interior (S.domain e') := by
    have : OrdConnected (S.domain e') := by
      rcases e' with i | i
      exacts [ordConnected_univ, ordConnected_Icc]
    exact interior_mono (Ioo_subset_Icc_self.trans (this.out
      (hρd (hdom (1 / 2) (by norm_num))) (hρd (hdom 1 (by norm_num)))))
      (by rw [interior_Ioo]; exact ⟨hρ (by norm_num), hρ (by norm_num)⟩)
  have hcur₁ : S.curve e' (ρ (3 / 4)) = X.graph.curve e (3 / 4) :=
    (hcur _ (hdom _ (by norm_num))).symm
  obtain ⟨ψ₁, hψ₁, hr₁, -⟩ :=
    exists_isModificationBox (X := ⟨X.manifold, S, hS, ωS⟩) (hcol.symm ▸ hP) hint'
      (hV₁.mem_nhds (hcur₁.symm ▸ hm₁))
  -- the modifications there
  obtain ⟨G₀, ω₀, hG₀'⟩ := hin X hX _ ψ₀ hψ₀
  obtain ⟨G₃, ω₃, hG₃'⟩ := hin ⟨X.manifold, S, hS, ωS⟩ hY _ ψ₁ hψ₁
  have hl₀ := isLocalModification_iff.2 ⟨ψ₀, hG₀'⟩
  have hl₃ := isLocalModification_iff.2 ⟨ψ₁, hG₃'⟩
  obtain ⟨hG₀, x₀, hx₀⟩ := hl₀.exists_value hval hnon hc
  obtain ⟨hG₃, y₀, hy₀⟩ := hl₃.exists_value (X := ⟨X.manifold, S, hS, ωS⟩) hval hnon hc
  obtain ⟨P₀, W₀, α₀, f₀, g₀, m₀⟩ := hG₀'
  obtain ⟨P₃, W₃, α₃, f₃, g₃, m₃⟩ := hG₃'
  obtain ⟨G₀', hG₀'', ω₀', hm₀', hd₀⟩ := m₀.exists_reframed hG₀ Ψ hΨ.smooth hΨ.independent
    hΨ.zero hΨ.periodic hΨ.ends hV₀ ((image_subset_range _ _).trans hr₀)
    (fun e₁ u _ t ht hV => hrest e₁ t ht (hc₀ e₁ t ht hV) u) hid hZ hstrZ hcpZ himgZ hωX
  obtain ⟨G₃', hG₃'', ω₃', hm₃', hd₃⟩ := m₃.exists_reframed (X := ⟨X.manifold, S, hS, ωS⟩)
    hG₃ Ψ' hΨ'.smooth hΨ'.independent hΨ'.zero hΨ'.periodic hΨ'.ends hV₁
    ((image_subset_range _ _).trans hr₁)
    (fun e₁ u _ s hs hV => hrest' e₁ s hs (fun e₂ t ht he => hc₁ e₂ t ht (he.symm ▸ hV)) u)
    hR hZ (fun U => (hstrZ U).trans (hend U)) (hcpZ.trans hRc) (himgZ.trans himg.symm) hωS
  obtain ⟨_, hcomp₀⟩ := id hm₀'.isCompatible
  obtain ⟨_, hcomp₃⟩ := id hm₃'.isCompatible
  calc x = x₀ := IsLocalModification.value_eq hmod hval hnon hin hdouble hc hX h₁ hl₀ hx hx₀
    _ = y₀ := IsLocalModification.value_eq (X := ⟨X.manifold, Z, hZ, ωZ⟩) hmod hval hnon hin
        hdouble hc hZc (isLocalModification_iff.2 ⟨ψ₀, _, _, _, _, _, hm₀'⟩)
        (isLocalModification_iff.2 ⟨ψ₁, _, _, _, _, _, hm₃'⟩)
        (hx₀.of_isDiffeomorphic hd₀ hcomp₀) (hy₀.of_isDiffeomorphic hd₃ hcomp₃)
    _ = y := (IsLocalModification.value_eq (X := ⟨X.manifold, S, hS, ωS⟩) hmod hval hnon hin
        hdouble hc hY h₂ hl₃ hy hy₀).symm

include hU hmod hval hnon hin hdouble in
/-- Diffeomorphic triples have the same value. -/
theorem IsExtendedCGPInvariant.eq_of_isDiffeomorphic {x y : ℂ} (h : X.IsDiffeomorphic Y)
    (hx : X.IsExtendedCGPInvariant x) (hy : Y.IsExtendedCGPInvariant y) : x = y := by
  obtain ⟨hcX, hX, hxv⟩ := id hx
  obtain ⟨hcY, hY, hyv⟩ := id hy
  rcases hxv with hxv | ⟨G₁, hG₁, ω₁, hl₁, hxv⟩
  · exact IsExtendedCGPInvariant.eq hU hmod hval hnon hin hdouble
      ⟨hcY, hY, .inl (hxv.of_isDiffeomorphic h hY.1)⟩ hy
  rcases hyv with hyv | ⟨G₂, hG₂, ω₂, hl₂, hyv⟩
  · exact IsExtendedCGPInvariant.eq hU hmod hval hnon hin hdouble hx
      ⟨hcX, hX, .inl (hyv.of_isDiffeomorphic h.symm hX.1)⟩
  obtain ⟨φ, ho, hc, f, hf, hω⟩ := h
  obtain ⟨ψ, P, W, α, p, q, m⟩ := isLocalModification_iff.1 hl₁
  set T := X.graph.map φ.contMDiff φ.injective
    fun z => (φ.mfderivToContinuousLinearEquiv (by simp) z).injective with hT
  have hcT : IsCarriedBy φ X.graph T :=
    .of_tangentMap_eq (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) fun _ _ _ ↦ rfl
  obtain ⟨ωT, hdT, hωT⟩ := exists_isDiffeomorphic_of_isCarriedBy φ ho (S := T) X.isClosed hcT
  obtain ⟨G₁', hG₁', ω₁', hm', hd'⟩ := m.exists_map φ ho hG₁ hωT
  obtain ⟨_, hcomp⟩ := id hm'.isCompatible
  have hcar : IsCarriedBy id T Y.graph := by
    have := IsCarriedBy.trans φ.symm.contMDiff φ.contMDiff
      (fun z => (φ.mfderivToContinuousLinearEquiv (by simp) z).injective) hcT.symm hc
    rwa [show (φ : X.manifold.carrier → Y.manifold.carrier) ∘ φ.symm = id from
      funext φ.apply_symm_apply] at this
  refine IsLocalModification.value_eq_of_isCarriedBy_id (X := ⟨Y.manifold, T, X.isClosed, ωT⟩)
    (S := Y.graph) (hS := Y.isClosed) (ωS := Y.omega) hmod hval hnon hin hdouble hcY
    (hX.1.of_isDiffeomorphic hdT) hcar (fun k hk z => ?_)
    (isLocalModification_iff.2 ⟨φ ∘ ψ, _, _, _, _, _, hm'⟩) hl₂
    (hxv.of_isDiffeomorphic hd' hcomp) hyv
  let fT : C(↥X.graph.imageᶜ, ↥T.imageᶜ) :=
    ⟨fun p => ⟨φ p, fun hp => p.2 (φ.injective.mem_set_image.1 (hcT.image_eq.superset hp))⟩,
      (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let g : C(↥T.imageᶜ, ↥X.graph.imageᶜ) :=
    ⟨fun p => ⟨φ.symm p, fun hp => p.2 (hcT.image_eq.subset ⟨_, hp, φ.apply_symm_apply _⟩)⟩,
      (φ.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hid : fT.comp g = ContinuousMap.id _ :=
    ContinuousMap.ext fun p => Subtype.ext (φ.apply_symm_apply _)
  show Y.omega (singularHomologyMap 1 k z) = ωT z
  conv_rhs => rw [show z = singularHomologyMap 1 fT (singularHomologyMap 1 g z) by
    rw [← singularHomologyMap_comp, hid, singularHomologyMap_id]]
  rw [hωT fT fun _ => rfl, ← hω, ← singularHomologyMap_comp,
    show f.comp g = k from ContinuousMap.ext fun p => Subtype.ext
      (((hf _).trans (φ.apply_symm_apply _)).trans (hk p).symm)]

end Canon.ColouredTriple

end
