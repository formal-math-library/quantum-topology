/-
Tests for closed surfaces made by crosscaps and tubes.
-/
import Canon.Lemmas.CircleFibration.SphereDiscFibre
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.KernelCovering
import Canon.Lemmas.Surface.PlanarType
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.TopManifold.Corner
import Canon.Lemmas.Topology.MappingTorus.Bundle
import Canon.Lemmas.Topology.SphereCone
import Canon.Published2.ClosedGluing
import Canon.Published2.KleinBottle.Sanity
import Canon.Surface.Basic.Witnesses.TorusNotSphere
import Canon.Surface.ProjectivePlane

/-!
# Tests for `Published2.ClosedGluing.IsGluing`

* Without crosscaps and tubes the closed orientable surfaces of genus `g` come out.
* One tube on an annulus can give the torus and the Klein bottle. One crosscap on a disc gives the
  projective plane and nothing else.
* The surfaces are compact and connected, so the plane is none of them.
-/

namespace Published2.ClosedGluing.Sanity

open Set Topology

/-- A surface without boundary circles is not changed. -/
theorem isGluing_zero_zero_iff {X : Type*} [TopologicalSpace X] {g : ℕ} :
    IsGluing X g 0 0 ↔ Surface.IsOfType X g 0 0 := by
  constructor
  · rintro ⟨F, _, ψ, q, hF, -, -, hq, hqe⟩
    have hinj : Function.Injective q := fun x y h => by
      rcases (hqe x y).1 h with h | ⟨i, -⟩ | ⟨j, -⟩
      exacts [h, i.elim0, j.elim0]
    have hopen : IsOpenMap q := fun U hU => hq.isOpen_preimage.1 (by rwa [hinj.preimage_image])
    exact hF.of_homeomorph (Equiv.ofBijective q ⟨hinj, hq.surjective⟩
      |>.toHomeomorphOfContinuousOpen hq.continuous hopen)
  · intro h
    obtain ⟨e⟩ := h.nonempty_homeomorph_standard
    have hF := h.of_homeomorph e
    refine ⟨Surface.standard g, inferInstance, fun p => isEmptyElim p.1, e.symm, hF,
      (continuous_of_const fun p => isEmptyElim p.1).isClosedEmbedding (fun p => isEmptyElim p.1)
        |>.isEmbedding, ?_, e.symm.isQuotientMap, fun x y => ?_⟩
    · rw [hF.topManifold_boundary_eq_empty_iff.2 rfl, range_eq_empty]
    · simp

/-- **One tube.** An annulus whose boundary circles are joined by a homeomorphism `φ` of the circle
is the mapping torus of `φ`. -/
theorem isGluing_of_isPresentation {X : Type*} [TopologicalSpace X] {φ : Circle ≃ₜ Circle}
    {q : Circle × ℝ → X} (hq : MappingTorusB.IsPresentation φ q) : IsGluing X 0 0 1 := by
  refine ⟨Circle × unitInterval, inferInstance,
    fun p => Sum.elim isEmptyElim (Sum.elim (fun _ => (p.2, 0)) fun _ => (φ p.2, 1)) p.1, _,
    Surface.isOfType_cylinder, (Continuous.isClosedEmbedding ?_ ?_).isEmbedding, ?_,
    hq.isQuotientMap_restrict_Icc, ?_⟩
  · refine continuous_prod_of_discrete_left.2 ?_
    rintro (i | i | i)
    exacts [i.elim0, continuous_id.prodMk continuous_const, φ.continuous.prodMk continuous_const]
  · rintro ⟨i | i | i, z⟩ ⟨j | j | j, w⟩ h
    all_goals first | exact i.elim0 | exact j.elim0 | skip
    all_goals simp_all [Subsingleton.elim i j]
  · rw [TopManifold.boundary_circle_prod_unitInterval]
    ext ⟨z, t⟩
    constructor
    · rintro ⟨⟨i | i | i, w⟩, h⟩
      exacts [i.elim0, .inl (congrArg Prod.snd h).symm, .inr (congrArg Prod.snd h).symm]
    · rintro (h | h)
      · exact ⟨(.inr (.inl 0), z), Prod.ext rfl h.symm⟩
      · exact ⟨(.inr (.inr 0), φ.symm z), Prod.ext (φ.apply_symm_apply z) h.symm⟩
  · rintro ⟨z, s⟩ ⟨w, t⟩
    rw [hq.apply_eq_iff_of_mem_Icc s.2 t.2]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨h, h', rfl⟩ | ⟨h, h', rfl⟩)
      · exact .inl (Prod.ext rfl (Subtype.ext h))
      · obtain rfl : s = 0 := Subtype.ext h
        obtain rfl : t = 1 := Subtype.ext h'
        exact .inr (.inr ⟨0, z, rfl⟩)
      · obtain rfl : s = 1 := Subtype.ext h
        obtain rfl : t = 0 := Subtype.ext h'
        exact .inr (.inr ⟨0, w, Sym2.eq_swap⟩)
    · rintro (h | ⟨i, -⟩ | ⟨j, v, h⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact .inl ⟨rfl, rfl⟩
      · exact i.elim0
      · rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1 <;>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        exacts [.inr (.inl ⟨rfl, rfl, rfl⟩), .inr (.inr ⟨rfl, rfl, rfl⟩)]

/-- The torus arises from a tube on an annulus. -/
theorem isGluing_torus : IsGluing (Circle × Circle) 0 0 1 :=
  isGluing_of_isPresentation (MappingTorusB.isPresentation_prod_circle Circle)

/-- The Klein bottle, which is not orientable, arises from the other tube on an annulus. -/
theorem isGluing_kleinBottle :
    IsGluing KleinBottle.Space 0 0 1 ∧ Surface.IsNonorientableOfGenus KleinBottle.Space 2 :=
  have ⟨_, _, h⟩ := KleinBottle.Test.exists_isPresentation
  ⟨isGluing_of_isPresentation h, KleinBottle.Test.isNonorientableOfGenus_two⟩

/-- The point of the upper half of the unit sphere above a point of the closed unit disc. -/
private noncomputable def up (z : Metric.closedBall (0 : ℂ) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨!₂[(z : ℂ).re, (z : ℂ).im, √(1 - ‖(z : ℂ)‖ ^ 2)], by
    have h : ‖(z : ℂ)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 z.2)
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_one]
    change ‖(z : ℂ).re‖ ^ 2 + ‖(z : ℂ).im‖ ^ 2 + ‖√(1 - ‖(z : ℂ)‖ ^ 2)‖ ^ 2 = 1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq_abs,
      Real.sq_sqrt (sub_nonneg.2 h), Complex.sq_norm, Complex.normSq_apply]
    ring⟩

private theorem continuous_up : Continuous up := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i <;> simp <;> fun_prop

private theorem up_injective : Function.Injective up := fun _ _ h =>
  Subtype.ext (Complex.ext (congrArg (fun v => v.1 0) h) (congrArg (fun v => v.1 1) h))

private theorem exists_up_eq {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hv : 0 ≤ v.1 2) :
    ∃ z, up z = v := by
  have h := v.2
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_one] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  have hz : ‖(⟨v.1 0, v.1 1⟩ : ℂ)‖ ^ 2 = v.1 0 ^ 2 + v.1 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  refine ⟨⟨⟨v.1 0, v.1 1⟩, mem_closedBall_zero_iff.2 ?_⟩, Subtype.ext ?_⟩
  · rw [← sq_le_one_iff₀ (norm_nonneg _), hz]
    nlinarith
  · ext i
    fin_cases i
    · rfl
    · rfl
    · change √(1 - ‖(⟨v.1 0, v.1 1⟩ : ℂ)‖ ^ 2) = v.1 2
      rw [hz, show 1 - (v.1 0 ^ 2 + v.1 1 ^ 2) = v.1 2 ^ 2 by linarith, Real.sqrt_sq hv]

private theorem up_eq_neg_up_iff (z w : Metric.closedBall (0 : ℂ) 1) :
    up z = -up w ↔ ‖(z : ℂ)‖ = 1 ∧ (w : ℂ) = -z := by
  constructor
  · intro h
    have h0 : (z : ℂ) = -w :=
      Complex.ext (congrArg (fun v => v.1 0) h) (congrArg (fun v => v.1 1) h)
    have h2 : √(1 - ‖(z : ℂ)‖ ^ 2) = -√(1 - ‖(w : ℂ)‖ ^ 2) := congrArg (fun v => v.1 2) h
    have h3 : √(1 - ‖(z : ℂ)‖ ^ 2) = 0 :=
      le_antisymm (h2.trans_le (neg_nonpos.2 (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _)
    have h4 : 1 - ‖(z : ℂ)‖ ^ 2 ≤ 0 := Real.sqrt_eq_zero'.1 h3
    have h5 := mem_closedBall_zero_iff.1 z.2
    refine ⟨le_antisymm h5 ?_, by rw [h0, neg_neg]⟩
    nlinarith [norm_nonneg (z : ℂ)]
  · rintro ⟨h1, h2⟩
    have h3 : ‖(w : ℂ)‖ = 1 := by rw [h2, norm_neg, h1]
    refine Subtype.ext ?_
    ext i
    fin_cases i
    · change (z : ℂ).re = -(w : ℂ).re
      simp [h2]
    · change (z : ℂ).im = -(w : ℂ).im
      simp [h2]
    · change √(1 - ‖(z : ℂ)‖ ^ 2) = -√(1 - ‖(w : ℂ)‖ ^ 2)
      simp [h1, h3]

private theorem isQuotientMap_up {X : Type*} [TopologicalSpace X]
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → X} (hp : IsQuotientMap p)
    (hpe : ∀ v w, p v = p w ↔ v = w ∨ v = -w) : IsQuotientMap (p ∘ up) := by
  have hclosed : IsClosedMap p := fun C hC => by
    rw [← hp.isClosed_preimage]
    have h : p ⁻¹' (p '' C) = C ∪ Neg.neg ⁻¹' C := by
      ext v
      simp only [mem_preimage, mem_image, hpe, mem_union]
      constructor
      · rintro ⟨w, hw, rfl | rfl⟩
        exacts [.inl hw, .inr (by simpa using hw)]
      · rintro (hv | hv)
        exacts [⟨v, hv, .inl rfl⟩, ⟨-v, hv, .inr rfl⟩]
    rw [h]
    exact hC.union (hC.preimage continuous_neg)
  refine (hclosed.comp continuous_up.isClosedMap).isQuotientMap
    (hp.continuous.comp continuous_up) fun x => ?_
  obtain ⟨v, rfl⟩ := hp.surjective x
  rcases le_total 0 (v.1 2) with hv | hv
  · obtain ⟨z, rfl⟩ := exists_up_eq hv
    exact ⟨z, rfl⟩
  · obtain ⟨z, hz⟩ := exists_up_eq (v := -v) (neg_nonneg.2 hv)
    exact ⟨z, (hpe _ _).2 (.inr hz)⟩

private theorem exists_homeomorph_of_boundary {F : Type*} [TopologicalSpace F]
    (hF : Surface.IsOfType F 0 1 0) {γ : Circle → F} (hγ : Continuous γ) (hi : Function.Injective γ)
    (hb : range γ = TopManifold.boundary 2 F) :
    ∃ f : Metric.closedBall (0 : ℂ) 1 ≃ₜ F,
      ∀ z : Circle, f ⟨z, mem_closedBall_zero_iff.2 z.norm_coe.le⟩ = γ z := by
  obtain ⟨e⟩ := hF.nonempty_homeomorph_complexClosedBall
  have he (x : F) : ‖(e x : ℂ)‖ = 1 ↔ x ∈ range γ := by
    rw [hb, ← TopManifold.preimage_boundary e, TopManifold.boundary_complexClosedBall]
    rfl
  let g (z : Metric.sphere (0 : ℂ) 1) : Metric.sphere (0 : ℂ) 1 :=
    ⟨e (γ ⟨z, z.2⟩), mem_sphere_zero_iff_norm.2 ((he _).2 ⟨_, rfl⟩)⟩
  have hg : Continuous g := by fun_prop
  have hgb : Function.Bijective g := by
    constructor
    · intro z w h
      have h1 : (e (γ ⟨z, z.2⟩) : ℂ) = e (γ ⟨w, w.2⟩) :=
        congrArg (fun v : Metric.sphere (0 : ℂ) 1 => (v : ℂ)) h
      exact Subtype.ext (congrArg Subtype.val (hi (e.injective (Subtype.ext h1))))
    · intro v
      obtain ⟨w, hw⟩ := (he (e.symm ⟨v, Metric.sphere_subset_closedBall v.2⟩)).1 (by simp)
      have h1 : (e (γ w) : ℂ) = v := congrArg Subtype.val (e.eq_symm_apply.1 hw)
      exact ⟨⟨w, w.2⟩, Subtype.ext h1⟩
  let k := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hgb) hg
  refine ⟨(Homeomorph.SphereCone.coneHomeomorph k).trans e.symm, fun z => e.injective ?_⟩
  rw [Homeomorph.trans_apply, e.apply_symm_apply]
  exact Subtype.ext (Homeomorph.SphereCone.cone_of_norm_eq_one k z.norm_coe)

/-- **One crosscap.** A disc with antipodal boundary points identified is the projective plane. -/
theorem isGluing_zero_one_zero_iff {X : Type*} [TopologicalSpace X] :
    IsGluing X 0 1 0 ↔ Surface.IsProjectivePlane X := by
  constructor
  · rintro ⟨F, _, ψ, q, hF, hψ, hψb, hq, hqe⟩
    obtain ⟨f, hf⟩ := exists_homeomorph_of_boundary hF (γ := fun z => ψ (.inl 0, z))
      (by have := hψ.continuous; fun_prop) (fun z w h => (Prod.mk.inj (hψ.injective h)).2) (by
        rw [← hψb]
        ext x
        constructor
        · rintro ⟨z, rfl⟩
          exact ⟨_, rfl⟩
        · rintro ⟨⟨i | j | j, z⟩, rfl⟩
          exacts [⟨z, by rw [Subsingleton.elim i 0]⟩, j.elim0, j.elim0])
    let s : Setoid (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      ⟨fun v w => v = w ∨ v = -w, fun v => .inl rfl, by
        rintro v w (rfl | rfl)
        exacts [.inl rfl, .inr (neg_neg w).symm], by
        rintro u v w (rfl | rfl) (rfl | rfl)
        exacts [.inl rfl, .inr rfl, .inr rfl, .inl (neg_neg w)]⟩
    have hs (v w) : Quotient.mk s v = Quotient.mk s w ↔ v = w ∨ v = -w := Quotient.eq
    have h1 := isQuotientMap_up (p := Quotient.mk s) isQuotientMap_quotient_mk' hs
    have h2 := hq.comp f.isQuotientMap
    have hker : Setoid.ker (Quotient.mk s ∘ up) = Setoid.ker (q ∘ f) := by
      ext x y
      rw [Setoid.ker_def, Setoid.ker_def, Function.comp_apply, Function.comp_apply, hs,
        up_injective.eq_iff, up_eq_neg_up_iff, Function.comp_apply, Function.comp_apply, hqe,
        f.injective.eq_iff]
      refine or_congr_right ⟨fun h => ?_, ?_⟩
      · refine .inl ⟨0, ⟨x, mem_sphere_zero_iff_norm.2 h.1⟩, (hf _).symm ▸ rfl, ?_⟩
        rw [← hf]
        exact congrArg f (Subtype.ext h.2)
      · rintro (⟨i, z, hx, hy⟩ | ⟨j, -⟩)
        · obtain rfl := Subsingleton.elim i 0
          rw [← hf, f.injective.eq_iff] at hx hy
          subst hx hy
          exact ⟨z.norm_coe, rfl⟩
        · exact j.elim0
    obtain ⟨e⟩ : Nonempty (Quotient s ≃ₜ X) :=
      ⟨(IsQuotientMap.homeomorph (f := ⟨_, h1.continuous⟩) h1).symm.trans
        (hker ▸ IsQuotientMap.homeomorph (f := ⟨_, h2.continuous⟩) h2)⟩
    exact ⟨e ∘ Quotient.mk s, e.isQuotientMap.comp isQuotientMap_quotient_mk',
      fun v w => e.injective.eq_iff.trans (hs v w)⟩
  · rintro ⟨p, hp, hpe⟩
    refine ⟨Metric.closedBall (0 : ℂ) 1, inferInstance,
      fun x => ⟨x.2, mem_closedBall_zero_iff.2 x.2.norm_coe.le⟩, p ∘ up,
      Surface.isOfType_closedBall_complex,
      (Continuous.isClosedEmbedding (by fun_prop) ?_).isEmbedding, ?_, isQuotientMap_up hp hpe, ?_⟩
    · rintro ⟨i | i | i, z⟩ ⟨j | j | j, w⟩ h
      all_goals first | exact i.elim0 | exact j.elim0 | skip
      obtain rfl : z = w := Subtype.ext (Subtype.mk.inj h)
      rw [Subsingleton.elim i j]
    · rw [TopManifold.boundary_complexClosedBall]
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        exact x.2.norm_coe
      · exact fun h => ⟨(.inl 0, ⟨z, mem_sphere_zero_iff_norm.2 h⟩), rfl⟩
    · intro x y
      simp only [Function.comp, hpe, up_injective.eq_iff, up_eq_neg_up_iff]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact .inl h
        · exact .inr (.inl ⟨0, ⟨x, mem_sphere_zero_iff_norm.2 h1⟩, rfl, Subtype.ext h2⟩)
      · rintro (h | ⟨i, z, rfl, rfl⟩ | ⟨j, -⟩)
        exacts [.inl h, .inr ⟨z.norm_coe, rfl⟩, j.elim0]

/-- The surfaces made by crosscaps and tubes are compact. -/
theorem compactSpace_of_isGluing {X : Type*} [TopologicalSpace X] {g a b : ℕ}
    (h : IsGluing X g a b) : CompactSpace X := by
  obtain ⟨F, _, ψ, q, hF, -, -, hq, -⟩ := h
  have := hF.compactSpace
  exact hq.surjective.compactSpace hq.continuous

/-- The surfaces made by crosscaps and tubes are connected. -/
theorem pathConnectedSpace_of_isGluing {X : Type*} [TopologicalSpace X] {g a b : ℕ}
    (h : IsGluing X g a b) : PathConnectedSpace X := by
  obtain ⟨F, _, ψ, q, hF, -, -, hq, -⟩ := h
  have := hF.pathConnectedSpace
  exact hq.surjective.pathConnectedSpace hq.continuous

/-- The plane is not a closed surface. -/
theorem not_isGluing_complex {g a b : ℕ} : ¬ IsGluing ℂ g a b := fun h =>
  not_compactSpace_iff.2 inferInstance (compactSpace_of_isGluing h)

end Published2.ClosedGluing.Sanity
