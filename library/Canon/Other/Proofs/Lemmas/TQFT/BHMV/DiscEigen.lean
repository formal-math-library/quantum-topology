import Canon.Other.Proofs.Lemmas.Skein.Encircling.Loop
import Canon.Other.Proofs.Lemmas.Skein.Encircling.PlaneLoop
import Canon.Other.Proofs.Lemmas.Skein.ParallelCopies.Evaluation
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.DiscPlane

/-!
# The curve of a meridian disc acts by loops round boxes

A link high in a collar that meets a meridian disc only in straight lines through a small box
across the disc is carried by the operator of the curve of the disc to the same link with the loop
round the lines: the curve, pushed above the link, bounds a large round circle of the disc, which
shrinks onto the loop. So up to links with fewer points on some level of the box the operator
multiplies by `-A ^ (2n + 2) - A ^ -(2n + 2)`.

## Main results

* `Canon.DiscPlane.exists_encircled_eq`
* `Canon.DiscPlane.apply_sub_smul_mem`
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff Topology Real

namespace Canon

open Skein (Subinterval)
open Skein.Encircling (HoldsInBox lineSet meridianSet fewerSpan sliceMap)
open Skein.LineKink (Space)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {genera : List ℕ} {oP : ManifoldOrientation (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
  {c : F × openUnitInterval → standardHandlebodyUnion genera}
  {hc : IsBoundaryCollar oP (standardHandlebodyOrientation genera) c}
  {γ : SimpleClosedCurve I F} {R : Type*} [CommRing R] {A : Rˣ}

section Radial

variable {d : openUnitDisc → standardHandlebodyUnion genera} (D : DiscPlane hc γ d)

/-- High in the collar the radial vectors of the coordinates of a disc are vertical. -/
lemma DiscPlane.tangentMap_radial {σ : ℝ} (hσ : 0 < σ) (s : ℝ) :
    tangentMap 𝓘(ℝ, ℂ) (𝓡 3) D.toFun ⟨polarExp σ s, polarExp σ s⟩ =
      tangentMap (I.prod 𝓘(ℝ)) (𝓡 3) c
        (γ.verticalBand (D.height σ) (deriv (fun u => (D.height u : ℝ)) σ / (2 * π)) s) := by
  set f : ℝ → ℂ := fun u => polarExp u s
  have hf : HasFDerivAt f ((1 : ℝ →L[ℝ] ℝ).smulRight (polarExp σ s * (2 * π))) σ := by
    have h : HasDerivAt f (polarExp σ s * (2 * π)) σ := by
      simpa [f, polarExp] using
        ((((Complex.ofRealCLM.hasDerivAt (x := σ)).add_const ((s : ℂ) * Complex.I)).const_mul
          ((2 : ℂ) * π)).cexp)
    exact h.hasFDerivAt
  set g : ℝ → F × openUnitInterval := fun u => (γ s, D.height u)
  have hg : HasMFDerivAt 𝓘(ℝ) (I.prod 𝓘(ℝ)) g σ
      ((0 : ℝ →L[ℝ] E).prod (mfderiv 𝓘(ℝ) 𝓘(ℝ) D.height σ)) :=
    (hasMFDerivAt_const (γ s) σ).prodMk
      (D.contMDiff_height.mdifferentiable (by simp) σ).hasMFDerivAt
  have hev : D.toFun ∘ f =ᶠ[𝓝 σ] c ∘ g :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hσ) fun u hu => D.apply_polarExp u s (le_of_lt hu)
  have h1 := ((D.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp σ
    hf.hasMFDerivAt).mfderiv
  have h2 := ((hc.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp σ hg).mfderiv
  have h := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L ((2 * π)⁻¹))
    (h1.symm.trans ((hev.mfderiv_eq (I := 𝓘(ℝ))).trans h2))
  refine TotalSpace.ext (D.apply_polarExp σ s hσ.le) (heq_of_eq ?_)
  refine Eq.trans ?_ (h.trans ?_)
  · refine congrArg (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D.toFun (polarExp σ s)) ?_
    show @Eq ℂ (polarExp σ s) ((2 * π)⁻¹ • (polarExp σ s * (2 * π)))
    rw [Complex.real_smul]
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp
  · refine congrArg (mfderiv (I.prod 𝓘(ℝ)) (𝓡 3) c (γ s, D.height σ)) (Prod.ext rfl ?_)
    show mfderiv 𝓘(ℝ) 𝓘(ℝ) D.height σ _ = _
    rw [D.mfderiv_height]
    exact (div_eq_mul_inv (deriv (fun u => (D.height u : ℝ)) σ) (2 * π)).symm

end Radial

/-- The operator of a curve acts on a link of the collar below a subinterval by the union with the
curve pushed into the subinterval. -/
lemma apply_vector_map_eq_union {T : Module.End R (bhmvStateSpace R A genera)}
    (hT : IsTQFTOperator hc γ.flatLift T) (J : Subinterval)
    (N : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
    (hN : ∀ p ∈ N.image, (p.2 : ℝ) ≤ J.lo) :
    ∃ e : Disjoint (γ.flatLift.map (hc.contMDiff.comp (Subinterval.contMDiff_vmap I J))
        (hc.injective.comp J.vmap_injective) (injective_mfderiv_comp hc.contMDiff
          (Subinterval.contMDiff_vmap I J) hc.injective_mfderiv
          (Subinterval.injective_mfderiv_vmap I J))).image
        (N.map hc.contMDiff hc.injective hc.injective_mfderiv).image,
      T (bhmvStateSpace.vector R A (N.map hc.contMDiff hc.injective hc.injective_mfderiv)) =
        bhmvStateSpace.vector R A
          (FramedLink.union (γ.flatLift.map (hc.contMDiff.comp (Subinterval.contMDiff_vmap I J))
            (hc.injective.comp J.vmap_injective) (injective_mfderiv_comp hc.contMDiff
              (Subinterval.contMDiff_vmap I J) hc.injective_mfderiv
              (Subinterval.injective_mfderiv_vmap I J)))
            (N.map hc.contMDiff hc.injective hc.injective_mfderiv) e) := by
  set J₁ : Subinterval := ⟨0, 1 / 4, le_rfl, by norm_num, by norm_num⟩
  set g : ℝ → F × openUnitInterval → standardHandlebodyUnion genera :=
    fun s => c ∘ (Subinterval.full.slide J s).vmap F
  set g' : ℝ → F × openUnitInterval → standardHandlebodyUnion genera :=
    fun s => c ∘ (J₁.slide Subinterval.full s).vmap F
  have hg := hc.contMDiff.comp (Subinterval.contMDiff_slide I (M := F) Subinterval.full J)
  have hg' := hc.contMDiff.comp (Subinterval.contMDiff_slide I (M := F) J₁ Subinterval.full)
  have himm : ∀ (K : Subinterval) x,
      Injective (mfderiv (I.prod 𝓘(ℝ)) (𝓡 3) (c ∘ K.vmap F) x) := fun K =>
    injective_mfderiv_comp hc.contMDiff (Subinterval.contMDiff_vmap I K) hc.injective_mfderiv
      (Subinterval.injective_mfderiv_vmap I K)
  have hγh : ∀ p ∈ γ.flatLift.image, p.2 = middleHeight := by
    rintro _ ⟨_, hz, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz
    rfl
  have hfam : ∀ s, Disjoint (g s '' γ.flatLift.image) (g' s '' N.image) := fun s => by
    rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    have h := congrArg (fun z : F × openUnitInterval => (z.2 : ℝ)) (hc.injective e)
    simp only [Subinterval.vmap, Subinterval.toFun, Subinterval.slide, Subinterval.lerp,
      Subinterval.full, J₁, hγh p hp, middleHeight] at h
    have := hN q hq
    have := q.2.2.1
    have := q.2.2.2
    have := J.lt
    obtain ⟨h0, h1⟩ : 0 ≤ Real.smoothTransition s ∧ Real.smoothTransition s ≤ 1 :=
      ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
    rcases h1.eq_or_lt with h2 | h2
    · rw [h2] at h; linarith
    · nlinarith
  have hN' : bhmvStateSpace.vector R A (N.map hc.contMDiff hc.injective hc.injective_mfderiv) =
      bhmvStateSpace.vector R A (N.map (hc.contMDiff.comp (Subinterval.contMDiff_vmap I J₁))
        (hc.injective.comp J₁.vmap_injective) (himm J₁)) :=
    congrArg Submodule.Quotient.mk (SkeinModule.mk_eq_mk_of_isIsotopic (.symm _ _ (.rel _ _
      (N.isotopyStep_map_family hg' (fun s => hc.injective.comp (Subinterval.vmap_injective _))
        (fun s => himm _) (by rw [Subinterval.slide_of_nonpos _ _ le_rfl])
        (by rw [Subinterval.slide_of_one_le _ _ le_rfl, Subinterval.vmap_full, comp_id])
        _ _ _ _ _ _))))
  obtain ⟨a, ha⟩ : ∃ a : openUnitInterval, (a : ℝ) = 3 / 8 :=
    ⟨⟨3 / 8, by norm_num, by norm_num⟩, rfl⟩
  have hLa : γ.flatLift.image ⊆ univ ×ˢ Ioi a := fun p hp => ⟨mem_univ _, by
    show (a : ℝ) < p.2
    rw [ha, hγh p hp]
    norm_num [middleHeight]⟩
  have hKa : Disjoint (N.map (hc.contMDiff.comp (Subinterval.contMDiff_vmap I J₁))
      (hc.injective.comp J₁.vmap_injective) (himm J₁)).image (c '' (univ ×ˢ Ici a)) := by
    rw [FramedLink.image_map, disjoint_left]
    rintro _ ⟨q, -, rfl⟩ ⟨p, ⟨-, hp⟩, e⟩
    rw [hc.injective e] at hp
    have h1 : (a : ℝ) ≤ J₁.toFun q.2 := hp
    exact absurd ((ha.symm.trans_le h1).trans_lt (J₁.toFun_lt_hi q.2))
      (by norm_num [show J₁.hi = 1 / 4 from rfl])
  have e₀ : Disjoint (γ.flatLift.map hc.contMDiff hc.injective hc.injective_mfderiv).image
      (N.map (hc.contMDiff.comp (Subinterval.contMDiff_vmap I J₁))
        (hc.injective.comp J₁.vmap_injective) (himm J₁)).image := by
    simpa [FramedLink.image_map, g, g', Subinterval.slide_of_nonpos, Subinterval.vmap_full]
      using hfam 0
  have e₁ : Disjoint (γ.flatLift.map (hc.contMDiff.comp (Subinterval.contMDiff_vmap I J))
        (hc.injective.comp J.vmap_injective) (himm J)).image
      (N.map hc.contMDiff hc.injective hc.injective_mfderiv).image := by
    simpa [FramedLink.image_map, g, g', Subinterval.slide_of_one_le, Subinterval.vmap_full]
      using hfam 1
  refine ⟨e₁, ?_⟩
  rw [hN', hT a _ hLa hKa e₀]
  refine congrArg Submodule.Quotient.mk (SkeinModule.mk_eq_mk_of_isIsotopic ?_)
  exact γ.flatLift.isIsotopic_union_families N (g := g) (g' := g') hg hg'
    (fun s => hc.injective.comp (Subinterval.vmap_injective _))
    (fun s => hc.injective.comp (Subinterval.vmap_injective _)) (fun s => himm _) (fun s => himm _)
    hfam (by simp only [g, Subinterval.slide_of_nonpos _ _ le_rfl, Subinterval.vmap_full, comp_id])
    (by simp only [g, Subinterval.slide_of_one_le _ _ le_rfl])
    (by simp only [g', Subinterval.slide_of_nonpos _ _ le_rfl])
    (by simp only [g', Subinterval.slide_of_one_le _ _ le_rfl, Subinterval.vmap_full, comp_id])
    e₀ e₁

variable {d : openUnitDisc → standardHandlebodyUnion genera} (D : DiscPlane hc γ d)
  {φ : Space → standardHandlebodyUnion genera}
  {C : Set (TangentBundle (𝓡 3) (standardHandlebodyUnion genera))} {σ₀ s₀ δ : ℝ} {X : Finset ℝ}
  {T : Module.End R (bhmvStateSpace R A genera)}

/-- The operator of the curve of a meridian disc adds the loop round the lines of a box across the
disc. -/
theorem DiscPlane.exists_encircled_eq (hT : IsTQFTOperator hc γ.flatLift T)
    (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 16) (hσ₀ : δ ≤ 2 * π * σ₀)
    (hslice : ∀ x z : ℝ, |x| < 1 → |z| < 1 → φ !₂[x, 0, z] =
      c (γ (s₀ + δ / (2 * π) * x), D.height (σ₀ + δ / (2 * π) * z)))
    (hlevel : ∀ p ∈ Skein.modelBox, φ p ∈ range d → p 1 = 0)
    (hX : ∀ x ∈ X, |x| ≤ 1 / 2) (hout : Disjoint (TotalSpace.proj '' C) (range d))
    (N : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
    (hN : HoldsInBox φ C (lineSet X) (N.map hc.contMDiff hc.injective hc.injective_mfderiv))
    (hbelow : ∀ p ∈ N.image, p.2 < D.height (σ₀ + Real.log 3 / (2 * π))) :
    ∃ L, HoldsInBox φ C (lineSet X ∪ meridianSet (3 / 4)) L ∧
      T (bhmvStateSpace.vector R A (N.map hc.contMDiff hc.injective hc.injective_mfderiv)) =
        bhmvStateSpace.vector R A L := by
  have hπ := Real.pi_pos
  set σ : ℝ := σ₀ + Real.log 3 / (2 * π)
  have hσ : 0 < σ := by
    have h1 : 0 < σ₀ := pos_of_mul_pos_right (hδ.trans_le hσ₀) (by positivity)
    have h2 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    positivity
  set h := D.height σ
  obtain ⟨lo, hlo0, hloh, hlo⟩ : ∃ lo : ℝ, 0 ≤ lo ∧ lo < h ∧ ∀ p ∈ N.image, (p.2 : ℝ) ≤ lo := by
    rcases N.image.eq_empty_or_nonempty with he | he
    · exact ⟨0, le_rfl, h.2.1, by simp [he]⟩
    · obtain ⟨p, hp, hmax⟩ := N.isCompact_image.exists_isMaxOn he
        (continuous_subtype_val.comp continuous_snd).continuousOn
      exact ⟨p.2, p.2.2.1.le, hbelow p hp, fun q hq => hmax hq⟩
  set η : ℝ := min ((h : ℝ) - lo) (1 - h)
  have hη : 0 < η := lt_min (sub_pos.2 hloh) (sub_pos.2 h.2.2)
  set J : Subinterval := ⟨h - η, h + η, by linarith [min_le_left ((h : ℝ) - lo) (1 - h)],
    by linarith, by linarith [min_le_right ((h : ℝ) - lo) (1 - h)]⟩
  obtain ⟨e, he⟩ := apply_vector_map_eq_union hT J N fun p hp =>
    (hlo p hp).trans (by
      show lo ≤ h - η
      linarith [min_le_left ((h : ℝ) - lo) (1 - h)])
  set G := γ.flatLift.map (hc.contMDiff.comp (Subinterval.contMDiff_vmap I J))
    (hc.injective.comp J.vmap_injective) (injective_mfderiv_comp hc.contMDiff
      (Subinterval.contMDiff_vmap I J) hc.injective_mfderiv
      (Subinterval.injective_mfderiv_vmap I J))
  set w₀ : ℂ := polarExp σ₀ s₀
  have hw : ‖w₀‖ = Real.exp (2 * π * σ₀) := norm_polarExp σ₀ s₀
  have hrad : ∀ t : ℝ, polarExp σ t = 3 * (‖w₀‖ : ℂ) * Complex.exp (2 * π * t * Complex.I) := by
    intro t
    rw [hw, show (3 : ℂ) = Complex.exp ((Real.log 3 : ℝ) : ℂ) by
        rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]; norm_num,
      Complex.ofReal_exp, polarExp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hπ.ne'
    simp only [σ]
    push_cast
    field_simp
    ring
  set h' := deriv (fun u => (D.height u : ℝ)) σ
  have hh' : 0 < h' := D.deriv_height_pos σ
  set κ : ℝ := 2 * η * (2 * π) / h' * (3 * ‖w₀‖)
  have hκ : 0 < κ := by
    have : 0 < ‖w₀‖ := by rw [hw]; exact Real.exp_pos _
    positivity
  have hG : G.support = range fun t : ℝ => tangentMap 𝓘(ℝ, ℂ) (𝓡 3) D.toFun
      ⟨3 * (‖w₀‖ : ℂ) * Complex.exp (2 * π * t * Complex.I),
        (κ : ℂ) * Complex.exp (2 * π * t * Complex.I)⟩ := by
    have hs : γ.flatLift.support = range (γ.verticalBand middleHeight 1) :=
      subset_antisymm (iUnion_subset fun _ => Subset.rfl)
        (subset_iUnion (fun i : Fin γ.flatLift.numComponents => range (γ.flatLift.band i))
          ⟨0, Nat.one_pos⟩)
    rw [FramedLink.support_map, hs, ← range_comp]
    refine congrArg range (funext fun t => ?_)
    rw [Function.comp_apply, tangentMap_comp_at _ (hc.contMDiff.mdifferentiableAt (by simp))
      ((Subinterval.contMDiff_vmap I J).mdifferentiableAt (by simp)),
      tangentMap_vmap_verticalBand J]
    have hmid : J.toFun middleHeight = h := Subtype.ext (by
      show h - η + (h + η - (h - η)) * (1 / 2) = (h : ℝ)
      ring)
    rw [hmid, show (J.hi - J.lo) * 1 = 2 * η by show (h + η - (h - η)) * 1 = _; ring]
    have hrd := D.tangentMap_radial hσ t
    have hv : ((0 : E), 2 * η) = (2 * η * (2 * π) / h') • ((0 : E), h' / (2 * π)) :=
      Prod.ext (smul_zero (2 * η * (2 * π) / h')).symm (by
        show (2 * η : ℝ) = 2 * η * (2 * π) / h' * (h' / (2 * π))
        field_simp)
    refine TotalSpace.ext ?_ (heq_of_eq ?_)
    · show c (γ t, h) = D.toFun _
      rw [← hrad, D.apply_polarExp σ t hσ.le]
    · refine ((congrArg (fun v : E × ℝ => mfderiv (I.prod 𝓘(ℝ)) (𝓡 3) c (γ t, h) v) hv).trans
        ((mfderiv (I.prod 𝓘(ℝ)) (𝓡 3) c (γ t, h)).map_smul (2 * η * (2 * π) / h')
        (((0 : E), h' / (2 * π)) : E × ℝ))).trans ?_
      have h2 : mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D.toFun (polarExp σ t) (polarExp σ t) =
          mfderiv (I.prod 𝓘(ℝ)) (𝓡 3) c (γ t, h) (((0 : E), h' / (2 * π)) : E × ℝ) :=
        eq_of_heq (TotalSpace.mk.inj hrd).2
      rw [← h2]
      refine ((mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D.toFun (polarExp σ t)).map_smul _ _).symm.trans ?_
      refine congrArg₂ (fun z (u : ℂ) => mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D.toFun z u) (hrad t) ?_
      show @Eq ℂ ((2 * η * (2 * π) / h') • polarExp σ t) _
      rw [hrad, Complex.real_smul]
      simp only [κ]
      push_cast
      ring
  have hsl : ∀ v : ℂ, |v.re| < 1 → |v.im| < 1 →
      φ (sliceMap v) = D.toFun (w₀ * Complex.exp (δ * v)) := fun v hre him => by
    rw [Skein.Encircling.sliceMap_apply, hslice v.im v.re him hre,
      ← D.apply_polarExp _ _ (by
        have h1 : 0 ≤ δ * (1 + v.re) := mul_nonneg hδ.le (by linarith [(abs_lt.1 hre).1])
        rw [show σ₀ + δ / (2 * π) * v.re = (2 * π * σ₀ - δ + δ * (1 + v.re)) / (2 * π) by
          field_simp; ring]
        exact div_nonneg (by linarith) (by positivity))]
    congr 1
    rw [polarExp, show w₀ = polarExp σ₀ s₀ from rfl, polarExp, ← Complex.exp_add]
    congr 1
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hπ.ne'
    conv_rhs => rw [← Complex.re_add_im v]
    push_cast
    field_simp
    ring
  obtain ⟨hd, L, hL, hiso⟩ := Skein.Encircling.exists_isIsotopic_meridianSet (φ := φ)
    (w₀ := w₀) hφ D.contMDiff D.injective D.injective_mfderiv
    (Complex.exp_ne_zero _) hδ hδ' hsl hX hN (by rwa [D.range_eq]) (by rwa [D.range_eq]) hκ hG
  exact ⟨L, hL, he.trans (congrArg Submodule.Quotient.mk
    (SkeinModule.mk_eq_mk_of_isIsotopic hiso))⟩

/-- **The curve of a meridian disc** multiplies a link that crosses the disc in `n` lines of a box
by `-A ^ (2n + 2) - A ^ -(2n + 2)`, up to links with fewer points on some level of the box. -/
theorem DiscPlane.apply_sub_smul_mem (hT : IsTQFTOperator hc γ.flatLift T)
    (hφ : Skein.IsPositiveEmbedding (standardHandlebodyOrientation genera) φ) (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 16) (hσ₀ : δ ≤ 2 * π * σ₀)
    (hslice : ∀ x z : ℝ, |x| < 1 → |z| < 1 → φ !₂[x, 0, z] =
      c (γ (s₀ + δ / (2 * π) * x), D.height (σ₀ + δ / (2 * π) * z)))
    (hlevel : ∀ p ∈ Skein.modelBox, φ p ∈ range d → p 1 = 0)
    (hX : ∀ x ∈ X, x ∈ Ioo (-(1 / 2) : ℝ) 0) (hout : Disjoint (TotalSpace.proj '' C) (range d))
    (N : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
    (hN : HoldsInBox φ C (lineSet (insert 0 X))
      (N.map hc.contMDiff hc.injective hc.injective_mfderiv))
    (hbelow : ∀ p ∈ N.image, p.2 < D.height (σ₀ + Real.log 3 / (2 * π))) {n : ℕ}
    (hn : n = X.card + 1) :
    T (bhmvStateSpace.vector R A (N.map hc.contMDiff hc.injective hc.injective_mfderiv)) -
        (-(A : R) ^ (2 * n + 2) - ((A⁻¹ : Rˣ) : R) ^ (2 * n + 2)) •
          bhmvStateSpace.vector R A (N.map hc.contMDiff hc.injective hc.injective_mfderiv) ∈
      (fewerSpan (standardHandlebodyOrientation genera) R A φ C n).map
        (Submodule.mkQ _ : _ →ₗ[R] bhmvStateSpace R A genera) := by
  obtain ⟨L, hL, hTL⟩ := D.exists_encircled_eq hT hφ.2.1 hδ hδ' hσ₀ hslice hlevel
    (X := insert 0 X) (fun x hx => by
      rcases Finset.mem_insert.1 hx with rfl | hx
      · simp
      · obtain ⟨h1, h2⟩ := hX x hx
        rw [abs_le]; constructor <;> linarith) hout N hN hbelow
  rw [hTL]
  exact ⟨_, Skein.Encircling.mk_encircled_sub_smul_mem hφ A hX hL hN hn,
    by simp [bhmvStateSpace.vector]⟩

end Canon
