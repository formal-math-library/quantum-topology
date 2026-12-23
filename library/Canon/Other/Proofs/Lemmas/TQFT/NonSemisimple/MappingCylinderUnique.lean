import Canon.Other.Proofs.Lemmas.Analysis.MonotoneExtension
import Canon.Other.Proofs.Lemmas.Analysis.SmoothExtension
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.AdaptedCollar
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.CylinderSum
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Relabel
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelUnion
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.UnionShift

/-!
# Mapping cylinders are unique

In a product cobordism every marked point carries exactly one arc, which runs monotonically along
the vertical segment over it, and there are no circles. So the product structure carries the graph
to the vertical one, two mapping cylinders of one diffeomorphism are diffeomorphic, and the
disjoint union of a mapping cylinder with an identity is the mapping cylinder of the relabelling
of that summand.

## Main results

* `Canon.DecoratedCobordism.exists_verticalEdges`;
* `Canon.DecoratedCobordism.IsMappingCylinder.isDiffeomorphic`;
* `Canon.DecoratedCobordism.IsMappingCylinder.isDisjointUnion`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

open DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {S T : DecoratedSurface r} {M : DecoratedCobordism S T}

section VerticalEdges

variable (ψ : M.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ S.Tube)

/-- An arc over vertical segments stays over one marked point. -/
private lemma exists_point_edge (himg : ψ '' M.graph.image = Prod.fst ⁻¹' S.points)
    (i : Fin M.graph.numEdges) :
    ∃ p, ∀ t ∈ Icc (0 : ℝ) 1, (ψ (M.graph.curve (.inr i) t)).1 = (S.point p).proj := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (ψ (M.graph.curve (.inr i) t)).1 ∈ S.points := fun t ht ↦
    himg.subset ⟨_, Or.inl (mem_iUnion.2 ⟨.inr i, t, ht, rfl⟩), rfl⟩
  obtain ⟨p, hp⟩ := hmem 0 (left_mem_Icc.2 zero_le_one)
  refine ⟨p, fun t ht ↦ ?_⟩
  have hc : ContinuousOn (fun t ↦ (ψ (M.graph.curve (.inr i) t)).1) (Icc 0 1) :=
    (continuous_fst.comp ψ.continuous).comp_continuousOn
      fun u hu ↦ (M.graph.mdifferentiableWithinAt_curve (.inr i) hu).continuousWithinAt
  exact (isPreconnected_Icc.constant_of_mapsTo (finite_range _).isDiscrete hc hmem ht
    (left_mem_Icc.2 zero_le_one)).trans hp.symm

/-- An arc from one end of a vertical segment to the other runs monotonically along it. -/
private lemma exists_reparam_edge {i : Fin M.graph.numEdges} {down : Bool} {x : S.surface.carrier}
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, (ψ (M.graph.curve (.inr i) t)).1 = x)
    (h₀ : ((ψ (M.graph.curve (.inr i) 0)).2 : ℝ) = if down then 1 else 0)
    (h₁ : ((ψ (M.graph.curve (.inr i) 1)).2 : ℝ) = if down then 0 else 1) :
    ∃ ρ : IntervalReparam, ∀ t ∈ Icc (0 : ℝ) 1,
      ψ (M.graph.curve (.inr i) t) = (x, segmentHeight down (ρ.toFun t)) := by
  let c : ℝ → S.Tube := fun t ↦ ψ (M.graph.curve (.inr i) t)
  let k : ℝ → ℝ := fun t ↦ if down then 1 - ((c t).2 : ℝ) else (c t).2
  have hkI : ∀ t, k t ∈ Icc (0 : ℝ) 1 := fun t ↦ by
    show (if _ then _ else _) ∈ Icc (0 : ℝ) 1
    cases down <;> simp [(c t).2.2.1, (c t).2.2.2]
  have hck : ∀ t ∈ Icc (0 : ℝ) 1, c t = (x, segmentHeight down (k t)) := fun t ht ↦ by
    refine Prod.ext (hx t ht) (Subtype.ext ?_)
    rw [coe_segmentHeight _ (hkI t)]
    cases down <;> simp [k]
  have hcs : ContMDiffOn 𝓘(ℝ) (collarModel 2) ∞ c (Icc 0 1) :=
    ψ.contMDiff.comp_contMDiffOn ((Bundle.contMDiff_proj (IB := collarModel 2)
      (TangentSpace (collarModel 2) : M.Carrier → Type _)).comp_contMDiffOn
        (M.graph.smooth_edge i))
  have hks : ContDiffOn ℝ ∞ k (Icc 0 1) := by
    have h : ContDiffOn ℝ ∞ (fun t ↦ ((c t).2 : ℝ)) (Icc 0 1) :=
      contMDiffOn_iff_contDiffOn.1
        (contMDiff_subtypeVal_Icc.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn hcs))
    cases down
    · exact h
    · exact contDiffOn_const.sub h
  have hinj : InjOn k (Icc 0 1) := fun s hs t ht e ↦ by
    have hst : c s = c t := by rw [hck s hs, hck t ht, e]
    exact congrArg Prod.snd (M.graph.injOn_edge (x₁ := (i, s)) (x₂ := (i, t)) hs ht
      (ψ.injective hst))
  have hk0 : k 0 = 0 := by
    show (if down then 1 - ((c 0).2 : ℝ) else (c 0).2) = 0
    rw [show ((c 0).2 : ℝ) = _ from h₀]
    cases down <;> simp
  have hk1 : k 1 = 1 := by
    show (if down then 1 - ((c 1).2 : ℝ) else (c 1).2) = 1
    rw [show ((c 1).2 : ℝ) = _ from h₁]
    cases down <;> simp
  have hmono : StrictMonoOn k (Icc 0 1) :=
    hks.continuousOn.strictMonoOn_of_injOn_Icc zero_le_one (by rw [hk0, hk1]; exact zero_le_one)
      hinj
  obtain ⟨G, hG, hGk⟩ := exists_contDiff_eqOn_Icc zero_lt_one hks
  have hGd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv G t := fun t ht ↦ by
    have hu := uniqueDiffOn_Icc zero_lt_one t ht
    have hd : derivWithin G (Icc 0 1) t = deriv G t :=
      (hG.differentiable (by simp) t).derivWithin hu
    have hnn : 0 ≤ deriv G t := by
      rw [← hd]
      exact ((hmono.congr hGk.symm).monotoneOn).derivWithin_nonneg
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    have hv := M.graph.independent_edge i t ht
    refine (hv.ne_zero 0) ((ψ.mfderivToContinuousLinearEquiv (by simp) _).injective ?_)
    rw [map_zero]
    have hG' : MapsTo G (Icc 0 1) (Icc 0 1) := fun u hu' ↦ hGk hu' ▸ hkI u
    let g : ℝ → S.Tube := fun u ↦ (x, segmentHeight down u)
    have hg : ContMDiffOn 𝓘(ℝ) (collarModel 2) ∞ g (Icc 0 1) :=
      contMDiffOn_const.prodMk (contMDiffOn_segmentHeight down)
    have e : mfderivWithin 𝓘(ℝ) (collarModel 2) c (Icc 0 1) t =
        mfderivWithin 𝓘(ℝ) (collarModel 2) (g ∘ G) (Icc 0 1) t :=
      mfderivWithin_congr (fun u hu' ↦ (hck u hu').trans (by rw [← hGk hu']; rfl))
        ((hck t ht).trans (by rw [← hGk ht]; rfl))
    have hu' : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) t := hu.uniqueMDiffWithinAt
    have e₁ := mfderiv_comp_mfderivWithin (g := ψ) t (ψ.mdifferentiable (by simp) _)
      (M.graph.mdifferentiableWithinAt_curve (.inr i) ht) hu'
    have e₂ : mfderivWithin 𝓘(ℝ) 𝓘(ℝ) G (Icc 0 1) t (1 : ℝ) = (0 : ℝ) := by
      rw [mfderivWithin_eq_fderivWithin]
      show fderivWithin ℝ G (Icc 0 1) t (1 : ℝ) = (0 : ℝ)
      rw [fderivWithin_eq_fderiv hu (hG.differentiable (by simp) t)]
      exact fderiv_apply_one_eq_deriv.trans h0.symm
    refine ((DFunLike.congr_fun e₁ (1 : ℝ)).symm.trans (DFunLike.congr_fun e (1 : ℝ))).trans ?_
    rw [mfderivWithin_comp t ((hg (G t) (hG' ht)).mdifferentiableWithinAt (by simp))
      (mdifferentiableWithinAt_iff_differentiableWithinAt.2
        (hG.differentiable (by simp) t).differentiableWithinAt) hG' hu']
    let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) :=
      mfderivWithin 𝓘(ℝ) (collarModel 2) g (Icc 0 1) (G t)
    exact (congrArg D e₂).trans (map_zero D)
  obtain ⟨H, hH, hHd, hHs, hHG⟩ :=
    exists_extension_deriv_pos isOpen_univ zero_le_one (subset_univ _) hG.contDiffOn hGd
  have hHk : ∀ t ∈ Icc (0 : ℝ) 1, H t = k t := fun t ht ↦ (hHG ht).trans (hGk ht)
  exact ⟨⟨H, hH, hHd, (hHk 0 (left_mem_Icc.2 zero_le_one)).trans hk0,
    (hHk 1 (right_mem_Icc.2 zero_le_one)).trans hk1, hHs⟩,
    fun t ht ↦ (hck t ht).trans (by rw [← hHk t ht])⟩

/-- When a product structure takes the graph onto the vertical segments and there are no coupons,
the arcs correspond to the marked points, with their colours, run along the segments downwards at
the positive ones, and there are no circles. -/
theorem exists_verticalEdges (hc : M.graph.numCoupons = 0)
    (hin : ∀ x, ψ (M.bordism.inFace x) = (x, 0))
    (hout : ∀ y, (ψ (M.bordism.outFace y)).2 = 1)
    (himg : ψ '' M.graph.image = Prod.fst ⁻¹' S.points) :
    M.graph.numLoops = 0 ∧ ∃ σ : Fin M.graph.numEdges ≃ Fin S.numPoints,
      (∀ i, M.graph.edgeColour i = S.colour (σ i)) ∧ ∀ i, ∃ ρ : IntervalReparam,
        ∀ t ∈ Icc (0 : ℝ) 1, ψ (M.graph.curve (.inr i) t) =
          ((S.point (σ i)).proj, segmentHeight (S.sign (σ i)) (ρ.toFun t)) := by
  classical
  choose σ hσ using exists_point_edge ψ himg
  have : IsEmpty (Fin M.graph.numCoupons) := by rw [hc]; exact Fin.isEmpty'
  have hends : ∀ i b, ∃ e, M.graph.endpoint (i, b) = Sum.inr e := fun i b ↦ by
    cases h : M.graph.endpoint (i, b) with
    | inl c => exact isEmptyElim c.1
    | inr e => exact ⟨e, rfl⟩
  -- an incoming end lies at the bottom of its segment, an outgoing one at the top
  have hend : ∀ i b e, M.graph.endpoint (i, b) = Sum.inr e →
      (∀ p, M.endEquiv e = Sum.inl p → σ i = p ∧ M.graph.edgeColour i = S.colour p ∧
        decide (b = 1) = S.sign p ∧ (ψ (M.graph.curve (.inr i) ((b : ℕ) : ℝ))).2 = 0) ∧
      ∀ q, M.endEquiv e = Sum.inr q → (ψ (M.graph.curve (.inr i) ((b : ℕ) : ℝ))).2 = 1 := by
    intro i b e he
    have h := M.isMarkedEnd i b e he
    refine ⟨fun p hp ↦ ?_, fun q hq ↦ ?_⟩
    · rw [hp] at h
      obtain ⟨⟨hcol, hat, -⟩, hs⟩ := h
      have hψ : ψ (M.graph.curve (.inr i) ((b : ℕ) : ℝ)) = ((S.point p).proj, 0) :=
        (congrArg ψ hat).trans (hin _)
      refine ⟨S.injective_point ?_, hcol, hs, congrArg Prod.snd hψ⟩
      exact ((hσ i _ (arcEnd_mem_Icc b)).symm.trans (congrArg Prod.fst hψ))
    · rw [hq] at h
      exact (congrArg (fun z ↦ (ψ z).2) h.1.2.1).trans (hout _)
  -- so each arc has exactly one incoming end
  have hne : ∀ i, (ψ (M.graph.curve (.inr i) 0)).2 ≠ (ψ (M.graph.curve (.inr i) 1)).2 := by
    intro i h
    have := M.graph.injOn_edge (x₁ := (i, 0)) (x₂ := (i, 1)) (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one) (ψ.injective (Prod.ext
        ((hσ i 0 (left_mem_Icc.2 zero_le_one)).trans
          (hσ i 1 (right_mem_Icc.2 zero_le_one)).symm) h))
    exact zero_ne_one (congrArg Prod.snd this)
  have hone : ∀ i, ∃ b e, M.graph.endpoint (i, b) = Sum.inr e ∧
      M.endEquiv e = Sum.inl (σ i) := by
    intro i
    obtain ⟨e₀, he₀⟩ := hends i 0
    obtain ⟨e₁, he₁⟩ := hends i 1
    rcases h₀ : M.endEquiv e₀ with p | q
    · exact ⟨0, e₀, he₀, by rw [h₀, ((hend i 0 e₀ he₀).1 p h₀).1]⟩
    rcases h₁ : M.endEquiv e₁ with p | q'
    · exact ⟨1, e₁, he₁, by rw [h₁, ((hend i 1 e₁ he₁).1 p h₁).1]⟩
    exact absurd (by simpa using ((hend i 0 e₀ he₀).2 q h₀).trans ((hend i 1 e₁ he₁).2 q' h₁).symm)
      (hne i)
  have hbij : Bijective σ := by
    constructor
    · intro i j hij
      obtain ⟨b, e, he, hp⟩ := hone i
      obtain ⟨b', e', he', hp'⟩ := hone j
      obtain rfl : e = e' := M.endEquiv.injective (hp.trans ((congrArg Sum.inl hij).trans hp'.symm))
      exact congrArg Prod.fst (M.graph.endpoint.injective (he.trans he'.symm))
    · intro p
      obtain ⟨⟨i, b⟩, hib⟩ := M.graph.endpoint.surjective (Sum.inr (M.endEquiv.symm (Sum.inl p)))
      exact ⟨i, ((hend i b _ hib).1 p (M.endEquiv.apply_symm_apply _)).1⟩
  have hvert : ∀ i, M.graph.edgeColour i = S.colour (σ i) ∧ ∃ ρ : IntervalReparam,
      ∀ t ∈ Icc (0 : ℝ) 1, ψ (M.graph.curve (.inr i) t) =
        ((S.point (σ i)).proj, segmentHeight (S.sign (σ i)) (ρ.toFun t)) := by
    intro i
    obtain ⟨b, e, he, hp⟩ := hone i
    obtain ⟨-, hcol, hs, hb⟩ := (hend i b e he).1 _ hp
    refine ⟨hcol, ?_⟩
    -- the other end is at the top
    have hother : ∀ b' : Fin 2, b' ≠ b →
        ((ψ (M.graph.curve (.inr i) ((b' : ℕ) : ℝ))).2 : ℝ) = 1 := by
      intro b' hb'
      obtain ⟨e', he'⟩ := hends i b'
      rcases h' : M.endEquiv e' with p | q
      · obtain ⟨hσp, -, hs', -⟩ := (hend i b' e' he').1 p h'
        rw [← hσp] at hs'
        refine absurd ?_ hb'
        revert hs hs'
        generalize S.sign (σ i) = s
        fin_cases b <;> fin_cases b' <;> cases s <;> simp
      · exact congrArg Subtype.val ((hend i b' e' he').2 q h')
    refine exists_reparam_edge ψ (hσ i) ?_ ?_
    all_goals
      fin_cases b <;> simp at hs hb <;> rw [hs] <;>
        first
          | simpa using congrArg Subtype.val hb
          | simpa using hother 0 (by decide)
          | simpa using hother 1 (by decide)
  refine ⟨?_, Equiv.ofBijective σ hbij, fun i ↦ (hvert i).1, fun i ↦ (hvert i).2⟩
  by_contra hl
  let l : Fin M.graph.numLoops := ⟨0, Nat.pos_of_ne_zero hl⟩
  obtain ⟨p, hp⟩ := himg.subset
    ⟨(M.graph.loop l 0).proj, Or.inl (mem_iUnion.2 ⟨.inl l, 0, mem_univ _, rfl⟩), rfl⟩
  obtain ⟨i, rfl⟩ := hbij.2 p
  obtain ⟨ρ, hρ⟩ := (hvert i).2
  let z : ℝ := if S.sign (σ i) then 1 - ((ψ (M.graph.loop l 0).proj).2 : ℝ)
    else (ψ (M.graph.loop l 0).proj).2
  have hz : z ∈ Icc (ρ.toFun 0) (ρ.toFun 1) := by
    rw [ρ.map_zero, ρ.map_one]
    show (if _ then _ else _) ∈ Icc (0 : ℝ) 1
    cases S.sign (σ i) <;> simp [((ψ (M.graph.loop l 0).proj).2).2.1,
      ((ψ (M.graph.loop l 0).proj).2).2.2]
  obtain ⟨t, ht, hzt⟩ := intermediate_value_Icc zero_le_one ρ.smooth.continuous.continuousOn hz
  refine M.graph.loop_ne_edge l i 0 t ht (ψ.injective (((hρ t ht).trans ?_).symm))
  refine Prod.ext hp (Subtype.ext ?_)
  rw [hzt, coe_segmentHeight _ (by rwa [ρ.map_zero, ρ.map_one] at hz)]
  cases h : S.sign (σ i) <;> simp [z, h]

end VerticalEdges

/-- A point of the segment from a positive multiple of a vector to the vector is a multiple. -/
private lemma segment_eq_smul {V : Type*} [AddCommGroup V] [Module ℝ V] {a : ℝ} {v w : V}
    (e : w = a • v) (u : ℝ) : w + u • (v - w) = ((1 - u) * a + u) • v := by
  subst e
  module

/-- The product structure of a product cobordism carries its graph to the vertical one. -/
theorem IsProductVia.isCarriedBy {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    {hf : IsOrientationPreserving S.surface.orientation T.surface.orientation f}
    {ψ : M.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ S.Tube} (h : IsProductVia f hf M ψ) :
    EmbeddedRibbonGraph.IsCarriedBy ψ M.graph S.verticalGraph := by
  obtain ⟨-, hl, hc, -, hin, hout, himg, hband⟩ := h
  let ψ' : M.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ S.Tube := ψ
  obtain ⟨-, σ, hcol, hvert⟩ := exists_verticalEdges ψ' hc
    (fun x ↦ (hin x).trans (Manifold.cylinderCollarBot_zero x))
    (fun y ↦ congrArg Prod.snd ((hout y).trans (Manifold.cylinderCollarTop_zero _))) himg
  have : IsEmpty (Fin M.graph.numCoupons) := by rw [hc]; exact Fin.isEmpty'
  have : IsEmpty (Fin M.graph.numLoops) := by rw [hl]; exact Fin.isEmpty'
  refine ⟨Equiv.equivOfIsEmpty _ _, σ, Equiv.equivOfIsEmpty _ _, isEmptyElim,
    fun i ↦ (hcol i).symm, isEmptyElim, isEmptyElim, isEmptyElim, fun i ↦ ?_⟩
  obtain ⟨ρ, hρ⟩ := hvert i
  have hρI : MapsTo ρ.toFun (Icc 0 1) (Icc 0 1) := fun t ht ↦ ρ.mem_Icc ht
  have hvec : ∀ t ∈ Icc (0 : ℝ) 1, ∃ a : ℝ, 0 < a ∧
      (differential (collarModel 2) (collarModel 2) ψ' (M.graph.curve (.inr i) t)
        (M.graph.band (.inr i) t).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
      a • (S.strandBand (σ i) (ρ.toFun t)).2 := fun t ht ↦
    hband (.inr i) t ht (σ i) (congrArg Prod.fst (hρ t ht))
  let A : ℝ × ℝ → TangentBundle (collarModel 2) S.Tube :=
    fun q ↦ tangentMap (collarModel 2) (collarModel 2) ψ' (M.graph.edge i q.2)
  let B : ℝ × ℝ → TangentBundle (collarModel 2) S.Tube :=
    fun q ↦ S.strandBand (σ i) (ρ.toFun q.2)
  have hsnd : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (Prod.snd : ℝ × ℝ → ℝ) :=
    contMDiff_iff_contDiff.2 contDiff_snd
  have hfst : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (Prod.fst : ℝ × ℝ → ℝ) :=
    contMDiff_iff_contDiff.2 contDiff_fst
  have hA : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (collarModel 2).tangent ∞ A (Icc 0 1 ×ˢ Icc 0 1) :=
    (ψ'.contMDiff.contMDiff_tangentMap (m := ∞) le_rfl).comp_contMDiffOn
      ((M.graph.smooth_edge i).comp hsnd.contMDiffOn fun q hq ↦ hq.2)
  have hB : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (collarModel 2).tangent ∞ B (Icc 0 1 ×ˢ Icc 0 1) :=
    (S.contMDiffOn_strandBand (σ i)).comp
      ((contMDiff_iff_contDiff.2 ρ.smooth).comp hsnd).contMDiffOn fun q hq ↦ hρI hq.2
  have hproj : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (B q).proj = (A q).proj :=
    fun q hq ↦ ((hρ q.2 hq.2).trans rfl).symm
  refine ⟨ρ, fun q ↦ lineBetween (A q) (B q) q.1, fun t ht ↦ hρ t ht, fun q hq ↦
      contMDiffWithinAt_lineBetween (hA q hq) (hB q hq) (hfst.contMDiffAt.contMDiffWithinAt) hq
        hproj, fun u hu t ht ↦ ⟨hρ t ht, ?_⟩, fun t ht ↦ ⟨?_, ?_⟩, fun u hu t ht ↦ ?_⟩
  · obtain ⟨a, ha, e⟩ := hvec t ht
    have hv := S.verticalGraph.independent_edge (σ i) (ρ.toFun t) (hρI ht)
    set v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) :=
      (S.strandBand (σ i) (ρ.toFun t)).2
    show LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
      ![_, ((lineBetween (A (u, t)) (B (u, t)) u).2 :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))]
    rw [show ((lineBetween (A (u, t)) (B (u, t)) u).2 :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = ((1 - u) * a + u) • v from
      segment_eq_smul e u]
    refine LinearIndependent.pair_iff.2 fun s s' hs ↦ ?_
    rw [smul_smul] at hs
    obtain ⟨h₁, h₂⟩ := LinearIndependent.pair_iff.1 hv _ _ hs
    refine ⟨h₁, (mul_eq_zero.1 h₂).resolve_right (ne_of_gt ?_)⟩
    rcases hu.2.lt_or_eq with hlt | rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) ha) hu.1
    · simp
  · show (lineBetween (A (0, t)) (B (0, t)) 0).2 = _
    rw [lineBetween_zero]
    rfl
  · show (_ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) + (1 : ℝ) • (_ - _) = _
    rw [one_smul, add_sub_cancel]
    rfl
  · have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    obtain ⟨a, ha, e⟩ := hvec t htI
    refine ⟨((1 - u) * a + u) / a, div_pos ?_ ha, ?_⟩
    · rcases hu.2.lt_or_eq with hlt | rfl
      · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) ha) hu.1
      · simp
    · set v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) :=
        (S.strandBand (σ i) (ρ.toFun t)).2
      show ((lineBetween (A (u, t)) (B (u, t)) u).2 :
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = (((1 - u) * a + u) / a) •
        ((lineBetween (A (0, t)) (B (0, t)) 0).2 :
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
      rw [show ((lineBetween (A (u, t)) (B (u, t)) u).2 :
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = ((1 - u) * a + u) • v from
        segment_eq_smul e u,
        show ((lineBetween (A (0, t)) (B (0, t)) 0).2 :
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = a • v from
        (segment_eq_smul e 0).trans (congrArg (· • v) (by ring))]
      exact ((smul_smul _ a v).trans (congrArg (· • v) (div_mul_cancel₀ _ ha.ne'))).symm

/-- **Mapping cylinders of one diffeomorphism are diffeomorphic.** -/
theorem IsMappingCylinder.isDiffeomorphic
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    {hf : IsOrientationPreserving S.surface.orientation T.surface.orientation f}
    {N : DecoratedCobordism S T} (hM : M.IsMappingCylinder f hf)
    (hN : N.IsMappingCylinder f hf) : M.IsDiffeomorphic N := by
  obtain ⟨-, ψ, hψ, π, hπ, hπv, hω⟩ := hM
  obtain ⟨-, χ, hχ, π', hπ', hπv', hω'⟩ := hN
  have hG : EmbeddedRibbonGraph.IsCarriedBy (ψ.trans χ.symm) M.graph N.graph :=
    EmbeddedRibbonGraph.IsCarriedBy.trans (g := χ.symm) ψ.contMDiff χ.symm.contMDiff
      (fun x ↦ (χ.symm.mfderivToContinuousLinearEquiv (by simp) x).injective) hψ.isCarriedBy
        hχ.isCarriedBy.symm
  obtain ⟨hw, -, -, ho, hin, hout, himg, -⟩ := hψ
  obtain ⟨hw', -, -, ho', hin', hout', himg', -⟩ := hχ
  refine ⟨hw.trans hw'.symm, ψ.trans χ.symm, ho'.symm_diffeomorph.comp ho
      (χ.symm.mdifferentiable (by simp)) (ψ.mdifferentiable (by simp)),
    fun x ↦ χ.symm_apply_eq.2 ((hin x).trans (hin' x).symm),
    fun y ↦ χ.symm_apply_eq.2 ((hout y).trans (hout' y).symm), hG, ?_⟩
  let g : C(M.Complement, N.Complement) :=
    ⟨fun p ↦ ⟨χ.symm (ψ p.1), fun hp ↦ p.2 (ψ.injective.mem_set_image.1 (himg.superset
      (himg'.subset ⟨_, hp, χ.apply_symm_apply (ψ p.1)⟩)))⟩,
      ((χ.symm.continuous.comp ψ.continuous).comp continuous_subtype_val).subtype_mk _⟩
  have hg : MapsTo g (Subtype.val ⁻¹' M.basePoints) (Subtype.val ⁻¹' N.basePoints) := by
    rintro p (⟨x, hx, e⟩ | ⟨y, hy, e⟩)
    · exact Or.inl ⟨x, hx, ((congrArg (fun z ↦ χ.symm (ψ z)) e.symm).trans
        (χ.symm_apply_eq.2 ((hin x).trans (hin' x).symm))).symm⟩
    · exact Or.inr ⟨y, hy, ((congrArg (fun z ↦ χ.symm (ψ z)) e.symm).trans
        (χ.symm_apply_eq.2 ((hout y).trans (hout' y).symm))).symm⟩
  refine ⟨g, hg, fun _ ↦ rfl, ?_⟩
  rw [hω, hω', RelativeCohomologyOne.map_map]
  refine RelativeCohomologyOne.map_congr (ContinuousMap.ext fun p ↦ Subtype.ext ?_) _ _ _
  show ((π' (g p) : S.Punctured) : S.surface.carrier) = π p
  rw [hπv', hπv]
  exact congrArg Prod.fst (χ.apply_symm_apply _)

/-- The disjoint union of a mapping cylinder and an identity is the mapping cylinder of the
relabelling of the summand. -/
theorem IsMappingCylinder.isDisjointUnion {S' : DecoratedSurface r} {L : Relabelling S S'}
    {M : DecoratedCobordism S S'} {I : DecoratedCobordism T T}
    {K : DecoratedCobordism (S.disjointUnion T) (S'.disjointUnion T)}
    (hM : M.IsMappingCylinder L.toDiffeomorph L.preserves) (hI : I.IsIdentity)
    (hK : IsDisjointUnion M I K) :
    K.IsMappingCylinder (L.sumRight T).toDiffeomorph (L.sumRight T).preserves := by
  obtain ⟨-, ψ₀, ⟨hw₁, -, hc₁, ho₁, hin₁, hout₁, himg₁, hband₁⟩, π₁, hπ₁, hπv₁, hω₁⟩ := hM
  obtain ⟨-, χ₀, ⟨hw₂, -, hc₂, ho₂, hin₂, hout₂, himg₂, hband₂⟩, π₂, hπ₂, hπv₂, hω₂⟩ := hI
  obtain ⟨hw, φ₀, ho, hin, hout, himg, hcp, hst, ⟨j, hj, hjv, hjω⟩, k, hk, hkv, hkω⟩ := hK
  let ψ : M.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ S.Tube := ψ₀
  let χ : I.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ T.Tube := χ₀
  let φ : K.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ (M.Carrier ⊕ I.Carrier) := φ₀
  let G : (M.Carrier ⊕ I.Carrier) ≃ₘ^∞⟮collarModel 2, collarModel 2⟯
      (S.disjointUnion T).Tube := (ψ.sumCongr χ).trans (S.tubeSplit T).symm
  let Ψ : K.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ (S.disjointUnion T).Tube := φ.trans G
  have hGl : ∀ x, G (Sum.inl x) = S.tubeInl T (ψ x) := fun x ↦
    (S.tubeSplit T).symm_apply_eq.2 rfl
  have hGr : ∀ x, G (Sum.inr x) = S.tubeInr T (χ x) := fun x ↦
    (S.tubeSplit T).symm_apply_eq.2 rfl
  have hdl : ∀ x v, (differential (collarModel 2) (collarModel 2) G (Sum.inl x)
      (differential (collarModel 2) (collarModel 2) (Sum.inl : M.Carrier → _ ⊕ I.Carrier) x v) :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
      differential (collarModel 2) (collarModel 2) ψ x v := fun x v ↦ by
    have h₁ := mfderiv_comp x (G.mdifferentiable (by simp) (Sum.inl x))
      (mdifferentiableAt_inl (I := collarModel 2) (M' := I.Carrier) x)
    have h₂ := mfderiv_comp x (g := S.tubeInl T)
      ((mdifferentiableAt_inl (ψ x).1).prodMap mdifferentiableAt_id) (ψ.mdifferentiable (by simp) x)
    rw [show G ∘ Sum.inl = S.tubeInl T ∘ ψ from funext hGl] at h₁
    exact ((DFunLike.congr_fun (h₁.symm.trans h₂) v).trans (S.differential_tubeInl T _ _))
  have hdr : ∀ x v, (differential (collarModel 2) (collarModel 2) G (Sum.inr x)
      (differential (collarModel 2) (collarModel 2) (Sum.inr : I.Carrier → M.Carrier ⊕ _) x v) :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
      differential (collarModel 2) (collarModel 2) χ x v := fun x v ↦ by
    have h₁ := mfderiv_comp x (G.mdifferentiable (by simp) (Sum.inr x))
      (mdifferentiableAt_inr (I := collarModel 2) (M := M.Carrier) x)
    have h₂ := mfderiv_comp x (g := S.tubeInr T)
      ((mdifferentiableAt_inr (χ x).1).prodMap mdifferentiableAt_id) (χ.mdifferentiable (by simp) x)
    rw [show G ∘ Sum.inr = S.tubeInr T ∘ χ from funext hGr] at h₁
    exact ((DFunLike.congr_fun (h₁.symm.trans h₂) v).trans (S.differential_tubeInr T _ _))
  have hΨin : ∀ x, Ψ (K.bordism.inFace x) = (x, 0) := by
    rintro (x | x) <;> refine (congrArg G (hin _)).trans ?_
    · exact (hGl _).trans (congrArg (S.tubeInl T)
        ((hin₁ x).trans (Manifold.cylinderCollarBot_zero x)))
    · exact (hGr _).trans (congrArg (S.tubeInr T)
        ((hin₂ x).trans (Manifold.cylinderCollarBot_zero x)))
  have hΨout : ∀ y, Ψ (K.bordism.outFace y) = ((L.sumRight T).toDiffeomorph.symm y, 1) := by
    rintro (y | y) <;> refine (congrArg G (hout _)).trans ?_
    · exact (hGl _).trans (congrArg (S.tubeInl T)
        ((hout₁ y).trans (Manifold.cylinderCollarTop_zero _)))
    · exact (hGr _).trans (congrArg (S.tubeInr T)
        ((hout₂ y).trans (Manifold.cylinderCollarTop_zero _)))
  have himgΨ : Ψ '' K.graph.image = Prod.fst ⁻¹' (S.disjointUnion T).points := by
    rw [show (Ψ : K.Carrier → _) = G ∘ φ from rfl, image_comp,
      show φ '' K.graph.image = _ from himg,
      image_union, image_image, image_image]
    simp only [hGl, hGr]
    ext ⟨x | x, t⟩
    · refine Iff.trans ?_ (S.mem_range_sumPoint T).symm
      constructor
      · rintro (⟨y, hy, e⟩ | ⟨y, -, e⟩)
        · exact Sum.inl_injective (congrArg Prod.fst e) ▸ himg₁.subset ⟨y, hy, rfl⟩
        · exact absurd (congrArg Prod.fst e) Sum.inr_ne_inl
      · intro hx
        obtain ⟨y, hy, e⟩ := himg₁.superset (show (x, t) ∈ Prod.fst ⁻¹' S.points from hx)
        exact Or.inl ⟨y, hy, congrArg (S.tubeInl T) e⟩
    · refine Iff.trans ?_ (S.mem_range_sumPoint T).symm
      constructor
      · rintro (⟨y, -, e⟩ | ⟨y, hy, e⟩)
        · exact absurd (congrArg Prod.fst e) Sum.inl_ne_inr
        · exact Sum.inr_injective (congrArg Prod.fst e) ▸ himg₂.subset ⟨y, hy, rfl⟩
      · intro hx
        obtain ⟨y, hy, e⟩ := himg₂.superset (show (x, t) ∈ Prod.fst ⁻¹' T.points from hx)
        exact Or.inr ⟨y, hy, congrArg (S.tubeInr T) e⟩
  have hKc : K.graph.numCoupons = 0 := by
    by_contra h
    rcases hcp.subset ⟨⟨0, Nat.pos_of_ne_zero h⟩, rfl⟩ with ⟨c, -⟩ | ⟨c, -⟩
    exacts [(Fin.cast hc₁ c).elim0, (Fin.cast hc₂ c).elim0]
  obtain ⟨hKl, -⟩ :=
    exists_verticalEdges Ψ hKc hΨin (fun y ↦ congrArg Prod.snd (hΨout y)) himgΨ
  refine ⟨((S.disjointUnion T).isIdentity_identityCylinder.relabel (L.sumRight T)).1, Ψ,
    ⟨?_, hKl, hKc, ?_, fun x ↦ (hΨin x).trans (Manifold.cylinderCollarBot_zero x).symm,
      fun y ↦ (hΨout y).trans (Manifold.cylinderCollarTop_zero _).symm, himgΨ, ?_⟩, ?_⟩
  · rw [hw, hw₁, hw₂, add_zero]
  · have hs : IsOrientationPreserving (S.disjointUnion T).identityBordism.orientation
        (S.identityBordism.sum T.identityBordism).orientation (S.tubeSplit T) :=
      isOrientationPreserving_sumProdMap (isOrientationPreserving_id _)
        (isOrientationPreserving_id _)
        (Diffeomorph.refl (collarModel 2) S.Tube ∞).isLocalDiffeomorph
        (Diffeomorph.refl (collarModel 2) T.Tube ∞).isLocalDiffeomorph
    exact (hs.symm_diffeomorph.comp (ho₁.sumMap ho₂ (ψ.mdifferentiable (by simp))
      (χ.mdifferentiable (by simp))) ((S.tubeSplit T).symm.mdifferentiable (by simp))
      ((ψ.sumCongr χ).mdifferentiable (by simp))).comp ho (G.mdifferentiable (by simp))
      (φ.mdifferentiable (by simp))
  · intro e t ht p hp
    have hd : ∀ v, (differential (collarModel 2) (collarModel 2) Ψ (K.graph.curve e t) v :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
        differential (collarModel 2) (collarModel 2) G (φ (K.graph.curve e t))
          (differential (collarModel 2) (collarModel 2) φ (K.graph.curve e t) v) := fun v ↦
      DFunLike.congr_fun (mfderiv_comp _ (G.mdifferentiable (by simp) _)
        (φ.mdifferentiable (by simp) _)) v
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective p
    replace hp : (G (φ (K.graph.curve e t))).1 =
        ((S.disjointUnion T).point (finSumFinEquiv x)).proj := hp
    rcases hst.subset ⟨e, t, ht, trivial, rfl⟩ with
      ⟨e', t', ht', -, hq⟩ | ⟨e', t', ht', -, hq⟩
    · have hcur : φ (K.graph.curve e t) = Sum.inl (M.graph.curve e' t') :=
        congrArg (fun q ↦ q.2.1.proj) hq
      have hvec : (differential (collarModel 2) (collarModel 2) φ (K.graph.curve e t)
          (K.graph.band e t).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
          differential (collarModel 2) (collarModel 2) (Sum.inl : M.Carrier → _ ⊕ I.Carrier)
            (M.graph.curve e' t') (M.graph.band e' t').2 :=
        congrArg (fun q ↦ (q.2.1.2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))) hq
      rw [hcur, hGl] at hp
      rcases x with a | a
      · rw [disjointUnion_point_inl] at hp
        obtain ⟨c, hc, he⟩ := hband₁ e' t' ht' a (Sum.inl_injective hp)
        refine ⟨c, hc, (hd _).trans ?_⟩
        rw [hcur]
        refine ((congrArg _ hvec).trans (hdl _ _)).trans (he.trans ?_)
        rw [disjointUnion_sign, disjointUnion_point_inl]
        rfl
      · rw [disjointUnion_point_inr] at hp
        exact absurd hp Sum.inl_ne_inr
    · have hcur : φ (K.graph.curve e t) = Sum.inr (I.graph.curve e' t') :=
        congrArg (fun q ↦ q.2.1.proj) hq
      have hvec : (differential (collarModel 2) (collarModel 2) φ (K.graph.curve e t)
          (K.graph.band e t).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
          differential (collarModel 2) (collarModel 2) (Sum.inr : I.Carrier → M.Carrier ⊕ _)
            (I.graph.curve e' t') (I.graph.band e' t').2 :=
        congrArg (fun q ↦ (q.2.1.2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))) hq
      rw [hcur, hGr] at hp
      rcases x with a | a
      · rw [disjointUnion_point_inl] at hp
        exact absurd hp Sum.inr_ne_inl
      · rw [disjointUnion_point_inr] at hp
        obtain ⟨c, hc, he⟩ := hband₂ e' t' ht' a (Sum.inr_injective hp)
        refine ⟨c, hc, (hd _).trans ?_⟩
        rw [hcur]
        refine ((congrArg _ hvec).trans (hdr _ _)).trans (he.trans ?_)
        rw [disjointUnion_sign, disjointUnion_point_inr]
        rfl
  · let π : C(K.Complement, (S.disjointUnion T).Punctured) :=
      ⟨fun p ↦ ⟨(Ψ p.1).1, fun h ↦ p.2 (Ψ.injective.mem_set_image.1 (himgΨ.superset h))⟩,
        ((continuous_fst.comp Ψ.continuous).comp continuous_subtype_val).subtype_mk _⟩
    have hπ : MapsTo π (Subtype.val ⁻¹' K.basePoints) (S.disjointUnion T).baseSet := by
      rintro p (⟨x, hx, e⟩ | ⟨x, hx, e⟩) <;>
        show (Ψ p.1).1 ∈ range (S.disjointUnion T).basePoint
      · rwa [← e, hΨin]
      · rw [← e, hΨout]
        obtain ⟨y, hy, e'⟩ := (L.sumRight T).range_basePoint.superset hx
        rwa [← e', Diffeomorph.symm_apply_apply]
    let q : C(K.Complement, M.Complement ⊕ I.Complement) := (M.complementSplit I).comp
      ⟨fun p ↦ ⟨φ p.1, fun hp ↦ p.2 (φ.injective.mem_set_image.1
          (himg.symm ▸ (M.graph.image_disjointSum I.graph ▸ hp)))⟩,
        (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
    have hq : MapsTo q (Subtype.val ⁻¹' K.basePoints)
        (Sum.elim (· ∈ Subtype.val ⁻¹' M.basePoints) (· ∈ Subtype.val ⁻¹' I.basePoints)) := by
      rintro p (⟨x, hx, e⟩ | ⟨x, hx, e⟩) <;> refine M.mapsTo_complementSplit I ?_
      · exact Or.inl ⟨x, hx, ((congrArg φ e.symm).trans (hin x)).symm⟩
      · exact Or.inr ⟨x, hx, ((congrArg φ e.symm).trans (hout x)).symm⟩
    refine ⟨π, hπ, fun _ ↦ rfl, RelativeCohomologyOne.eq_of_restrict_parts j hj k hk q hq
      (fun z ↦ ?_) ?_ ?_⟩
    · have e : Sum.map Subtype.val Subtype.val (q z) = φ z.1 := M.map_complementSplit I _
      rcases hz : q z with a | a <;> rw [hz] at e
      exacts [Subtype.ext (φ.injective ((hjv a).trans e)),
        Subtype.ext (φ.injective ((hkv a).trans e))]
    · rw [hjω, hω₁, ← S.map_puncturedInl_omega T, RelativeCohomologyOne.map_map,
        RelativeCohomologyOne.map_map]
      refine RelativeCohomologyOne.map_congr (ContinuousMap.ext fun p ↦ Subtype.ext ?_) _ _ _
      show Sum.inl (π₁ p).1 = (G (φ (j p).1)).1
      rw [show φ (j p).1 = Sum.inl p.1 from hjv p, hGl, hπv₁]
      rfl
    · rw [hkω, hω₂, ← S.map_puncturedInr_omega T, RelativeCohomologyOne.map_map,
        RelativeCohomologyOne.map_map]
      refine RelativeCohomologyOne.map_congr (ContinuousMap.ext fun p ↦ Subtype.ext ?_) _ _ _
      show Sum.inr (π₂ p).1 = (G (φ (k p).1)).1
      rw [show φ (k p).1 = Sum.inr p.1 from hkv p, hGr, hπv₂]
      rfl

/-- A disjoint union of a mapping cylinder and an identity is diffeomorphic to the relabelled
identity cylinder of the union. -/
theorem IsDisjointUnion.isDiffeomorphic_relabel {S' : DecoratedSurface r} {L : Relabelling S S'}
    {M : DecoratedCobordism S S'} {I : DecoratedCobordism T T}
    {K : DecoratedCobordism (S.disjointUnion T) (S'.disjointUnion T)} (hK : IsDisjointUnion M I K)
    (hM : M.IsMappingCylinder L.toDiffeomorph L.preserves) (hI : I.IsIdentity) :
    K.IsDiffeomorphic ((S.disjointUnion T).identityCylinder.relabel (L.sumRight T)) :=
  (hM.isDisjointUnion hI hK).isDiffeomorphic
    ((S.disjointUnion T).isIdentity_identityCylinder.relabel (L.sumRight T))

end Canon.DecoratedCobordism

end
