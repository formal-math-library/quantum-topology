import Canon.Other.Proofs.Lemmas.Manifold.Curve.Avoidance
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.HeightMap
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Tame
import Canon.Other.Proofs.Lemmas.Skein.Height.Reparametrisation
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.SpineResidue
import Canon.Other.Proofs.Lemmas.Skein.SurfaceAlgebra.SideIdeal

/-!
# The two sides of a Heegaard surface

The thickened middle surface of a flow with one source and one sink is the complement of the two
graphs. The skeins killed off the upper graph form a left ideal of the skein algebra of the
surface and those killed off the lower graph a right ideal, and either complement embeds in the
thickening by a map homotopic in the manifold to the inclusion.

## Main definitions

* `HeegaardFlow.MiddleSurface.thickening m`: the thickened middle surface.

## Main results

* `HeegaardFlow.MiddleSurface.map_mul_eq_zero_of_eq_compl_highGraph`;
* `HeegaardFlow.MiddleSurface.map_mul_eq_zero_of_eq_compl_lowGraph`;
* `HeegaardFlow.MiddleSurface.exists_displacement_lowGraph` and its twin for the upper graph.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.HeegaardFlow.MiddleSurface

open Skein

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} (m : H.MiddleSurface)

/-- The thickened middle surface, as the complement of the two graphs. -/
def thickening : m.surface.carrier × openUnitInterval → M.carrier :=
  m.collar ∘ Prod.map id lineHeight

/-- The thickening is smooth. -/
lemma contMDiff_thickening : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ m.thickening :=
  m.isLocalDiffeomorph.contMDiff.comp (contMDiff_id.prodMap lineHeight.contMDiff)

/-- The thickening is injective. -/
lemma injective_thickening : Injective m.thickening :=
  m.injective.comp (injective_id.prodMap lineHeight.injective)

/-- The thickening preserves orientations. -/
lemma isOrientationPreserving_thickening :
    IsOrientationPreserving (thickeningOrientation m.surface.orientation) M.orientation
      m.thickening :=
  IsOrientationPreserving.comp (o' := m.surface.orientation.prod ManifoldOrientation.real)
    (fun w => m.preservesOrientation w)
    ((isOrientationPreserving_id _).prodMap isOrientationPreserving_lineHeight mdifferentiable_id
      (lineHeight.contMDiff.mdifferentiable (by simp)))
    (m.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp))
    (mdifferentiable_id.prodMap (lineHeight.contMDiff.mdifferentiable (by simp)))

/-- The thickening is the complement of the two graphs. -/
lemma range_thickening : range m.thickening = (H.lowGraph ∪ H.highGraph)ᶜ := by
  rw [thickening, range_comp,
    (surjective_id.prodMap
      (show Surjective ⇑lineHeight from lineHeight.toEquiv.surjective)).range_eq,
    image_univ, m.range_eq]

/-- The thickening avoids the lower graph. -/
lemma thickening_notMem_lowGraph (z : m.surface.carrier × openUnitInterval) :
    m.thickening z ∉ H.lowGraph := fun h =>
  (m.range_thickening ▸ mem_range_self z : m.thickening z ∈ (H.lowGraph ∪ H.highGraph)ᶜ) (.inl h)

/-- The thickening avoids the upper graph. -/
lemma thickening_notMem_highGraph (z : m.surface.carrier × openUnitInterval) :
    m.thickening z ∉ H.highGraph := fun h =>
  (m.range_thickening ▸ mem_range_self z : m.thickening z ∈ (H.lowGraph ∪ H.highGraph)ᶜ) (.inr h)

variable {V : TopologicalSpace.Opens M.carrier}

/-- A change of height on an open piece by an increasing function that is the identity near its
graph. -/
private lemma isEmbedding_heightMap {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hpos : ∀ s, 0 < deriv σ s)
    (hl : ∀ x ∈ V, x ∈ H.lowGraph → ∃ T, ∀ s ≤ T, σ s = s)
    (hh : ∀ x ∈ V, x ∈ H.highGraph → ∃ T, ∀ s, T ≤ s → σ s = s) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (fun x : V => m.heightMap σ x) ∧
      Injective (fun x : V => m.heightMap σ x) ∧
      IsOrientationPreserving (M.orientation.restrict V) M.orientation
        fun x : V => m.heightMap σ x := by
  have hs : ∀ x : V, ContMDiffAt (𝓡 3) (𝓡 3) ∞ (m.heightMap σ) x := fun x =>
    (m.contMDiffAt_heightMap (σ := fun _ => σ) (hσ.comp contDiff_snd)
      (fun h => (hl x x.2 h).imp fun T hT _ => hT)
      (fun h => (hh x x.2 h).imp fun T hT _ => hT) 0).comp (x : M.carrier)
      (contMDiffAt_const.prodMk contMDiffAt_id)
  refine ⟨fun x => (hs x).comp x contMDiff_subtype_val.contMDiffAt,
    (m.injective_heightMap (strictMono_of_deriv_pos hpos).injective).comp Subtype.val_injective,
    fun x => ?_⟩
  exact PreservesOrientationAt.comp
    (m.preservesOrientationAt_heightMap hσ hpos (hl x x.2) (hh x x.2))
    (M.orientation.isOrientationPreserving_restrict V x)
    ((hs x).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))

omit m in
/-- A family of changes of height of a thickened surface from the identity to `2 sigmoid ∘ σ - d`
read on the line. -/
private lemma exists_reparam_family (S : ClosedOrientedManifold 2) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hpos : ∀ s, 0 < deriv σ s) {d : ℝ}
    (hd : ∀ y, 2 * Real.sigmoid (σ y) - d ∈ Ioo (0 : ℝ) 1) :
    ∃ ν : ℝ → S.carrier × openUnitInterval → S.carrier × openUnitInterval,
      ContMDiff (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ))) ((𝓡 2).prod 𝓘(ℝ)) ∞
        (fun q : ℝ × (S.carrier × openUnitInterval) => ν q.1 q.2) ∧
      (∀ u, Injective (ν u)) ∧
      (∀ u p, Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) (ν u) p)) ∧
      ν 0 = id ∧ ∀ z, (ν 1 z).1 = z.1 ∧
        ((ν 1 z).2 : ℝ) = 2 * Real.sigmoid (σ (lineHeight z.2)) - d := by
  let G : ℝ → ℝ → ℝ := fun u y => (1 - Real.smoothTransition u) * Real.sigmoid y +
    Real.smoothTransition u * (2 * Real.sigmoid (σ y) - d)
  have hG : ∀ u y, G u y ∈ Ioo (0 : ℝ) 1 := fun u y =>
    convex_Ioo 0 1 ⟨Real.sigmoid_pos y, Real.sigmoid_lt_one y⟩ (hd y)
      (sub_nonneg.2 (Real.smoothTransition.le_one u)) (Real.smoothTransition.nonneg u)
      (sub_add_cancel _ _)
  have hsig : ContDiff ℝ ∞ Real.sigmoid := contDiff_sigmoid.of_le le_top
  have hGs : ContDiff ℝ ∞ fun q : ℝ × ℝ => G q.1 q.2 := by fun_prop
  have hGd : ∀ u y, 0 < deriv (G u) y := fun u y => by
    have h₂ := (Real.hasDerivAt_sigmoid (σ y)).comp y (hσ.differentiable (by simp) y).hasDerivAt
    have h : HasDerivAt (G u) _ y :=
      ((Real.hasDerivAt_sigmoid y).const_mul (1 - Real.smoothTransition u)).fun_add
        (((h₂.const_mul 2).sub_const d).const_mul (Real.smoothTransition u))
    rw [h.deriv]
    have p₁ := mul_pos (Real.sigmoid_pos y) (sub_pos.2 (Real.sigmoid_lt_one y))
    have p₂ := mul_pos (mul_pos (Real.sigmoid_pos (σ y))
      (sub_pos.2 (Real.sigmoid_lt_one (σ y)))) (hpos y)
    rcases (Real.smoothTransition.le_one u).eq_or_lt with h | h
    · rw [h]; linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) p₁)
        (mul_nonneg (Real.smoothTransition.nonneg u) (by linarith))
  have hGs' : ∀ u, ContDiff ℝ ∞ (G u) := fun u => hGs.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨fun u => reparam (G u) (hG u), contMDiff_reparam hGs hG,
    fun u => injective_reparam _ (strictMono_of_deriv_pos (hGd u)).injective,
    fun u => (isOrientationPreserving_reparam S.orientation (hGs' u) (hG u)
      (hGd u)).injective_mfderiv,
    funext fun z => Prod.ext rfl (Subtype.ext ?_), fun z => ⟨rfl, ?_⟩⟩
  · show G 0 (lineHeight z.2) = (z.2 : ℝ)
    simp only [G, Real.smoothTransition.zero, sub_zero, one_mul, zero_mul, add_zero]
    rw [← coe_lineHeight_symm, lineHeight.symm_apply_apply]
  · show G 1 (lineHeight z.2) = _
    simp [G]

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- The skeins killed off the upper graph form a left ideal. -/
theorem map_mul_eq_zero_of_eq_compl_highGraph (hV : (V : Set M.carrier) = H.highGraphᶜ)
    (hjV : ∀ z, m.thickening z ∈ V) (a : SkeinAlgebra m.surface.orientation R A)
    {x : SkeinAlgebra m.surface.orientation R A}
    (hx : SkeinModule.map R A (contMDiff_codRestrictOpens m.contMDiff_thickening V hjV)
      (injective_codRestrictOpens m.injective_thickening hjV)
      (m.isOrientationPreserving_thickening.codRestrict m.contMDiff_thickening V hjV) x = 0) :
    SkeinModule.map R A (contMDiff_codRestrictOpens m.contMDiff_thickening V hjV)
      (injective_codRestrictOpens m.injective_thickening hjV)
      (m.isOrientationPreserving_thickening.codRestrict m.contMDiff_thickening V hjV) (a * x) =
        0 := by
  obtain ⟨σ, hσ, hpos, hid, hneg⟩ := exists_increasing_lt 0
  have hVh : ∀ {y}, y ∈ V ↔ y ∉ H.highGraph := fun {y} => Set.ext_iff.1 hV y
  have hmem : ∀ y : V, m.heightMap σ y ∈ V := fun y =>
    hVh.2 (mt (m.heightMap_mem_highGraph_iff σ y).1 (hVh.1 y.2))
  obtain ⟨he, hei, heo⟩ := m.isEmbedding_heightMap (V := V) hσ hpos
    (fun _ _ _ => ⟨-2, fun s hs => hid s (by linarith)⟩) fun y hy h => absurd h (hVh.1 hy)
  obtain ⟨ν, hν, hνi, hνd, hν0, hν1⟩ := exists_reparam_family m.surface hσ hpos (d := 0) fun y => by
    have h₁ := Real.sigmoid_pos (σ y)
    have h₂ := Real.sigmoid_lt (hneg y)
    rw [Real.sigmoid_zero] at h₂
    constructor <;> linarith
  refine SkeinAlgebra.map_mul_eq_zero_of_squeeze_lower
    (e := fun y : V => ⟨m.heightMap σ y, hmem y⟩) (ν := ν)
    _ _ _ (contMDiff_codRestrictOpens he V hmem) (injective_codRestrictOpens hei hmem)
    (heo.codRestrict he V hmem) ?_ hν hνi hνd hν0 ?_ a hx
  · refine disjoint_left.2 ?_
    rintro _ ⟨⟨p, t⟩, rfl⟩ ⟨y, hy⟩
    have hy' : m.heightMap σ (y : M.carrier) = m.thickening (raise (p, t)) :=
      congrArg Subtype.val hy
    by_cases hyl : (y : M.carrier) ∈ H.lowGraph
    · exact m.thickening_notMem_lowGraph _
        ((congrArg (· ∈ H.lowGraph) hy').mp ((m.heightMap_mem_lowGraph_iff σ y).2 hyl))
    obtain ⟨q, s, hqs⟩ := m.exists_collar_eq hyl (hVh.1 y.2)
    rw [← hqs, heightMap_collar] at hy'
    have h0 : 0 < lineHeight (raise (p, t)).2 := (lineHeight_pos_iff _).2 (by
      have := t.2.1
      show 1 / 2 < (1 + (t : ℝ)) / 2
      linarith)
    have hs' : σ s = lineHeight (raise (p, t)).2 := congrArg Prod.snd (m.injective hy')
    linarith [hneg s]
  · funext z
    refine Subtype.ext ?_
    show m.heightMap σ (m.collar (z.1, lineHeight z.2)) =
      m.collar ((ν 1 z).1, lineHeight (lower (ν 1 z)).2)
    rw [heightMap_collar, (hν1 z).1, show (lower (ν 1 z)).2 =
      lineHeight.symm (σ (lineHeight z.2)) from Subtype.ext (by
        show ((ν 1 z).2 : ℝ) / 2 = Real.sigmoid (σ (lineHeight z.2))
        rw [(hν1 z).2]; ring), lineHeight.apply_symm_apply]

/-- The skeins killed off the lower graph form a right ideal. -/
theorem map_mul_eq_zero_of_eq_compl_lowGraph (hV : (V : Set M.carrier) = H.lowGraphᶜ)
    (hjV : ∀ z, m.thickening z ∈ V) {x : SkeinAlgebra m.surface.orientation R A}
    (hx : SkeinModule.map R A (contMDiff_codRestrictOpens m.contMDiff_thickening V hjV)
      (injective_codRestrictOpens m.injective_thickening hjV)
      (m.isOrientationPreserving_thickening.codRestrict m.contMDiff_thickening V hjV) x = 0)
    (a : SkeinAlgebra m.surface.orientation R A) :
    SkeinModule.map R A (contMDiff_codRestrictOpens m.contMDiff_thickening V hjV)
      (injective_codRestrictOpens m.injective_thickening hjV)
      (m.isOrientationPreserving_thickening.codRestrict m.contMDiff_thickening V hjV) (x * a) =
        0 := by
  obtain ⟨τ, hτ, hτpos, hτid, hτneg⟩ := exists_increasing_lt 0
  set σ : ℝ → ℝ := fun s => -τ (-s) with hσdef
  have hσ : ContDiff ℝ ∞ σ := (hτ.comp contDiff_neg).neg
  have hpos : ∀ s, 0 < deriv σ s := fun s => by
    rw [hσdef, deriv.fun_neg, deriv_comp_neg, neg_neg]; exact hτpos _
  have hgt : ∀ s, 0 < σ s := fun s => neg_pos.2 (hτneg _)
  have hVl : ∀ {y}, y ∈ V ↔ y ∉ H.lowGraph := fun {y} => Set.ext_iff.1 hV y
  have hmem : ∀ y : V, m.heightMap σ y ∈ V := fun y =>
    hVl.2 (mt (m.heightMap_mem_lowGraph_iff σ y).1 (hVl.1 y.2))
  obtain ⟨he, hei, heo⟩ := m.isEmbedding_heightMap (V := V) hσ hpos
    (fun y hy h => absurd h (hVl.1 hy))
    fun _ _ _ => ⟨2, fun s hs => by simp [σ, hτid (-s) (by linarith)]⟩
  obtain ⟨ν, hν, hνi, hνd, hν0, hν1⟩ := exists_reparam_family m.surface hσ hpos (d := 1) fun y => by
    have h₁ := Real.sigmoid_lt (hgt y)
    have h₂ := Real.sigmoid_lt_one (σ y)
    rw [Real.sigmoid_zero] at h₁
    constructor <;> linarith
  refine SkeinAlgebra.map_mul_eq_zero_of_squeeze_raise
    (e := fun y : V => ⟨m.heightMap σ y, hmem y⟩) (ν := ν)
    _ _ _ (contMDiff_codRestrictOpens he V hmem) (injective_codRestrictOpens hei hmem)
    (heo.codRestrict he V hmem) ?_ hν hνi hνd hν0 ?_ hx a
  · refine disjoint_right.2 ?_
    rintro _ ⟨⟨p, t⟩, rfl⟩ ⟨y, hy⟩
    have hy' : m.heightMap σ (y : M.carrier) = m.thickening (lower (p, t)) :=
      congrArg Subtype.val hy
    by_cases hyh : (y : M.carrier) ∈ H.highGraph
    · exact m.thickening_notMem_highGraph _
        ((congrArg (· ∈ H.highGraph) hy').mp ((m.heightMap_mem_highGraph_iff σ y).2 hyh))
    obtain ⟨q, s, hqs⟩ := m.exists_collar_eq (hVl.1 y.2) hyh
    rw [← hqs, heightMap_collar] at hy'
    have h0 : lineHeight (lower (p, t)).2 < 0 := (lineHeight_neg_iff _).2 (by
      have := t.2.2
      show (t : ℝ) / 2 < 1 / 2
      linarith)
    have hs' : σ s = lineHeight (lower (p, t)).2 := congrArg Prod.snd (m.injective hy')
    linarith [hgt s]
  · funext z
    refine Subtype.ext ?_
    show m.heightMap σ (m.collar (z.1, lineHeight z.2)) =
      m.collar ((ν 1 z).1, lineHeight (raise (ν 1 z)).2)
    rw [heightMap_collar, (hν1 z).1, show (raise (ν 1 z)).2 =
      lineHeight.symm (σ (lineHeight z.2)) from Subtype.ext (by
        show (1 + ((ν 1 z).2 : ℝ)) / 2 = Real.sigmoid (σ (lineHeight z.2))
        rw [(hν1 z).2]; ring), lineHeight.apply_symm_apply]

/-- If changes of height carry an open piece near a compact part of the graphs, the piece embeds
in the thickening by a map homotopic to the inclusion. -/
private theorem exists_displacement {G : Set M.carrier} (hG : IsCompact G)
    (hGK : G ⊆ H.lowGraph ∪ H.highGraph)
    (hVG : ∀ x ∈ V, x ∈ H.lowGraph ∪ H.highGraph → x ∈ G)
    (hsq : ∀ U : Set M.carrier, IsOpen U → G ⊆ U → ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧
      (∀ s, 0 < deriv σ s) ∧ (∀ x ∈ V, x ∈ H.lowGraph → ∃ T, ∀ s ≤ T, σ s = s) ∧
      (∀ x ∈ V, x ∈ H.highGraph → ∃ T, ∀ s, T ≤ s → σ s = s) ∧
      ∀ p s, m.collar (p, σ s) ∈ U) :
    ∃ (e : V → m.surface.carrier × openUnitInterval),
      ContMDiff (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) ∞ e ∧ Injective e ∧
      IsOrientationPreserving (M.orientation.restrict V)
        (thickeningOrientation m.surface.orientation) e ∧
      ∃ Φ : C(ℝ × V, M.carrier), ∀ x, Φ (0, x) = x ∧ Φ (1, x) = m.thickening (e x) := by
  obtain ⟨F, hF, hcov⟩ := H.exists_orbits_lowGraph_union_highGraph
  have := hF.countable.to_subtype
  have horb : ∀ y : F, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ fun t => H.flow t (y : M.carrier) := fun _ =>
    H.isFlow.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  obtain ⟨d, hd, hdG⟩ := exists_isIsotopicToIdIn_disjoint_of_subset_curves horb
    ((LinearZeroFlow.isCompact_lowGraph H.hasBranchesToExtrema).union
      (LinearZeroFlow.isCompact_highGraph H.hasBranchesToExtrema)).isClosed
    (hcov.trans (iUnion_mono fun y => (image_univ (f := fun t => H.flow t (y : M.carrier))).subset))
    (fun _ => convex_univ) (fun y => (horb y).contMDiffOn) hG (hGK.trans hcov) isCompact_empty
    (empty_disjoint _) isOpen_univ (subset_univ _)
  have hopen : IsOpen (d ⁻¹' range m.thickening) := by
    rw [m.range_thickening]
    exact ((LinearZeroFlow.isCompact_lowGraph H.hasBranchesToExtrema).union
      (LinearZeroFlow.isCompact_highGraph H.hasBranchesToExtrema)).isClosed.isOpen_compl.preimage
      hd.contMDiff.continuous
  obtain ⟨σ, hσ, hpos, hl, hh, hrange⟩ := hsq _ hopen fun x hx => by
    show d x ∈ range m.thickening
    rw [m.range_thickening]
    exact disjoint_left.1 hdG (mem_image_of_mem d (by simpa using hx))
  obtain ⟨hf, hfi, hfo⟩ := m.isEmbedding_heightMap hσ hpos hl hh
  have hmem : ∀ x : V, d (m.heightMap σ x) ∈ range m.thickening := fun x => by
    by_cases hx : (x : M.carrier) ∈ H.lowGraph ∪ H.highGraph
    · rw [m.heightMap_of_mem σ hx, m.range_thickening]
      exact disjoint_left.1 hdG (mem_image_of_mem d (by simpa using hVG x x.2 hx))
    · obtain ⟨p, s, hps⟩ := m.exists_collar_eq (fun h => hx (.inl h)) fun h => hx (.inr h)
      rw [← hps, heightMap_collar]
      exact hrange p (s)
  set f : V → M.carrier := fun x => d (m.heightMap σ x)
  have hdo := hd.isOrientationPreserving M.orientation
  have hfs : ContMDiff (𝓡 3) (𝓡 3) ∞ f := hd.contMDiff.comp hf
  have hfo' : IsOrientationPreserving (M.orientation.restrict V) M.orientation f :=
    hdo.comp hfo (hd.contMDiff.mdifferentiable (by simp)) (hf.mdifferentiable (by simp))
  obtain ⟨z₀⟩ : Nonempty m.surface.carrier := m.connectedSpace.toNonempty
  have : Nonempty (m.surface.carrier × openUnitInterval) := ⟨(z₀, middleHeight)⟩
  obtain ⟨hopen', hinv⟩ := isOpen_range_and_contMDiffOn_invFun m.contMDiff_thickening
    m.injective_thickening fun z => (m.isOrientationPreserving_thickening z).bijective
  set e : V → m.surface.carrier × openUnitInterval := fun x => invFun m.thickening (f x)
  have he : ContMDiff (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) ∞ e := hinv.comp_contMDiff hfs hmem
  have hje : ∀ x, m.thickening (e x) = f x := fun x => invFun_eq (hmem x)
  refine ⟨e, he, fun x y h => hfi (hd.injective ((hje x).symm.trans
    ((congrArg m.thickening h).trans (hje y)))), fun x => ?_, ?_⟩
  · refine PreservesOrientationAt.of_comp_left (g := m.thickening) (f := e)
      (m.isOrientationPreserving_thickening (e x)) ?_
      ((m.contMDiff_thickening _).mdifferentiableAt (by simp)) ((he x).mdifferentiableAt (by simp))
    rw [show m.thickening ∘ e = f from funext hje]
    exact hfo' x
  obtain ⟨Φ, hΦ, -, hΦ0, hΦ1, -⟩ := hd
  let ρ : ℝ → ℝ → ℝ := fun u s =>
    (1 - Real.smoothTransition u) * s + Real.smoothTransition u * σ s
  have hρ : ContDiff ℝ ∞ fun q : ℝ × ℝ => ρ q.1 q.2 := by fun_prop
  have hρid : ∀ {s}, σ s = s → ∀ u, ρ u s = s := fun h u => by simp only [ρ, h]; ring
  have hcont : Continuous fun q : ℝ × V => m.heightMap (ρ q.1) (q.2 : M.carrier) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨u, x⟩
    have h := (m.contMDiffAt_heightMap hρ
      (fun h => (hl x x.2 h).imp fun T hT u s hs => hρid (hT s hs) u)
      (fun h => (hh x x.2 h).imp fun T hT u s hs => hρid (hT s hs) u) u).continuousAt
    exact ContinuousAt.comp_of_eq (f := Prod.map id (Subtype.val : V → M.carrier)) h
      (continuous_id.prodMap continuous_subtype_val).continuousAt rfl
  refine ⟨⟨fun q => Φ q.1 (m.heightMap (ρ q.1) q.2),
    hΦ.continuous.comp (f := fun q : ℝ × V => (q.1, m.heightMap (ρ q.1) (q.2 : M.carrier)))
      (continuous_fst.prodMk hcont)⟩, fun x => ⟨?_, ?_⟩⟩
  · show Φ 0 (m.heightMap (ρ 0) x) = x
    rw [hΦ0, show ρ 0 = id from funext fun s => by simp [ρ]]
    by_cases hx : (x : M.carrier) ∈ H.lowGraph ∪ H.highGraph
    · exact m.heightMap_of_mem id hx
    · obtain ⟨p, s, hps⟩ := m.exists_collar_eq (fun h => hx (.inl h)) fun h => hx (.inr h)
      rw [← hps, heightMap_collar]; rfl
  · show Φ 1 (m.heightMap (ρ 1) x) = _
    rw [hje, show ρ 1 = σ from funext fun s => by simp [ρ]]
    exact congrFun hΦ1 _

/-- The complement of the upper graph embeds in the thickening by a map homotopic to the
inclusion. -/
theorem exists_displacement_lowGraph (hV : (V : Set M.carrier) = H.highGraphᶜ) :
    ∃ (e : V → m.surface.carrier × openUnitInterval),
      ContMDiff (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) ∞ e ∧ Injective e ∧
      IsOrientationPreserving (M.orientation.restrict V)
        (thickeningOrientation m.surface.orientation) e ∧
      ∃ Φ : C(ℝ × V, M.carrier), ∀ x, Φ (0, x) = x ∧ Φ (1, x) = m.thickening (e x) := by
  refine m.exists_displacement (LinearZeroFlow.isCompact_lowGraph H.hasBranchesToExtrema)
    subset_union_left (fun x hx h => h.resolve_right ((Set.ext_iff.1 hV x).1 hx))
    fun U hU hGU => ?_
  obtain ⟨T, hT⟩ := eventually_atBot.1 (m.isTame.eventually_mem U hU hGU)
  obtain ⟨σ, hσ, hpos, hid, hlt⟩ := exists_increasing_lt T
  exact ⟨σ, hσ, hpos, fun _ _ _ => ⟨T - 2, hid⟩,
    fun x hx h => absurd h ((Set.ext_iff.1 hV x).1 hx), fun p s => hT _ (hlt s).le p⟩

/-- The complement of the lower graph embeds in the thickening by a map homotopic to the
inclusion. -/
theorem exists_displacement_highGraph (hV : (V : Set M.carrier) = H.lowGraphᶜ) :
    ∃ (e : V → m.surface.carrier × openUnitInterval),
      ContMDiff (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) ∞ e ∧ Injective e ∧
      IsOrientationPreserving (M.orientation.restrict V)
        (thickeningOrientation m.surface.orientation) e ∧
      ∃ Φ : C(ℝ × V, M.carrier), ∀ x, Φ (0, x) = x ∧ Φ (1, x) = m.thickening (e x) := by
  refine m.exists_displacement (LinearZeroFlow.isCompact_highGraph H.hasBranchesToExtrema)
    subset_union_right (fun x hx h => h.resolve_left ((Set.ext_iff.1 hV x).1 hx))
    fun U hU hGU => ?_
  obtain ⟨T, hT⟩ := LinearZeroFlow.exists_time_mapsTo_highGraph H.hasBranchesToExtrema hU hGU
    (C := m.collar '' (univ ×ˢ {0}))
    ((isCompact_univ.prod isCompact_singleton).image m.isLocalDiffeomorph.contMDiff.continuous)
    (disjoint_left.2 fun y ⟨z, _, e⟩ hy =>
      m.mem_lowGraph_union_highGraph_iff.1 (.inl hy) ⟨z, e⟩)
  obtain ⟨τ, hτ, hτpos, hτid, hτlt⟩ := exists_increasing_lt (-T)
  refine ⟨fun s => -τ (-s), (hτ.comp contDiff_neg).neg, fun s => ?_,
    fun x hx h => absurd h ((Set.ext_iff.1 hV x).1 hx),
    fun _ _ _ => ⟨T + 2, fun s hs => by simp [hτid (-s) (by linarith)]⟩, fun p s => ?_⟩
  · rw [deriv.fun_neg, deriv_comp_neg, neg_neg]; exact hτpos _
  · have := hT (-τ (-s)) (by linarith [hτlt (-s)])
      (mem_image_of_mem m.collar (mk_mem_prod (mem_univ p) (mem_singleton (0 : ℝ))))
    rwa [m.flow_collar, add_zero] at this

end Canon.HeegaardFlow.MiddleSurface
