import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Finger.Surface

/-!
# Finger caps exist

The tube with vertical arcs and arches, with its class, is a decorated cobordism to the surface
from the surface under the arches, and a finger cap.

## Main results

* `Canon.DecoratedSurface.IsFingerPlanes.isFingerCap_fingerCap`.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff Real

namespace Canon.DecoratedSurface

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {S : DecoratedSurface r} {n : ℕ}
  {κ : Fin n → E2 → S.surface.carrier}

/-- An end of an arch is not horizontal. -/
lemma mfderivWithin_archTime_ne_zero (b : Fin 2) :
    (mfderivWithin 𝓘(ℝ) (𝓡∂ 1) archTime (Icc 0 1) ((b : ℕ) : ℝ) (1 : ℝ) : E1) ≠ 0 := by
  intro h0
  have ht : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ b.isLt⟩
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) ((b : ℕ) : ℝ) :=
    (uniqueDiffOn_Icc one_pos _ ht).uniqueMDiffWithinAt
  have hc := mfderiv_comp_mfderivWithin ((b : ℕ) : ℝ)
    (contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) one_ne_zero)
    ((contMDiffOn_archTime _ ht).mdifferentiableWithinAt (by simp)) hu
  rw [mfderivWithin_congr (f₁ := Subtype.val ∘ archTime) (f := fun t : ℝ ↦ 2 * t * (1 - t))
    (fun t ht' ↦ coe_archTime ht') (coe_archTime ht)] at hc
  have hd : mfderivWithin 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ ↦ 2 * t * (1 - t)) (Icc 0 1) ((b : ℕ) : ℝ)
      (1 : ℝ) = (2 - 4 * ((b : ℕ) : ℝ) : ℝ) := by
    rw [mfderivWithin_eq_fderivWithin]
    show fderivWithin ℝ (fun t : ℝ ↦ 2 * t * (1 - t)) (Icc 0 1) ((b : ℕ) : ℝ) (1 : ℝ) = _
    rw [fderivWithin_eq_fderiv (uniqueDiffOn_Icc one_pos _ ht) (by fun_prop)]
    have h : HasDerivAt (fun t : ℝ ↦ 2 * t * (1 - t)) (2 - 4 * ((b : ℕ) : ℝ)) ((b : ℕ) : ℝ) :=
      (((hasDerivAt_id' _).const_mul 2).mul ((hasDerivAt_id' _).const_sub 1)).congr_deriv (by ring)
    rw [h.hasFDerivAt.fderiv]
    simp
  have h1 := (DFunLike.congr_fun hc (1 : ℝ)).symm.trans hd
  have h2 : (0 : ℝ) = 2 - 4 * ((b : ℕ) : ℝ) := (map_zero (mfderiv (𝓡∂ 1) 𝓘(ℝ)
    (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (archTime ((b : ℕ) : ℝ)))).symm.trans
      ((congrArg _ h0).symm.trans h1)
  fin_cases b <;> norm_num at h2

namespace IsFingerPlanes

variable (hκ : S.IsFingerPlanes κ) {V : UnrolledWeightModule r} {a : ℂ}
  (hV : UnrolledWeightModule.weightDegree (QuotientAddGroup.mk a) V)

/-- The ends of the arcs and arches as the marked points of the two surfaces. -/
def fingerEnds (_hκ : S.IsFingerPlanes κ) :
    Fin ((S.numPoints + n) * 2) ≃ Fin (S.numPoints + n * 2) ⊕ Fin S.numPoints :=
  finProdFinEquiv.symm.trans ((finSumFinEquiv.symm.prodCongr (Equiv.refl _)).trans
    ((Equiv.sumProdDistrib _ _ _).trans ((S.strandEnd.sumCongr finProdFinEquiv).trans
      ((Equiv.sumAssoc _ _ _).trans (((Equiv.refl _).sumCongr (Equiv.sumComm _ _)).trans
        ((Equiv.sumAssoc _ _ _).symm.trans (finSumFinEquiv.sumCongr (Equiv.refl _))))))))

lemma fingerEnds_line (i : Fin S.numPoints) (b : Fin 2) :
    hκ.fingerEnds (finProdFinEquiv (finSumFinEquiv (Sum.inl i), b)) =
      Sum.map (fun j ↦ finSumFinEquiv (Sum.inl j)) id (S.strandEnd (i, b)) := by
  simp only [fingerEnds, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply,
    Prod.map, Equiv.refl_apply, Equiv.sumProdDistrib_apply_left, Equiv.sumCongr_apply, Sum.map_inl]
  rcases S.strandEnd (i, b) with j | j <;> simp

lemma fingerEnds_arch (i : Fin n) (b : Fin 2) :
    hκ.fingerEnds (finProdFinEquiv (finSumFinEquiv (Sum.inr i), b)) =
      Sum.inl (finSumFinEquiv (Sum.inr (finProdFinEquiv (i, b)))) := by
  simp [fingerEnds, Equiv.sumProdDistrib]

lemma edge_line (i : Fin S.numPoints) :
    (hκ.fingerGraph V).edge (finSumFinEquiv (Sum.inl i)) = S.strandBand i := by
  show fingerBand κ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

lemma edge_arch (i : Fin n) :
    (hκ.fingerGraph V).edge (finSumFinEquiv (Sum.inr i)) = archBand κ i := by
  show fingerBand κ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The ends of the vertical arcs are marked ends. -/
lemma isMarkedEnd_line {face : S.surface.carrier → S.Tube} {c : Icc (0 : ℝ) 1}
    (hf : ∀ x, face x = (x, c)) (i : Fin S.numPoints) (b : Fin 2)
    (hb : segmentHeight (S.sign i) ((b : ℕ) : ℝ) = c) :
    IsMarkedEnd (hκ.fingerGraph V) face (S.point i) (S.sign i) (S.colour i)
      (finSumFinEquiv (Sum.inl i)) b := by
  obtain ⟨-, h2, h3, h4⟩ := S.isMarkedEnd_strand hf i b hb
  have he := hκ.edge_line (V := V) i
  refine ⟨by show Sum.elim _ _ (finSumFinEquiv.symm _) = _; rw [Equiv.symm_apply_apply]; rfl,
    by rw [he]; exact h2, fun h ↦ h3 ?_, by rw [he]; exact h4⟩
  have hcur : (hκ.fingerGraph V).curve (Sum.inr (finSumFinEquiv (Sum.inl i))) =
      fun u ↦ (S.strandBand i u).proj := funext fun u ↦ congrArg Bundle.TotalSpace.proj
        (congrFun he u)
  have key : (hκ.fingerGraph V).velocity (Sum.inr (finSumFinEquiv (Sum.inl i))) ((b : ℕ) : ℝ) =
      S.verticalGraph.velocity (Sum.inr i) ((b : ℕ) : ℝ) :=
    congrArg (fun f : ℝ → S.Tube ↦ (mfderivWithin 𝓘(ℝ) (collarModel 2) f (Icc 0 1)
      ((b : ℕ) : ℝ) (1 : ℝ) : E2 × E1)) hcur
  exact key ▸ h

/-- The ends of the arches are marked ends. -/
lemma isMarkedEnd_arch {face : S.surface.carrier → S.Tube} (hf : ∀ x, face x = (x, 0)) (i : Fin n)
    (b : Fin 2) : IsMarkedEnd (hκ.fingerGraph V) face (hκ.endPoint (i, b)) (decide (b = 1)) V
      (finSumFinEquiv (Sum.inr i)) b := by
  have ht : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ b.isLt⟩
  have hd : ∀ v, differential (𝓡 2) (collarModel 2) face (hκ.endPoint (i, b)).proj v =
      ((v : E2), (0 : E1)) := fun v ↦ by
    rw [show face = fun x ↦ (x, 0) from funext hf]
    show mfderiv (𝓡 2) (collarModel 2) (fun x ↦ (x, (0 : Icc (0 : ℝ) 1)))
      (hκ.endPoint (i, b)).proj v = _
    rw [mfderiv_prod_left]
    rfl
  refine ⟨by show Sum.elim _ _ (finSumFinEquiv.symm _) = _; rw [Equiv.symm_apply_apply]; rfl,
    ?_, ?_, ?_⟩
  · rw [hκ.edge_arch i, hf, archBand_proj]
    refine Prod.ext rfl (Subtype.ext ?_)
    rw [coe_archTime ht]
    fin_cases b <;> simp
  · rintro ⟨v, hv⟩
    rw [hd] at hv
    have hcur : (hκ.fingerGraph V).curve (Sum.inr (finSumFinEquiv (Sum.inr i))) =
        fun u ↦ (archBand κ i u).proj := funext fun u ↦ congrArg Bundle.TotalSpace.proj
          (congrFun (hκ.edge_arch i) u)
    have key : ((hκ.fingerGraph V).velocity (Sum.inr (finSumFinEquiv (Sum.inr i)))
        ((b : ℕ) : ℝ) : E2 × E1) =
        (mfderivWithin 𝓘(ℝ) (collarModel 2) (fun u ↦ (archBand κ i u).proj) (Icc 0 1)
          ((b : ℕ) : ℝ) (1 : ℝ) : E2 × E1) :=
      congrArg (fun f : ℝ → S.Tube ↦ (mfderivWithin 𝓘(ℝ) (collarModel 2) f (Icc 0 1)
        ((b : ℕ) : ℝ) (1 : ℝ) : E2 × E1)) hcur
    exact mfderivWithin_archTime_ne_zero b
      (congrArg Prod.snd (hv.trans (key.trans (hκ.mfderivWithin_archBand i ht)))).symm
  · refine ⟨1, one_pos, ?_⟩
    rw [one_smul, hκ.edge_arch i, archBand_vector]
    set v := (differential (𝓡 2) (𝓡 2) (κ i) (archPlace ((b : ℕ) : ℝ))
      (EuclideanSpace.single 0 1) : E2) with hv
    have he : ((if decide (b = 1) then (1 : ℝ) else -1) •
        ((hκ.endPoint (i, b)).2 : E2) : E2) = v := by
      show ((if decide (b = 1) then (1 : ℝ) else -1) •
        (differential (𝓡 2) (𝓡 2) (κ i) (archPlace ((b : ℕ) : ℝ))
          ((if decide (b = 1) then (1 : ℝ) else -1) • (EuclideanSpace.single 0 1 : E2)) : E2)) = v
      rw [map_smul, smul_smul, hv]
      fin_cases b <;> norm_num
    exact ((hd ((if decide (b = 1) then (1 : ℝ) else -1) •
      ((hκ.endPoint (i, b)).2 : E2))).trans (congrArg (fun y : E2 ↦ (y, (0 : E1))) he)).symm

include hV in
/-- The meridians of the vertical arcs and of the arches get the degrees of their colours. -/
theorem weightDegree_fingerClass (e : (hκ.fingerGraph V).Strand)
    (γ : C(Circle, ↥(hκ.fingerGraph V).imageᶜ))
    (hγ : IsMeridianLoop S.surface.cylinderOrientation (hκ.fingerGraph V).image
      ((hκ.fingerGraph V).curve e) ((hκ.fingerGraph V).domain e) γ) :
    UnrolledWeightModule.weightDegree
      (RelativeCohomologyOne.toHomologyHom (hκ.fingerClass V a) (loopHomologyClass γ))
      ((hκ.fingerGraph V).strandColour e) := by
  rcases e with e | e
  · exact Fin.elim0 e
  obtain ⟨e, rfl⟩ := finSumFinEquiv.surjective e
  rw [fingerClass_loop]
  obtain ⟨φ, hloc, hinj, hor, hK, ⟨s, hs, hsc, hsa⟩, hw⟩ := hγ
  have hφc : Continuous φ :=
    continuous_iff_continuousAt.2 fun x ↦ (hloc x).contMDiffAt.continuousAt
  let disc : C(unitInterval × Circle, E3) :=
    ⟨fun p ↦ (1 - (p.1 : ℝ)) • !₂[(p.2 : ℂ).re, (p.2 : ℂ).im, 0],
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ by
          fin_cases j <;> simp <;> fun_prop)))⟩
  have haxis : ∀ x, φ x ∈ (hκ.fingerGraph V).image →
      φ x = (hκ.fingerGraph V).curve (Sum.inr (finSumFinEquiv e)) (s (x 2)) := fun x hx ↦ by
    obtain ⟨h0, h1⟩ := (hK x).1 hx
    rw [← (hsa (x 2)).2]
    exact congrArg φ (by ext k; fin_cases k <;> simp [h0, h1])
  have hcol : (hκ.fingerGraph V).strandColour (Sum.inr (finSumFinEquiv e)) =
      Sum.elim S.colour (fun _ ↦ V) e := by
    show Sum.elim _ _ (finSumFinEquiv.symm (finSumFinEquiv e)) = _
    rw [Equiv.symm_apply_apply]
  rw [hcol]
  rcases e with i | i
  · have hcur : ∀ t, (hκ.fingerGraph V).curve (Sum.inr (finSumFinEquiv (Sum.inl i))) t =
        (S.strandBand i t).proj := fun t ↦
      congrArg Bundle.TotalSpace.proj (congrFun (hκ.edge_line i) t)
    -- the loop does not wind round the arches
    have hz : ∀ p, Arch.winding κ (φ (disc p)) ≠ 0 := fun p h ↦ by
      obtain ⟨j, ⟨y, t⟩, hy, he⟩ := mem_iUnion.1
        ((Arch.winding_eq_zero_iff hκ.isOpenEmbedding hκ.pairwise_disjoint).1 h)
      have hmem : φ (disc p) ∈ (hκ.fingerGraph V).image := by
        rw [hκ.image_fingerGraph]
        exact Or.inr (mem_iUnion.2 ⟨j, (y, t), hy, he⟩)
      have h1 := (haxis _ hmem).trans (hcur _)
      exact (hκ.disjoint_points j).notMem_of_mem_left ⟨y, congrArg Prod.fst (he.trans h1)⟩
        ⟨i, rfl⟩
    have hinc : CircleWinding.increment ((hκ.fingerUnit V).comp γ) = 0 :=
      (CircleWinding.increment_eq_of_homotopic ⟨{
        toFun := fun p ↦ ⟨Arch.winding κ (φ (disc p)), hz p⟩
        continuous_toFun := ((Arch.continuous_winding hκ.isOpenEmbedding
          hκ.pairwise_disjoint).comp (hφc.comp disc.continuous)).subtype_mk _
        map_zero_left := fun w ↦ Subtype.ext (show Arch.winding κ (φ (disc (0, w))) =
          Arch.winding κ (γ w).1 by simp [disc, hw])
        map_one_left := fun w ↦ Subtype.ext (show Arch.winding κ (φ (disc (1, w))) =
          ((ContinuousMap.const Circle (⟨Arch.winding κ (φ 0), by
            simpa [disc] using hz (1, 1)⟩ : {z : ℂ // z ≠ 0})) w : ℂ) by simp [disc]) }⟩).trans
        (CircleWinding.increment_const _)
    rw [hinc, map_zero, add_zero]
    have hline : ∀ x : S.Tube, x.1 ∈ S.points → x ∈ (hκ.fingerGraph V).image := fun x hx ↦ by
      rw [hκ.image_fingerGraph]
      exact Or.inl ⟨hx, trivial⟩
    let incl : C(↥(hκ.fingerGraph V).imageᶜ, ↥S.verticalGraph.imageᶜ) :=
      ⟨fun p ↦ ⟨p.1, fun h ↦ p.2 (hline _ (S.mem_image_verticalGraph.1 h))⟩,
        continuous_subtype_val.subtype_mk _⟩
    have hmer : IsMeridianLoop S.surface.cylinderOrientation S.verticalGraph.image
        (fun t ↦ (S.strandBand i t).proj) (Icc 0 1) (incl.comp γ) := by
      refine ⟨φ, hloc, hinj, hor,
        fun x ↦ ⟨fun h ↦ (hK x).1 (hline _ (S.mem_image_verticalGraph.1 h)), fun h ↦ ?_⟩,
        ⟨s, hs, hsc, fun z ↦ ⟨(hsa z).1, (hsa z).2.trans (hcur _)⟩⟩, fun w ↦ hw w⟩
      rw [haxis x ((hK x).2 h), hcur, S.mem_image_verticalGraph]
      exact ⟨i, rfl⟩
    obtain ⟨γ', hγ', hcl⟩ := IsMeridianLoop.exists_isPointMeridian
      (P := S.points) (p := (S.point i).proj) (down := S.sign i)
      (fun x ↦ S.mem_image_verticalGraph) (fun t _ ↦ S.strandBand_proj i t) hmer
      S.tubeProjection fun _ ↦ rfl
    rw [show (hκ.fingerProjection V).comp γ = S.tubeProjection.comp (incl.comp γ) from rfl, hcl,
      map_zsmul]
    exact S.omega_meridian i γ' hγ'
  · have hcur : ∀ t, (hκ.fingerGraph V).curve (Sum.inr (finSumFinEquiv (Sum.inr i))) t =
        (κ i (archPlace t), archTime t) := fun t ↦
      congrArg Bundle.TotalSpace.proj (congrFun (hκ.edge_arch i) t)
    -- the loop projects to one that bounds off the points
    have hoff : ∀ p, (φ (disc p)).1 ∈ S.pointsᶜ := fun p h ↦ by
      have hmem : φ (disc p) ∈ (hκ.fingerGraph V).image := by
        rw [hκ.image_fingerGraph]
        exact Or.inl ⟨h, trivial⟩
      rw [haxis _ hmem, hcur] at h
      exact (hκ.disjoint_points i).notMem_of_mem_left ⟨_, rfl⟩ h
    have hS : loopHomologyClass ((hκ.fingerProjection V).comp γ) = 0 :=
      loopHomologyClass_eq_zero_of_homotopic_const
        (c := ⟨(φ 0).1, by simpa [disc] using hoff (1, 1)⟩) ⟨{
        toFun := fun p ↦ ⟨(φ (disc p)).1, hoff p⟩
        continuous_toFun := (continuous_fst.comp (hφc.comp disc.continuous)).subtype_mk _
        map_zero_left := fun w ↦ Subtype.ext (show (φ (disc (0, w))).1 = (γ w).1.1 by
          simp [disc, hw])
        map_one_left := fun w ↦ Subtype.ext (show (φ (disc (1, w))).1 = (φ 0).1 by
          simp [disc]) }⟩
    rw [hS, map_zero, zero_add, hκ.increment_winding_meridian
      (K := (hκ.fingerGraph V).image)
      (by rw [hκ.image_fingerGraph]; exact subset_union_right) i (fun t _ ↦ hcur t)
      ⟨φ, hloc, hinj, hor, hK, ⟨s, hs, hsc, hsa⟩, hw⟩ _ fun w ↦ rfl,
      show (2 * π * Complex.I : ℂ) = ((1 : ℤ) : ℂ) * (2 * π * Complex.I) by simp,
      CircleWinding.turnDegree_int_mul, one_zsmul]
    exact hV

/-- The tube with vertical arcs and arches, as a decorated cobordism of weight zero. -/
@[reducible]
def fingerCap : DecoratedCobordism (hκ.fingerSurface hV) S where
  bordism := S.identityBordism
  weight := 0
  graph := hκ.fingerGraph V
  endEquiv := hκ.fingerEnds
  isMarkedEnd i b e h := by
    have he : e = finProdFinEquiv (i, b) := (Sum.inr.inj h).symm
    subst he
    obtain ⟨e, rfl⟩ := finSumFinEquiv.surjective i
    rcases e with j | j
    · rw [hκ.fingerEnds_line]
      show Sum.elim _ _ (Sum.map _ _
        (if decide (b = 1) = S.sign j then Sum.inl j else Sum.inr j))
      have ht : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ b.isLt⟩
      by_cases hb : decide (b = 1) = S.sign j
      · rw [if_pos hb]
        simp only [Sum.map_inl, Sum.elim_inl, bottomPoint, Equiv.symm_apply_apply]
        refine ⟨hκ.isMarkedEnd_line (c := 0) S.identityBordism_inFace j b (Subtype.ext ?_), hb⟩
        rw [coe_segmentHeight _ ht, ← hb]
        fin_cases b <;> simp
      · rw [if_neg hb]
        simp only [Sum.map_inr, Sum.elim_inr, id_eq]
        have hb' : decide (b = 0) = S.sign j := by
          rw [show decide (b = 0) = !decide (b = 1) by fin_cases b <;> rfl]
          revert hb
          cases decide (b = 1) <;> cases S.sign j <;> simp
        refine ⟨hκ.isMarkedEnd_line (c := 1) S.identityBordism_outFace j b (Subtype.ext ?_), hb'⟩
        rw [coe_segmentHeight _ ht, ← hb']
        fin_cases b <;> simp
    · rw [hκ.fingerEnds_arch]
      simp only [Sum.elim_inl, bottomPoint, Equiv.symm_apply_apply, Sum.elim_inr, comp_apply]
      exact ⟨hκ.isMarkedEnd_arch S.identityBordism_inFace j b, trivial⟩
  image_inter_boundary := by
    ext ⟨x, t⟩
    constructor
    · rintro ⟨hp, hb⟩
      rw [S.identityBordism.boundary_eq] at hb
      rcases hb with ⟨⟨y, c⟩, hc, hy⟩ | ⟨⟨y, c⟩, hc, hy⟩ <;> obtain rfl : c = 0 := hc
      · rw [show S.identityBordism.inCollar (y, 0) = (y, 0) from S.identityBordism_inFace y] at hy
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy
        exact Or.inl ⟨y, (hκ.bottom_mem_image_iff V).1 hp, S.identityBordism_inFace y⟩
      · rw [show S.identityBordism.outCollar (y, 0) = (y, 1) from
          S.identityBordism_outFace y] at hy
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy
        refine Or.inr ⟨y, ?_, S.identityBordism_outFace y⟩
        rcases (hκ.image_fingerGraph V).subset hp with ⟨hy, -⟩ | h
        · exact hy
        obtain ⟨j, ⟨z, u⟩, ⟨-, hu⟩, e⟩ := mem_iUnion.1 h
        obtain rfl : u = 1 := congrArg Prod.snd e
        have h1 : (1 : ℝ) = Arch.height (z 1) := hu
        linarith [Arch.height_le_half (z 1)]
    · rintro (⟨y, hy, e⟩ | ⟨y, hy, e⟩)
      · refine ⟨?_, e ▸ S.identityBordism.inFace_mem_boundary y⟩
        rw [← e, identityBordism_inFace]
        exact (hκ.bottom_mem_image_iff V).2 hy
      · refine ⟨?_, e ▸ S.identityBordism.outFace_mem_boundary y⟩
        rw [← e, identityBordism_outFace]
        exact (hκ.image_fingerGraph V).symm.subset (Or.inl ⟨hy, trivial⟩)
  omega := hκ.fingerClass V a
  omega_inFace f h hf := RelativeCohomologyOne.map_congr
    (ContinuousMap.ext fun x ↦ Subtype.ext ((hf x).trans (S.identityBordism_inFace x.1))) h
    (hκ.mapsTo_bottom V) _
  omega_outFace f h hf := hκ.map_fingerClass_top V a f h
    fun x ↦ (hf x).trans (S.identityBordism_outFace x.1)
  omega_meridian := hκ.weightDegree_fingerClass hV
  admissible x hx := by
    exfalso
    have : ConnectedSpace (Icc (0 : ℝ) 1) :=
      isConnected_iff_connectedSpace.1 (isConnected_Icc zero_le_one)
    refine disjoint_left.1 hx ?_ ⟨x.1, rfl⟩
    exact (isPreconnected_range (f := fun t : Icc (0 : ℝ) 1 ↦ (x.1, t))
      (continuous_const.prodMk continuous_id)).subset_connectedComponent ⟨x.2, rfl⟩
      ⟨0, (S.identityBordism_inFace x.1).symm⟩

/-- The tube with vertical arcs and arches is a finger cap. -/
theorem isFingerCap_fingerCap : (hκ.fingerCap hV).IsFingerCap κ V := by
  refine ⟨hκ, Diffeomorph.refl _ _ _, id, contMDiff_id, bijective_id, fun p ↦ ?_,
    isOrientationPreserving_id _, fun y ↦ (S.identityBordism_outFace y).symm,
    fun x ↦ (S.identityBordism_inFace x).symm, image_id _, (image_id _).symm, rfl, rfl,
    fun p q γ hp hq hγ ↦ hκ.pathValue_fingerClass V a γ hp hq fun t ↦ ?_⟩
  · show Injective (mfderiv (collarModel 2) (collarModel 2) (id : S.Tube → S.Tube) p)
    rw [mfderiv_id]
    exact injective_id
  · obtain ⟨k, u, e⟩ := hγ t
    exact ⟨k, (congrArg Prod.fst e).symm⟩

end IsFingerPlanes

end Canon.DecoratedSurface

end
