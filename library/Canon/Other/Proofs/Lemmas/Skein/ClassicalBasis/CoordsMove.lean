import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Coords
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.SupportedMove

/-!
# Moving a diagram by a family of maps of the plane inside coordinates

A smooth family of injective immersions of the plane that starts at the identity and is fixed off a
compact subset of the target of coordinates moves a diagram by an isotopy inside the coordinates.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

namespace PlaneCoords

variable (κ : PlaneCoords S)

open Classical in
/-- A map of the plane read in coordinates, continued by the identity. -/
def extend (G : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))) (x : S.carrier) :
  S.carrier :=
  if x ∈ κ.source then κ.invFun (G (κ x)) else x

lemma extend_of_mem {G : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))} {x : S.carrier}
    (hx : x ∈ κ.source) :
    κ.extend G x = κ.invFun (G (κ x)) := if_pos hx

lemma extend_of_notMem {G : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))} {x :
    S.carrier} (hx : x ∉ κ.source) :
    κ.extend G x = x := if_neg hx

/-- Coordinates cut down to an open part of the target. -/
def restrict {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (h : U ⊆ κ.target) : PlaneCoords
  S where
  toPartialEquiv :=
    { toFun := κ.toFun
      invFun := κ.invFun
      source := κ.source ∩ κ.toFun ⁻¹' U
      target := U
      map_source' := fun _ hx => hx.2
      map_target' := fun z hz => ⟨κ.map_target (h hz), by rwa [mem_preimage, κ.right_inv' (h hz)]⟩
      left_inv' := fun _ hx => κ.left_inv hx.1
      right_inv' := fun _ hz => κ.right_inv (h hz) }
  open_source := κ.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage κ.open_source hU
  contMDiffOn_toFun := κ.contMDiffOn_toFun.mono inter_subset_left
  contMDiffOn_invFun := κ.contMDiffOn_invFun.mono h

end PlaneCoords

namespace PlaneCoords

variable (κ : PlaneCoords S) {G : ℝ → (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))}

/-- The points of a diagram after it was moved inside coordinates. -/
lemma extend_image (hmaps : ∀ s, MapsTo (G s) κ.target κ.target) (T : Set S.carrier) (s : ℝ) :
    κ.extend (G s) '' T \ κ.source = T \ κ.source ∧
      κ.extend (G s) '' T ∩ κ.source = κ.invFun '' (G s '' {z ∈ κ.target | κ.invFun z ∈ T}) := by
  have hmem : ∀ y, κ.extend (G s) y ∈ κ.source ↔ y ∈ κ.source := fun y => by
    by_cases h : y ∈ κ.source
    · rw [κ.extend_of_mem h]
      exact iff_of_true (κ.map_target (hmaps s (κ.map_source h))) h
    · rw [κ.extend_of_notMem h]
  constructor
  · ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hn⟩
      have hy' : y ∉ κ.source := fun h => hn ((hmem y).2 h)
      rw [κ.extend_of_notMem hy'] at hn ⊢
      exact ⟨hy, hn⟩
    · exact fun ⟨hx, hn⟩ => ⟨⟨x, hx, κ.extend_of_notMem hn⟩, hn⟩
  · ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hs⟩
      have hy' := (hmem y).1 hs
      exact ⟨G s (κ y), ⟨κ y, ⟨κ.map_source hy', mem_of_eq_of_mem (κ.left_inv hy') hy⟩, rfl⟩,
        (κ.extend_of_mem hy').symm⟩
    · rintro ⟨_, ⟨z, ⟨hz, hzT⟩, rfl⟩, rfl⟩
      refine ⟨⟨_, hzT, ?_⟩, κ.map_target (hmaps s hz)⟩
      exact (κ.extend_of_mem (κ.map_target hz)).trans
        (congrArg (fun w => κ.invFun (G s w)) (κ.right_inv hz))

variable {K : Set S.carrier}

/-- A family of injective immersions of the target, fixed off a closed set of the surface whose
unmarked interior points lie in the coordinates, gives such a family on the surface. -/
lemma extend_props (htarget : IsOpen κ.target) (hfree : κ.source ⊆ S.freePoints)
    (hK : IsClosed K) (hKs : K ∩ S.freePoints ⊆ κ.source)
    (h0 : ∀ z ∈ κ.target, G 0 z = z) (hG : ContDiffOn ℝ ∞ (Function.uncurry G) (univ ×ˢ κ.target))
    (hmaps : ∀ s, MapsTo (G s) κ.target κ.target) (hinj : ∀ s, InjOn (G s) κ.target)
    (himm : ∀ s, ∀ z ∈ κ.target, Function.Injective (fderiv ℝ (G s) z))
    (hoff : ∀ s, ∀ z ∈ κ.target, κ.invFun z ∉ K → G s z = z) :
    κ.extend (G 0) = id ∧ (∀ s, ∀ x ∉ K, κ.extend (G s) x = x) ∧
    (∀ s, ∀ x ∈ S.freePoints, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
      (fun p : ℝ × S.carrier => κ.extend (G p.1) p.2) (s, x)) ∧
    (∀ s, ∀ x ∈ S.freePoints, κ.extend (G s) x ∈ S.freePoints) ∧
    (∀ s, ∀ x ∈ S.freePoints,
      Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (κ.extend (G s)) x)) ∧
    (∀ s, Function.Injective (κ.extend (G s))) ∧ ∀ s, ∀ x ∈ S.marked, κ.extend (G s) x = x := by
  set F : ℝ → S.carrier → S.carrier := fun s => κ.extend (G s)
  have hoff' : ∀ s, ∀ x ∉ K, F s x = x := fun s x hx => by
    by_cases h : x ∈ κ.source
    · show κ.extend (G s) x = x
      rw [κ.extend_of_mem h, hoff s _ (κ.map_source h) fun hk => hx (mem_of_eq_of_mem (κ.left_inv
        h).symm hk)]
      exact κ.left_inv h
    · exact κ.extend_of_notMem h
  have hF0 : F 0 = id := by
    funext x
    by_cases h : x ∈ κ.source
    · show κ.extend (G 0) x = x
      rw [κ.extend_of_mem h, h0 _ (κ.map_source h)]
      exact κ.left_inv h
    · exact κ.extend_of_notMem h
  have hmem : ∀ s x, F s x ∈ κ.source ↔ x ∈ κ.source := fun s x => by
    by_cases h : x ∈ κ.source
    · exact iff_of_true
        (by rw [show F s x = _ from κ.extend_of_mem h]; exact κ.map_target (hmaps s (κ.map_source
          h)))
        h
    · rw [show F s x = x from κ.extend_of_notMem h]
  have hFκ : ∀ s x, x ∈ κ.source → κ (F s x) = G s (κ x) := fun s x h => by
    rw [show F s x = _ from κ.extend_of_mem h]
    exact κ.right_inv (hmaps s (κ.map_source h))
  have hFinj : ∀ s, Function.Injective (F s) := fun s x y e => by
    by_cases hx : x ∈ κ.source
    · have hy : y ∈ κ.source := (hmem s y).1 (e ▸ (hmem s x).2 hx)
      exact κ.injOn hx hy (hinj s (κ.map_source hx) (κ.map_source hy)
        ((hFκ s x hx).symm.trans (e ▸ hFκ s y hy)))
    · have hy : y ∉ κ.source := fun hy => hx ((hmem s x).1 (e ▸ (hmem s y).2 hy))
      rwa [show F s x = x from κ.extend_of_notMem hx,
        show F s y = y from κ.extend_of_notMem hy] at e
  have hfree' : ∀ s, ∀ x ∈ S.freePoints, F s x ∈ S.freePoints := fun s x hx => by
    by_cases h : x ∈ κ.source
    · exact hfree ((hmem s x).2 h)
    · rwa [show F s x = x from κ.extend_of_notMem h]
  have hopen : ∀ x ∈ S.freePoints, x ∉ κ.source → x ∉ K := fun x hx h hk => h (hKs ⟨hk, hx⟩)
  have hsmooth : ∀ s, ∀ x ∈ S.freePoints,
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun p : ℝ × S.carrier => F p.1 p.2) (s, x) := by
    intro s x hx
    by_cases h : x ∈ κ.source
    · have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin 2))) ∞
          (fun p : ℝ × S.carrier => (p.1, κ p.2)) (s, x) :=
        contMDiffAt_fst.prodMk_space
          (((κ.contMDiffOn_toFun x h).contMDiffAt (κ.open_source.mem_nhds h)).comp (s, x)
            contMDiffAt_snd)
      have h2 : ContDiffAt ℝ ∞ (Function.uncurry G) (s, κ x) :=
        hG.contDiffAt ((isOpen_univ.prod htarget).mem_nhds ⟨trivial, κ.map_source h⟩)
      refine (((κ.contMDiffOn_invFun _ (hmaps s (κ.map_source h))).contMDiffAt
        (htarget.mem_nhds (hmaps s (κ.map_source h)))).comp (s, x)
          (f := fun p : ℝ × S.carrier => G p.1 (κ p.2))
          (h2.contMDiffAt.comp (s, x) h1)).congr_of_eventuallyEq ?_
      filter_upwards [(κ.open_source.preimage continuous_snd).mem_nhds h] with p hp
      exact κ.extend_of_mem hp
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [(hK.isOpen_compl.preimage continuous_snd).mem_nhds (hopen x hx h)] with p hp
      exact hoff' _ _ hp
  refine ⟨hF0, hoff', hsmooth, hfree', fun s x hx => ?_, hFinj, fun s x hx =>
    κ.extend_of_notMem fun h => (hfree h).2 hx⟩
  by_cases h : x ∈ κ.source
  · have hd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (F s) x :=
      ((hsmooth s x hx).comp x (f := fun y => (s, y))
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
    have hG1 : DifferentiableAt ℝ (G s) (κ x) :=
      ((hG.contDiffAt ((isOpen_univ.prod htarget).mem_nhds ⟨trivial, κ.map_source h⟩)).comp (κ x)
        (f := fun z : EuclideanSpace ℝ (Fin 2) => (s, z))
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have e : κ ∘ F s =ᶠ[𝓝 x] G s ∘ κ :=
      eventually_of_mem (κ.open_source.mem_nhds h) fun y hy => hFκ s y hy
    have h1 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, (EuclideanSpace ℝ (Fin 2))) (κ ∘ F s) x
        ((κ.differential (F s x)).comp (mfderiv (𝓡∂ 2) (𝓡∂ 2) (F s) x)) :=
      (κ.hasMFDerivAt ((hmem s x).2 h)).comp x hd.hasMFDerivAt
    have h2 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, (EuclideanSpace ℝ (Fin 2))) (G s ∘ κ) x
        ((fderiv ℝ (G s) (κ x)).comp (κ.differential x)) :=
      hG1.hasFDerivAt.hasMFDerivAt.comp x (κ.hasMFDerivAt h)
    have h3 := h1.mfderiv.symm.trans ((e.mfderiv_eq).trans h2.mfderiv)
    intro v w hvw
    exact κ.injective_differential h (himm s (κ x) (κ.map_source h)
      ((DFunLike.congr_fun h3 v).symm.trans
        ((congrArg (κ.differential (F s x)) hvw).trans (DFunLike.congr_fun h3 w))))
  · have e : F s =ᶠ[𝓝 x] id :=
      eventually_of_mem (hK.isOpen_compl.mem_nhds (hopen x hx h)) fun y hy => hoff' s y hy
    rw [e.mfderiv_eq, mfderiv_id]
    exact fun v w hvw => hvw

end PlaneCoords

/-- A family of plane maps supported in coordinates moves a diagram by an isotopy. -/
theorem CurveDiagram.exists_isIsotopic_coords (D : CurveDiagram S) (κ : PlaneCoords S)
    (htarget : IsOpen κ.target) (hfree : κ.source ⊆ S.freePoints) {K : Set (EuclideanSpace ℝ (Fin
      2))} (hK : IsCompact K)
    (hKt : K ⊆ κ.target) {G : ℝ → (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))} (h0 : ∀
      z, G 0 z = z)
    (hG : ContDiff ℝ ∞ (Function.uncurry G)) (hinj : ∀ s, Function.Injective (G s))
    (himm : ∀ s z, Function.Injective (fderiv ℝ (G s) z)) (hoff : ∀ s, ∀ z ∉ K, G s z = z) :
    ∃ D' : CurveDiagram S, D.IsIsotopic D' ∧ D'.image \ κ.source = D.image \ κ.source ∧
      D'.image ∩ κ.source = κ.invFun '' (G 1 '' {z ∈ κ.target | κ.invFun z ∈ D.image}) := by
  have hmaps : ∀ s, MapsTo (G s) κ.target κ.target := fun s z hz => by
    by_contra h
    have h' := hinj s (hoff s _ fun hk => h (hKt hk))
    rw [h'] at h
    exact h hz
  have hK' : IsCompact (κ.invFun '' K) :=
    hK.image_of_continuousOn (κ.contMDiffOn_invFun.continuousOn.mono hKt)
  have hK's : κ.invFun '' K ⊆ κ.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact κ.map_target (hKt hz)
  obtain ⟨e0, eoff, esm, -, eimm, einj, -⟩ := κ.extend_props htarget hfree hK'.isClosed
    (inter_subset_left.trans hK's) (fun z _ => h0 z) hG.contDiffOn hmaps
    (fun s => (hinj s).injOn) (fun s z _ => himm s z)
    fun s z _ hz => hoff s z fun hk => hz ⟨z, hk, rfl⟩
  obtain ⟨D', hiso, himg⟩ := exists_isIsotopic_map_of_support hK' (hK's.trans hfree) e0 esm
    eimm einj eoff D
  refine ⟨D', hiso, ?_⟩
  rw [himg]
  exact κ.extend_image hmaps D.image 1

end Canon.MarkedSurface

end
